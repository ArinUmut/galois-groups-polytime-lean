import Mathlib
import GaloisGroups.E2E.CameronGalois.ProgUtil
import GaloisGroups.E2E.CameronGalois.Irreducible
import GaloisGroups.E2E.CameronGalois.CamSLP
import GaloisGroups.E2E.CameronGalois.ThreeCycles

/-!
# Algorithm 3.7, step 3, for one structure (inventory C.17)

`structProg` is step 3 of Algorithm 3.7 for one structure `S` of Proposition 3.3, as a computable
program in the oracle monad. Its subroutines are parameters, to be instantiated by programs meeting
the WP-1 contracts of `E2E.Interface.Contracts2` (`IsResolventTupleOrbitsAlg`,
`IsLabelledResolventAlg`, `IsLandauLabSepAlg`); it also asks the level-0 query `factorQ` [LLL82].

1. (coordinate polynomial) for `c₀ = 0, 1, …, 2n·C(rm, 2) + 1`, the labelled resolvent `H` of the
   straight-line programs `thetaSLP` until the values are distinct; then `Hη` from `etaSLP` in the
   same way, `c₁ ≤ 2m·C(r, 2) + 1`;
2. (Lemma 3.5) `H` and `Hη` irreducible (one factor each); (a) on the orbits of `Gal(H)` on
   `t`-tuples, `t = 6` for `m ≥ 8` and `t = m - 2` otherwise (`TestA`); (b) on the orbits on
   `5`-tuples (`TestB`); (c) the elements of `Gal(Hη)` by Landau with `b = r!`, then Landau on `H`
   with `b = |Gal(Hη)|` capped at `r!` (`landauCap`) returns `none`;
3. (Lemma 3.6) for `λ = 0, …, (2r)^2`, the labelled resolvent `U` of `uSLP` until the values are
   distinct; the elements of `Gal(U)` by Landau with `b = 2^r r!`; the output is the list of the
   images through `ι` of their lifts (`liftSign`) and of the 3-cycles in each coordinate (`outGens`).

Uncharged local steps:
* building the straight-line programs `thetaSLP S c₀ j`, `etaSLP S c₀ c₁ c`, `uSLP S c₀ c₁ l j`
  (`wList` filters the `n` roots through `ι`; the programs have `O(n³ log c₀)`, `O(m³ n³ log c₀c₁)`,
  `O(m² n³ log c₀ + m³ n³ log c₀c₁ + log λ)` gates), once per tried parameter;
* the tests `TestA` and `TestB`: for every coordinate `c` (resp. pair `c ≠ c'`) and all pairs of
  `t`-tuples (resp. `4`-tuples and two points) of `[m]`, a search of the orbit lists `T`, `T5`;
  `O(r² m^{2t+2} · |T| · t)` comparisons with `t ≤ 6`, where `|T|` is the length of the answer;
* the comparisons `fH.length = 1`, `fHη.length = 1` and the length of the list of elements of
  `Gal(Hη)`: linear in the answers;
* `outGens`: one lift (`liftSign`, a search of `[r]`) per element of `Gal(U)`, the list of the
  `r · m(m-1)(m-2)` 3-cycles, and the action through `ι` of each (`S.toPerm`, `n` evaluations of
  `ι`, `ι⁻¹` and of the product action).
-/

namespace GaloisGroups

open Polynomial Equiv E2E

/-- Programs computing orbits on `t`-tuples (`IsResolventTupleOrbitsAlg`). -/
abbrev TupProg : Type := TupleOrbitsProg

/-- Programs computing labelled resolvents from straight-line expressions
(`IsLabelledResolventAlg`). -/
abbrev ResProg : Type := LabelledResolventProg

/-- Programs for Landau's algorithm on labelled roots (`IsLandauLabSepAlg`). -/
abbrev LanProg : Type := LandauLabProg
/-- Sequencing on `Option`. -/
def optBind {α β : Type} (p : GProg (Option α)) (k : α → GProg (Option β)) : GProg (Option β) :=
  p >>= fun o => match o with
    | none => pure none
    | some x => k x

theorem run_optBind_eq_some {α β : Type} {O : GOracle} {p : GProg (Option α)}
    {k : α → GProg (Option β)} {b : β} :
    (optBind p k).run O = some b ↔ ∃ x, p.run O = some x ∧ (k x).run O = some b := by
  unfold optBind
  rw [Prog.run_bind]
  cases h : p.run O with
  | none => simp
  | some x => simp

theorem run_optBind_of_eq_some {α β : Type} {O : GOracle} {p : GProg (Option α)}
    {k : α → GProg (Option β)} {x : α} (h : p.run O = some x) :
    (optBind p k).run O = (k x).run O := by
  unfold optBind
  rw [Prog.run_bind, h]

/-- Tag the answer with the parameter of the search. -/
def tagSome {α β : Type} (x : α) (p : GProg (Option β)) : GProg (Option (α × β)) :=
  (fun o => o.map (x, ·)) <$> p

theorem run_tagSome {α β : Type} (O : GOracle) (x : α) (p : GProg (Option β)) :
    (tagSome x p).run O = (p.run O).map (x, ·) := by
  simp [tagSome]

/-- The query `factorQ H` [LLL82], with its answer typed as a list of polynomials. -/
def askFactorQ (H : ℤ[X]) : GProg (List ℤ[X]) := ask (.factorQ H)

theorem run_askFactorQ (O : GOracle) (H : ℤ[X]) : (askFactorQ H).run O = ansFactorQ O H := rfl

theorem cost_askFactorQ (O : GOracle) (H : ℤ[X]) :
    (askFactorQ H).cost O = O.cost (.factorQ H) := Prog.cost_ask O _

section

variable {f : ℤ[X]} {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)

/-- The `t`-tuple of roots of `H` at the points `(c, x_i)`. -/
def blockTup {H : ℤ[X]} (h : H.natDegree = S.r * S.m) (c : Fin S.r) {t : ℕ}
    (x : Fin t ↪ Fin S.m) : Fin t ↪ Fin H.natDegree :=
  x.trans ⟨fun z => (finCongr h).symm ((blockEnum S).symm (c, z)), fun a b hab => by
    simpa using congrArg Prod.snd (((finCongr h).trans (blockEnum S)).symm.injective hab)⟩

/-- The `5`-tuple of roots of `H` at the points `(c', y), (c, x_1), …, (c, x_4)`. -/
def blockTup5 {H : ℤ[X]} (h : H.natDegree = S.r * S.m) {c c' : Fin S.r} (hcc' : c ≠ c')
    (x : Fin 4 ↪ Fin S.m) (y : Fin S.m) : Fin 5 ↪ Fin H.natDegree :=
  ⟨Fin.cons (((finCongr h).trans (blockEnum S)).symm (c', y))
      fun i => ((finCongr h).trans (blockEnum S)).symm (c, x i), by
    rw [Fin.cons_injective_iff]
    refine ⟨fun ⟨i, hi⟩ => hcc' ?_, fun i j hij => x.injective ?_⟩
    · exact congrArg Prod.fst (((finCongr h).trans (blockEnum S)).symm.injective hi)
    · exact congrArg Prod.snd (((finCongr h).trans (blockEnum S)).symm.injective hij)⟩

/-- Two tuples lie in a common block of the orbit list `T`. -/
def SameBlock {N t : ℕ} (T : List (List (Fin t ↪ Fin N))) (x y : Fin t ↪ Fin N) : Prop :=
  ∃ B ∈ T, x ∈ B ∧ y ∈ B

instance {N t : ℕ} (T : List (List (Fin t ↪ Fin N))) (x y : Fin t ↪ Fin N) :
    Decidable (SameBlock T x y) := by
  unfold SameBlock; infer_instance

/-- A map `Fin t → Fin m` with an injectivity proof, as an embedding. -/
def toEmb {t m : ℕ} (x : Fin t → Fin m) (hx : ∀ i j, x i = x j → i = j) : Fin t ↪ Fin m :=
  ⟨x, fun i j h => hx i j h⟩

/-- Test (a) on the orbit list `T` of `t`-tuples of roots of `H` (tuples of `[m]` enumerated as
maps with an injectivity check). -/
def TestA (H : ℤ[X]) (t : ℕ) (T : List (List (Fin t ↪ Fin H.natDegree))) : Prop :=
  ∃ h : H.natDegree = S.r * S.m, ∀ (c : Fin S.r) (x y : Fin t → Fin S.m)
    (hx : ∀ i j, x i = x j → i = j) (hy : ∀ i j, y i = y j → i = j),
    SameBlock T (blockTup S h c (toEmb x hx)) (blockTup S h c (toEmb y hy))

instance (H : ℤ[X]) (t : ℕ) (T : List (List (Fin t ↪ Fin H.natDegree))) :
    Decidable (TestA S H t T) := by
  unfold TestA; infer_instance

/-- Test (b) on the orbit list `T` of `5`-tuples of roots of `H`. -/
def TestB (H : ℤ[X]) (T : List (List (Fin 5 ↪ Fin H.natDegree))) : Prop :=
  ∃ h : H.natDegree = S.r * S.m, ∀ (c c' : Fin S.r) (hcc' : c ≠ c') (x : Fin 4 → Fin S.m)
    (hx : ∀ i j, x i = x j → i = j) (y y' : Fin S.m),
    SameBlock T (blockTup5 S h hcc' (toEmb x hx) y) (blockTup5 S h hcc' (toEmb x hx) y')

instance (H : ℤ[X]) (T : List (List (Fin 5 ↪ Fin H.natDegree))) : Decidable (TestB S H T) := by
  unfold TestB; infer_instance

theorem testA_iff (H : ℤ[X]) (t : ℕ) (T : List (List (Fin t ↪ Fin H.natDegree))) :
    TestA S H t T ↔ ∃ h : H.natDegree = S.r * S.m, ∀ (c : Fin S.r) (x y : Fin t ↪ Fin S.m),
      SameBlock T (blockTup S h c x) (blockTup S h c y) := by
  refine exists_congr fun h => ⟨fun hA c x y => ?_, fun hA c x y hx hy => hA c _ _⟩
  exact hA c x y (fun i j hij => x.injective hij) (fun i j hij => y.injective hij)

theorem testB_iff (H : ℤ[X]) (T : List (List (Fin 5 ↪ Fin H.natDegree))) :
    TestB S H T ↔ ∃ h : H.natDegree = S.r * S.m, ∀ (c c' : Fin S.r) (hcc' : c ≠ c')
      (x : Fin 4 ↪ Fin S.m) (y y' : Fin S.m),
      SameBlock T (blockTup5 S h hcc' x y) (blockTup5 S h hcc' x y') := by
  refine exists_congr fun h => ⟨fun hB c c' hcc' x y y' => ?_,
    fun hB c c' hcc' x hx y y' => hB c c' hcc' _ y y'⟩
  exact hB c c' hcc' x (fun i j hij => x.injective hij) y y'

/-- The 3-cycles in each coordinate, as a list. -/
def threeCycleList (m r : ℕ) : List (Wr m r) :=
  (List.finRange r).flatMap fun c =>
    (threeCyclesL m).map fun t => SemidirectProduct.inl (Pi.mulSingle c t)

theorem mem_threeCycleList {m r : ℕ} {w : Wr m r} :
    w ∈ threeCycleList m r ↔ w ∈ threeCycles m r := by
  simp only [threeCycleList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    mem_threeCyclesL, threeCycles, Set.mem_setOf_eq]
  constructor
  · rintro ⟨c, t, ht, rfl⟩
    exact ⟨c, t, ht, rfl⟩
  · rintro ⟨c, t, ht, rfl⟩
    exact ⟨c, t, ht, rfl⟩

/-- The output: images through `ι` of the lifts of the generators of `Gal(U)` and of the 3-cycles. -/
def outGens (U : ℤ[X]) (gU : List (Perm (Fin U.natDegree))) : List (Perm (Fin f.natDegree)) :=
  if h : U.natDegree = S.r * 2 then
    (gU.map (fun π => liftSign S.m (Equiv.permCongr ((finCongr h).trans (uEnum S.r)) π)) ++
      threeCycleList S.m S.r).map S.toPerm
  else []

/-- The tuple length of test (a): `6` for `m ≥ 8`, `m - 2` otherwise. -/
def tA (m : ℕ) : ℕ := if 8 ≤ m then 6 else m - 2

variable (progT : TupProg) (progR : ResProg) (progL : LanProg)

/-- **Algorithm 3.7, step 3, for the structure `S`.** -/
def structProg (a : List (ℚ × ℚ)) : GProg (Option (List (Perm (Fin f.natDegree)))) :=
  optBind (firstSomeM (fun c₀ => tagSome c₀ (progR f a (S.r * S.m) (thetaSLP S c₀)))
    (List.range (2 * f.natDegree * (S.r * S.m).choose 2 + 2))) fun ⟨c₀, H, b⟩ =>
  optBind (firstSomeM (fun c₁ => tagSome c₁ (progR f a S.r (etaSLP S c₀ c₁)))
    (List.range (2 * S.m * S.r.choose 2 + 2))) fun ⟨c₁, Hη, bη⟩ =>
  askFactorQ H >>= fun fH =>
  askFactorQ Hη >>= fun fHη =>
  progT H b (tA S.m) >>= fun T =>
  progT H b 5 >>= fun T5 =>
  if fH.length = 1 ∧ fHη.length = 1 ∧
      TestA S H (tA S.m) T ∧ TestB S H T5 then
    optBind (progL Hη bη S.r.factorial) fun gη =>
    landauCap progL S.r.factorial H b gη.length >>= fun oC =>
    match oC with
    | none =>
      optBind (firstSomeM (fun l : ℕ => progR f a (S.r * 2) (uSLP S c₀ c₁ l))
        (List.range ((2 * S.r) ^ 2 + 1))) fun ⟨U, bU⟩ =>
      optBind (progL U bU (2 ^ S.r * S.r.factorial)) fun gU => pure (some (outGens S U gU))
    | some _ => pure none
  else pure none

end

end GaloisGroups
