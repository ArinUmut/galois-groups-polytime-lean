import Mathlib
import GaloisGroups.E2E.CameronGalois.ProgUtil
import GaloisGroups.E2E.CameronGalois.Irreducible

/-!
# Algorithm 3.7, step 3, for one structure (inventory C.17)

`structProg` is step 3 of Algorithm 3.7 for one structure `S` of Proposition 3.3, as a program in the
oracle monad over the WP-1 subroutines (passed as arguments, to be instantiated by the programs of
the contracts `ResolventTupleOrbitsSpec`, `LabelledResolventSpec`, `LandauLabSpec`,
`LandauLabSepSpec`) and the level-0 query `factorQ` [LLL82]:

1. (coordinate polynomial) for `c₀ = 0, 1, …, 2n·C(rm, 2) + 1`, the labelled resolvent `H` of
   `(θ̂_{e(j)})_j` until the values are distinct; then `Hη` for `(η̂_c)_c` in the same way;
2. (Lemma 3.5) `H` and `Hη` irreducible (one factor each); (a) on the orbits of `Gal(H)` on
   `t`-tuples, `t = 6` for `m ≥ 8` and `t = m - 2` otherwise (`TestA`); (b) on the orbits on
   `5`-tuples (`TestB`); (c) `Gal(Hη)` by Landau with `b = r!`, then Landau on `H` with
   `b = |Gal(Hη)|` returns `none`;
3. (Lemma 3.6) for `λ = 0, …, (2r)^2`, the labelled resolvent `U` of `(û_{e(j)})_j` until the values
   are distinct; generators of `Gal(U)` by Landau with `b = 2^r r!`; the output is the list of the
   images through `ι` of their lifts (`liftSign`) and of the 3-cycles in each coordinate (`outGens`).

The tests of step 2 are propositions about the oracle answers, decided classically; they are
finite checks on lists of the answers (orbit lists, factor lists).
-/

namespace GaloisGroups

open Polynomial Equiv E2E

open scoped Classical

noncomputable section

/-- Programs computing orbits on `t`-tuples (`ResolventTupleOrbitsSpec`). -/
abbrev TupProg : Type :=
  (f : ℤ[X]) → List (ℚ × ℚ) → (t : ℕ) → GProg (List (List (Fin t ↪ Fin f.natDegree)))

/-- Programs computing labelled resolvents (`LabelledResolventSpec`). -/
abbrev ResProg : Type :=
  (f : ℤ[X]) → List (ℚ × ℚ) → (N : ℕ) → (Fin N → MvPolynomial (Fin f.natDegree) ℤ) →
    GProg (Option (ℤ[X] × List (ℚ × ℚ)))

/-- Programs for Landau's algorithm on labelled roots (`LandauLabSpec`, `LandauLabSepSpec`). -/
abbrev LanProg : Type :=
  (g : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (Option (List (Perm (Fin g.natDegree))))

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

/-- Test (a) on the orbit list `T` of `t`-tuples of roots of `H`. -/
def TestA (H : ℤ[X]) (t : ℕ) (T : List (List (Fin t ↪ Fin H.natDegree))) : Prop :=
  ∃ h : H.natDegree = S.r * S.m, ∀ (c : Fin S.r) (x y : Fin t ↪ Fin S.m),
    SameBlock T (blockTup S h c x) (blockTup S h c y)

/-- Test (b) on the orbit list `T` of `5`-tuples of roots of `H`. -/
def TestB (H : ℤ[X]) (T : List (List (Fin 5 ↪ Fin H.natDegree))) : Prop :=
  ∃ h : H.natDegree = S.r * S.m, ∀ (c c' : Fin S.r) (hcc' : c ≠ c') (x : Fin 4 ↪ Fin S.m)
    (y y' : Fin S.m), SameBlock T (blockTup5 S h hcc' x y) (blockTup5 S h hcc' x y')

/-- The 3-cycles in each coordinate, as a list. -/
def threeCycleList (m r : ℕ) : List (Wr m r) :=
  (List.finRange r).flatMap fun c =>
    ((Finset.univ.filter fun t : Perm (Fin m) => t.IsThreeCycle).toList).map fun t =>
      SemidirectProduct.inl (Pi.mulSingle c t)

theorem mem_threeCycleList {m r : ℕ} {w : Wr m r} :
    w ∈ threeCycleList m r ↔ w ∈ threeCycles m r := by
  simp only [threeCycleList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, threeCycles, Set.mem_setOf_eq]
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

variable (progT : TupProg) (progR : ResProg) (progL progS : LanProg)

/-- **Algorithm 3.7, step 3, for the structure `S`.** -/
def structProg (a : List (ℚ × ℚ)) : GProg (Option (List (Perm (Fin f.natDegree)))) :=
  optBind (firstSomeM (fun c₀ => tagSome c₀ (progR f a (S.r * S.m) (thetaFun S c₀)))
    (List.range (2 * f.natDegree * (S.r * S.m).choose 2 + 2))) fun ⟨c₀, H, b⟩ =>
  optBind (firstSomeM (fun c₁ => tagSome c₁ (progR f a S.r (etaFun S c₀ c₁)))
    (List.range (2 * S.m * S.r.choose 2 + 2))) fun ⟨c₁, Hη, bη⟩ =>
  askFactorQ H >>= fun fH =>
  askFactorQ Hη >>= fun fHη =>
  progT H b (tA S.m) >>= fun T =>
  progT H b 5 >>= fun T5 =>
  if fH.length = 1 ∧ fHη.length = 1 ∧
      TestA S H (tA S.m) T ∧ TestB S H T5 then
    optBind (progL Hη bη S.r.factorial) fun gη =>
    progL H b (Nat.card (genGroup gη)) >>= fun oC =>
    if oC = none then
      optBind (firstSomeM (fun l : ℕ => progR f a (S.r * 2) (uFun S c₀ c₁ l))
        (List.range ((2 * S.r) ^ 2 + 1))) fun ⟨U, bU⟩ =>
      optBind (progS U bU (2 ^ S.r * S.r.factorial)) fun gU => pure (some (outGens S U gU))
    else pure none
  else pure none

end

end GaloisGroups
