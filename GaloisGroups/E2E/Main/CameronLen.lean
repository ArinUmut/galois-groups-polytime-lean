import Mathlib
import GaloisGroups.E2E.CameronGalois.Main
import GaloisGroups.E2E.Core.LandauCost

/-!
# The number of generators returned by the Cameron branch

The order of `G` is computed from the generators that a branch returns, at a cost polynomial in
their number. For the Cameron branch the number is bounded here.

* `capLandau`: WP-1b's `landauLabP` with the list of elements cut at the bound `b`. On valid input
  with `|G| ≤ b` the list has `|G|` elements, so the cut changes nothing (`capLandau_isLandauLabSepAlg`),
  and every answer has at most `b` elements (`length_capLandau_le`).
* `structProg_run_some`: an output of `structProg` is `outGens S U gU` for an answer `gU` of the
  Landau call with bound `2^r r!`; `length_structProg_le`: it has at most `2^r r! + r m³` elements.
* `length_cameronProg_le`: an output of the Cameron branch has at most `n^{log₂ log₂ n + 2} + n⁴`
  elements; `length_cameronProg_le_of_cameron`: on a Cameron group of type `(m, k, r)` with `m ≥ 5`,
  at most `2^r r! + n⁴` (the structures are tried in increasing order of `r`).
-/

namespace GaloisGroups.E2E

open Polynomial Equiv GaloisGroups

/-! ### Landau with the element list cut at the bound -/

/-- **Landau's algorithm with the element list cut at `b`.**

Uncharged local steps: those of `landauLabP`, and the cut `List.take b` of the answer. -/
def capLandau : LandauLabProg := fun g a b =>
  (fun o => o.map (List.take b)) <$> Core.landauLabP g a b

variable {O : GOracle}

theorem run_capLandau (g : ℤ[X]) (a : List (ℚ × ℚ)) (b : ℕ) :
    (capLandau g a b).run O = ((Core.landauLabP g a b).run O).map (List.take b) := by
  simp [capLandau]

theorem cost_capLandau (g : ℤ[X]) (a : List (ℚ × ℚ)) (b : ℕ) :
    (capLandau g a b).cost O = (Core.landauLabP g a b).cost O := by
  simp [capLandau]

theorem length_capLandau_le {g : ℤ[X]} {a : List (ℚ × ℚ)} {b : ℕ}
    {els : List (Perm (Fin g.natDegree))} (h : (capLandau g a b).run O = some els) :
    els.length ≤ b := by
  rw [run_capLandau] at h
  cases h' : (Core.landauLabP g a b).run O with
  | none => rw [h'] at h; simp at h
  | some l =>
    rw [h'] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h]
    exact List.length_take_le _ _

theorem capLandau_isLandauLabSepAlg : IsLandauLabSepAlg capLandau := by
  intro O hO
  obtain ⟨hc, hk⟩ := Core.landauLabP_isLandauLabSepAlg O hO
  refine ⟨fun g a ℓ b hm hsep hl hb => ⟨fun hle => ?_, fun hlt => ?_⟩, fun hA => ?_⟩
  · obtain ⟨els, hrun, hnd, hmem⟩ := (hc g a ℓ b hm hsep hl hb).1 hle
    have hlen : els.length ≤ b := by
      have := (genGroup_eq_and_card_of_elements hnd hmem).2
      omega
    refine ⟨els, ?_, hnd, hmem⟩
    rw [run_capLandau, hrun, Option.map_some, List.take_of_length_le hlen]
  · rw [run_capLandau, (hc g a ℓ b hm hsep hl hb).2 hlt]
    rfl
  · obtain ⟨K, -, hcost⟩ := hk hA
    refine ⟨K + 1, fun g a b els h => ?_, fun g a b => ?_⟩
    · have h1 := length_capLandau_le h
      have h2 : 1 ≤ (b + inSize g a + 2) ^ (K + 1) := Nat.one_le_pow _ _ (by omega)
      have h3 : b + inSize g a + 2 ≤ (b + inSize g a + 2) ^ (K + 1) :=
        Nat.le_self_pow (by omega) _
      nlinarith
    · rw [cost_capLandau]
      refine (hcost g a b).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega)
        (by omega)))

/-! ### The output of one structure -/

theorem length_tripleList_le (m : ℕ) : (tripleList m).length ≤ m ^ 3 := by
  unfold tripleList
  rw [List.length_flatMap]
  have h : ∀ a ∈ List.finRange m, ((List.finRange m).flatMap fun b =>
      ((List.finRange m).filter fun c => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)).map fun c => (a, b, c)).length
        ≤ m * m := by
    intro a _
    rw [List.length_flatMap]
    have h' : ∀ b ∈ List.finRange m, (((List.finRange m).filter fun c =>
        decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)).map fun c => (a, b, c)).length ≤ m := by
      intro b _
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (List.length_finRange).le
    have := List.sum_le_card_nsmul _ m (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact h' b hb)
    simpa [List.length_finRange] using this
  have := List.sum_le_card_nsmul _ (m * m) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at this
  calc _ ≤ m * (m * m) := this
    _ = m ^ 3 := by ring

theorem length_threeCycleList_le (m r : ℕ) : (threeCycleList m r).length ≤ r * m ^ 3 := by
  unfold threeCycleList
  rw [List.length_flatMap]
  have := List.sum_le_card_nsmul ((List.finRange r).map fun c =>
      ((threeCyclesL m).map fun t => (SemidirectProduct.inl (Pi.mulSingle c t) : Wr m r)).length)
    (m ^ 3) (by
      intro x hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      rw [List.length_map, threeCyclesL, List.length_map]
      exact length_tripleList_le m)
  simpa [List.length_finRange] using this

section Struct

variable {f : ℤ[X]} {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)

theorem length_outGens_le (U : ℤ[X]) (gU : List (Perm (Fin U.natDegree))) :
    (outGens S U gU).length ≤ gU.length + S.r * S.m ^ 3 := by
  unfold outGens
  split_ifs
  · rw [List.length_map, List.length_append, List.length_map]
    have := length_threeCycleList_le S.m S.r
    omega
  · simp

/-- An output of `structProg` is `outGens S U gU` for an answer `gU` of the Landau call with bound
`2^r r!`. -/
theorem structProg_run_some {progT : TupProg} {progR : ResProg} {progL : LanProg}
    {a : List (ℚ × ℚ)} {gens : List (Perm (Fin f.natDegree))}
    (h : (structProg S progT progR progL a).run O = some gens) :
    ∃ (U : ℤ[X]) (bU : List (ℚ × ℚ)) (gU : List (Perm (Fin U.natDegree))),
      (progL U bU (2 ^ S.r * S.r.factorial)).run O = some gU ∧ gens = outGens S U gU := by
  unfold structProg at h
  rw [run_optBind_eq_some] at h
  obtain ⟨⟨c₀, H, b⟩, -, h⟩ := h
  dsimp only at h
  rw [run_optBind_eq_some] at h
  obtain ⟨⟨c₁, Hη, bη⟩, -, h⟩ := h
  dsimp only at h
  simp only [Prog.run_bind] at h
  split_ifs at h
  · rw [run_optBind_eq_some] at h
    obtain ⟨gη, -, h⟩ := h
    simp only [Prog.run_bind] at h
    split at h
    · rw [run_optBind_eq_some] at h
      obtain ⟨⟨U, bU⟩, -, h⟩ := h
      dsimp only at h
      rw [run_optBind_eq_some] at h
      obtain ⟨gU, hgU, h⟩ := h
      simp only [Prog.run_pure', Option.some.injEq] at h
      exact ⟨U, bU, gU, hgU, h.symm⟩
    · simp at h
  · simp at h

/-- **The number of generators of one structure**: at most `2^r r! + r m³`. -/
theorem length_structProg_le {progT : TupProg} {progR : ResProg} {a : List (ℚ × ℚ)}
    {gens : List (Perm (Fin f.natDegree))}
    (h : (structProg S progT progR capLandau a).run O = some gens) :
    gens.length ≤ 2 ^ S.r * S.r.factorial + S.r * S.m ^ 3 := by
  obtain ⟨U, bU, gU, hgU, rfl⟩ := structProg_run_some S h
  have h1 := length_capLandau_le hgU
  have h2 := length_outGens_le S U gU
  omega

end Struct

/-! ### The output of the branch -/

/-- The first `some` of a loop over a list sorted by `R` comes from an item at or before any item
with a `some`. -/
theorem firstSomeM_eq_some_le_of_pairwise {α β : Type} {g : α → GProg (Option β)} {R : α → α → Prop}
    {l : List α} (hl : l.Pairwise R) {x : α} (hx : x ∈ l) {b : β} (hb : (g x).run O = some b)
    {c : β} (hc : (firstSomeM g l).run O = some c) :
    ∃ y ∈ l, (y = x ∨ R y x) ∧ (g y).run O = some c := by
  rw [run_firstSomeM] at hc
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.findSome?_cons] at hc
    cases hy : (g y).run O with
    | some c' =>
      rw [hy] at hc
      refine ⟨y, List.mem_cons_self, ?_, hy.trans hc⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (hl.1 x hx')
    | none =>
      rw [hy] at hc
      have hx' : x ∈ l := by
        rcases List.mem_cons.1 hx with rfl | hx'
        · rw [hb] at hy; exact absurd hy (by simp)
        · exact hx'
      obtain ⟨z, hz, hzx, hzc⟩ := ih hl.2 hx' hc
      exact ⟨z, List.mem_cons_of_mem y hz, hzx, hzc⟩

theorem cameronProg_run_some {progT : TupProg} {progR : ResProg} {progL : LanProg} {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {gens : List (Perm (Fin f.natDegree))}
    (h : (cameronProg progT progR progL f a).run O = some gens) :
    ∃ p ∈ sortByR ((structList ((progT f a 2).run O)).run O),
      (structProg (f := f) p.2 progT progR progL a).run O = some gens := by
  unfold cameronProg at h
  simp only [Prog.run_bind] at h
  exact firstSomeM_eq_some h

/-- **The number of generators returned by the Cameron branch**, on every input. -/
theorem length_cameronProg_le {progT : TupProg} {progR : ResProg} {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {gens : List (Perm (Fin f.natDegree))}
    (h : (cameronProg progT progR capLandau f a).run O = some gens) :
    gens.length ≤ f.natDegree ^ (Nat.log 2 (Nat.log 2 f.natDegree) + 2) + f.natDegree ^ 4 := by
  obtain ⟨p, hp, hrun⟩ := cameronProg_run_some h
  obtain ⟨hm, hk, h5, -, hr⟩ := mem_sortByR hp
  have h1 := length_structProg_le p.2 hrun
  have h2 : 2 ^ p.2.r * p.2.r.factorial ≤
      f.natDegree ^ (Nat.log 2 (Nat.log 2 f.natDegree) + 2) :=
    two_pow_mul_factorial_le (two_pow_le_card hk hm h5 hr)
  have h3 : p.2.r * p.2.m ^ 3 ≤ f.natDegree * f.natDegree ^ 3 :=
    Nat.mul_le_mul (r_le_card hk hm h5 hr) (Nat.pow_le_pow_left (m_le_card hk hm h5 hr) 3)
  have h4 : f.natDegree * f.natDegree ^ 3 = f.natDegree ^ 4 := by ring
  omega

/-- **The number of generators on a Cameron group** of type `(m, k, r)`, `m ≥ 5`. -/
theorem length_cameronProg_le_of_cameron {progT : TupProg} {progR : ResProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hLLL : LLLSpec O)
    (hFHS : FHSSpec O) (hSix : SixTransitiveGiant) (hIM : _root_.GaloisGroups.ImrichMillerPower)
    (hSab : _root_.GaloisGroups.SabidussiUnique) (hL : LanSepSpecO O capLandau)
    {f : ℤ[X]} {ℓ : Labelling f} {a : List (ℚ × ℚ)} (hgood : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {m k r : ℕ} (hCam : IsCameron (GalLab f ℓ) m k r) (h5 : 5 ≤ m)
    {gens : List (Perm (Fin f.natDegree))}
    (h : (cameronProg progT progR capLandau f a).run O = some gens) :
    gens.length ≤ 2 ^ r * r.factorial + f.natDegree ^ 4 := by
  obtain ⟨p, hp, hpr, gens', hgens'⟩ := cameronProg_complete_struct hT hR hL hLLL hFHS hSix hIM
    hSab hgood hprim hCam h5
  unfold cameronProg at h
  simp only [Prog.run_bind] at h
  obtain ⟨q, hq, hqp, hrun⟩ := firstSomeM_eq_some_le_of_pairwise (sortByR_pairwise _) hp hgens' h
  have hqr : q.2.r ≤ r := by
    rcases hqp with rfl | h'
    · exact hpr.le
    · exact hpr ▸ h'
  obtain ⟨hm, hk, h5', -, hr⟩ := mem_sortByR hq
  have h1 := length_structProg_le q.2 hrun
  have h2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hqr) (Nat.factorial_le hqr)
  have h3 : q.2.r * q.2.m ^ 3 ≤ f.natDegree * f.natDegree ^ 3 :=
    Nat.mul_le_mul (r_le_card hk hm h5' hr) (Nat.pow_le_pow_left (m_le_card hk hm h5' hr) 3)
  have h4 : f.natDegree * f.natDegree ^ 3 = f.natDegree ^ 4 := by ring
  omega

end GaloisGroups.E2E
