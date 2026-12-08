import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSub4b

/-!
# Base Helpers and Combinator Specs for Recursive `NormalSubgroupInv` (`SubgroupInvFoldBase`)

Proves shared predicates (`NormalSubInvInput`, `NormalSubInvOut`), transversal lengths,
constant-bitwidth bounds, arithmetic bounds, and `combineTopInvP` correctness/cost
(`combineTopInvP_spec`, `cost_combineTopInvP_le`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Shared predicates, transversal lengths, bitwidth, and arithmetic helpers -/

section FoldHelpers

/-- Input invariant for `normalSubgroupInvAuxP` on `(pts, gGens, uGens)`. -/
def NormalSubInvInput (f : ℤ[X]) (ℓ : Labelling f) (M_amb : ℕ)
    (gGens uGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)) : Prop :=
  pts ≠ [] ∧
  pts.Nodup ∧
  genGroup gGens ≤ GalLab f ℓ ∧
  genGroup uGens ≤ genGroup gGens ∧
  (genGroup uGens).relIndex (GalLab f ℓ) * pts.length ≤ M_amb ∧
  (∀ g ∈ genGroup gGens, ∀ u ∈ genGroup uGens, g * u * g⁻¹ ∈ genGroup uGens) ∧
  (∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts) ∧
  genGroup gGens ⊓ fixKer (.star pts) ≤ genGroup uGens

/-- Output specification for `normalSubgroupInvAuxP` on `(pts, gGens, uGens)`. -/
def NormalSubInvOut (f : ℤ[X]) (ℓ : Labelling f) (M_amb : ℕ)
    (gGens uGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree))
    (z : SLP f.natDegree) : Prop :=
  z.WellFormed ∧
  z.VarsIn pts ∧
  z.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) ∧
  z.gates.length + 3 ≤
    400 * (genGroup uGens).relIndex (genGroup gGens) * 16 ^ pts.length * (f.natDegree + 2) ∧
  z.deg ≤
    400 * (genGroup uGens).relIndex (genGroup gGens) * 16 ^ pts.length * (f.natDegree + 2) ∧
  (∀ g ∈ genGroup gGens, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ genGroup uGens)

theorem normalSubInvInput_u_relIndex_gal {f : ℤ[X]} {ℓ : Labelling f} {M_amb : ℕ}
    {gGens uGens : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    (h : NormalSubInvInput f ℓ M_amb gGens uGens pts) :
    (genGroup uGens).relIndex (GalLab f ℓ) ≤ M_amb := by
  have hpos : 0 < pts.length := List.length_pos_iff.2 h.1
  calc (genGroup uGens).relIndex (GalLab f ℓ)
      ≤ (genGroup uGens).relIndex (GalLab f ℓ) * pts.length := Nat.le_mul_of_pos_right _ hpos
    _ ≤ M_amb := h.2.2.2.2.1

theorem normalSubInvInput_u_relIndex_g {f : ℤ[X]} {ℓ : Labelling f} {M_amb : ℕ}
    {gGens uGens : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    (h : NormalSubInvInput f ℓ M_amb gGens uGens pts) :
    (genGroup uGens).relIndex (genGroup gGens) ≤ M_amb := by
  have hmul := Subgroup.relIndex_mul_relIndex (genGroup uGens) (genGroup gGens) (GalLab f ℓ)
    h.2.2.2.1 h.2.2.1
  have h1 : (genGroup uGens).relIndex (genGroup gGens) ≤ (genGroup uGens).relIndex (GalLab f ℓ) := by
    rw [← hmul]
    exact Nat.le_mul_of_pos_right _ (relIndex_pos' (genGroup gGens) (GalLab f ℓ))
  exact h1.trans (normalSubInvInput_u_relIndex_gal h)

theorem constZeroSLP_spec {f : ℤ[X]} {ℓ : Labelling f} {M_amb : ℕ}
    {gGens uGens : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    (hEq : genGroup uGens = genGroup gGens) :
    NormalSubInvOut f ℓ M_amb gGens uGens pts ⟨[.const 0]⟩ := by
  refine ⟨⟨by simp, fun k hk => by simp at hk; subst hk; trivial⟩,
    fun g hg => by simp at hg; subst hg; trivial,
    fun g hg => by
      simp at hg; subst hg
      change bitLen 0 ≤ 10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20
      unfold bitLen; simp,
    ?_, ?_, fun g hg => ?_⟩
  · have hi : 1 ≤ (genGroup uGens).relIndex (genGroup gGens) := by rw [hEq]; simp
    have hp : 1 ≤ 16 ^ pts.length := Nat.one_le_pow _ 16 (by decide)
    have hpos : 1 ≤ (genGroup uGens).relIndex (genGroup gGens) * 16 ^ pts.length * (f.natDegree + 2) :=
      Nat.le_trans (by decide : 1 ≤ 1 * 1 * 2) (Nat.mul_le_mul (Nat.mul_le_mul hi hp) (by omega))
    simp only [List.length_singleton]; nlinarith
  · have hi : 1 ≤ (genGroup uGens).relIndex (genGroup gGens) := by rw [hEq]; simp
    have hp : 1 ≤ 16 ^ pts.length := Nat.one_le_pow _ 16 (by decide)
    have hpos : 1 ≤ (genGroup uGens).relIndex (genGroup gGens) * 16 ^ pts.length * (f.natDegree + 2) :=
      Nat.le_trans (by decide : 1 ≤ 1 * 1 * 2) (Nat.mul_le_mul (Nat.mul_le_mul hi hp) (by omega))
    have hdeg : (⟨[.const 0]⟩ : SLP f.natDegree).deg = 1 := by simp [SLP.deg, SLP.degs, slpScan, SLPGate.deg]
    rw [hdeg]; nlinarith
  · have hrel : (⟨[.const 0]⟩ : SLP f.natDegree).relabel g = ⟨[.const 0]⟩ := rfl
    rw [hrel, hEq]; exact ⟨fun _ => hg, fun _ => rfl⟩

theorem genGroup_append_eq {n : ℕ} (l₁ l₂ : List (Perm (Fin n))) :
    genGroup (l₁ ++ l₂) = genGroup l₁ ⊔ genGroup l₂ := by
  unfold genGroup; rw [← Subgroup.closure_union]; congr 1; ext x; simp

theorem fixKer_star_eq_iInf_stabilizer {n : ℕ} (S : List (Fin n)) :
    (⨅ b ∈ S, MulAction.stabilizer (Perm (Fin n)) b) = fixKer (.star S) := by
  ext g
  simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, Perm.smul_def]
  constructor
  · intro hg x hx; rw [RootTree.leaves_star] at hx; exact hg x hx
  · intro hg x hx; have := hg x; rw [RootTree.leaves_star] at this; exact this hx

theorem isLeftTransversal_length_eq {n : ℕ} {A K : Subgroup (Perm (Fin n))}
    (_hKA : K ≤ A) {ts : List (Perm (Fin n))} (htr : IsLeftTransversal A K ts) :
    ts.length = K.relIndex A := by
  let f : Fin ts.length → A ⧸ K.subgroupOf A := fun i =>
    QuotientGroup.mk ⟨ts[i], htr.1 _ (List.getElem_mem _)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    change QuotientGroup.mk (⟨ts[i], htr.1 _ (List.getElem_mem _)⟩ : A) =
      QuotientGroup.mk ⟨ts[j], htr.1 _ (List.getElem_mem _)⟩ at hij
    rw [QuotientGroup.eq] at hij
    have hmem : ts[i]⁻¹ * ts[j] ∈ K := hij
    have heq := htr.2.2.1 ts[i] (List.getElem_mem _) ts[j] (List.getElem_mem _) hmem
    exact Fin.ext (htr.2.1.getElem_inj_iff.1 heq)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientGroup.mk_surjective (s := K.subgroupOf A) q
    obtain ⟨t, ht, hta⟩ := htr.2.2.2 a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    exact ⟨⟨i, hi⟩, QuotientGroup.eq.2 hta⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  change ts.length = (K.subgroupOf A).index
  rw [Subgroup.index_eq_card]
  simpa [Fintype.card_fin] using hcard

theorem isLeftTransversal_tail_length_le {n : ℕ} {A K : Subgroup (Perm (Fin n))}
    (hKA : K ≤ A) {ts : List (Perm (Fin n))} (htr : IsLeftTransversal A K ts) :
    ts.tail.length ≤ K.relIndex A :=
  (by simp [List.length_tail] : ts.tail.length ≤ ts.length).trans
    (isLeftTransversal_length_eq hKA htr).le

theorem bitLen_constBound_of_nat_mul {n M k : ℕ} (hk : k ≤ 1 + n * M * M) :
    bitLen (k : ℤ) ≤ 10 * n + 4 * Nat.size (M + 2) + 20 := by
  have hn_lt : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hM_lt : M + 2 < 2 ^ Nat.size (M + 2) := Nat.size_le.1 le_rfl
  have hM_lt' : M + 1 ≤ 2 ^ Nat.size (M + 2) := by omega
  have hprod1 : n * M + 1 ≤ 2 ^ n * 2 ^ Nat.size (M + 2) :=
    (by nlinarith : n * M + 1 ≤ (n + 1) * (M + 1)).trans (Nat.mul_le_mul hn_lt hM_lt')
  have hprod2 : n * M * M + 1 ≤ 2 ^ n * 2 ^ Nat.size (M + 2) * 2 ^ Nat.size (M + 2) :=
    (by nlinarith : n * M * M + 1 ≤ (n * M + 1) * (M + 1)).trans (Nat.mul_le_mul hprod1 hM_lt')
  have hpow : 2 ^ n * 2 ^ Nat.size (M + 2) * 2 ^ Nat.size (M + 2) =
      2 ^ (n + 2 * Nat.size (M + 2)) := by rw [← pow_add, ← pow_add]; ring_nf
  rw [hpow] at hprod2
  have hk_lt : k < 2 ^ (n + 2 * Nat.size (M + 2) + 1) := by rw [pow_succ']; omega
  have hsz : Nat.size k ≤ n + 2 * Nat.size (M + 2) + 1 := Nat.size_le.2 hk_lt
  unfold bitLen; rw [Int.natAbs_natCast]; omega

theorem bitLen_constBound_of_n_cube {n M k : ℕ} (hk : k ≤ n ^ 3) :
    bitLen (k : ℤ) ≤ 10 * n + 4 * Nat.size (M + 2) + 20 := by
  have hn_lt : n < 2 ^ n := Nat.lt_two_pow_self
  have hcube : n ^ 3 < (2 ^ n) ^ 3 := Nat.pow_lt_pow_left hn_lt (by decide)
  rw [← pow_mul] at hcube
  have hsz : Nat.size k ≤ n * 3 := Nat.size_le.2 (lt_of_le_of_lt hk hcube)
  unfold bitLen; rw [Int.natAbs_natCast]; omega

theorem bitLen_constBound_of_add_one {n M k : ℕ} (hk : k ≤ 1 + M) :
    bitLen (k : ℤ) ≤ 10 * n + 4 * Nat.size (M + 2) + 20 := by
  have hM_lt : M + 2 < 2 ^ Nat.size (M + 2) := Nat.size_le.1 le_rfl
  have hsz : Nat.size k ≤ Nat.size (M + 2) := Nat.size_le.2 (by omega)
  unfold bitLen; rw [Int.natAbs_natCast]; omega

theorem arith_subcase4b_deg_gates {d r₀ : ℕ} (hd : 2 ≤ d) (hr0 : 2 ≤ r₀) :
    (d + 1) * 405 ≤ 20 * 16 ^ (d * r₀ - r₀) := by
  have h256 : ∀ k : ℕ, 2 ≤ k → (k + 1) * 405 ≤ 20 * 256 ^ (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hm1 : m - 1 + 1 = m := by omega
      calc (m + 1 + 1) * 405 ≤ 2 * ((m + 1) * 405) := by nlinarith
        _ ≤ 2 * (20 * 256 ^ (m - 1)) := Nat.mul_le_mul_left 2 ih
        _ ≤ 256 * (20 * 256 ^ (m - 1)) := Nat.mul_le_mul_right _ (by decide)
        _ = 20 * (256 ^ (m - 1) * 256) := by ring
        _ = 20 * 256 ^ (m - 1 + 1) := by rw [← pow_succ]
        _ = 20 * 256 ^ (m + 1 - 1) := by rw [hm1]; simp
  have hexp : 2 * (d - 1) ≤ d * r₀ - r₀ := by
    have hmul : d * r₀ - r₀ = (d - 1) * r₀ := by
      cases d with | zero => omega | succ d' => simp [Nat.succ_mul]
    rw [hmul, mul_comm 2 (d - 1)]
    exact Nat.mul_le_mul_left _ hr0
  have hpow : 256 ^ (d - 1) ≤ 16 ^ (d * r₀ - r₀) := by
    calc 256 ^ (d - 1) = (16 ^ 2) ^ (d - 1) := by norm_num
      _ = 16 ^ (2 * (d - 1)) := by rw [← pow_mul]
      _ ≤ 16 ^ (d * r₀ - r₀) := Nat.pow_le_pow_right (by decide) hexp
  exact (h256 d hd).trans (Nat.mul_le_mul_left 20 hpow)

theorem arith_fold_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    a + (2 * b - 1) ≤ 2 * (a * b) - 1 := by
  have h1 : a + 2 * b ≤ 2 * (a * b) := by nlinarith
  omega

theorem max_add_one_le_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    max a b + 1 ≤ a * b := by
  rcases le_total a b with h | h
  · rw [Nat.max_eq_right h]; nlinarith
  · rw [Nat.max_eq_left h]; nlinarith

theorem two_le_relIndex_of_lt {n : ℕ} {A B : Subgroup (Perm (Fin n))}
    (hAB : A ≤ B) (hne : A ≠ B) : 2 ≤ A.relIndex B := by
  have hpos : 0 < A.relIndex B := relIndex_pos' A B
  by_contra hlt
  have h1 : A.relIndex B = 1 := by omega
  change (A.subgroupOf B).index = 1 at h1
  rw [Subgroup.index_eq_one] at h1
  apply hne; apply le_antisymm hAB
  intro b hb
  have hm : (⟨b, hb⟩ : B) ∈ A.subgroupOf B := h1.symm ▸ Subgroup.mem_top _
  exact hm

theorem four_terms_sq_le_pow4 {X₀ a b : ℕ} (hX2 : 2 ≤ X₀) (ha : a ≤ X₀ ^ 2) (hb : b ≤ X₀ ^ 2) :
    X₀ + a + b ≤ X₀ ^ 4 := by
  have hX1 : 1 ≤ X₀ := by omega
  have h4 : 4 ≤ X₀ ^ 2 := by nlinarith
  have hsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
  calc X₀ + a + b ≤ 3 * X₀ ^ 2 := by omega
    _ ≤ 4 * X₀ ^ 2 := by omega
    _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4
    _ = X₀ ^ 4 := by ring

theorem scale_16r_x3_pow_le {r X₀ A K : ℕ} (hX2 : 2 ≤ X₀)
    (hA : A ≤ 16 ^ r * (20000 * X₀ ^ 3)) :
    A ^ K ≤ 2 ^ ((4 * K) * r) * X₀ ^ (18 * K) := by
  have h16 : (16 : ℕ) ^ r = 2 ^ (4 * r) := by
    calc (16 : ℕ) ^ r = (2 ^ 4) ^ r := by norm_num
      _ = 2 ^ (4 * r) := by rw [← pow_mul]
  have h20k : 20000 ≤ X₀ ^ 15 := by
    have h1 : (2 : ℕ) ^ 15 ≤ X₀ ^ 15 := Nat.pow_le_pow_left hX2 15
    exact (by decide : 20000 ≤ 2 ^ 15).trans h1
  have hinner : A ≤ 2 ^ (4 * r) * X₀ ^ 18 := by
    calc A ≤ 16 ^ r * (20000 * X₀ ^ 3) := hA
      _ ≤ 2 ^ (4 * r) * (X₀ ^ 15 * X₀ ^ 3) := by rw [h16]; gcongr
      _ = 2 ^ (4 * r) * X₀ ^ 18 := by ring
  calc A ^ K ≤ (2 ^ (4 * r) * X₀ ^ 18) ^ K := Nat.pow_le_pow_left hinner K
    _ = (2 ^ (4 * r)) ^ K * (X₀ ^ 18) ^ K := mul_pow _ _ K
    _ = 2 ^ ((4 * K) * r) * X₀ ^ (18 * K) := by rw [← pow_mul, ← pow_mul]; ring_nf

theorem list_mem_length_lt_sum {α : Type*} :
    ∀ l : List (List α), 2 ≤ l.length → (∀ y ∈ l, y ≠ []) → ∀ x ∈ l, x.length < (l.map List.length).sum
  | [], h2, _, _, _ => by simp at h2
  | [_], h2, _, _, _ => by simp at h2
  | a :: b :: tl, _, hne, x, hx => by
    simp only [List.map_cons, List.sum_cons]
    have ha_pos : 0 < a.length := List.length_pos_iff.2 (hne a List.mem_cons_self)
    have hb_pos : 0 < b.length := List.length_pos_iff.2 (hne b (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · have hle : x.length ≤ b.length + (List.map List.length tl).sum := by
        have h := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hx')
        simp only [List.map_cons, List.sum_cons] at h
        exact h
      omega

theorem subcase4_b0_facts {n : ℕ} {pts b0 : List (Fin n)} {rest : List (List (Fin n))}
    {G' U G'_B0 tildeUB0 : Subgroup (Perm (Fin n))}
    (hIs : IsPtsBlockSystem pts (b0 :: rest) G')
    (hGpts : ∀ g ∈ G', ∀ x ∈ pts, g x ∈ pts)
    (hUG' : U ≤ G')
    (hUNorm : ∀ g ∈ G', ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (hG'B0_def : ∀ g, g ∈ G'_B0 ↔ g ∈ G' ∧
      blockPermOf (b0 :: rest) g ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩)
    (hU_trans : ∀ i : Fin (b0 :: rest).length,
      ∃ u ∈ U, blockPermOf (b0 :: rest) u ⟨0, Nat.zero_lt_succ _⟩ = i)
    (htilde_eq : tildeUB0 = (U ⊓ G'_B0) ⊔ (G'_B0 ⊓ fixKer (.star b0)))
    (hB_mul : b0.length * (b0 :: rest).length = pts.length)
    {M_amb : ℕ} (_hU_idx : U.relIndex G' ≤ M_amb)
    {Gal : Subgroup (Perm (Fin n))} (hG'Gal : G' ≤ Gal)
    (hU_gal : U.relIndex Gal * pts.length ≤ M_amb)
    {orbU : List (Fin (b0 :: rest).length × Perm (Fin n))}
    (horbU_tr : IsLeftTransversal U (U ⊓ G'_B0) (orbU.map Prod.snd))
    (horbU_len : orbU.length = (b0 :: rest).length) :
    b0 ≠ [] ∧ b0.Nodup ∧ (∀ x ∈ b0, x ∈ pts) ∧
    (∀ g ∈ G'_B0, ∀ x ∈ b0, g x ∈ b0) ∧
    tildeUB0 ≤ G'_B0 ∧
    (∀ g ∈ G'_B0, ∀ u ∈ tildeUB0, g * u * g⁻¹ ∈ tildeUB0) ∧
    G'_B0 ⊓ fixKer (.star b0) ≤ tildeUB0 ∧
    G'_B0.relIndex G' = (b0 :: rest).length ∧
    (U ⊓ G'_B0).relIndex U = (b0 :: rest).length ∧
    tildeUB0.relIndex G'_B0 ≤ U.relIndex G' ∧
    tildeUB0.relIndex Gal * b0.length ≤ M_amb := by
  have hb0_nd := hIs.2.1 b0 List.mem_cons_self
  have hG'B0_le : G'_B0 ≤ G' := fun g hg => ((hG'B0_def g).1 hg).1
  have hG'B0_pts : ∀ g ∈ G'_B0, ∀ x ∈ b0, g x ∈ b0 := by
    intro g hg x hx
    have hgB := (hG'B0_def g).1 hg
    have hmem := blockPermOf_pts_spec hIs hGpts hgB.1 ⟨0, Nat.zero_lt_succ _⟩ x hx
    have hBeq : (b0 :: rest)[blockPermOf (b0 :: rest) g ⟨0, Nat.zero_lt_succ _⟩] = b0 :=
      congrArg (fun j : Fin (b0 :: rest).length => (b0 :: rest)[j]) hgB.2
    exact hBeq ▸ hmem
  have hU_B0_norm : ∀ g ∈ G'_B0, ∀ u ∈ U ⊓ G'_B0, g * u * g⁻¹ ∈ U ⊓ G'_B0 := fun g hg u hu =>
    ⟨hUNorm g (hG'B0_le hg) u hu.1,
      G'_B0.mul_mem (G'_B0.mul_mem hg hu.2) (G'_B0.inv_mem hg)⟩
  have hFix_norm : ∀ g ∈ G'_B0, ∀ k ∈ G'_B0 ⊓ fixKer (.star b0),
      g * k * g⁻¹ ∈ G'_B0 ⊓ fixKer (.star b0) := by
    intro g hg k hk
    refine ⟨G'_B0.mul_mem (G'_B0.mul_mem hg hk.1) (G'_B0.inv_mem hg), fun x hx => ?_⟩
    rw [RootTree.leaves_star] at hx
    have hx_inv : g⁻¹ x ∈ b0 := hG'B0_pts g⁻¹ (G'_B0.inv_mem hg) x hx
    have hk_fix : k (g⁻¹ x) = g⁻¹ x := by
      have hh := hk.2 (g⁻¹ x); rw [RootTree.leaves_star] at hh; exact hh hx_inv
    change g (k (g⁻¹ x)) = x
    rw [hk_fix, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have htilde_le : tildeUB0 ≤ G'_B0 := by rw [htilde_eq]; exact sup_le inf_le_right inf_le_left
  have htilde_norm : ∀ g ∈ G'_B0, ∀ u ∈ tildeUB0, g * u * g⁻¹ ∈ tildeUB0 := by
    intro g hg u hu
    rw [htilde_eq] at hu ⊢
    let N : Subgroup (Perm (Fin n)) :=
      { carrier := { x | x ∈ G'_B0 ∧ ∀ y ∈ G'_B0, y * x * y⁻¹ ∈ (U ⊓ G'_B0) ⊔ (G'_B0 ⊓ fixKer (.star b0)) }
        one_mem' := ⟨G'_B0.one_mem, fun y _ => by simp⟩
        mul_mem' := fun {a b} ha hb => ⟨G'_B0.mul_mem ha.1 hb.1, fun y hy => by
          have hid : y * (a * b) * y⁻¹ = (y * a * y⁻¹) * (y * b * y⁻¹) := by group
          rw [hid]; exact Subgroup.mul_mem _ (ha.2 y hy) (hb.2 y hy)⟩
        inv_mem' := fun {a} ha => ⟨G'_B0.inv_mem ha.1, fun y hy => by
          have hid : y * a⁻¹ * y⁻¹ = (y * a * y⁻¹)⁻¹ := by group
          rw [hid]; exact Subgroup.inv_mem _ (ha.2 y hy)⟩ }
    have hsup_le : (U ⊓ G'_B0) ⊔ (G'_B0 ⊓ fixKer (.star b0)) ≤ N := sup_le
      (fun v hv => ⟨hv.2, fun y hy => Subgroup.mem_sup_left (hU_B0_norm y hy v hv)⟩)
      (fun v hv => ⟨hv.1, fun y hy => Subgroup.mem_sup_right (hFix_norm y hy v hv)⟩)
    exact (hsup_le hu).2 g hg
  have hfix_le : G'_B0 ⊓ fixKer (.star b0) ≤ tildeUB0 := by rw [htilde_eq]; exact le_sup_right
  have hUB0_U_idx : (U ⊓ G'_B0).relIndex U = (b0 :: rest).length := by
    have h1 := isLeftTransversal_length_eq (inf_le_left : U ⊓ G'_B0 ≤ U) horbU_tr
    simpa [horbU_len] using h1.symm
  have hB0_G'_idx : G'_B0.relIndex G' = (b0 :: rest).length := by
    let B := b0 :: rest
    let idx0 : Fin B.length := ⟨0, Nat.zero_lt_succ _⟩
    let φ : G' ⧸ G'_B0.subgroupOf G' → Fin B.length :=
      Quotient.lift (fun g : G' => blockPermOf B g.1 idx0) fun a b hab => by
        have hmem : (a⁻¹ * b : G').1 ∈ G'_B0 := (QuotientGroup.leftRel_apply (s := G'_B0.subgroupOf G')).1 hab
        have hm2 := ((hG'B0_def _).1 hmem).2
        have hba : a.1 * (a⁻¹ * b : G').1 = b.1 := by change a.1 * (a.1⁻¹ * b.1) = b.1; group
        have hmul := blockPermOf_pts_mul' hIs hGpts a.2 (hG'B0_le hmem) idx0
        rw [hm2, hba] at hmul; exact hmul.symm
    have hinj : Function.Injective φ := by
      refine Quotient.ind₂ fun a b hab => Quotient.sound (QuotientGroup.leftRel_apply.2 ?_)
      refine (hG'B0_def _).2 ⟨G'.mul_mem (G'.inv_mem a.2) b.2, ?_⟩
      change blockPermOf B (a.1⁻¹ * b.1) idx0 = idx0
      rw [blockPermOf_pts_mul' hIs hGpts (G'.inv_mem a.2) b.2 idx0, blockPermOf_pts_inv' hIs hGpts a.2]
      change (blockPermOf B a.1)⁻¹ (blockPermOf B b.1 idx0) = idx0
      have heq : blockPermOf B a.1 idx0 = blockPermOf B b.1 idx0 := hab
      rw [← heq, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    have hsurj : Function.Surjective φ := fun i => by
      obtain ⟨u, hu, hui⟩ := hU_trans i
      exact ⟨QuotientGroup.mk ⟨u, hUG' hu⟩, hui⟩
    have hcard := Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
    change (G'_B0.subgroupOf G').index = _
    rw [Subgroup.index_eq_card]; simpa [Fintype.card_fin, B] using hcard
  have hUB0_G'B0 : (U ⊓ G'_B0).relIndex G'_B0 = U.relIndex G' := by
    have hmul1 := Subgroup.relIndex_mul_relIndex (U ⊓ G'_B0) G'_B0 G' inf_le_right hG'B0_le
    have hmul2 := Subgroup.relIndex_mul_relIndex (U ⊓ G'_B0) U G' inf_le_left hUG'
    have heq : (U ⊓ G'_B0).relIndex G'_B0 * G'_B0.relIndex G' =
        (U ⊓ G'_B0).relIndex U * U.relIndex G' := hmul1.trans hmul2.symm
    rw [hB0_G'_idx, hUB0_U_idx, mul_comm _ (b0 :: rest).length, List.length_cons] at heq
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) heq
  have htilde_G'B0 : tildeUB0.relIndex G'_B0 ≤ U.relIndex G' := by
    have hUB0_le_t : U ⊓ G'_B0 ≤ tildeUB0 := by rw [htilde_eq]; exact le_sup_left
    have hmul := Subgroup.relIndex_mul_relIndex (U ⊓ G'_B0) tildeUB0 G'_B0 hUB0_le_t htilde_le
    have hle : tildeUB0.relIndex G'_B0 ≤ (U ⊓ G'_B0).relIndex G'_B0 := by
      rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (U ⊓ G'_B0) tildeUB0)
    exact hle.trans hUB0_G'B0.le
  have htilde_gal : tildeUB0.relIndex Gal * b0.length ≤ M_amb := by
    have hUB0_le_t : U ⊓ G'_B0 ≤ tildeUB0 := by rw [htilde_eq]; exact le_sup_left
    have htilde_G' : tildeUB0 ≤ Gal := htilde_le.trans (hG'B0_le.trans hG'Gal)
    have hmul1 := Subgroup.relIndex_mul_relIndex (U ⊓ G'_B0) tildeUB0 Gal hUB0_le_t htilde_G'
    have hle1 : tildeUB0.relIndex Gal ≤ (U ⊓ G'_B0).relIndex Gal := by
      rw [← hmul1]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (U ⊓ G'_B0) tildeUB0)
    have hmul2 := Subgroup.relIndex_mul_relIndex (U ⊓ G'_B0) U Gal inf_le_left (hUG'.trans hG'Gal)
    rw [hUB0_U_idx] at hmul2
    have hle2 : tildeUB0.relIndex Gal * b0.length ≤ U.relIndex Gal * pts.length := by
      calc tildeUB0.relIndex Gal * b0.length
          ≤ (U ⊓ G'_B0).relIndex Gal * b0.length := Nat.mul_le_mul_right _ hle1
        _ = ((b0 :: rest).length * U.relIndex Gal) * b0.length := by rw [← hmul2]
        _ = U.relIndex Gal * (b0.length * (b0 :: rest).length) := by ring
        _ = U.relIndex Gal * pts.length := by rw [hB_mul]
    exact hle2.trans hU_gal
  exact ⟨hb0_nd.1, hb0_nd.2.1, hb0_nd.2.2, hG'B0_pts, htilde_le, htilde_norm, hfix_le,
    hB0_G'_idx, hUB0_U_idx, htilde_G'B0, htilde_gal⟩
where
  blockPermOf_pts_mul' {n : ℕ} {pts : List (Fin n)} {B : List (List (Fin n))}
      {G : Subgroup (Perm (Fin n))} (hIs : IsPtsBlockSystem pts B G)
      (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) {g₁ g₂ : Perm (Fin n)}
      (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) (i : Fin B.length) :
      blockPermOf B (g₁ * g₂) i = blockPermOf B g₁ (blockPermOf B g₂ i) := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B[i] (hIs.2.1 _ (List.getElem_mem i.isLt)).1
    have h1 := blockPermOf_pts_spec hIs hGpts (G.mul_mem hg₁ hg₂) i x hx
    have h2 := blockPermOf_pts_spec hIs hGpts hg₂ i x hx
    have h3 := blockPermOf_pts_spec hIs hGpts hg₁ (blockPermOf B g₂ i) (g₂ x) h2
    have hxpts : x ∈ pts := (hIs.2.1 _ (List.getElem_mem i.isLt)).2.2 x hx
    exact (hIs.2.2.1 ((g₁ * g₂) x) (hGpts _ (G.mul_mem hg₁ hg₂) x hxpts)).unique h1 h3
  blockPermOf_pts_inv' {n : ℕ} {pts : List (Fin n)} {B : List (List (Fin n))}
      {G : Subgroup (Perm (Fin n))} (hIs : IsPtsBlockSystem pts B G)
      (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) {g : Perm (Fin n)}
      (hg : g ∈ G) : blockPermOf B g⁻¹ = (blockPermOf B g)⁻¹ := by
    apply Equiv.ext; intro i
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B[i] (hIs.2.1 _ (List.getElem_mem i.isLt)).1
    have h1 := blockPermOf_pts_spec hIs hGpts (G.inv_mem hg) i x hx
    have h2 := blockPermOf_pts_spec hIs hGpts hg (blockPermOf B g⁻¹ i) (g⁻¹ x) h1
    have hfix : g (g⁻¹ x) = x := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    rw [hfix] at h2
    have hxpts : x ∈ pts := (hIs.2.1 _ (List.getElem_mem i.isLt)).2.2 x hx
    have hidx : i = blockPermOf B g (blockPermOf B g⁻¹ i) := (hIs.2.2.1 x hxpts).unique hx h2
    exact (Equiv.Perm.inv_eq_iff_eq.2 hidx).symm

theorem subcase4_b0_restrict_iff {n : ℕ} {b0 : List (Fin n)} (hnd : b0.Nodup)
    {G'_B0 U G'B0Gens UB0Gens tildeUB0 : Subgroup (Perm (Fin n))}
    (hG'_B0_pts : ∀ g ∈ G'_B0, ∀ x ∈ b0, g x ∈ b0)
    (hUB0_le : U ⊓ G'_B0 ≤ G'_B0)
    (htilde_eq : tildeUB0 = (U ⊓ G'_B0) ⊔ (G'_B0 ⊓ fixKer (.star b0)))
    (hG'B0_gen : G'B0Gens = G'_B0) (hUB0_gen : UB0Gens = U ⊓ G'_B0)
    {g'B0Gens uB0Gens : List (Perm (Fin n))}
    (hgB0 : genGroup g'B0Gens = G'B0Gens) (huB0 : genGroup uB0Gens = UB0Gens) :
    (genGroup (g'B0Gens.map (restrictPerm b0)) ≤ genGroup (uB0Gens.map (restrictPerm b0)) →
      ∀ g ∈ G'_B0, ∃ u ∈ U ⊓ G'_B0, ∀ x ∈ b0, g x = u x) ∧
    (¬ genGroup (g'B0Gens.map (restrictPerm b0)) ≤ genGroup (uB0Gens.map (restrictPerm b0)) →
      tildeUB0 ≠ G'_B0) := by
  let φ₀ := restrictPermHom b0 hnd G'_B0 hG'_B0_pts
  have hImgG : genGroup (g'B0Gens.map (restrictPerm b0)) = (⊤ : Subgroup G'_B0).map φ₀ := by
    refine le_antisymm ?_ ?_
    · rw [genGroup, Subgroup.closure_le]
      rintro p hp; change p ∈ g'B0Gens.map (restrictPerm b0) at hp
      rcases List.mem_map.1 hp with ⟨g, hg, rfl⟩
      have hg' : g ∈ G'_B0 := hG'B0_gen ▸ hgB0 ▸ mem_genGroup_of_mem hg
      exact ⟨⟨g, hg'⟩, Subgroup.mem_top _, rfl⟩
    · rw [Subgroup.map_le_iff_le_comap]
      rintro ⟨g, hg⟩ _
      let H : Subgroup (Perm (Fin n)) :=
        { carrier := { x | ∃ hx : x ∈ G'_B0, restrictPerm b0 x ∈ genGroup (g'B0Gens.map (restrictPerm b0)) }
          one_mem' := ⟨G'_B0.one_mem, by
            rw [show restrictPerm b0 1 = φ₀ 1 from rfl, map_one]; exact Subgroup.one_mem _⟩
          mul_mem' := fun ha hb => ⟨G'_B0.mul_mem ha.1 hb.1, by
            rw [show restrictPerm b0 (_ * _) = φ₀ (⟨_, ha.1⟩ * ⟨_, hb.1⟩) from rfl, map_mul]
            exact Subgroup.mul_mem _ ha.2 hb.2⟩
          inv_mem' := fun ha => ⟨G'_B0.inv_mem ha.1, by
            rw [show restrictPerm b0 _⁻¹ = φ₀ (⟨_, ha.1⟩⁻¹) from rfl, map_inv]
            exact Subgroup.inv_mem _ ha.2⟩ }
      have hle : G'_B0 ≤ H := by
        rw [← hG'B0_gen, ← hgB0, genGroup, Subgroup.closure_le]
        intro x hx; change x ∈ g'B0Gens at hx
        exact ⟨hG'B0_gen ▸ hgB0 ▸ mem_genGroup_of_mem hx, mem_genGroup_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)⟩
      exact (hle hg).2
  have hImgU : genGroup (uB0Gens.map (restrictPerm b0)) = ((U ⊓ G'_B0).subgroupOf G'_B0).map φ₀ := by
    refine le_antisymm ?_ ?_
    · rw [genGroup, Subgroup.closure_le]
      rintro p hp; change p ∈ uB0Gens.map (restrictPerm b0) at hp
      rcases List.mem_map.1 hp with ⟨u, hu, rfl⟩
      have hu' : u ∈ U ⊓ G'_B0 := hUB0_gen ▸ huB0 ▸ mem_genGroup_of_mem hu
      exact ⟨⟨u, hUB0_le hu'⟩, hu', rfl⟩
    · rw [Subgroup.map_le_iff_le_comap]
      rintro ⟨u, huG⟩ hu
      let H : Subgroup (Perm (Fin n)) :=
        { carrier := { x | ∃ hx : x ∈ G'_B0, restrictPerm b0 x ∈ genGroup (uB0Gens.map (restrictPerm b0)) }
          one_mem' := ⟨G'_B0.one_mem, by
            rw [show restrictPerm b0 1 = φ₀ 1 from rfl, map_one]; exact Subgroup.one_mem _⟩
          mul_mem' := fun ha hb => ⟨G'_B0.mul_mem ha.1 hb.1, by
            rw [show restrictPerm b0 (_ * _) = φ₀ (⟨_, ha.1⟩ * ⟨_, hb.1⟩) from rfl, map_mul]
            exact Subgroup.mul_mem _ ha.2 hb.2⟩
          inv_mem' := fun ha => ⟨G'_B0.inv_mem ha.1, by
            rw [show restrictPerm b0 _⁻¹ = φ₀ (⟨_, ha.1⟩⁻¹) from rfl, map_inv]
            exact Subgroup.inv_mem _ ha.2⟩ }
      have hle : U ⊓ G'_B0 ≤ H := by
        rw [← hUB0_gen, ← huB0, genGroup, Subgroup.closure_le]
        intro x hx; change x ∈ uB0Gens at hx
        exact ⟨hUB0_le (hUB0_gen ▸ huB0 ▸ mem_genGroup_of_mem hx), mem_genGroup_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)⟩
      exact (hle hu).2
  have hker : ∀ g : G'_B0, g.1 ∈ G'_B0 ⊓ fixKer (.star b0) → φ₀ g = 1 := by
    intro g hg; ext i
    have hinv : ∀ x ∈ b0, g.1 x ∈ b0 ∧ g.1⁻¹ x ∈ b0 := fun x hx =>
      ⟨hG'_B0_pts g.1 g.2 x hx, hG'_B0_pts g.1⁻¹ (G'_B0.inv_mem g.2) x hx⟩
    have h1 := restrictPerm_apply hnd hinv i
    have h2 : g.1 b0[i.1] = b0[i.1] := by
      have hh := hg.2 b0[i.1]; rw [RootTree.leaves_star] at hh; exact hh (List.getElem_mem i.isLt)
    rw [Perm.one_apply]
    exact hnd.getElem_inj_iff.1 (h1.trans h2)
  have htilde_img : (tildeUB0.subgroupOf G'_B0).map φ₀ ≤ ((U ⊓ G'_B0).subgroupOf G'_B0).map φ₀ := by
    rw [Subgroup.map_le_iff_le_comap]
    rintro ⟨x, hxG⟩ hx
    rw [htilde_eq] at hx
    let K : Subgroup (Perm (Fin n)) :=
      { carrier := { y | ∃ hy : y ∈ G'_B0, φ₀ ⟨y, hy⟩ ∈ ((U ⊓ G'_B0).subgroupOf G'_B0).map φ₀ }
        one_mem' := ⟨G'_B0.one_mem, by
          rw [show (⟨1, G'_B0.one_mem⟩ : G'_B0) = 1 from rfl, map_one]; exact Subgroup.one_mem _⟩
        mul_mem' := fun ha hb => ⟨G'_B0.mul_mem ha.1 hb.1, by
          rw [show (⟨_ * _, G'_B0.mul_mem ha.1 hb.1⟩ : G'_B0) = ⟨_, ha.1⟩ * ⟨_, hb.1⟩ from rfl, map_mul]
          exact Subgroup.mul_mem _ ha.2 hb.2⟩
        inv_mem' := fun ha => ⟨G'_B0.inv_mem ha.1, by
          rw [show (⟨_⁻¹, G'_B0.inv_mem ha.1⟩ : G'_B0) = ⟨_, ha.1⟩⁻¹ from rfl, map_inv]
          exact Subgroup.inv_mem _ ha.2⟩ }
    have hsup : (U ⊓ G'_B0) ⊔ (G'_B0 ⊓ fixKer (.star b0)) ≤ K := sup_le
      (fun u hu => ⟨hUB0_le hu, ⟨⟨u, hUB0_le hu⟩, hu, rfl⟩⟩)
      (fun k hk => ⟨hk.1, by rw [hker ⟨k, hk.1⟩ hk]; exact Subgroup.one_mem _⟩)
    exact (hsup hx).2
  constructor
  · intro hle g hg
    have hmem : restrictPerm b0 g ∈ genGroup (uB0Gens.map (restrictPerm b0)) := by
      apply hle; rw [hImgG]; exact ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩
    rw [hImgU] at hmem
    obtain ⟨⟨u, huG⟩, hu, hu_eq⟩ := hmem
    refine ⟨u, hu, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hinv_g : ∀ y ∈ b0, g y ∈ b0 ∧ g⁻¹ y ∈ b0 := fun y hy =>
      ⟨hG'_B0_pts g hg y hy, hG'_B0_pts g⁻¹ (G'_B0.inv_mem hg) y hy⟩
    have hinv_u : ∀ y ∈ b0, u y ∈ b0 ∧ u⁻¹ y ∈ b0 := fun y hy =>
      ⟨hG'_B0_pts u huG y hy, hG'_B0_pts u⁻¹ (G'_B0.inv_mem huG) y hy⟩
    have h1 := restrictPerm_apply hnd hinv_g ⟨i, hi⟩
    have h2 := restrictPerm_apply hnd hinv_u ⟨i, hi⟩
    have h3 : (φ₀ ⟨u, huG⟩) ⟨i, hi⟩ = (φ₀ ⟨g, hg⟩) ⟨i, hi⟩ := congrFun (congrArg DFunLike.coe hu_eq) ⟨i, hi⟩
    change (restrictPerm b0 u) ⟨i, hi⟩ = (restrictPerm b0 g) ⟨i, hi⟩ at h3
    exact (h1.symm.trans (congrArg (fun j : Fin b0.length => b0[j]) h3.symm)).trans h2
  · intro hnot heq
    apply hnot; rw [hImgG, hImgU]
    have htop : (⊤ : Subgroup G'_B0) = tildeUB0.subgroupOf G'_B0 := by ext ⟨x, hx⟩; simp [heq]
    rw [htop]; exact htilde_img

end FoldHelpers

/-! ## 2. Shared cost helpers and `combineTopInvP` specification -/

section CombineTopInv

theorem cost_stabChain_cosetBFS_memChain_le {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n M : ℕ) (gGens uGens : List (Perm (Fin n))),
      (genGroup uGens) ≤ (genGroup gGens) →
      (genGroup uGens).relIndex (genGroup gGens) ≤ M →
      (do
        let uChain ← stabChainP n uGens
        cosetSubgroupBFSP n gGens (fun g => memChainP uChain g) M).cost O ≤
        K * (M + n + gGens.length + uGens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Ks, hKs⟩ := cost_stabChainP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  let C : ℕ := Ks + 4 * Kr + 20 * (K₀ * 3 ^ K₀) + 20
  refine ⟨C, fun n M gGens uGens _ _ => ?_⟩
  set X := M + n + gGens.length + uGens.length + 2
  have hX1 : 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  simp only [Prog.cost_bind]
  set uChain := (stabChainP n uGens).run O
  have hc1 : (stabChainP n uGens).cost O ≤ Ks * X ^ Ks :=
    (hKs n uGens).trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left (by omega) Ks))
  obtain ⟨hlen, hL⟩ := chainInv_length_le (stabChain_spec n uGens)
  rw [List.length_finRange] at hlen
  have huChain_L : ∀ p ∈ uChain, p.2.length ≤ n := by simpa [uChain, run_stabChainP] using hL
  have huChain_len : uChain.length = n := by simpa [uChain, run_stabChainP] using hlen
  have hmem_cost : ∀ g : Perm (Fin n), (memChainP uChain g).cost O ≤ X ^ 3 * (K₀ * 3 ^ K₀) := fun g => by
    have h1 := cost_memChainP_le O uChain g huChain_L
    rw [huChain_len] at h1
    have hnn : n * n + 1 ≤ X ^ 3 := by
      have hsq : n * n ≤ X ^ 2 := (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq X).symm
      have h1x : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX1
      calc n * n + 1 ≤ X ^ 2 + X ^ 2 := by omega
        _ = 2 * X ^ 2 := by ring
        _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ hX2
        _ = X ^ 3 := by ring
    exact h1.trans (Nat.mul_le_mul hnn (hK₀ (.prim .step)))
  have hc2 := cosetSubgroupBFSP_cost_le O gGens (fun g => memChainP uChain g) M
    (X ^ 3 * (K₀ * 3 ^ K₀)) Kr (fun m gs => hKr m gs) hmem_cost
  have hcap_X : max M 1 ≤ X := by omega
  have hNsch : n + max M 1 * (n * n) + 2 ≤ X ^ 4 := by
    have hsq : n * n ≤ X ^ 2 := (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq X).symm
    have hmul : max M 1 * (n * n) ≤ X ^ 3 :=
      (Nat.mul_le_mul hcap_X hsq).trans_eq (by ring)
    have hX_3 : X ≤ X ^ 3 := le_self_pow₀ hX1 (by omega)
    calc n + max M 1 * (n * n) + 2 ≤ X + X ^ 3 := by omega
      _ ≤ X ^ 3 + X ^ 3 := by omega
      _ = 2 * X ^ 3 := by ring
      _ ≤ X * X ^ 3 := Nat.mul_le_mul_right _ hX2
      _ = X ^ 4 := by ring
  set YC := X ^ C
  have hA1 : Kr * (n + gGens.length + 2) ^ Kr ≤ Kr * YC :=
    Nat.mul_le_mul_left Kr ((Nat.pow_le_pow_left (by omega) Kr).trans
      (Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)))
  have hA2 : Kr * (n + max M 1 * (n * n) + 2) ^ Kr ≤ Kr * YC := by
    refine Nat.mul_le_mul_left Kr ?_
    calc (n + max M 1 * (n * n) + 2) ^ Kr ≤ (X ^ 4) ^ Kr := Nat.pow_le_pow_left hNsch Kr
      _ = X ^ (4 * Kr) := by rw [← pow_mul]
      _ ≤ YC := Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
  have hnn : n * n ≤ X ^ 2 := (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq X).symm
  have hpow : X ^ 7 ≤ YC := Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
  have hb1 : max M 1 * (2 * (n * n) * (max M 1 * (X ^ 3 * (K₀ * 3 ^ K₀)))) ≤
      2 * (K₀ * 3 ^ K₀) * X ^ 7 := by
    calc max M 1 * (2 * (n * n) * (max M 1 * (X ^ 3 * (K₀ * 3 ^ K₀))))
        ≤ X * (2 * X ^ 2 * (X * (X ^ 3 * (K₀ * 3 ^ K₀)))) := by gcongr
      _ = 2 * (K₀ * 3 ^ K₀) * X ^ 7 := by ring
  have hb2 : max M 1 * (n * n) * (max M 1 * (X ^ 3 * (K₀ * 3 ^ K₀))) ≤
      (K₀ * 3 ^ K₀) * X ^ 7 := by
    calc max M 1 * (n * n) * (max M 1 * (X ^ 3 * (K₀ * 3 ^ K₀)))
        ≤ X * X ^ 2 * (X * (X ^ 3 * (K₀ * 3 ^ K₀))) := by gcongr
      _ = (K₀ * 3 ^ K₀) * X ^ 7 := by ring
  have hA3 : max M 1 * (2 * (n * n) * (max M 1 * (X ^ 3 * (K₀ * 3 ^ K₀)))) +
      max M 1 * (n * n) * (max M 1 * (X ^ 3 * (K₀ * 3 ^ K₀))) ≤
      3 * (K₀ * 3 ^ K₀) * YC := by
    have hsum12 : 2 * (K₀ * 3 ^ K₀) * X ^ 7 + (K₀ * 3 ^ K₀) * X ^ 7 = 3 * (K₀ * 3 ^ K₀) * X ^ 7 := by
      set t := (K₀ * 3 ^ K₀) * X ^ 7
      rw [show 2 * (K₀ * 3 ^ K₀) * X ^ 7 = 2 * t by ring,
          show 3 * (K₀ * 3 ^ K₀) * X ^ 7 = 3 * t by ring]
      omega
    exact (Nat.add_le_add hb1 hb2).trans (by rw [hsum12]; exact Nat.mul_le_mul_left _ hpow)
  have hc2' : (cosetSubgroupBFSP n gGens (fun g => memChainP uChain g) M).cost O ≤
      (2 * Kr + 3 * (K₀ * 3 ^ K₀)) * YC := by
    have h12 : Kr * YC + Kr * YC + 3 * (K₀ * 3 ^ K₀) * YC = (2 * Kr + 3 * (K₀ * 3 ^ K₀)) * YC := by
      rw [← two_mul (Kr * YC), ← mul_assoc, ← add_mul]
    exact (hc2.trans (Nat.add_le_add (Nat.add_le_add hA1 hA2) hA3)).trans_eq h12
  have hc1' : (stabChainP n uGens).cost O ≤ Ks * YC :=
    hc1.trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)))
  have hC_ge : Ks + (2 * Kr + 3 * (K₀ * 3 ^ K₀)) ≤ C := by dsimp only [C]; omega
  calc _ ≤ Ks * YC + (2 * Kr + 3 * (K₀ * 3 ^ K₀)) * YC := Nat.add_le_add hc1' hc2'
    _ = (Ks + (2 * Kr + 3 * (K₀ * 3 ^ K₀))) * YC := (add_mul _ _ _).symm
    _ ≤ C * YC := Nat.mul_le_mul_right YC hC_ge

theorem slp_size_deg_le_of_out {f : ℤ[X]} {a : List (ℚ × ℚ)} {M_amb r q : ℕ}
    {z : SLP f.natDegree} (hq : q ≤ M_amb)
    (hcb : z.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20))
    (hg : z.gates.length + 3 ≤ 400 * q * 16 ^ r * (f.natDegree + 2))
    (hd : z.deg ≤ 400 * q * 16 ^ r * (f.natDegree + 2)) :
    let X₀ := M_amb + inSize f a + 2
    z.size ≤ 16 ^ r * (8400 * X₀ ^ 3) ∧ z.deg ≤ 16 ^ r * (400 * X₀ ^ 2) := by
  intro X₀
  have hX0_eq : X₀ = M_amb + inSize f a + 2 := rfl
  have hn_in : f.natDegree ≤ inSize f a := natDegree_le_inSize f a
  have hM_X : M_amb + 2 ≤ X₀ := by rw [hX0_eq]; omega
  have hn2 : f.natDegree + 2 ≤ X₀ := by rw [hX0_eq]; omega
  have hq_X : q ≤ X₀ := hq.trans (by omega)
  have hsz_M : Nat.size (M_amb + 2) ≤ M_amb + 2 := Nat.size_le.2 Nat.lt_two_pow_self
  have hB : 10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20 + 1 ≤ 20 * X₀ := by omega
  have hg' : z.gates.length ≤ 16 ^ r * (400 * X₀ ^ 2) := by
    calc z.gates.length ≤ 400 * q * 16 ^ r * (f.natDegree + 2) := by omega
      _ ≤ 400 * X₀ * 16 ^ r * X₀ := by gcongr
      _ = 16 ^ r * (400 * X₀ ^ 2) := by ring
  have hd' : z.deg ≤ 16 ^ r * (400 * X₀ ^ 2) := by
    calc z.deg ≤ 400 * q * 16 ^ r * (f.natDegree + 2) := hd
      _ ≤ 400 * X₀ * 16 ^ r * X₀ := by gcongr
      _ = 16 ^ r * (400 * X₀ ^ 2) := by ring
  have hs' : z.size ≤ 16 ^ r * (8400 * X₀ ^ 3) := by
    calc z.size ≤ z.gates.length * (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20 + 1) :=
          SLP.size_le_of_constBitsLe hcb
      _ ≤ (16 ^ r * (400 * X₀ ^ 2)) * (20 * X₀) := Nat.mul_le_mul hg' hB
      _ = 16 ^ r * (8000 * X₀ ^ 3) := by ring
      _ ≤ 16 ^ r * (8400 * X₀ ^ 3) := by gcongr; norm_num
  exact ⟨hs', hd'⟩

theorem combineTopInvP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {pts : List (Fin f.natDegree)} {gReds uReds : List (Perm (Fin f.natDegree))}
    {G' : Subgroup (Perm (Fin f.natDegree))}
    (hAG : genGroup gReds ≤ GalLab f ℓ) (hG'G : G' ≤ genGroup gReds)
    (hUG' : genGroup uReds ≤ G') (hUidx : (genGroup uReds).relIndex (GalLab f ℓ) ≤ M)
    {zTop zSub : SLP f.natDegree}
    (hWT : zTop.WellFormed) (hWS : zSub.WellFormed)
    (hVT : zTop.VarsIn pts) (hVS : zSub.VarsIn pts)
    {B_cb : ℕ} (hCT : zTop.ConstBitsLe B_cb) (hCS : zSub.ConstBitsLe B_cb)
    (hB_cb : bitLen ((1 + M : ℕ) : ℤ) ≤ B_cb)
    (hTopStab : ∀ g ∈ genGroup gReds, slpVal ℓ (zTop.relabel g) = slpVal ℓ zTop ↔ g ∈ G')
    (hSubStab : ∀ g ∈ G', slpVal ℓ (zSub.relabel g) = slpVal ℓ zSub ↔ g ∈ genGroup uReds) :
    let zC := (combineTopInvP f a M gReds uReds zTop zSub).run O
    zC.WellFormed ∧
    zC.VarsIn pts ∧
    zC.ConstBitsLe B_cb ∧
    zC.gates.length = zTop.gates.length + zSub.gates.length + 3 ∧
    zC.deg ≤ max zTop.deg zSub.deg + 2 ∧
    (∀ g ∈ genGroup gReds, slpVal ℓ (zC.relabel g) = slpVal ℓ zC ↔ g ∈ genGroup uReds) := by
  intro zC
  set G := genGroup gReds
  set U := genGroup uReds
  have hUG : U ≤ G := hUG'.trans hG'G
  have hU_relG : U.relIndex G ≤ M := by
    have hmul := Subgroup.relIndex_mul_relIndex U G (GalLab f ℓ) hUG hAG
    have h1 : U.relIndex G ≤ U.relIndex (GalLab f ℓ) := by
      rw [← hmul]; exact Nat.le_mul_of_pos_right _ (relIndex_pos' G (GalLab f ℓ))
    exact h1.trans hUidx
  let n := f.natDegree
  set uChain := (stabChainP n uReds).run O
  have huChain_inv : ChainInv U (List.finRange n) uChain := by
    simpa [uChain, run_stabChainP, U] using stabChain_spec n uReds
  have hmem : ∀ g ∈ G, (memChainP uChain g).run O = true ↔ g ∈ U := fun g _ => by
    rw [run_memChainP, memChain_iff huChain_inv g]
  set bfsRes := (cosetSubgroupBFSP n gReds (fun g => memChainP uChain g) M).run O
  have hbfs := cosetSubgroupBFSP_spec O gReds (fun g => memChainP uChain g) M U hUG hmem hU_relG
  have hts_len : bfsRes.2.tail.length ≤ M :=
    (isLeftTransversal_tail_length_le hUG hbfs.2.2.1).trans hU_relG
  have hzC_eq : zC = (combineSLPsAddP f a M zTop zSub bfsRes.2.tail).run O := by
    simp only [zC, combineTopInvP, Prog.run_bind]; rfl
  have hFixU : ∀ u ∈ U, slpVal ℓ (zTop.relabel u) = slpVal ℓ zTop ∧ slpVal ℓ (zSub.relabel u) = slpVal ℓ zSub :=
    fun u hu => ⟨(hTopStab u (hUG hu)).2 (hUG' hu), (hSubStab u (hUG' hu)).2 hu⟩
  have hMove : ∀ g ∈ G, g ∉ U →
      slpVal ℓ (zTop.relabel g) ≠ slpVal ℓ zTop ∨ slpVal ℓ (zSub.relabel g) ≠ slpVal ℓ zSub := by
    intro g hg hgU
    by_cases hgG' : g ∈ G'
    · exact Or.inr (mt (hSubStab g hgG').1 hgU)
    · exact Or.inl (mt (hTopStab g hg).1 hgG')
  have hcomb := combineSLPsAddP_spec hO hg hAG hUG hUidx hbfs.2.2.1 hbfs.2.2.2.1
    hWT hWS hVT hVS hCT hCS hFixU hMove
  rw [← hzC_eq] at hcomb
  refine ⟨hcomb.1, hcomb.2.1, SLP.constBitsLe_mono ?_ hcomb.2.2.1,
    hcomb.2.2.2.1, hcomb.2.2.2.2.1, hcomb.2.2.2.2.2⟩
  refine max_le le_rfl (max_le le_rfl ?_)
  have hbit : bitLen ((1 + bfsRes.2.tail.length : ℕ) : ℤ) ≤ bitLen ((1 + M : ℕ) : ℤ) := by
    unfold bitLen; rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.add_le_add_right (Nat.size_le_size (by omega)) 1
  exact hbit.trans hB_cb

theorem cost_combineTopInvP_le {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (gReds uReds : List (Perm (Fin f.natDegree)))
      (zTop zSub : SLP f.natDegree),
      zTop.WellFormed → zSub.WellFormed →
      (genGroup uReds).relIndex (genGroup gReds) ≤ M →
      (genGroup uReds) ≤ (genGroup gReds) →
      (combineTopInvP f a M gReds uReds zTop zSub).cost O ≤
        K * (M + gReds.length + uReds.length + zTop.size + zSub.size +
          zTop.deg + zSub.deg + inSize f a + 2) ^ K := by
  obtain ⟨Kbfs, hKbfs⟩ := cost_stabChain_cosetBFS_memChain_le hO
  obtain ⟨Kca, hKca⟩ := cost_combineSLPsAddP hO hA
  let C : ℕ := Kbfs + Kca * 2 ^ Kca + 4
  refine ⟨C, fun f a M gReds uReds zTop zSub hWT hWS hUidx hUG => ?_⟩
  let n := f.natDegree
  set X := M + gReds.length + uReds.length + zTop.size + zSub.size + zTop.deg + zSub.deg + inSize f a + 2
  have hX1 : 1 ≤ X := by omega
  have hn_in : n ≤ inSize f a := natDegree_le_inSize f a
  have h1 := hKbfs n M gReds uReds hUG hUidx
  set uChain := (stabChainP n uReds).run O
  have hmem_iff : ∀ g ∈ genGroup gReds, (memChainP uChain g).run O = true ↔ g ∈ genGroup uReds :=
    fun g _ => by rw [run_memChainP]; exact memChain_iff (by simpa [uChain, run_stabChainP] using stabChain_spec n uReds) g
  have hbfs := cosetSubgroupBFSP_spec O gReds (fun g => memChainP uChain g) M
    (genGroup uReds) hUG hmem_iff hUidx
  set bfsRes := (cosetSubgroupBFSP n gReds (fun g => memChainP uChain g) M).run O
  have hts_len : bfsRes.2.tail.length ≤ M :=
    (isLeftTransversal_tail_length_le hUG hbfs.2.2.1).trans hUidx
  have hcost_bind : (combineTopInvP f a M gReds uReds zTop zSub).cost O =
      (do let uChain ← stabChainP n uReds; cosetSubgroupBFSP n gReds (fun g => memChainP uChain g) M).cost O +
      (combineSLPsAddP f a M zTop zSub bfsRes.2.tail).cost O := by
    simp only [combineTopInvP, Prog.cost_bind, add_assoc]; rfl
  rw [hcost_bind]
  have h2K : 1 ≤ 2 ^ Kca := Nat.one_le_two_pow
  set YC := X ^ C
  have hc1 : (do let uChain ← stabChainP n uReds; cosetSubgroupBFSP n gReds (fun g => memChainP uChain g) M).cost O ≤
      Kbfs * YC := by
    refine h1.trans (Nat.mul_le_mul_left Kbfs ?_)
    exact (Nat.pow_le_pow_left (by omega) Kbfs).trans (Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega))
  have hc2 : (combineSLPsAddP f a M zTop zSub bfsRes.2.tail).cost O ≤ (Kca * 2 ^ Kca) * YC := by
    have h0 := hKca f a M zTop zSub bfsRes.2.tail hWT hWS
    have hpow : (M + zTop.size + zSub.size + zTop.deg + zSub.deg + bfsRes.2.tail.length + inSize f a + 2) ^ Kca ≤
        (2 * X) ^ Kca := Nat.pow_le_pow_left (by omega) Kca
    have hKca_le : Kca ≤ C := by dsimp only [C]; nlinarith
    calc _ ≤ Kca * (2 * X) ^ Kca := h0.trans (Nat.mul_le_mul_left Kca hpow)
      _ = (Kca * 2 ^ Kca) * X ^ Kca := by rw [mul_pow]; ring
      _ ≤ (Kca * 2 ^ Kca) * YC := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKca_le)
  have hC_ge : Kbfs + Kca * 2 ^ Kca ≤ C := by dsimp only [C]; omega
  calc _ ≤ Kbfs * YC + (Kca * 2 ^ Kca) * YC := Nat.add_le_add hc1 hc2
    _ = (Kbfs + Kca * 2 ^ Kca) * YC := by ring
    _ ≤ C * YC := Nat.mul_le_mul_right YC hC_ge

end CombineTopInv

end GaloisGroups.E2E.Primitive
