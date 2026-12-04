import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompGeom

/-!
# Completeness of Parallel Foliation Propagation

Proves:
1. `c2_tensor_exists_proj`, `c2TensorProj`, `c2_tensor_sum_unique`: uniqueness of coefficients in
   `∑ i, u i ⊗ₜ w i` for `K_q`-independent `w`.
2. `c2PropagateFoliation_complete`: exact completeness of `c2PropagateFoliation`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Tensor uniqueness over `K_q`-independent vectors -/

/-- If `w : Fin k → B` is `K_q`-linearly independent, there is a `K_q`-linear projection
`P : Fin k → TensorProduct K_q A B →ₗ[K_q] A` extracting the `j`-th `A`-coordinate of `∑ i, u i ⊗ₜ w i`. -/
lemma c2_tensor_exists_proj {K_q A B : Type*} [Field K_q] [AddCommGroup A] [Module K_q A]
    [AddCommGroup B] [Module K_q B] {k : ℕ} {w : Fin k → B}
    (hind : LinearIndependent K_q w) :
    ∃ φ : Fin k → B →ₗ[K_q] K_q, ∀ j i : Fin k, φ j (w i) = if j = i then 1 else 0 := by
  classical
  let U : Submodule K_q B := Submodule.span K_q (Set.range w)
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let basU := Module.Basis.span hind
  let proj : B →ₗ[K_q] U := Submodule.linearProjOfIsCompl U W hUW
  refine ⟨fun j => (basU.coord j).comp proj, fun j i => ?_⟩
  change (basU.coord j) (proj (w i)) = _
  have hmem : w i ∈ U := Submodule.subset_span ⟨i, rfl⟩
  have hp : proj (w i) = ⟨w i, hmem⟩ := Submodule.linearProjOfIsCompl_apply_left hUW ⟨_, hmem⟩
  rw [hp, show (⟨w i, hmem⟩ : U) = basU i from (Module.Basis.span_apply hind i).symm]
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : j = i <;> simp [h, eq_comm]

/-- Tensor projection `TensorProduct K_q A B →ₗ[K_q] A` induced by a linear functional `φ : B →ₗ[K_q] K_q`. -/
def c2TensorProj {K_q A B : Type*} [Field K_q] [AddCommGroup A] [Module K_q A]
    [AddCommGroup B] [Module K_q B] (φ : B →ₗ[K_q] K_q) :
    TensorProduct K_q A B →ₗ[K_q] A :=
  TensorProduct.lift (LinearMap.mk₂ K_q (fun (a : A) (b : B) => φ b • a)
    (fun a1 a2 b => smul_add _ _ _)
    (fun c a b => smul_comm (φ b) c a)
    (fun a b1 b2 => by rw [map_add, add_smul])
    (fun c a b => by rw [map_smul, smul_eq_mul, mul_smul]))

lemma c2TensorProj_tmul {K_q A B : Type*} [Field K_q] [AddCommGroup A] [Module K_q A]
    [AddCommGroup B] [Module K_q B] (φ : B →ₗ[K_q] K_q) (a : A) (b : B) :
    c2TensorProj φ (a ⊗ₜ[K_q] b) = φ b • a := rfl

/-- Uniqueness of `A`-coefficients in `∑ i : Fin k, u i ⊗ₜ w i` for `K_q`-independent `w : Fin k → B`. -/
lemma c2_tensor_sum_unique {K_q A B : Type*} [Field K_q] [AddCommGroup A] [Module K_q A]
    [AddCommGroup B] [Module K_q B] {k : ℕ} {w : Fin k → B}
    (hind : LinearIndependent K_q w) {u₁ u₂ : Fin k → A}
    (h : ∑ i : Fin k, u₁ i ⊗ₜ[K_q] w i = ∑ i : Fin k, u₂ i ⊗ₜ[K_q] w i) : u₁ = u₂ := by
  obtain ⟨φ, hφ⟩ := c2_tensor_exists_proj (A := A) hind
  funext j
  have h1 := congrArg (c2TensorProj (A := A) (φ j)) h
  simp only [map_sum, c2TensorProj_tmul, hφ] at h1
  simpa only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h1

/-! ### Section 2: Completeness of `c2PropagateFoliation` -/

private lemma c2PropagateFoliation_bfs_cons (Γ : GraphData) (rsArr : Array (List (List (Fin Γ.N))))
    (fuel : ℕ) (fol : Array (Option (List (Fin Γ.N)))) (x1 : Fin Γ.N) (qs : List (Fin Γ.N))
    (a1 : List (Fin Γ.N)) (hx1 : fol.getD x1.1 none = some a1)
    (fol' : Array (Option (List (Fin Γ.N)))) (qs' : List (Fin Γ.N))
    (hstep : (c2Nbrs Γ x1).foldlM
      (fun (st : Array (Option (List (Fin Γ.N))) × List (Fin Γ.N)) x2 =>
        if (st.1.getD x2.1 none).isSome then some st
        else if a1.any (· == x2) then some (st.1.set! x2.1 (some a1), st.2 ++ [x2])
        else
          let cands := (rsArr.getD x2.1 []).filter fun S =>
            S.length == a1.length &&
              !(S.any fun z => a1.any (· == z)) &&
              a1.all fun u => S.any fun z => c2Adj Γ u z
          match cands with
          | [a2] => some (st.1.set! x2.1 (some a2), st.2 ++ [x2])
          | _ => none) (fol, qs) = some (fol', qs')) :
    c2PropagateFoliation.bfs Γ rsArr (fuel + 1) fol (x1 :: qs) =
      c2PropagateFoliation.bfs Γ rsArr fuel fol' qs' := by
  conv_lhs => unfold c2PropagateFoliation.bfs
  rw [hx1]; dsimp only; dsimp only at hstep; erw [hstep]

/-- Exact completeness of `c2PropagateFoliation`: for any `w ∈ pg.WB` and nodup `a0` representing
`src0 + A ⊗ w`, `c2PropagateFoliation` succeeds and returns `fol` with `fol[x] = x + A ⊗ w` for all `x`. -/
lemma c2PropagateFoliation_complete {p f₀ dQ a₀ b : ℕ} [Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    {Γ : GraphData}
    {τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {SA : C2GoodSetA alg X G''_A} (pg : C2PureGraph alg Γ τ SA)
    (src0 : Fin Γ.N) {a0 : List (Fin Γ.N)} {w : Fin b → GaloisField p f₀} (hw : w ∈ pg.WB)
    (ha0_nd : a0.Nodup) (ha0_len : a0.length = (p ^ dQ) ^ a₀)
    (ha0_iff : letI := alg; ∀ y, y ∈ a0 ↔ ∃ v : Fin a₀ → GaloisField p dQ, τ y - τ src0 = v ⊗ₜ[GaloisField p f₀] w) :
    letI := alg
    let rsArr : Array (List (List (Fin Γ.N))) := Array.ofFn fun x => c2RowSpacesAt Γ x
    ∃ fol : Array (List (Fin Γ.N)),
      c2PropagateFoliation Γ rsArr src0 a0 = some fol ∧
      fol.size = Γ.N ∧
      ∀ x : Fin Γ.N, (fol.getD x.1 []).Nodup ∧ (fol.getD x.1 []).length = (p ^ dQ) ^ a₀ ∧
        ∀ y, y ∈ fol.getD x.1 [] ↔ ∃ v : Fin a₀ → GaloisField p dQ, τ y - τ x = v ⊗ₜ[GaloisField p f₀] w := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  let rsArr : Array (List (List (Fin Γ.N))) := Array.ofFn fun x => c2RowSpacesAt Γ x
  let m := (p ^ dQ) ^ a₀
  have hw_nz : w ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw)
  have hsmul_alg : ∀ (c : K_q) (v : A), algebraMap K_q K_Q c • v = c • v := fun c v =>
    funext fun i => by simp only [A, Pi.smul_apply, Algebra.smul_def]; rfl
  have hcands_uniq : ∀ (x1 x2 : Fin Γ.N) (a1 : List (Fin Γ.N)),
      c2Adj Γ x1 x2 = true → a1.length = m →
      (∀ y, y ∈ a1 ↔ ∃ v : A, τ y - τ x1 = v ⊗ₜ[K_q] w) → x2 ∉ a1 →
      ∃ a2, (c2RowSpacesAt Γ x2).filter (fun S =>
        S.length == a1.length && !(S.any fun z => a1.any (· == z)) &&
          a1.all fun u => S.any fun z => c2Adj Γ u z) = [a2] ∧
        a2.Nodup ∧ a2.length = m ∧ ∀ y, y ∈ a2 ↔ ∃ v : A, τ y - τ x2 = v ⊗ₜ[K_q] w := by
    intro x1 x2 a1 hedge ha1_len ha1_iff hx2_nmem
    obtain ⟨v₀, hv₀, w₀, hw₀, hx12⟩ := (pg.adj_iff x1 x2).1 hedge
    have hrow2 := c2RowSpacesAt_complete hf0 hfdQ ha0 hb h6b alg pg x2
    obtain ⟨a2, ⟨ha2_mem, ha2_iff⟩, ha2_uniq⟩ := hrow2.2 w hw
    have ha2_nd := (hrow2.1 a2 ha2_mem).1
    have ha2_len := (hrow2.1 a2 ha2_mem).2.1
    have hpred : ∀ S ∈ c2RowSpacesAt Γ x2,
        (S.length == a1.length && !(S.any fun z => a1.any (· == z)) &&
          a1.all fun u => S.any fun z => c2Adj Γ u z) = true ↔ S = a2 := by
      intro S hS
      obtain ⟨_, hS_len, w', hw', hS_iff⟩ := hrow2.1 S hS
      constructor
      · intro hok
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, List.any_eq_true] at hok
        have hdisj : ∀ z, z ∈ S → z ∉ a1 := fun z hz hza => by
          have h1 : (S.any fun z => a1.any (· == z)) = true :=
            List.any_eq_true.2 ⟨z, hz, List.any_eq_true.2 ⟨z, hza, beq_self_eq_true z⟩⟩
          rw [hok.1.2] at h1; exact Bool.false_ne_true h1
        by_cases hdep : ∃ c : K_q, w' = c • w
        · obtain ⟨c, rfl⟩ := hdep
          have hc : c ≠ 0 := fun h0 => pg.wb_zero_nmem (by rw [h0, zero_smul] at hw'; exact hw')
          exact ha2_uniq S ⟨hS, fun y => by
            rw [hS_iff y]; constructor
            · rintro ⟨v, hv⟩; exact ⟨algebraMap K_q K_Q c • v, by rw [hv, hsmul_alg]; exact (TensorProduct.smul_tmul c v w).symm⟩
            · rintro ⟨v, hv⟩; exact ⟨algebraMap K_q K_Q c⁻¹ • v, by rw [hv, hsmul_alg, ← TensorProduct.smul_tmul, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩⟩
        · push Not at hdep
          exfalso
          by_cases hsp : w₀ ∈ Submodule.span K_q ({w, w'} : Set B)
          · rw [Submodule.mem_span_pair] at hsp
            obtain ⟨c, c', hcc'⟩ := hsp
            let z := τ.symm (τ x1 + (algebraMap K_q K_Q c • v₀) ⊗ₜ[K_q] w)
            have hz_a1 : z ∈ a1 := (ha1_iff z).2 ⟨algebraMap K_q K_Q c • v₀, by simp [z]⟩
            have hz_S : z ∈ S := (hS_iff z).2 ⟨-(algebraMap K_q K_Q c' • v₀), by
              have h1 : τ x2 - τ x1 = (algebraMap K_q K_Q c • v₀) ⊗ₜ[K_q] w + (algebraMap K_q K_Q c' • v₀) ⊗ₜ[K_q] w' := by
                rw [hx12, ← hcc', TensorProduct.tmul_add, hsmul_alg, hsmul_alg, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
              simp only [z, Equiv.apply_symm_apply, TensorProduct.neg_tmul]
              linear_combination -h1⟩
            exact hdisj z hz_S hz_a1
          · have hv_ex : ∃ v : A, ∀ c : K_q, v ≠ c • v₀ := by
              have hne : Submodule.span K_q ({v₀} : Set A) ≠ ⊤ := fun htop => by
                have h1 := finrank_span_le_card (R := K_q) ({v₀} : Set A)
                rw [htop, finrank_top] at h1
                have hfr : a₀ ≤ Module.finrank K_q A := by
                  have := Module.finrank_mul_finrank K_q K_Q A
                  rw [Module.finrank_fin_fun] at this
                  have hpos : 0 < Module.finrank K_q K_Q := Module.finrank_pos
                  nlinarith
                simp only [Set.toFinset_singleton, Finset.card_singleton] at h1; omega
              obtain ⟨v, hv⟩ : ∃ v : A, v ∉ Submodule.span K_q ({v₀} : Set A) := by
                by_contra hall; push Not at hall; exact hne (eq_top_iff.2 fun v _ => hall v)
              exact ⟨v, fun c hc => hv (Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩)⟩
            obtain ⟨v, hv_ind⟩ := hv_ex
            let u := τ.symm (τ x1 + v ⊗ₜ[K_q] w)
            obtain ⟨z, hzS, huz⟩ := hok.2 u ((ha1_iff u).2 ⟨v, by simp [u]⟩)
            obtain ⟨vz, hvz⟩ := (hS_iff z).1 hzS
            obtain ⟨va, hva, wa, hwa, hzu⟩ := (pg.adj_iff u z).1 huz
            have htot : v₀ ⊗ₜ[K_q] w₀ + (-v) ⊗ₜ[K_q] w + vz ⊗ₜ[K_q] w' = va ⊗ₜ[K_q] wa := by
              rw [TensorProduct.neg_tmul, ← hx12, ← hvz, ← hzu]
              simp only [u, Equiv.apply_symm_apply]; abel
            have hlin_ind : LinearIndependent K_q (![w₀, w, w'] : Fin 3 → B) := by
              rw [Fintype.linearIndependent_iff]
              intro g hsum
              have hsum' : g 0 • w₀ + g 1 • w + g 2 • w' = 0 := by
                simpa [Fin.sum_univ_three, add_assoc] using hsum
              have hg0 : g 0 = 0 := by
                by_contra h0
                apply hsp; rw [Submodule.mem_span_pair]
                refine ⟨-(g 0)⁻¹ * g 1, -(g 0)⁻¹ * g 2, ?_⟩
                have h1 : g 0 • w₀ = -(g 1 • w + g 2 • w') := eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at hsum')
                have h2 := congrArg ((g 0)⁻¹ • ·) h1
                rw [inv_smul_smul₀ h0, smul_neg, smul_add, smul_smul, smul_smul] at h2
                rw [neg_mul, neg_mul, neg_smul, neg_smul, ← neg_add]
                exact h2.symm
              rw [hg0, zero_smul, zero_add] at hsum'
              have hg2 : g 2 = 0 := by
                by_contra h2
                apply hdep (-(g 2)⁻¹ * g 1)
                have h1 : g 2 • w' = -(g 1 • w) := eq_neg_of_add_eq_zero_right hsum'
                have h3 := congrArg ((g 2)⁻¹ • ·) h1
                rw [inv_smul_smul₀ h2, smul_neg, smul_smul] at h3
                rw [neg_mul, neg_smul]
                exact h3
              rw [hg2, zero_smul, add_zero] at hsum'
              have hg1 : g 1 = 0 := (smul_eq_zero.1 hsum').resolve_right hw_nz
              intro i; fin_cases i
              · exact hg0
              · exact hg1
              · exact hg2
            obtain ⟨φ, hφ⟩ := c2_tensor_exists_proj (A := A) hlin_ind
            have h0 := congrArg (c2TensorProj (A := A) (φ 0)) htot
            have h1 := congrArg (c2TensorProj (A := A) (φ 1)) htot
            simp only [map_add, c2TensorProj_tmul] at h0 h1
            have h00 : φ 0 w₀ = 1 := by simpa using hφ 0 0
            have h01 : φ 0 w = 0 := by simpa using hφ 0 1
            have h02 : φ 0 w' = 0 := by simpa using hφ 0 2
            have h10 : φ 1 w₀ = 0 := by simpa using hφ 1 0
            have h11 : φ 1 w = 1 := by simpa using hφ 1 1
            have h12 : φ 1 w' = 0 := by simpa using hφ 1 2
            rw [h00, h01, h02, one_smul, zero_smul, zero_smul, add_zero, add_zero] at h0
            rw [h10, h11, h12, zero_smul, one_smul, zero_smul, zero_add, add_zero] at h1
            have hv₀_nz : v₀ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₀)
            have hc0_nz : φ 0 wa ≠ 0 := fun hc => hv₀_nz (by rw [h0, hc, zero_smul])
            have hva_eq : va = (φ 0 wa)⁻¹ • v₀ := by rw [h0, inv_smul_smul₀ hc0_nz]
            exact hv_ind (-(φ 1 wa * (φ 0 wa)⁻¹)) (by
              have hv_eq : v = -(φ 1 wa • va) := by rw [← neg_neg v, h1]
              rw [hv_eq, hva_eq, smul_smul, neg_smul])
      · rintro rfl
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, List.any_eq_true]
        refine ⟨⟨ha2_len.trans ha1_len.symm, Bool.eq_false_iff.2 fun h => ?_⟩, fun u hu => ?_⟩
        · obtain ⟨z, hz2, hza1⟩ := List.any_eq_true.1 h
          obtain ⟨z', hz1, hzz'⟩ := List.any_eq_true.1 hza1
          rw [beq_iff_eq.1 hzz'] at hz1
          obtain ⟨v1, hv1⟩ := (ha1_iff z).1 hz1; obtain ⟨v2, hv2⟩ := (ha2_iff z).1 hz2
          exact hx2_nmem ((ha1_iff x2).2 ⟨v1 - v2, by rw [TensorProduct.sub_tmul, ← hv1, ← hv2]; abel⟩)
        · obtain ⟨vu, hvu⟩ := (ha1_iff u).1 hu
          let z := τ.symm (τ x2 + vu ⊗ₜ[K_q] w)
          exact ⟨z, (ha2_iff z).2 ⟨vu, by dsimp only [z]; rw [Equiv.apply_symm_apply]; abel⟩,
            (pg.adj_iff u z).2 ⟨v₀, hv₀, w₀, hw₀, by
              simp only [z, Equiv.apply_symm_apply]; rw [← hx12, ← hvu]; abel⟩⟩
    have hnd_r : (c2RowSpacesAt Γ x2).Nodup := by
      have hnd_s : (c2RootSlicesAt Γ x2).Nodup := by
        have hnd_c : (graphComponents (c2SliceGraphAt Γ x2 (Nat.sqrt (c2Nbrs Γ x2).length))).Nodup := by
          rw [graphComponents_eq]
          exact ((List.nodup_finRange _).filter _).map_on fun i hi j hj hbij => by
            have hi' : i ∈ compBlock _ i := (mem_compBlock_iff _ i i).2 (SimpleGraph.Reachable.refl i)
            rw [hbij] at hi'
            have hij := (mem_compBlock_iff _ j i).1 hi'
            exact Fin.ext (le_antisymm ((mem_compReps_iff _ i).1 hi j hij.symm) ((mem_compReps_iff _ j).1 hj i hij))
        exact hnd_c.filter _
      exact hnd_s.map_on fun rs1 h1 rs2 h2 hcl => by
        obtain ⟨hrnd1, w1, hw1, hiff1⟩ := (c2RootSlicesAt_complete hf0 hfdQ ha0 hb h6b alg pg x2).1 rs1 h1
        obtain ⟨hrnd2, w2, hw2, hiff2⟩ := (c2RootSlicesAt_complete hf0 hfdQ ha0 hb h6b alg pg x2).1 rs2 h2
        obtain ⟨_, _, hcl1⟩ := c2CloseSliceBFS_complete hf0 hfdQ ha0 hb h6b alg pg x2 hw1 hrnd1 hiff1
        obtain ⟨_, _, hcl2⟩ := c2CloseSliceBFS_complete hf0 hfdQ ha0 hb h6b alg pg x2 hw2 hrnd2 hiff2
        obtain ⟨_, _, huniq⟩ := (c2RootSlicesAt_complete hf0 hfdQ ha0 hb h6b alg pg x2).2.1 w1 hw1
        obtain ⟨v₀', hv₀'⟩ := SA.nonempty
        have hv₀'_nz : v₀' ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₀')
        have hw1_nz : w1 ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw1)
        have hmem2 := (hcl2 (τ.symm (τ x2 + v₀' ⊗ₜ[K_q] w1))).1
          (hcl ▸ (hcl1 _).2 ⟨v₀', by rw [Equiv.apply_symm_apply]; abel⟩)
        obtain ⟨v', heq'⟩ := hmem2
        have heq'' : v₀' ⊗ₜ[K_q] w1 = v' ⊗ₜ[K_q] w2 := by rw [← heq', Equiv.apply_symm_apply]; abel
        obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₀'_nz hw1_nz).1 heq''
        exact (huniq rs1 ⟨h1, hiff1⟩).trans (huniq rs2 ⟨h2, fun y => by
          rw [hiff2 y]; constructor
          · rintro ⟨v, hv, hy⟩; exact ⟨algebraMap K_q K_Q c⁻¹ • v, SA.smul_closed _ ((map_ne_zero (algebraMap K_q K_Q)).2 (inv_ne_zero hc)) v hv,
              by rw [hy, hweq, hsmul_alg]; exact (TensorProduct.smul_tmul c⁻¹ v w1).symm⟩
          · rintro ⟨v, hv, hy⟩; exact ⟨algebraMap K_q K_Q c • v, SA.smul_closed _ ((map_ne_zero (algebraMap K_q K_Q)).2 hc) v hv,
              by rw [hy, hweq, hsmul_alg, ← TensorProduct.smul_tmul, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩⟩).symm
    refine ⟨a2, ?_, ha2_nd, ha2_len, ha2_iff⟩
    let pred : List (Fin Γ.N) → Bool := fun S =>
      S.length == a1.length && !(S.any fun z => a1.any (· == z)) &&
        a1.all fun u => S.any fun z => c2Adj Γ u z
    have hflt_nd : ((c2RowSpacesAt Γ x2).filter pred).Nodup := hnd_r.filter pred
    have hflt_mem : ∀ S, S ∈ (c2RowSpacesAt Γ x2).filter pred ↔ S = a2 := fun S => by
      rw [List.mem_filter]; exact ⟨fun ⟨hS, hp⟩ => (hpred S hS).1 hp, fun h => h ▸ ⟨ha2_mem, (hpred a2 ha2_mem).2 rfl⟩⟩
    cases hfl : (c2RowSpacesAt Γ x2).filter pred with
    | nil => exact absurd ((hflt_mem a2).2 rfl) (by rw [hfl]; simp)
    | cons s1 tl =>
      have hs1 : s1 = a2 := (hflt_mem s1).1 (by rw [hfl]; simp)
      cases tl with
      | nil => rw [hs1]
      | cons s2 tl' =>
        have hs2 : s2 = a2 := (hflt_mem s2).1 (by rw [hfl]; simp)
        rw [hfl] at hflt_nd
        exact absurd (by rw [hs1, hs2]; simp) (List.nodup_cons.1 hflt_nd).1
  have hreach_all : ∀ P : Fin Γ.N → Prop, P src0 →
      (∀ x1 x2 : Fin Γ.N, P x1 → c2Adj Γ x1 x2 = true → P x2) → ∀ y : Fin Γ.N, P y := by
    intro P hP0 hstep
    have hshift : ∀ t : TensorProduct K_q A B, ∀ z : Fin Γ.N, P z → P (τ.symm (τ z + t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => exact fun z hz => by simpa using hz
      | tmul v w0 =>
        have hw0_mem : w0 ∈ Submodule.span K_q pg.WB := pg.wb_span_top.symm ▸ Submodule.mem_top
        revert v
        refine Submodule.span_induction (p := fun w0 _ => ∀ v : A, ∀ z : Fin Γ.N, P z → P (τ.symm (τ z + v ⊗ₜ[K_q] w0)))
          (fun w0 hw0 v z hz => by
            by_cases hv0 : v = 0
            · subst hv0; simpa using hz
            · rcases SA.sum_two v hv0 with hvSA | ⟨v1, hv1, v2, hv2, hsum⟩
              · exact hstep z _ hz ((pg.adj_iff z _).2 ⟨v, hvSA, w0, hw0, by rw [Equiv.apply_symm_apply]; abel⟩)
              · let z1 := τ.symm (τ z + v1 ⊗ₜ[K_q] w0)
                have h1 : P z1 := hstep z z1 hz ((pg.adj_iff z z1).2 ⟨v1, hv1, w0, hw0, by dsimp only [z1]; rw [Equiv.apply_symm_apply]; abel⟩)
                have h2 : P (τ.symm (τ z1 + v2 ⊗ₜ[K_q] w0)) :=
                  hstep z1 _ h1 ((pg.adj_iff z1 _).2 ⟨v2, hv2, w0, hw0, by rw [Equiv.apply_symm_apply]; abel⟩)
                have heqz : τ z1 + v2 ⊗ₜ[K_q] w0 = τ z + v ⊗ₜ[K_q] w0 := by
                  dsimp only [z1]; rw [Equiv.apply_symm_apply, add_assoc, ← TensorProduct.add_tmul]
                  first | rw [hsum] | rw [← hsum]
                rwa [heqz] at h2)
          (fun v z hz => by simpa using hz)
          (fun w1 w2 _ _ ih1 ih2 v z hz => by
            have h1 := ih1 v z hz; have h2 := ih2 v (τ.symm (τ z + v ⊗ₜ[K_q] w1)) h1
            simpa [TensorProduct.tmul_add, add_assoc] using h2)
          (fun c w1 _ ih1 v z hz => by
            have h1 := ih1 (c • v) z hz; simpa [TensorProduct.smul_tmul] using h1) hw0_mem
      | add t1 t2 ih1 ih2 =>
        exact fun z hz => by
          have h1 := ih1 z hz; have h2 := ih2 (τ.symm (τ z + t1)) h1; simpa [add_assoc] using h2
    intro y; simpa [add_sub_cancel] using hshift (τ y - τ src0) src0 hP0
  let unvis (fol : Array (Option (List (Fin Γ.N)))) : ℕ :=
    ((List.finRange Γ.N).filter fun x => !(fol.getD x.1 none).isSome).length
  let Inv (fol : Array (Option (List (Fin Γ.N)))) (q : List (Fin Γ.N)) : Prop :=
    fol.size = Γ.N ∧
    (∀ x : Fin Γ.N, ∀ a1, fol.getD x.1 none = some a1 →
      a1.Nodup ∧ a1.length = m ∧ ∀ y, y ∈ a1 ↔ ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w) ∧
    (∀ x ∈ q, (fol.getD x.1 none).isSome) ∧
    (∀ x1 x2 : Fin Γ.N, (fol.getD x1.1 none).isSome → x1 ∉ q → c2Adj Γ x1 x2 = true → (fol.getD x2.1 none).isSome)
  have hgetD_opt : ∀ (a : Array (Option (List (Fin Γ.N)))) (i : ℕ) (hi : i < a.size), a.getD i none = a[i]'hi :=
    fun a i hi => by simp [Array.getD, hi]
  have hset_opt : ∀ (a : Array (Option (List (Fin Γ.N)))) (i : ℕ) (v : Option (List (Fin Γ.N))) (hi : i < a.size),
      a.set! i v = a.set i v hi := fun a i v hi => by simp [Array.set!, Array.setIfInBounds, hi]
  have hunvis_set : ∀ (fol : Array (Option (List (Fin Γ.N)))) (x : Fin Γ.N) (a : List (Fin Γ.N)),
      fol.size = Γ.N → fol.getD x.1 none = none →
      unvis (fol.set! x.1 (some a)) + 1 = unvis fol := fun fol x a hsz hnone => by
    let p1 : Fin Γ.N → Bool := fun z => !(fol.getD z.1 none).isSome
    let p2 : Fin Γ.N → Bool := fun z => !((fol.set! x.1 (some a)).getD z.1 none).isSome
    have hdiff : ∀ z : Fin Γ.N, p2 z = (if z = x then false else p1 z) := fun z => by
      dsimp only [p1, p2]
      have hx_sz : x.1 < fol.size := hsz.symm ▸ x.2
      have hz_sz : z.1 < fol.size := hsz.symm ▸ z.2
      rw [hset_opt fol x.1 (some a) hx_sz, hgetD_opt _ z.1 (by simp [hz_sz]), hgetD_opt fol z.1 hz_sz]
      split_ifs with hzx
      · subst hzx; simp [Array.getElem_set_self]
      · rw [Array.getElem_set_ne hx_sz hz_sz (fun h => hzx (Fin.ext h.symm))]
    have h1 : p1 x = true := by dsimp only [p1]; rw [hnone]; rfl
    have haux : ∀ l : List (Fin Γ.N), l.Nodup → x ∈ l → (l.filter p2).length + 1 = (l.filter p1).length := fun l => by
      induction l with
      | nil => intro _ hx; simp at hx
      | cons hd tl ih =>
        intro hnd hx; rcases List.nodup_cons.1 hnd with ⟨hnt, hnd_tl⟩
        simp only [List.filter_cons]
        by_cases hhd : hd = x
        · subst hhd
          have hrest : tl.filter p2 = tl.filter p1 :=
            List.filter_congr fun z hz => by rw [hdiff z, if_neg (fun h => by subst h; exact hnt hz)]
          simp [hdiff hd, h1, hrest]
        · have hx' : x ∈ tl := (List.mem_cons.1 hx).resolve_left (Ne.symm hhd)
          rw [hdiff hd, if_neg hhd]; have hih := ih hnd_tl hx'; cases p1 hd <;> simp <;> omega
    exact haux (List.finRange Γ.N) (List.nodup_finRange Γ.N) (List.mem_finRange x)
  have hbfs : ∀ (fuel : ℕ) (fol : Array (Option (List (Fin Γ.N)))) (q : List (Fin Γ.N)),
      Inv fol q → q.length + unvis fol ≤ fuel →
      ∃ folEnd, c2PropagateFoliation.bfs Γ rsArr fuel fol q = some folEnd ∧
        Inv folEnd [] ∧ (∀ x : Fin Γ.N, (fol.getD x.1 none).isSome → (folEnd.getD x.1 none).isSome) := by
    intro fuel; induction fuel with
    | zero =>
      intro fol q hI hfuel; have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hq0; exact ⟨fol, rfl, hI, fun _ h => h⟩
    | succ fuel ih =>
      intro fol q hI hfuel
      cases q with
      | nil => exact ⟨fol, rfl, hI, fun _ h => h⟩
      | cons x1 qs =>
        rcases hI with ⟨hsz, hval, hq_some, hfront⟩
        have hx1_some := hq_some x1 List.mem_cons_self
        cases hx1_eq : fol.getD x1.1 none with
        | none => rw [hx1_eq] at hx1_some; cases hx1_some
        | some a1 =>
          obtain ⟨ha1_nd, ha1_len, ha1_iff⟩ := hval x1 a1 hx1_eq
          have hfold : ∀ (nbrs : List (Fin Γ.N)) (st0 : Array (Option (List (Fin Γ.N))) × List (Fin Γ.N)),
              (∀ z ∈ nbrs, c2Adj Γ x1 z = true) →
              st0.1.size = Γ.N →
              (∀ x a', st0.1.getD x.1 none = some a' →
                a'.Nodup ∧ a'.length = m ∧ ∀ y, y ∈ a' ↔ ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w) →
              (∀ x ∈ st0.2, (st0.1.getD x.1 none).isSome) →
              (∀ x y, (st0.1.getD x.1 none).isSome → x ≠ x1 → x ∉ st0.2 → c2Adj Γ x y = true → (st0.1.getD y.1 none).isSome) →
              st0.2.length + unvis st0.1 ≤ fuel →
              ∃ st1, nbrs.foldlM (fun (st : Array (Option (List (Fin Γ.N))) × List (Fin Γ.N)) x2 =>
                if (st.1.getD x2.1 none).isSome then some st
                else if a1.any (· == x2) then some (st.1.set! x2.1 (some a1), st.2 ++ [x2])
                else match (rsArr.getD x2.1 []).filter (fun S => S.length == a1.length &&
                    !(S.any fun z => a1.any (· == z)) && a1.all fun u => S.any fun z => c2Adj Γ u z) with
                  | [a2] => some (st.1.set! x2.1 (some a2), st.2 ++ [x2])
                  | _ => none) st0 = some st1 ∧
                st1.1.size = Γ.N ∧
                (∀ x a', st1.1.getD x.1 none = some a' →
                  a'.Nodup ∧ a'.length = m ∧ ∀ y, y ∈ a' ↔ ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w) ∧
                (∀ x ∈ st1.2, (st1.1.getD x.1 none).isSome) ∧
                (∀ x y, (st1.1.getD x.1 none).isSome → x ≠ x1 → x ∉ st1.2 → c2Adj Γ x y = true → (st1.1.getD y.1 none).isSome) ∧
                st1.2.length + unvis st1.1 ≤ fuel ∧
                (∀ z ∈ nbrs, (st1.1.getD z.1 none).isSome) ∧
                (∀ x : Fin Γ.N, (st0.1.getD x.1 none).isSome → (st1.1.getD x.1 none).isSome) := by
            intro nbrs; induction nbrs with
            | nil => intro st0 _ h1 h2 h3 h4 h5; exact ⟨st0, rfl, h1, h2, h3, h4, h5, (fun _ h => by cases h), fun _ h => h⟩
            | cons x2 rest ihr =>
              intro st0 hnbrs h1 h2 h3 h4 h5
              have hadj12 : c2Adj Γ x1 x2 = true := hnbrs x2 List.mem_cons_self
              have hadv : ∀ a2, st0.1.getD x2.1 none = none →
                  a2.Nodup → a2.length = m → (∀ y, y ∈ a2 ↔ ∃ v : A, τ y - τ x2 = v ⊗ₜ[K_q] w) →
                  ∃ st1, rest.foldlM _ (st0.1.set! x2.1 (some a2), st0.2 ++ [x2]) = some st1 ∧
                    st1.1.size = Γ.N ∧
                    (∀ x a', st1.1.getD x.1 none = some a' →
                      a'.Nodup ∧ a'.length = m ∧ ∀ y, y ∈ a' ↔ ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w) ∧
                    (∀ x ∈ st1.2, (st1.1.getD x.1 none).isSome) ∧
                    (∀ x y, (st1.1.getD x.1 none).isSome → x ≠ x1 → x ∉ st1.2 → c2Adj Γ x y = true → (st1.1.getD y.1 none).isSome) ∧
                    st1.2.length + unvis st1.1 ≤ fuel ∧
                    (∀ z ∈ x2 :: rest, (st1.1.getD z.1 none).isSome) ∧
                    (∀ x : Fin Γ.N, (st0.1.getD x.1 none).isSome → (st1.1.getD x.1 none).isSome) := fun a2 hnone ha2n ha2l ha2i => by
                have hget : ∀ x : Fin Γ.N, (st0.1.set! x2.1 (some a2)).getD x.1 none =
                    if x = x2 then some a2 else st0.1.getD x.1 none := fun x => by
                  have hx2_sz : x2.1 < st0.1.size := h1.symm ▸ x2.2
                  have hx_sz : x.1 < st0.1.size := h1.symm ▸ x.2
                  rw [hset_opt st0.1 x2.1 (some a2) hx2_sz, hgetD_opt _ x.1 (by simp [hx_sz]), hgetD_opt st0.1 x.1 hx_sz]
                  split_ifs with hxx2
                  · subst hxx2; simp [Array.getElem_set_self]
                  · rw [Array.getElem_set_ne hx2_sz hx_sz (fun h => hxx2 (Fin.ext h.symm))]
                have hstep_some : ∀ x : Fin Γ.N, (st0.1.getD x.1 none).isSome →
                    ((st0.1.set! x2.1 (some a2)).getD x.1 none).isSome := fun x hx => by
                  rw [hget x]
                  by_cases hxx2 : x = x2
                  · rw [if_pos hxx2]; rfl
                  · rw [if_neg hxx2]; exact hx
                have hu := hunvis_set st0.1 x2 a2 h1 hnone
                obtain ⟨st1, hfr, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := ihr (st0.1.set! x2.1 (some a2), st0.2 ++ [x2])
                  (fun z hz => hnbrs z (List.mem_cons_of_mem _ hz))
                  (by rw [Array.size_set!, h1])
                  (fun x a' hx => by
                    rw [hget x] at hx
                    by_cases hxx2 : x = x2
                    · rw [if_pos hxx2] at hx; cases hx; subst hxx2; exact ⟨ha2n, ha2l, ha2i⟩
                    · rw [if_neg hxx2] at hx; exact h2 x a' hx)
                  (fun x hx => by
                    rcases List.mem_append.1 hx with h | h
                    · exact hstep_some x (h3 x h)
                    · rw [List.mem_singleton.1 h, hget x2, if_pos rfl]; rfl)
                  (fun x y hxs hxne hxn hadj => by
                    have hxne2 : x ≠ x2 := fun h => hxn (List.mem_append.2 (Or.inr (by simp [h])))
                    rw [hget x, if_neg hxne2] at hxs
                    exact hstep_some y (h4 x y hxs hxne (fun h => hxn (List.mem_append.2 (Or.inl h))) hadj))
                  (by simp only [List.length_append, List.length_singleton]; omega)
                exact ⟨st1, hfr, hs1, hs2, hs3, hs4, hs5,
                  (fun z hz => by
                    rcases List.mem_cons.1 hz with hzx2 | hz'
                    · rw [hzx2]; exact hs7 x2 (by rw [hget x2, if_pos rfl]; rfl)
                    · exact hs6 z hz'),
                  fun x hx => hs7 x (hstep_some x hx)⟩
              simp only [List.foldlM_cons]
              cases hx2s : st0.1.getD x2.1 none with
              | some _ =>
                simp only [Option.isSome_some, ↓reduceIte, Option.bind_some]
                obtain ⟨st1, hfr, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ :=
                  ihr st0 (fun z hz => hnbrs z (List.mem_cons_of_mem _ hz)) h1 h2 h3 h4 h5
                exact ⟨st1, hfr, hs1, hs2, hs3, hs4, hs5,
                  (fun z hz => by
                    rcases List.mem_cons.1 hz with hzx2 | hz'
                    · rw [hzx2]; exact hs7 x2 (by rw [hx2s]; rfl)
                    · exact hs6 z hz'),
                  hs7⟩
              | none =>
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                by_cases hmem : a1.any (· == x2) = true
                · simp only [hmem, ↓reduceIte, Option.bind_some]
                  obtain ⟨x2', hx2'a, hbe⟩ := List.any_eq_true.1 hmem
                  rw [beq_iff_eq.1 hbe] at hx2'a
                  obtain ⟨vx2, hvx2⟩ := (ha1_iff x2).1 hx2'a
                  exact hadv a1 hx2s ha1_nd ha1_len fun y => by
                    rw [ha1_iff y]; constructor
                    · rintro ⟨vy, hvy⟩; exact ⟨vy - vx2, by rw [TensorProduct.sub_tmul, ← hvy, ← hvx2]; abel⟩
                    · rintro ⟨vy, hvy⟩; exact ⟨vy + vx2, by rw [TensorProduct.add_tmul, ← hvy, ← hvx2]; abel⟩
                · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
                  have hx2_nmem : x2 ∉ a1 := fun h => hmem (List.any_eq_true.2 ⟨x2, h, beq_self_eq_true x2⟩)
                  obtain ⟨a2, hcands, ha2n, ha2l, ha2i⟩ := hcands_uniq x1 x2 a1 hadj12 ha1_len ha1_iff hx2_nmem
                  have hrs_eq : rsArr.getD x2.1 [] = c2RowSpacesAt Γ x2 := by simp [rsArr, Array.getD, x2.2]
                  rw [hrs_eq, hcands]; simp only [Option.bind_some]
                  exact hadv a2 hx2s ha2n ha2l ha2i
          obtain ⟨⟨fol', qs'⟩, hstep_eq, hsz', hval', hqs', hfront', hfuel', hnbrs', hmono'⟩ :=
            hfold (c2Nbrs Γ x1) (fol, qs) (fun z hz => (List.mem_filter.1 hz).2) hsz hval
              (fun x hx => hq_some x (List.mem_cons_of_mem _ hx))
              (fun x y hxs hxne hxn hadj => hfront x y hxs (fun h => (List.mem_cons.1 h).elim hxne hxn) hadj)
              (by dsimp only; simp only [List.length_cons] at hfuel; omega)
          have hfront'' : ∀ x y, (fol'.getD x.1 none).isSome → x ∉ qs' → c2Adj Γ x y = true → (fol'.getD y.1 none).isSome :=
            fun x y hxs hxn hadj => by
              by_cases hx1 : x = x1
              · subst hx1; exact hnbrs' y (List.mem_filter.2 ⟨List.mem_finRange y, hadj⟩)
              · exact hfront' x y hxs hx1 hxn hadj
          obtain ⟨folEnd, hbfs_end, hIend, hmono_end⟩ := ih fol' qs' ⟨hsz', hval', hqs', hfront''⟩ hfuel'
          refine ⟨folEnd, ?_, hIend, fun x hx => hmono_end x (hmono' x hx)⟩
          rw [c2PropagateFoliation_bfs_cons Γ rsArr fuel fol x1 qs a1 hx1_eq fol' qs' (by
            refine (congrArg (fun f => (c2Nbrs Γ x1).foldlM f (fol, qs)) ?_).trans hstep_eq
            funext st x2
            split_ifs with h1 h2 <;> rfl)]
          exact hbfs_end
  let initFol : Array (Option (List (Fin Γ.N))) := (Array.replicate Γ.N none).set! src0.1 (some a0)
  have hinit_get : ∀ x : Fin Γ.N, initFol.getD x.1 none = if x = src0 then some a0 else none := fun x => by
    dsimp only [initFol]
    rw [hset_opt _ src0.1 (some a0) (by simp), hgetD_opt _ x.1 (by simp)]
    split_ifs with hxs
    · subst hxs; simp [Array.getElem_set_self]
    · rw [Array.getElem_set_ne (by simp) (by simp) (fun h => hxs (Fin.ext h.symm)), Array.getElem_replicate]
  have hinit_unvis : unvis initFol + 1 = Γ.N := by
    have h1 := hunvis_set (Array.replicate Γ.N none) src0 a0 (Array.size_replicate) (by simp [Array.getD, src0.2])
    have h2 : unvis (Array.replicate Γ.N none) = Γ.N := by
      have : ((List.finRange Γ.N).filter fun x => !((Array.replicate Γ.N (none : Option (List (Fin Γ.N)))).getD x.1 none).isSome) = List.finRange Γ.N :=
        List.filter_eq_self.2 fun x _ => by simp [Array.getD, x.2]
      simp [unvis, this]
    change unvis ((Array.replicate Γ.N none).set! src0.1 (some a0)) + 1 = Γ.N
    rw [h1, h2]
  obtain ⟨folEnd, hbfs_eq, ⟨hszE, hvalE, _, hfrontE⟩, hmonoE⟩ := hbfs Γ.N initFol [src0]
    ⟨by simp [initFol],
     (fun x a1 hx => by
       rw [hinit_get x] at hx
       by_cases hxs : x = src0
       · rw [if_pos hxs] at hx; cases hx; subst hxs; exact ⟨ha0_nd, ha0_len, ha0_iff⟩
       · rw [if_neg hxs] at hx; cases hx),
     (fun x hx => by rw [List.mem_singleton.1 hx, hinit_get src0, if_pos rfl]; rfl),
     (fun x1 _ hxs hxn _ => by
       rw [hinit_get x1] at hxs
       by_cases h : x1 = src0
       · exact absurd (List.mem_singleton.2 h) hxn
       · rw [if_neg h] at hxs; cases hxs)⟩
    (by simp only [List.length_singleton]; omega)
  have hall_some : ∀ x : Fin Γ.N, (folEnd.getD x.1 none).isSome :=
    hreach_all (fun x => (folEnd.getD x.1 none).isSome)
      (hmonoE src0 (by rw [hinit_get src0, if_pos rfl]; rfl))
      (fun x1 x2 hx1 hadj => hfrontE x1 x2 hx1 (by simp) hadj)
  refine ⟨Array.ofFn fun x : Fin Γ.N => (folEnd.getD x.1 none).getD [], ?_, by simp, fun x => ?_⟩
  · unfold c2PropagateFoliation
    dsimp only
    rw [hbfs_eq]
    dsimp only
    have hall_bool : ((List.finRange Γ.N).all fun x => (folEnd.getD x.1 none).isSome) = true :=
      List.all_eq_true.2 fun x _ => hall_some x
    rw [if_pos hall_bool]
  · cases hfx : folEnd.getD x.1 none with
    | none => have h := hall_some x; rw [hfx] at h; cases h
    | some ax =>
      have hgetD_list : ∀ (a : Array (List (Fin Γ.N))) (i : ℕ) (hi : i < a.size), a.getD i [] = a[i]'hi :=
        fun a i hi => by simp [Array.getD, hi]
      have hget : (Array.ofFn fun y : Fin Γ.N => (folEnd.getD y.1 none).getD []).getD x.1 [] = ax := by
        rw [hgetD_list _ x.1 (by simp), Array.getElem_ofFn, hfx]; rfl
      rw [hget]; exact hvalE x ax hfx

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
