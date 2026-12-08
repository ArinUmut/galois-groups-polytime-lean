import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.Basis

/-!
# Basis Verifier Soundness and Builder Completeness (`PhaseD_AS.G4Outer.BasisComplete`)

Proves `rref_span_and_indep`, `ffBasisExtract_spec`, verifier soundness
(`verifySympBasisB_sound`, `verifyUnitaryBasisB_sound`, `verifyOrthWittB_sound`),
and builder completeness (`buildSympBasis?_complete`, `buildUnitaryBasis?_complete`,
`buildOrthWitt?_complete`) for `VerifiedProjPolarGeom`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA

noncomputable section

/-! ## 1. `ffBasisExtract` span and linear independence specification -/

private theorem insertRREF_length_cases {q d : ℕ} (ops : FFOps q)
    (pivs : List (Fin d × Array (Fin q))) (row : Array (Fin q)) :
    (insertRREF ops d pivs row).length = pivs.length + 1 ∨
    insertRREF ops d pivs row = pivs := by
  unfold insertRREF; dsimp only
  cases firstNonzeroCol ops d _
  · exact Or.inr rfl
  · left; simp

private theorem insertRREF_foldl_length_le {q d : ℕ} (ops : FFOps q)
    (rows : List (Array (Fin q))) (p0 : List (Fin d × Array (Fin q))) :
    (rows.foldl (insertRREF ops d) p0).length ≤ p0.length + rows.length := by
  induction rows generalizing p0 with
  | nil => simp
  | cons r t ih =>
    rw [List.foldl_cons, List.length_cons]
    refine (ih _).trans ?_
    rcases insertRREF_length_cases ops p0 r with h | h
    · omega
    · rw [h]; omega

theorem rref_span_and_indep {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    {vs L : List (Fin d → Fin q)} {pivs : List (Fin d × Array (Fin q))}
    (hpVs : RREFState ops hOps d (vs.map Array.ofFn) pivs)
    (hpL : RREFState ops hOps d (L.map Array.ofFn) pivs)
    (hsub : ∀ u ∈ L, u ∈ vs)
    (hlen : pivs.length = L.length) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p fDeg
    LinearIndependent K (fun i : Fin L.length => fun k : Fin d => eF ⟨(L[i.1]'i.2) k⟩) ∧
    Submodule.span K (Set.range (fun i : Fin L.length => fun k : Fin d => eF ⟨(L[i.1]'i.2) k⟩)) =
      Submodule.span K (Set.range (fun i : Fin vs.length => fun k : Fin d => eF ⟨(vs[i.1]'i.2) k⟩)) ∧
    matRank ops d (L.map Array.ofFn) = L.length := by
  classical
  letI : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let LV : Fin L.length → (Fin d → K) := fun i k => eF ⟨(L[i.1]'i.2) k⟩
  let vsV : Fin vs.length → (Fin d → K) := fun i k => eF ⟨(vs[i.1]'i.2) k⟩
  have hget_ofFn : ∀ (u : Fin d → Fin q) (k : Fin d), (Array.ofFn u).getD k.1 ops.zero = u k :=
    fun u k => PhaseC_HA.getD_ofFn u k ops.zero
  let fL : (Fin d → K) →ₗ[K] (Fin L.length → K) :=
    { toFun := fun w i => ∑ k : Fin d, LV i k * w k
      map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by ext i; simp [mul_left_comm, Finset.mul_sum] }
  let gP : (Fin d → K) →ₗ[K] (Fin pivs.length → K) :=
    { toFun := fun w j => ∑ k : Fin d, eF ⟨(pivs[j.1]'j.2).2.getD k.1 ops.zero⟩ * w k
      map_add' := fun u v => by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by ext j; simp [mul_left_comm, Finset.mul_sum] }
  have hker_eq : LinearMap.ker fL = LinearMap.ker gP := by
    ext w
    simp only [LinearMap.mem_ker]
    let wF : Fin d → FFCarrier q ops := fun k => eF.symm (w k)
    have hf_iff : fL w = 0 ↔
        ∀ r ∈ L.map Array.ofFn, ∑ k : Fin d, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * wF k = 0 := by
      constructor
      · intro hw r hr
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        apply eF.injective; rw [map_zero, map_sum]
        have hi0 := congrFun hw ⟨i, hi⟩
        simp only [fL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi0
        rw [← hi0]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hget_ofFn, map_mul, eF.apply_symm_apply]
      · intro hw; ext ⟨i, hi⟩
        have hsum := hw (Array.ofFn (L[i]'hi)) (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
        have hsum' := congrArg eF hsum
        rw [map_zero, map_sum] at hsum'
        simp only [fL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        rw [← hsum']
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hget_ofFn, map_mul, eF.apply_symm_apply]
    have hg_iff : gP w = 0 ↔
        ∀ pr ∈ pivs, ∑ k : Fin d, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * wF k = 0 := by
      constructor
      · intro hw pr hpr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpr
        apply eF.injective; rw [map_zero, map_sum]
        have hj0 := congrFun hw ⟨j, hj⟩
        simp only [gP, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj0
        rw [← hj0]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, eF.apply_symm_apply]
      · intro hw; ext ⟨j, hj⟩
        have hsum := hw (pivs[j]'hj) (List.getElem_mem hj)
        have hsum' := congrArg eF hsum
        rw [map_zero, map_sum] at hsum'
        simp only [gP, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        rw [← hsum']
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, eF.apply_symm_apply]
    rw [hf_iff, hg_iff]
    exact ⟨(hpL.2.2 wF).1, (hpL.2.2 wF).2⟩
  have hg_surj : Function.Surjective gP := fun y => by
    let w : Fin d → K := fun k =>
      match (List.finRange pivs.length).find? (fun j => (pivs[j.1]'j.2).1 == k) with
      | none => 0
      | some j => y j
    refine ⟨w, ?_⟩
    ext ⟨j, hj⟩
    let pCol := (pivs[j]'hj).1
    let pRow := (pivs[j]'hj).2
    have hmem : (pCol, pRow) ∈ pivs := List.getElem_mem hj
    obtain ⟨hp1, hp0⟩ := hpL.2.1 pCol pRow hmem
    have hj_find : (List.finRange pivs.length).find? (fun j' => (pivs[j'.1]'j'.2).1 == pCol) =
        some ⟨j, hj⟩ := by
      rcases hf : (List.finRange pivs.length).find? (fun j' => (pivs[j'.1]'j'.2).1 == pCol) with _ | j'
      · exfalso
        have := List.find?_eq_none.1 hf ⟨j, hj⟩ (List.mem_finRange ⟨j, hj⟩)
        simp [pCol] at this
      · have hj'p := beq_iff_eq.1 (List.find?_some (p := fun j' : Fin pivs.length =>
          (pivs[j'.1]'j'.2).1 == pCol) hf)
        have hi_len : j'.1 < (pivs.map Prod.fst).length := by simpa using j'.2
        have hj_len : j < (pivs.map Prod.fst).length := by simpa using hj
        have hj'eq : j'.1 = j := (hpL.1.getElem_inj_iff (hi := hi_len) (hj := hj_len)).1
          (by rw [List.getElem_map, List.getElem_map, hj'p])
        have hfin : j' = ⟨j, hj⟩ := Fin.ext hj'eq
        exact hf.trans (congrArg some hfin)
    dsimp only [gP]
    change ∑ k : Fin d, eF ⟨pRow.getD k.1 ops.zero⟩ * w k = y ⟨j, hj⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pCol)]
    have hfirst : eF ⟨pRow.getD pCol.1 ops.zero⟩ * w pCol = y ⟨j, hj⟩ := by
      have hp1' : eF ⟨pRow.getD pCol.1 ops.zero⟩ = 1 :=
        (congrArg (fun z : Fin q => eF ⟨z⟩) hp1).trans
          ((congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF))
      rw [hp1', one_mul]
      simp [w, hj_find]
    have hrest : ∑ k ∈ Finset.univ.erase pCol, eF ⟨pRow.getD k.1 ops.zero⟩ * w k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k ≠ pCol := (Finset.mem_erase.1 hk).1
      rcases hfk : (List.finRange pivs.length).find? (fun j' => (pivs[j'.1]'j'.2).1 == k) with _ | j'
      · simp [w, hfk]
      · have hp'_eq := beq_iff_eq.1 (List.find?_some (p := fun j' : Fin pivs.length =>
          (pivs[j'.1]'j'.2).1 == k) hfk)
        have hmem' : (k, (pivs[j'.1]'j'.2).2) ∈ pivs := by
          rw [← hp'_eq]; exact List.getElem_mem j'.2
        have hp0' := hp0 k (pivs[j'.1]'j'.2).2 hmem' hne
        have hp0K : eF ⟨pRow.getD k.1 ops.zero⟩ = 0 :=
          (congrArg (fun z : Fin q => eF ⟨z⟩) hp0').trans
            ((congrArg eF (show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl)).trans (map_zero eF))
        rw [hp0K, zero_mul]
    rw [hfirst, hrest, add_zero]
  have hf_surj : Function.Surjective fL := by
    have hr_g : Module.finrank K (LinearMap.range gP) = pivs.length := by
      rw [LinearMap.range_eq_top.2 hg_surj, finrank_top, Module.finrank_fin_fun]
    have hr_f : Module.finrank K (LinearMap.range fL) = L.length := by
      have h1 := LinearMap.finrank_range_add_finrank_ker gP
      have h2 := LinearMap.finrank_range_add_finrank_ker fL
      rw [Module.finrank_fin_fun] at h1 h2
      rw [hr_g] at h1
      rw [hker_eq] at h2
      omega
    have htop : LinearMap.range fL = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hr_f, Module.finrank_fin_fun])
    exact LinearMap.range_eq_top.1 htop
  have hLI : LinearIndependent K LV := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    obtain ⟨w, hw⟩ := hf_surj (Pi.single i₀ 1)
    have hsum0 : ∑ k : Fin d, (∑ i : Fin L.length, c i • LV i k) * w k = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hk
      rw [hk, zero_mul]
    simp_rw [smul_eq_mul, Finset.sum_mul, mul_assoc] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hsum1 : ∑ i : Fin L.length, c i * fL w i = 0 := by
      refine Eq.trans ?_ hsum0
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]; rfl
    rw [hw] at hsum1
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hsum1
    exact hsum1
  let K_perp : Submodule K (Fin d → K) :=
    { carrier := {v | ∀ w ∈ LinearMap.ker fL, ∑ k : Fin d, v k * w k = 0}
      add_mem' := fun hu hv w hw => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu w hw, hv w hw, add_zero]
      zero_mem' := fun w _ => by simp
      smul_mem' := fun c u hu w hw => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu w hw, mul_zero] }
  have hS_L_le : Submodule.span K (Set.range LV) ≤ K_perp := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩ w hw
    rw [LinearMap.mem_ker] at hw
    exact congrFun hw i
  have hvs_le : Submodule.span K (Set.range vsV) ≤ K_perp := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩ w hw
    rw [hker_eq, LinearMap.mem_ker] at hw
    let wF : Fin d → FFCarrier q ops := fun k => eF.symm (w k)
    have hg_zero : ∀ pr ∈ pivs, ∑ k : Fin d, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * wF k = 0 := by
      intro pr hpr
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hpr
      apply eF.injective; rw [map_zero, map_sum]
      have hm0 := congrFun hw ⟨m, hm⟩
      simp only [gP, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hm0
      rw [← hm0]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, eF.apply_symm_apply]
    have hvs_zero := (hpVs.2.2 wF).2 hg_zero (Array.ofFn (vs[j.1]'j.2))
      (List.mem_map.2 ⟨_, List.getElem_mem j.2, rfl⟩)
    have hvs_K := congrArg eF hvs_zero
    rw [map_zero, map_sum] at hvs_K
    rw [← hvs_K]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hget_ofFn, map_mul, eF.apply_symm_apply]
  let quotMap : K_perp →ₗ[K] (((Fin d → K) ⧸ LinearMap.ker fL) →ₗ[K] K) :=
    { toFun := fun v => Submodule.liftQ (LinearMap.ker fL)
        { toFun := fun w => ∑ k : Fin d, v.1 k * w k
          map_add' := fun u w => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by simp [mul_left_comm, Finset.mul_sum] }
        (fun w hw => v.2 w hw)
      map_add' := fun u v => LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker fL) x
        change (∑ k, (u.1 k + v.1 k) * x k) = (∑ k, u.1 k * x k) + (∑ k, v.1 k * x k)
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker fL) x
        change (∑ k, (c * u.1 k) * x k) = c * (∑ k, u.1 k * x k)
        simp [mul_assoc, Finset.mul_sum] }
  have hquot_inj : Function.Injective quotMap := (LinearMap.ker_eq_bot (f := quotMap)).1 (by
    rw [eq_bot_iff]; rintro ⟨v, hv⟩ h0
    rw [LinearMap.mem_ker] at h0
    ext k
    have hk0 : quotMap ⟨v, hv⟩ (Submodule.Quotient.mk (Pi.single k 1)) = 0 := by
      rw [h0]; rfl
    have hk1 : quotMap ⟨v, hv⟩ (Submodule.Quotient.mk (Pi.single k 1)) = v k := by
      simp [quotMap, Submodule.liftQ_apply, Pi.single_apply]
    exact hk1.symm.trans hk0)
  have hdim_perp : Module.finrank K K_perp ≤ L.length := by
    have hle := LinearMap.finrank_le_finrank_of_injective hquot_inj
    have hq_dim : Module.finrank K (((Fin d → K) ⧸ LinearMap.ker fL) →ₗ[K] K) = L.length := by
      rw [Subspace.dual_finrank_eq]
      have hqu := (LinearMap.quotKerEquivRange fL).finrank_eq
      rw [hqu, LinearMap.range_eq_top.2 hf_surj, finrank_top, Module.finrank_fin_fun]
    exact hle.trans hq_dim.le
  have hS_L_eq_perp : Submodule.span K (Set.range LV) = K_perp := by
    refine Submodule.eq_of_le_of_finrank_le hS_L_le ?_
    rw [finrank_span_eq_card hLI, Fintype.card_fin]
    exact hdim_perp
  have hrank : matRank ops d (L.map Array.ofFn) = L.length := by
    unfold matRank
    have hpiv_L := rrefState_foldl ops hOps d (L.map Array.ofFn)
    have hker_gp' : ∀ w : Fin d → K, w ∈ LinearMap.ker fL ↔
        ∀ pr ∈ (L.map Array.ofFn).foldl (insertRREF ops d) [],
          ∑ k : Fin d, eF ⟨pr.2.getD k.1 ops.zero⟩ * w k = 0 := fun w => by
      rw [LinearMap.mem_ker]
      let wF : Fin d → FFCarrier q ops := fun k => eF.symm (w k)
      have hiff := hpiv_L.2.2 wF
      constructor
      · intro hw pr hpr
        have hsum := hiff.1 (fun r hr => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          apply eF.injective; rw [map_zero, map_sum]
          have hi0 := congrFun hw ⟨i, hi⟩
          simp only [fL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi0
          rw [← hi0]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hget_ofFn, map_mul, eF.apply_symm_apply]) pr hpr
        have hsum' := congrArg eF hsum
        rw [map_zero, map_sum] at hsum'
        rw [← hsum']
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, eF.apply_symm_apply]
      · intro hw; ext ⟨i, hi⟩
        have hsum := hiff.2 (fun pr hpr => by
          apply eF.injective; rw [map_zero, map_sum]
          have hpr' := hw pr hpr
          rw [← hpr']
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, eF.apply_symm_apply])
          (Array.ofFn (L[i]'hi)) (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
        have hsum' := congrArg eF hsum
        rw [map_zero, map_sum] at hsum'
        simp only [fL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        rw [← hsum']
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hget_ofFn, map_mul, eF.apply_symm_apply]
    let pivs2 := (L.map Array.ofFn).foldl (insertRREF ops d) []
    let gP2 : (Fin d → K) →ₗ[K] (Fin pivs2.length → K) :=
      { toFun := fun w j => ∑ k : Fin d, eF ⟨(pivs2[j.1]'j.2).2.getD k.1 ops.zero⟩ * w k
        map_add' := fun u v => by ext j; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by ext j; simp [mul_left_comm, Finset.mul_sum] }
    have hker2 : LinearMap.ker fL = LinearMap.ker gP2 := by
      ext w; rw [hker_gp' w, LinearMap.mem_ker]
      constructor
      · intro hw; ext ⟨j, hj⟩; exact hw _ (List.getElem_mem hj)
      · intro hw pr hpr; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpr; exact congrFun hw ⟨j, hj⟩
    have hg2_le : Module.finrank K (LinearMap.range gP2) ≤ pivs2.length :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    have hlen_le : L.length ≤ pivs2.length := by
      have h1 := LinearMap.finrank_range_add_finrank_ker fL
      have h2 := LinearMap.finrank_range_add_finrank_ker gP2
      rw [LinearMap.range_eq_top.2 hf_surj, finrank_top, Module.finrank_fin_fun] at h1
      rw [← hker2] at h2
      omega
    have hpiv2_le : pivs2.length ≤ L.length := by
      simpa [pivs2] using insertRREF_foldl_length_le ops (L.map Array.ofFn) []
    exact le_antisymm hpiv2_le hlen_le
  have hS_le_vs : Submodule.span K (Set.range LV) ≤ Submodule.span K (Set.range vsV) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj, hij⟩ := List.getElem_of_mem (hsub _ (List.getElem_mem i.2))
    refine Submodule.subset_span ⟨⟨j, hj⟩, ?_⟩
    ext k; simp [vsV, LV, hij]
  exact ⟨hLI, le_antisymm hS_le_vs (hS_L_eq_perp ▸ hvs_le), hrank⟩

private theorem rrefState_perm_rows {q d : ℕ} (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    {r₁ r₂ : List (Array (Fin q))} {pivs : List (Fin d × Array (Fin q))}
    (hperm : ∀ r, r ∈ r₁ ↔ r ∈ r₂) (h : RREFState ops hOps d r₁ pivs) :
    RREFState ops hOps d r₂ pivs :=
  ⟨h.1, h.2.1, fun w =>
    ⟨fun hw => (h.2.2 w).1 (fun r hr => hw r ((hperm r).1 hr)),
     fun hw r hr => (h.2.2 w).2 hw r ((hperm r).2 hr)⟩⟩

theorem ffBasisExtract_spec {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (vs : List (Fin d → Fin q)) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p fDeg
    let L := ffBasisExtract ops vs
    LinearIndependent K (fun i : Fin L.length => fun k : Fin d => eF ⟨(L[i.1]'i.2) k⟩) ∧
    Submodule.span K (Set.range (fun i : Fin L.length => fun k : Fin d => eF ⟨(L[i.1]'i.2) k⟩)) =
      Submodule.span K (Set.range (fun i : Fin vs.length => fun k : Fin d => eF ⟨(vs[i.1]'i.2) k⟩)) ∧
    matRank ops d (L.map Array.ofFn) = L.length ∧
    (∀ u ∈ L, u ∈ vs) ∧
    L.length ≤ d := by
  classical
  letI : Field (FFCarrier q ops) := ops.toField hOps
  let step : (List (Fin d × Array (Fin q)) × List (Fin d → Fin q)) → (Fin d → Fin q) →
      (List (Fin d × Array (Fin q)) × List (Fin d → Fin q)) := fun acc v =>
    let arr : Array (Fin q) := Array.ofFn v
    let nextPivs := insertRREF ops d acc.1 arr
    if nextPivs.length == acc.1.length + 1 then (nextPivs, acc.2 ++ [v]) else acc
  have hfold_inv : ∀ (l pref : List (Fin d → Fin q))
      (acc : List (Fin d × Array (Fin q)) × List (Fin d → Fin q)),
      acc.1 = (acc.2.map Array.ofFn).foldl (insertRREF ops d) [] →
      (∀ u ∈ acc.2, u ∈ pref) →
      acc.1.length = acc.2.length →
      (∀ w : Fin d → FFCarrier q ops,
        (∀ pr ∈ acc.1, ∑ k : Fin d, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0) →
        ∀ u ∈ pref, ∑ k : Fin d, (⟨u k⟩ : FFCarrier q ops) * w k = 0) →
      let res := l.foldl step acc
      res.1 = (res.2.map Array.ofFn).foldl (insertRREF ops d) [] ∧
      (∀ u ∈ res.2, u ∈ pref ++ l) ∧
      res.1.length = res.2.length ∧
      (∀ w : Fin d → FFCarrier q ops,
        (∀ pr ∈ res.1, ∑ k : Fin d, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0) →
        ∀ u ∈ pref ++ l, ∑ k : Fin d, (⟨u k⟩ : FFCarrier q ops) * w k = 0) := by
    intro l; induction l with
    | nil =>
      intro pref acc h1 hsub hlen horth
      simp only [List.foldl_nil, List.append_nil]
      exact ⟨h1, hsub, hlen, horth⟩
    | cons v t ih =>
      intro pref acc h1 hsub hlen horth
      rw [List.foldl_cons]
      have hfold_app : ((acc.2 ++ [v]).map Array.ofFn).foldl (insertRREF ops d) [] =
          insertRREF ops d acc.1 (Array.ofFn v) := by
        rw [List.map_append, List.foldl_append, ← h1]; rfl
      have hst_app := rrefState_foldl ops hOps d ((acc.2 ++ [v]).map Array.ofFn)
      rw [hfold_app] at hst_app
      have hst_acc := rrefState_foldl ops hOps d (acc.2.map Array.ofFn)
      rw [← h1] at hst_acc
      have hstep_res : (step acc v).1 = ((step acc v).2.map Array.ofFn).foldl (insertRREF ops d) [] ∧
          (∀ u ∈ (step acc v).2, u ∈ pref ++ [v]) ∧
          (step acc v).1.length = (step acc v).2.length ∧
          (∀ w : Fin d → FFCarrier q ops,
            (∀ pr ∈ (step acc v).1, ∑ k : Fin d, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0) →
            ∀ u ∈ pref ++ [v], ∑ k : Fin d, (⟨u k⟩ : FFCarrier q ops) * w k = 0) := by
        dsimp only [step]
        split_ifs with hlen_eq
        · refine ⟨hfold_app.symm, fun u hu => ?_, ?_, fun w hw u hu => ?_⟩
          · rcases List.mem_append.1 hu with hu | hu
            · exact List.mem_append_left _ (hsub u hu)
            · exact List.mem_append_right _ hu
          · rw [beq_iff_eq.1 hlen_eq, hlen, List.length_append]; rfl
          · have hw_rows := (hst_app.2.2 w).2 hw
            have hget : ∀ (x : Fin d → Fin q),
                (∑ k : Fin d, (⟨(Array.ofFn x).getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) =
                ∑ k : Fin d, (⟨x k⟩ : FFCarrier q ops) * w k := fun x =>
              Finset.sum_congr rfl fun k _ => by rw [PhaseC_HA.getD_ofFn x k ops.zero]
            have hw_acc1 : ∀ pr ∈ acc.1,
                ∑ k : Fin d, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0 :=
              (hst_acc.2.2 w).1 fun r hr => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
                exact hw_rows _ (List.mem_map.2 ⟨y, List.mem_append_left _ hy, rfl⟩)
            rcases List.mem_append.1 hu with hu | hu
            · exact horth w hw_acc1 u hu
            · rw [List.mem_singleton] at hu; rw [hu]
              rw [← hget]
              exact hw_rows _ (List.mem_map.2 ⟨v, List.mem_append_right _ (List.mem_singleton_self v), rfl⟩)
        · have hins_eq : insertRREF ops d acc.1 (Array.ofFn v) = acc.1 := by
            rcases insertRREF_length_cases ops acc.1 (Array.ofFn v) with h | h
            · exact absurd (beq_iff_eq.2 h) hlen_eq
            · exact h
          rw [hins_eq] at hst_app
          refine ⟨h1, fun u hu => List.mem_append_left _ (hsub u hu), hlen, fun w hw u hu => ?_⟩
          rcases List.mem_append.1 hu with hu | hu
          · exact horth w hw u hu
          · rw [List.mem_singleton] at hu; rw [hu]
            have hw_rows := (hst_app.2.2 w).2 hw
            have hv_row := hw_rows _ (List.mem_map.2 ⟨v, List.mem_append_right _ (List.mem_singleton_self v), rfl⟩)
            refine Eq.trans ?_ hv_row
            refine Finset.sum_congr rfl fun k _ => by rw [PhaseC_HA.getD_ofFn v k ops.zero]
      have hrec := ih (pref ++ [v]) (step acc v) hstep_res.1 hstep_res.2.1 hstep_res.2.2.1 hstep_res.2.2.2
      simpa [List.append_assoc] using hrec
  have hres := hfold_inv vs [] ([], []) rfl (fun _ h => absurd h List.not_mem_nil) rfl
    (fun _ _ _ h => absurd h List.not_mem_nil)
  simp only [List.nil_append] at hres
  set res := vs.foldl step ([], [])
  have hpL : RREFState ops hOps d (res.2.map Array.ofFn) res.1 := by
    have h := rrefState_foldl ops hOps d (res.2.map Array.ofFn); rwa [← hres.1] at h
  have hpVs : RREFState ops hOps d (vs.map Array.ofFn) res.1 := by
    refine ⟨hpL.1, hpL.2.1, fun w => ⟨fun hw pr hpr => ?_, fun hw r hr => ?_⟩⟩
    · exact (hpL.2.2 w).1 (fun r hr => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
        exact hw _ (List.mem_map.2 ⟨u, hres.2.1 u hu, rfl⟩)) pr hpr
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
      have hu0 := hres.2.2.2 w hw u hu
      refine Eq.trans ?_ hu0
      refine Finset.sum_congr rfl fun k _ => by rw [PhaseC_HA.getD_ofFn u k ops.zero]
  have hL_eq : ffBasisExtract ops vs = res.2 := rfl
  rw [hL_eq]
  obtain ⟨hLI, hspan, hrank⟩ := rref_span_and_indep hOps eF hpVs hpL hres.2.1 hres.2.2.1
  have hle_d : res.2.length ≤ d := by
    rw [← hres.2.2.1]
    calc res.1.length
        = (res.1.map Prod.fst).length := (List.length_map _).symm
      _ = (res.1.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hpL.1).symm
      _ ≤ Fintype.card (Fin d) := Finset.card_le_univ _
      _ = d := Fintype.card_fin d
  exact ⟨hLI, hspan, hrank, hres.2.1, hle_d⟩

/-! ## 2. Verifier Soundness (`verifySympBasisB`, `verifyUnitaryBasisB`, `verifyOrthWittB`) -/

private theorem basis_of_list_rank_eq {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (E : List (Fin d → Fin q)) (hlen : E.length = d)
    (hrank : matRank ops d (E.map Array.ofFn) = d) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p fDeg
    LinearIndependent K (fun i : Fin d => fun k : Fin d => eF ⟨(E.getD i.1 (fun _ => ops.zero)) k⟩) := by
  classical
  letI : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let eVec : Fin d → (Fin d → K) := fun i k => eF ⟨(E.getD i.1 (fun _ => ops.zero)) k⟩
  have hget_ofFn : ∀ (u : Fin d → Fin q) (k : Fin d), (Array.ofFn u).getD k.1 ops.zero = u k :=
    fun u k => PhaseC_HA.getD_ofFn u k ops.zero
  let fE : (Fin d → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun w i => ∑ k : Fin d, eVec i k * w k
      map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by ext i; simp [mul_left_comm, Finset.mul_sum] }
  have hker_bot : LinearMap.ker fE = ⊥ := by
    rw [eq_bot_iff]; intro w hw
    rw [LinearMap.mem_ker] at hw
    let wF : Fin d → FFCarrier q ops := fun k => eF.symm (w k)
    have h0 := (matRank_full_iff ops hOps (E.map Array.ofFn)).1 hrank wF (fun r hr => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      apply eF.injective; rw [map_zero, map_sum]
      have hi0 := congrFun hw ⟨i, hlen ▸ hi⟩
      refine Eq.trans ?_ hi0
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hget_ofFn, map_mul, eF.apply_symm_apply]
      have hget : E.getD i (fun _ => ops.zero) = E[i]'hi :=
        List.getD_eq_getElem _ _ hi
      change _ = eF ⟨(E.getD i (fun _ => ops.zero)) k⟩ * w k
      rw [hget])
    ext k
    have hk0 := congrFun h0 k
    have hk' := congrArg eF hk0
    rw [eF.apply_symm_apply, show (0 : Fin d → FFCarrier q ops) k = 0 from rfl, map_zero] at hk'
    exact hk'
  have hf_inj : Function.Injective fE := (LinearMap.ker_eq_bot (f := fE)).1 hker_bot
  have hf_surj : Function.Surjective fE := LinearMap.injective_iff_surjective.1 hf_inj
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  obtain ⟨w, hw⟩ := hf_surj (Pi.single i₀ 1)
  have hsum0 : ∑ k : Fin d, (∑ i : Fin d, c i • eVec i k) * w k = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hk
    rw [hk, zero_mul]
  simp_rw [smul_eq_mul, Finset.sum_mul, mul_assoc] at hsum0
  rw [Finset.sum_comm] at hsum0
  have hsum1 : ∑ i : Fin d, c i * fE w i = 0 := by
    refine Eq.trans ?_ hsum0
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; rfl
  rw [hw] at hsum1
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hsum1
  exact hsum1

theorem verifySympBasisB_sound {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (aMat : Fin d → Fin d → Fin q) (E : List (Fin d → Fin q))
    (hv : verifySympBasisB ops d aMat E = true) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p fDeg
    let eVec : Fin d → (Fin d → K) := fun i k => eF ⟨(E.getD i.1 (fun _ => ops.zero)) k⟩
    E.length = d ∧
    LinearIndependent K eVec ∧
    ∀ i j : Fin d, altFormOfMat (fun x => eF ⟨x⟩) aMat (eVec i) (eVec j) =
      if i.1 % 2 = 0 ∧ j.1 = i.1 + 1 then (1 : K)
      else if j.1 % 2 = 0 ∧ i.1 = j.1 + 1 then (-1 : K) else 0 := by
  letI : Field (FFCarrier q ops) := ops.toField hOps
  unfold verifySympBasisB at hv
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies] at hv
  rcases hv with ⟨⟨hlen, hrank⟩, hgram⟩
  refine ⟨hlen, basis_of_list_rank_eq hOps eF E hlen hrank, fun i j => ?_⟩
  have hev := evalAltMat_eq ops eF.toRingHom (map_zero eF)
    (fun a b => map_add eF ⟨a⟩ ⟨b⟩) (fun a b => map_mul eF ⟨a⟩ ⟨b⟩)
    aMat (E.getD i.1 (fun _ => ops.zero)) (E.getD j.1 (fun _ => ops.zero))
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hev
  rw [← hev, hgram i j]
  unfold ffStdSympMat
  have h1_iff : (i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ↔ (i.1 % 2 == 0 && j.1 == i.1 + 1) = true := by
    simp [Bool.and_eq_true]
  have h2_iff : (j.1 % 2 = 0 ∧ i.1 = j.1 + 1) ↔ (j.1 % 2 == 0 && i.1 == j.1 + 1) = true := by
    simp [Bool.and_eq_true]
  simp only [h1_iff, h2_iff]
  split_ifs
  · exact (congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)
  · rw [show (⟨ops.neg ops.one⟩ : FFCarrier q ops) = -1 from
      (checkFieldOps_neg_eq hOps ops.one).trans (congrArg Neg.neg rfl), map_neg, map_one]
  · exact (congrArg eF (show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl)).trans (map_zero eF)

theorem verifyUnitaryBasisB_sound {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true) (frob : Fin q → Fin q)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (σ : GaloisField p fDeg ≃+* GaloisField p fDeg) (hσρ : ∀ x, σ (eF ⟨x⟩) = eF ⟨frob x⟩)
    (hMat : Fin d → Fin d → Fin q) (E : List (Fin d → Fin q))
    (hv : verifyUnitaryBasisB ops frob d hMat E = true) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p fDeg
    let eVec : Fin d → (Fin d → K) := fun i k => eF ⟨(E.getD i.1 (fun _ => ops.zero)) k⟩
    E.length = d ∧
    LinearIndependent K eVec ∧
    ∀ i j : Fin d, hermFormOfMat σ (fun x => eF ⟨x⟩) hMat (eVec i) (eVec j) =
      if i = j then (1 : K) else 0 := by
  letI : Field (FFCarrier q ops) := ops.toField hOps
  unfold verifyUnitaryBasisB at hv
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies] at hv
  rcases hv with ⟨⟨hlen, hrank⟩, hgram⟩
  refine ⟨hlen, basis_of_list_rank_eq hOps eF E hlen hrank, fun i j => ?_⟩
  have hev := evalHermBilinMat_eq ops hOps frob eF σ hσρ hMat
    (E.getD i.1 (fun _ => ops.zero)) (E.getD j.1 (fun _ => ops.zero))
  rw [← hev, hgram i j]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    exact (congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)
  · have hne : (i == j) = false := beq_false_of_ne hij
    simp only [hij, hne, Bool.false_eq_true, ↓reduceIte]
    exact (congrArg eF (show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl)).trans (map_zero eF)

theorem verifyOrthWittB_sound {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (qMat : Fin d → Fin d → Fin q) (hyp aniso : List (Fin d → Fin q))
    (hv : verifyOrthWittB ops p d qMat hyp aniso = true) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p fDeg
    let Q := quadFormOfMat (fun x => eF ⟨x⟩) qMat
    let all := hyp ++ aniso
    let aVec : Fin d → (Fin d → K) := fun i k => eF ⟨(all.getD i.1 (fun _ => ops.zero)) k⟩
    let hVec : Fin hyp.length → (Fin d → K) := fun i k => eF ⟨(hyp.getD i.1 (fun _ => ops.zero)) k⟩
    let anVec : Fin aniso.length → (Fin d → K) :=
      fun i k => eF ⟨(aniso.getD i.1 (fun _ => ops.zero)) k⟩
    hyp.length % 2 = 0 ∧ aniso.length ≤ 2 ∧ all.length = d ∧
    LinearIndependent K aVec ∧
    (∀ k : ℕ, (hk : 2 * k + 1 < hyp.length) →
      Q (hVec ⟨2 * k, by omega⟩) = 0 ∧ Q (hVec ⟨2 * k + 1, hk⟩) = 0 ∧
      QuadraticMap.polarBilin Q (hVec ⟨2 * k, by omega⟩) (hVec ⟨2 * k + 1, hk⟩) = 1) ∧
    (∀ i j : Fin hyp.length, QuadraticMap.polarBilin Q (hVec i) (hVec j) =
      if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0) ∧
    (∀ i : Fin hyp.length, ∀ j : Fin aniso.length,
      QuadraticMap.polarBilin Q (hVec i) (anVec j) = 0) ∧
    (match aniso with
     | [] => True
     | [v₀] => p ≠ 2 ∧ Q (fun k => eF ⟨v₀ k⟩) ≠ 0
     | [v₀, v₁] =>
       if p = 2 then
         Q (fun k => eF ⟨v₀ k⟩) = 1 ∧
         QuadraticMap.polarBilin Q (fun k => eF ⟨v₀ k⟩) (fun k => eF ⟨v₁ k⟩) = 1 ∧
         Q (fun k => eF ⟨v₁ k⟩) ≠ 0 ∧
         ∀ c : K, Q (fun k => eF ⟨v₀ k⟩ + c * eF ⟨v₁ k⟩) ≠ 0
       else
         let q0 := Q (fun k => eF ⟨v₀ k⟩)
         let q1 := Q (fun k => eF ⟨v₁ k⟩)
         q0 ≠ 0 ∧ q1 ≠ 0 ∧
         QuadraticMap.polarBilin Q (fun k => eF ⟨v₀ k⟩) (fun k => eF ⟨v₁ k⟩) = 0 ∧
         ∀ y : K, y * y * q0 ≠ -q1
     | _ :: _ :: _ :: _ => False) := by
  classical
  letI : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  unfold verifyOrthWittB at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨heven, han_le⟩, hlen⟩, hrank⟩, hhyp_pairs⟩, hhyp_gram⟩, hhyp_an⟩, haniso⟩
  refine ⟨heven, han_le, hlen, basis_of_list_rank_eq hOps eF (hyp ++ aniso) hlen hrank, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [List.all_eq_true] at hhyp_pairs
    have hmem := hhyp_pairs k (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hmem
    rcases hmem with ⟨⟨h1, h2⟩, h3⟩
    have he1 := evalQuadMat_eq hOps eF qMat (hyp.getD (2 * k) (fun _ => ops.zero))
    have he2 := evalQuadMat_eq hOps eF qMat (hyp.getD (2 * k + 1) (fun _ => ops.zero))
    have he3 := evalPolarQuadMat_eq ops hOps eF qMat
      (hyp.getD (2 * k) (fun _ => ops.zero)) (hyp.getD (2 * k + 1) (fun _ => ops.zero))
    refine ⟨?_, ?_, ?_⟩
    · rw [← he1, h1]; exact map_zero eF
    · rw [← he2, h2]; exact map_zero eF
    · rw [← he3, h3]; exact (congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)
  · intro i j
    rw [List.all_eq_true] at hhyp_gram
    have hij := List.all_eq_true.1 (hhyp_gram i (List.mem_finRange i)) j (List.mem_finRange j)
    have hev := evalPolarQuadMat_eq ops hOps eF qMat
      (hyp.getD i.1 (fun _ => ops.zero)) (hyp.getD j.1 (fun _ => ops.zero))
    rw [← hev]
    split_ifs at hij with hcond
    · have hcond' : i.1 / 2 = j.1 / 2 ∧ i ≠ j := by
        simpa [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using hcond
      rw [if_pos hcond', beq_iff_eq.1 hij]
      exact (congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)
    · have hcond' : ¬ (i.1 / 2 = j.1 / 2 ∧ i ≠ j) := by
        simpa [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using hcond
      rw [if_neg hcond', beq_iff_eq.1 hij]
      exact (congrArg eF (show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl)).trans (map_zero eF)
  · intro i j
    rw [List.all_eq_true] at hhyp_an
    have hij := List.all_eq_true.1 (hhyp_an _ (List.getElem_mem i.2)) _ (List.getElem_mem j.2)
    have hev := evalPolarQuadMat_eq ops hOps eF qMat
      (hyp.getD i.1 (fun _ => ops.zero)) (aniso.getD j.1 (fun _ => ops.zero))
    rw [← hev, List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2, beq_iff_eq.1 hij]
    exact map_zero eF
  · cases aniso with
    | nil => trivial
    | cons v₀ t =>
      cases t with
      | nil =>
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at haniso
        refine ⟨haniso.1, fun h0 => haniso.2 (congrArg FFCarrier.val (eF.injective (a₁ := ⟨evalQuadMat ops d qMat v₀⟩) (a₂ := 0) ?_))⟩
        rw [evalQuadMat_eq hOps eF qMat v₀, h0]; exact (map_zero eF).symm
      | cons v₁ t2 =>
        cases t2 with
        | nil =>
          by_cases hp2 : p = 2
          · dsimp only at haniso
            rw [if_pos hp2] at haniso
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
              ne_eq, List.all_eq_true, List.mem_finRange, true_implies] at haniso
            rcases haniso with ⟨⟨⟨hq0, hpol⟩, hq1⟩, hnsing⟩
            dsimp only
            rw [if_pos hp2]
            refine ⟨?_, ?_, ?_, fun c hc => ?_⟩
            · rw [← evalQuadMat_eq hOps eF qMat v₀, hq0]
              exact (congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)
            · rw [← evalPolarQuadMat_eq ops hOps eF qMat v₀ v₁, hpol]
              exact (congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)
            · intro h0; apply hq1
              exact congrArg FFCarrier.val (eF.injective (a₁ := ⟨evalQuadMat ops d qMat v₁⟩) (a₂ := 0) (by
                rw [evalQuadMat_eq hOps eF qMat v₁, h0]; exact (map_zero eF).symm))
            · let cF : Fin q := (eF.symm c).val
              apply hnsing cF
              exact congrArg FFCarrier.val (eF.injective (a₁ := ⟨evalQuadMat ops d qMat (ffVecAdd ops v₀ (ffVecSmul ops cF v₁))⟩) (a₂ := 0) (by
                rw [evalQuadMat_eq hOps eF qMat]
                have hv' : (fun k => eF ⟨ffVecAdd ops v₀ (ffVecSmul ops cF v₁) k⟩) =
                    fun k => eF ⟨v₀ k⟩ + c * eF ⟨v₁ k⟩ := by
                  ext k; rw [ffVecAdd_eq hOps eF, ffVecSmul_eq hOps eF, eF.apply_symm_apply]
                rw [hv', hc]; exact (map_zero eF).symm))
          · dsimp only at haniso
            rw [if_neg hp2] at haniso
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq,
              beq_iff_eq, Bool.not_eq_true', List.any_eq_false, List.mem_finRange, true_implies] at haniso
            rcases haniso with ⟨⟨⟨hq0, hq1⟩, hpol⟩, hnosq⟩
            dsimp only
            rw [if_neg hp2]
            refine ⟨fun h0 => hq0 (congrArg FFCarrier.val (eF.injective (a₁ := ⟨evalQuadMat ops d qMat v₀⟩) (a₂ := 0) (by
              rw [evalQuadMat_eq hOps eF qMat v₀, h0]; exact (map_zero eF).symm))),
              fun h0 => hq1 (congrArg FFCarrier.val (eF.injective (a₁ := ⟨evalQuadMat ops d qMat v₁⟩) (a₂ := 0) (by
                rw [evalQuadMat_eq hOps eF qMat v₁, h0]; exact (map_zero eF).symm))),
              ?_, fun y hy => ?_⟩
            · rw [← evalPolarQuadMat_eq ops hOps eF qMat v₀ v₁, hpol]; exact map_zero eF
            · let yF : Fin q := (eF.symm y).val
              apply hnosq yF
              exact congrArg FFCarrier.val (eF.injective
                (a₁ := ⟨ops.mul (ops.mul yF yF) (evalQuadMat ops d qMat v₀)⟩)
                (a₂ := ⟨ops.neg (evalQuadMat ops d qMat v₁)⟩) (by
                rw [show (⟨ops.mul (ops.mul yF yF) (evalQuadMat ops d qMat v₀)⟩ : FFCarrier q ops) =
                    ⟨yF⟩ * ⟨yF⟩ * ⟨evalQuadMat ops d qMat v₀⟩ from rfl, map_mul, map_mul,
                  eF.apply_symm_apply, evalQuadMat_eq hOps eF qMat v₀, hy,
                  checkFieldOps_neg_eq hOps, map_neg, evalQuadMat_eq hOps eF qMat v₁]))
        | cons _ _ => simp at han_le

/-! ## 3. Shared linear-algebra helpers for basis builder completeness -/

theorem stdVec_linearIndependent_and_span_top {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p fDeg
    let init := (List.finRange d).map (ffStdVec ops d)
    let initV : Fin init.length → (Fin d → K) := fun i k => eF ⟨(init[i.1]'i.2) k⟩
    init.length = d ∧ LinearIndependent K initV ∧ Submodule.span K (Set.range initV) = ⊤ := by
  classical
  letI : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let init := (List.finRange d).map (ffStdVec ops d)
  let initV : Fin init.length → (Fin d → K) := fun i k => eF ⟨(init[i.1]'i.2) k⟩
  have hlen : init.length = d := by simp [init]
  have hsingle : ∀ i : Fin init.length, initV i = Pi.single (Fin.cast hlen i) 1 := fun i => by
    ext k
    simp only [initV, init, List.getElem_map, List.getElem_finRange, ffStdVec, Pi.single_apply,
      beq_iff_eq, Fin.ext_iff, Fin.val_cast]
    split_ifs
    · exact (congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)
    · exact (congrArg eF (show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl)).trans (map_zero eF)
  have hLI : LinearIndependent K initV := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hk := congrFun hc (Fin.cast hlen i)
    rw [Finset.sum_apply] at hk
    have hsum : ∑ j : Fin init.length, (c j • initV j) (Fin.cast hlen i) = c i := by
      rw [Finset.sum_eq_single i]
      · simp [hsingle i]
      · intro j _ hji
        have hne : Fin.cast hlen i ≠ Fin.cast hlen j := fun h => hji (Fin.cast_injective _ h.symm)
        simp [hsingle j, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hsum.symm.trans hk
  have htop : Submodule.span K (Set.range initV) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = ∑ i : Fin init.length, v (Fin.cast hlen i) • initV i := by
      ext k
      rw [Finset.sum_apply]
      have hk_eq : (∑ i : Fin init.length, (v (Fin.cast hlen i) • initV i) k) =
          ∑ i : Fin init.length, if i = Fin.cast hlen.symm k then v k else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, hsingle i, Pi.single_apply]
        by_cases hik : i = Fin.cast hlen.symm k
        · subst hik; simp
        · have hne : k ≠ Fin.cast hlen i := fun h =>
            hik (Fin.ext (by simpa using congrArg Fin.val h.symm))
          simp [hik, hne]
      rw [hk_eq]
      symm
      exact Finset.sum_ite_eq' Finset.univ (Fin.cast hlen.symm k) (fun _ => v k) |>.trans (if_pos (Finset.mem_univ _))
    rw [hv]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨hlen, hLI, htop⟩

/-! ## 4. Canonical basis builder completeness -/

theorem buildSympBasis?_complete {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hkind : D.kind = .sp) :
    ∃ E : List (Fin D.d → Fin D.q), buildSympBasis? D.ops D.d D.formMat = some E := by
  classical
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
  have hspec := G.hKindSpec
  rw [hkind] at hspec
  dsimp only at hspec
  rcases hspec with ⟨_, hEven, _, hBalt, hBnd, _, _⟩
  let B := altFormOfMat ρ D.formMat
  change ∀ v, B v v = 0 at hBalt
  have hevalB : ∀ u v : Fin D.d → Fin D.q,
      ρ (evalAltMat D.ops D.formMat u v) = B (fun k => ρ (u k)) (fun k => ρ (v k)) := fun u v =>
    evalAltMat_eq D.ops G.eF.toRingHom (map_zero G.eF)
      (fun a b => map_add G.eF ⟨a⟩ ⟨b⟩) (fun a b => map_mul G.eF ⟨a⟩ ⟨b⟩) D.formMat u v
  have hloop : ∀ (fuel : ℕ) (rem : List (Fin D.d → Fin D.q)),
      rem.length = 2 * fuel →
      LinearIndependent K (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)) →
      (let W := Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))
       ∀ u ∈ W, (∀ v ∈ W, B u v = 0) → u = 0) →
      let E := buildSympBasisLoop D.ops D.formMat fuel rem
      let W := Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))
      E.length = 2 * fuel ∧
      (∀ i : Fin E.length, (fun k => ρ ((E[i.1]'i.2) k)) ∈ W) ∧
      LinearIndependent K (fun i : Fin E.length => fun k : Fin D.d => ρ ((E[i.1]'i.2) k)) ∧
      (∀ i j : Fin E.length, B (fun k => ρ ((E[i.1]'i.2) k)) (fun k => ρ ((E[j.1]'j.2) k)) =
        if i.1 % 2 = 0 ∧ j.1 = i.1 + 1 then 1
        else if j.1 % 2 = 0 ∧ i.1 = j.1 + 1 then -1 else 0) := by
    intro fuel; induction fuel with
    | zero =>
      intro rem hlen _ _
      have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      dsimp only [buildSympBasisLoop]
      simp only [List.length_nil]
      refine ⟨trivial, fun i => Fin.elim0 i, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
    | succ fuel ih =>
      intro rem hlen hLI hW_nd
      cases rem with
      | nil => simp at hlen
      | cons e rest =>
        let eK : Fin D.d → K := fun k => ρ (e k)
        let W := Submodule.span K (Set.range (fun i : Fin (e :: rest).length =>
          fun k : Fin D.d => ρ (((e :: rest)[i.1]'i.2) k)))
        have heK_mem : eK ∈ W := Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩
        have heK_nz : eK ≠ 0 := fun h0 => by
          let c0 : Fin (e :: rest).length → K := Pi.single (⟨0, by simp⟩ : Fin (e :: rest).length) 1
          have hLI' := (Fintype.linearIndependent_iff.1 hLI) c0 (by
            ext k; rw [Finset.sum_apply]
            have hsum_e : (∑ i : Fin (e :: rest).length,
                (c0 i • fun k => ρ (((e :: rest)[i.1]'i.2) k)) k) =
                eK k := by
              rw [Finset.sum_eq_single ⟨0, by simp⟩]
              · simp [c0, eK]
              · intro j _ hj; simp only [c0]; rw [Pi.single_eq_of_ne hj, zero_smul, Pi.zero_apply]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_e, h0]) ⟨0, by simp⟩
          simp [c0] at hLI'
        have hex_f : ∃ fRaw ∈ rest, B eK (fun k => ρ (fRaw k)) ≠ 0 := by
          by_contra hnone; push Not at hnone
          have hW_orth : ∀ v ∈ W, B eK v = 0 := fun v hv => by
            refine Submodule.span_induction (p := fun x _ => B eK x = 0) ?_ (map_zero _)
              (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
              (fun c x _ hx => by rw [map_smul, smul_eq_mul, hx, mul_zero]) hv
            rintro _ ⟨⟨idx, hidx⟩, rfl⟩
            cases idx with
            | zero => exact hBalt eK
            | succ m => exact hnone _ (List.getElem_mem (by simpa using hidx))
          exact heK_nz (hW_nd eK heK_mem hW_orth)
        obtain ⟨fRaw, hfRaw_mem, hfRaw_ne⟩ := hex_f
        have hfind : ∃ fRaw' ∈ rest,
            rest.find? (fun f => evalAltMat D.ops D.formMat e f != D.ops.zero) = some fRaw' := by
          have hok : (evalAltMat D.ops D.formMat e fRaw != D.ops.zero) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro h0; apply hfRaw_ne; rw [← hevalB, h0]; exact map_zero G.eF
          rcases hres : rest.find? (fun f => evalAltMat D.ops D.formMat e f != D.ops.zero) with _ | fRaw'
          · exfalso; exact List.find?_eq_none.1 hres fRaw hfRaw_mem hok
          · exact ⟨fRaw', List.mem_of_find?_eq_some hres, rfl⟩
        rcases hfind with ⟨fRaw', hfRaw'_mem, hfind_eq⟩
        have hpred := List.find?_some (p := fun f => evalAltMat D.ops D.formMat e f != D.ops.zero) hfind_eq
        have hbef_ne : evalAltMat D.ops D.formMat e fRaw' ≠ D.ops.zero := by
          simpa [bne_iff_ne] using hpred
        let bef := evalAltMat D.ops D.formMat e fRaw'
        have hbefK_ne : ρ bef ≠ 0 := fun h0 =>
          hbef_ne (congrArg FFCarrier.val (G.eF.injective (h0.trans (map_zero G.eF).symm)))
        have hinv_bef : ρ (D.ops.inv bef) = (ρ bef)⁻¹ := by
          have h1 := congrArg (fun z : Fin D.q => ρ z) (checkFieldOps_inv_ne G.hOps hbef_ne)
          have hmul : ρ (D.ops.mul bef (D.ops.inv bef)) = ρ bef * ρ (D.ops.inv bef) := by
            change G.eF (⟨bef⟩ * ⟨D.ops.inv bef⟩) = _; exact map_mul G.eF _ _
          have h1' : ρ bef * ρ (D.ops.inv bef) = 1 :=
            hmul.symm.trans (h1.trans ((congrArg G.eF (show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl)).trans (map_one G.eF)))
          exact eq_inv_of_mul_eq_one_right h1'
        let f := ffVecSmul D.ops (D.ops.inv bef) fRaw'
        let fK : Fin D.d → K := fun k => ρ (f k)
        have hfK_eq : fK = (ρ bef)⁻¹ • (fun k => ρ (fRaw' k)) := by
          have hinv_bef' : G.eF ⟨D.ops.inv bef⟩ = (G.eF ⟨bef⟩)⁻¹ := hinv_bef
          ext k; simp only [fK, f, ρ, Pi.smul_apply, smul_eq_mul]
          rw [ffVecSmul_eq G.hOps G.eF, hinv_bef']
        have hfK_mem : fK ∈ W := by
          rw [hfK_eq]; apply W.smul_mem
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfRaw'_mem
          exact Submodule.subset_span ⟨⟨j + 1, by simpa using Nat.succ_lt_succ hj⟩, rfl⟩
        have hBef : B eK fK = 1 := by
          rw [hfK_eq, map_smul, smul_eq_mul, ← hevalB e fRaw', mul_comm, mul_inv_cancel₀ hbefK_ne]
        have hBfe : B fK eK = -1 := by
          have hskew : B eK fK + B fK eK = 0 := by
            have h0 := hBalt (eK + fK)
            simp only [map_add, LinearMap.add_apply, hBalt eK, hBalt fK, zero_add, add_zero] at h0
            rw [add_comm] at h0; exact h0
          rw [hBef] at hskew
          exact (eq_neg_of_add_eq_zero_right hskew)
        let proj := rest.map fun u =>
          let c1 := evalAltMat D.ops D.formMat u f
          let c2 := evalAltMat D.ops D.formMat u e
          ffVecAdd D.ops (ffVecSub D.ops u (ffVecSmul D.ops c1 e)) (ffVecSmul D.ops c2 f)
        let projV : Fin proj.length → (Fin D.d → K) := fun i k => ρ ((proj[i.1]'i.2) k)
        have hproj_mem_W : ∀ i : Fin proj.length, projV i ∈ W := fun i => by
          have hj : i.1 < rest.length := by simpa [proj] using i.2
          have huW : (fun k => ρ ((rest[i.1]'hj) k)) ∈ W :=
            Submodule.subset_span ⟨⟨i.1 + 1, by simpa using Nat.succ_lt_succ hj⟩, rfl⟩
          have heq_vec : projV i = (fun k => ρ ((rest[i.1]'hj) k)) -
              B (fun k => ρ ((rest[i.1]'hj) k)) fK • eK +
              B (fun k => ρ ((rest[i.1]'hj) k)) eK • fK := by
            ext k; simp only [projV, proj, List.getElem_map]
            change G.eF ⟨ffVecAdd _ _ _ k⟩ = _
            rw [ffVecAdd_eq G.hOps G.eF, ffVecSub_eq G.hOps G.eF,
              ffVecSmul_eq G.hOps G.eF, ffVecSmul_eq G.hOps G.eF]
            change ρ _ - ρ (evalAltMat _ _ _ f) * ρ (e k) + ρ (evalAltMat _ _ _ e) * ρ (f k) = _
            rw [hevalB, hevalB]; rfl
          rw [heq_vec]
          exact W.add_mem (W.sub_mem huW (W.smul_mem _ heK_mem)) (W.smul_mem _ hfK_mem)
        have hproj_orth : ∀ i : Fin proj.length, B (projV i) eK = 0 ∧ B (projV i) fK = 0 := fun i => by
          have hj : i.1 < rest.length := by simpa [proj] using i.2
          have hu_eq : projV i = (fun k => ρ ((rest[i.1]'hj) k)) -
              B (fun k => ρ ((rest[i.1]'hj) k)) fK • eK +
              B (fun k => ρ ((rest[i.1]'hj) k)) eK • fK := by
            ext k; simp only [projV, proj, List.getElem_map]
            change G.eF ⟨ffVecAdd _ _ _ k⟩ = _
            rw [ffVecAdd_eq G.hOps G.eF, ffVecSub_eq G.hOps G.eF,
              ffVecSmul_eq G.hOps G.eF, ffVecSmul_eq G.hOps G.eF]
            change ρ _ - ρ (evalAltMat _ _ _ f) * ρ (e k) + ρ (evalAltMat _ _ _ e) * ρ (f k) = _
            rw [hevalB, hevalB]; rfl
          rw [hu_eq]
          constructor
          · simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
              map_smul, LinearMap.smul_apply, smul_eq_mul, hBalt eK, hBfe]; ring
          · simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
              map_smul, LinearMap.smul_apply, smul_eq_mul, hBalt fK, hBef]; ring
        let W' : Submodule K (Fin D.d → K) :=
          { carrier := {w | w ∈ W ∧ B w eK = 0 ∧ B w fK = 0}
            add_mem' := fun ⟨hx, hx1, hx2⟩ ⟨hy, hy1, hy2⟩ =>
              ⟨W.add_mem hx hy, by simp [map_add, hx1, hy1], by simp [map_add, hx2, hy2]⟩
            zero_mem' := ⟨W.zero_mem, by simp, by simp⟩
            smul_mem' := fun c _ ⟨hx, hx1, hx2⟩ =>
              ⟨W.smul_mem c hx, by simp [map_smul, hx1], by simp [map_smul, hx2]⟩ }
        have hspan_proj_eq : Submodule.span K (Set.range projV) = W' := by
          refine le_antisymm ?_ ?_
          · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨hproj_mem_W i, hproj_orth i⟩
          · intro w ⟨hwW, hwe, hwf⟩
            have hdecomp : ∃ (α : K) (β : Fin rest.length → K),
                w = α • eK + ∑ j : Fin rest.length, β j • (fun k => ρ ((rest[j.1]'j.2) k)) := by
              rw [Submodule.mem_span_range_iff_exists_fun] at hwW
              obtain ⟨c, hc⟩ := hwW
              refine ⟨c ⟨0, by simp⟩, fun j => c ⟨j.1 + 1, by simpa using Nat.succ_lt_succ j.2⟩, ?_⟩
              rw [← hc]
              dsimp only [List.length_cons]
              rw [Fin.sum_univ_succ]
              rfl
            obtain ⟨α, β, hw_eq⟩ := hdecomp
            let pSum := ∑ j : Fin rest.length, β j • projV ⟨j.1, by simpa [proj] using j.2⟩
            have hpSum_orth : B pSum eK = 0 ∧ B pSum fK = 0 := by
              constructor
              · simp only [pSum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
                  smul_eq_mul]
                exact Finset.sum_eq_zero fun j _ => by rw [(hproj_orth _).1, mul_zero]
              · simp only [pSum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
                  smul_eq_mul]
                exact Finset.sum_eq_zero fun j _ => by rw [(hproj_orth _).2, mul_zero]
            have hw_sub_p : ∃ c₁ c₂ : K, w - pSum = c₁ • eK + c₂ • fK := by
              have hdiff : ∀ j : Fin rest.length, (fun k => ρ ((rest[j.1]'j.2) k)) -
                  projV ⟨j.1, by simpa [proj] using j.2⟩ =
                  B (fun k => ρ ((rest[j.1]'j.2) k)) fK • eK -
                  B (fun k => ρ ((rest[j.1]'j.2) k)) eK • fK := fun j => by
                ext k; simp only [projV, proj, List.getElem_map, Pi.sub_apply, Pi.smul_apply,
                  smul_eq_mul]
                change ρ (rest[j.1] k) - G.eF ⟨ffVecAdd _ _ _ k⟩ = _
                rw [ffVecAdd_eq G.hOps G.eF, ffVecSub_eq G.hOps G.eF,
                  ffVecSmul_eq G.hOps G.eF, ffVecSmul_eq G.hOps G.eF]
                change ρ (rest[j.1] k) - (ρ (rest[j.1] k) -
                  ρ (evalAltMat _ _ _ f) * ρ (e k) + ρ (evalAltMat _ _ _ e) * ρ (f k)) = _
                rw [hevalB, hevalB]; change _ = B _ fK * ρ (e k) - B _ eK * ρ (f k); ring
              refine ⟨α + ∑ j : Fin rest.length, β j * B (fun k => ρ ((rest[j.1]'j.2) k)) fK,
                -(∑ j : Fin rest.length, β j * B (fun k => ρ ((rest[j.1]'j.2) k)) eK), ?_⟩
              calc w - pSum
                  = α • eK + ∑ j : Fin rest.length, β j •
                      ((fun k => ρ ((rest[j.1]'j.2) k)) - projV ⟨j.1, by simpa [proj] using j.2⟩) := by
                    rw [hw_eq, add_sub_assoc, ← Finset.sum_sub_distrib]
                    congr 1; refine Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
                _ = (α + ∑ j : Fin rest.length, β j * B (fun k => ρ ((rest[j.1]'j.2) k)) fK) • eK +
                    (-(∑ j : Fin rest.length, β j * B (fun k => ρ ((rest[j.1]'j.2) k)) eK)) • fK := by
                    simp_rw [hdiff, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
                    module
            obtain ⟨c₁, c₂, hdiff_eq⟩ := hw_sub_p
            have hc1 : c₁ = 0 := by
              have h1 := congrArg (fun x => B x fK) hdiff_eq
              simp only [map_sub, LinearMap.sub_apply, hwf, hpSum_orth.2, sub_self,
                map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
                hBef, hBalt fK, mul_one, mul_zero, add_zero] at h1
              exact h1.symm
            have hc2 : c₂ = 0 := by
              have h1 := congrArg (fun x => B x eK) hdiff_eq
              simp only [map_sub, LinearMap.sub_apply, hwe, hpSum_orth.1, sub_self,
                map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
                hBfe, hBalt eK, mul_zero, zero_add] at h1
              exact mul_right_cancel₀ (neg_ne_zero.2 (one_ne_zero (α := K)))
                (by rw [zero_mul]; exact h1.symm)
            rw [hc1, hc2, zero_smul, zero_smul, add_zero, sub_eq_zero] at hdiff_eq
            rw [hdiff_eq]
            exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        have hW_dim : Module.finrank K W = 2 * (fuel + 1) := by
          rw [finrank_span_eq_card hLI, Fintype.card_fin, hlen]
        have hW'_nd : ∀ u ∈ W', (∀ v ∈ W', B u v = 0) → u = 0 := by
          intro u ⟨huW, hue, huf⟩ hu_orth
          refine hW_nd u huW fun v hvW => ?_
          let v' := v - B v fK • eK + B v eK • fK
          have hv'_mem : v' ∈ W' := ⟨W.add_mem (W.sub_mem hvW (W.smul_mem _ heK_mem))
            (W.smul_mem _ hfK_mem), by
            simp only [v', map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
              map_smul, LinearMap.smul_apply, smul_eq_mul, hBalt eK, hBfe]; ring, by
            simp only [v', map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
              map_smul, LinearMap.smul_apply, smul_eq_mul, hBalt fK, hBef]; ring⟩
          have huv' := hu_orth v' hv'_mem
          simp only [v', map_add, map_sub, map_smul, smul_eq_mul] at huv'
          have heu : B u eK = 0 := hue
          have hfu : B u fK = 0 := huf
          rw [heu, hfu, mul_zero, mul_zero, sub_zero, add_zero] at huv'
          exact huv'
        have hW'_dim : Module.finrank K W' = 2 * fuel := by
          let splitMap : W →ₗ[K] (K × K) × W' :=
            { toFun := fun ⟨w, hw⟩ =>
                ((B w fK, -B w eK), ⟨w - B w fK • eK + B w eK • fK,
                  ⟨W.add_mem (W.sub_mem hw (W.smul_mem _ heK_mem)) (W.smul_mem _ hfK_mem),
                   by simp [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
                        map_smul, LinearMap.smul_apply, smul_eq_mul, hBalt eK, hBfe],
                   by simp [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
                        map_smul, LinearMap.smul_apply, smul_eq_mul, hBalt fK, hBef]⟩⟩)
              map_add' := fun ⟨u, _⟩ ⟨v, _⟩ => by
                refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_) <;>
                  simp [map_add, LinearMap.add_apply] <;> module
              map_smul' := fun c ⟨u, _⟩ => by
                refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_) <;>
                  simp [map_smul, LinearMap.smul_apply, smul_eq_mul] <;> module }
          have hsplit_bij : Function.Bijective splitMap := by
            constructor
            · intro ⟨u, hu⟩ ⟨v, hv⟩ h
              have h1 : B u fK = B v fK := by simpa [splitMap] using congrArg (fun z => z.1.1) h
              have h2 : B u eK = B v eK := by
                have := congrArg (fun z => z.1.2) h
                dsimp [splitMap] at this; exact neg_inj.1 this
              have h3 : u - B u fK • eK + B u eK • fK = v - B v fK • eK + B v eK • fK := by
                simpa [splitMap] using congrArg (fun z => z.2.1) h
              rw [h1, h2] at h3
              exact Subtype.ext (by
                have := congrArg (fun z => z + B v fK • eK - B v eK • fK) h3
                simpa using this)
            · intro ⟨⟨a, b⟩, ⟨w', hw', hw'e, hw'f⟩⟩
              refine ⟨⟨w' + a • eK + b • fK, W.add_mem (W.add_mem hw' (W.smul_mem _ heK_mem))
                (W.smul_mem _ hfK_mem)⟩, ?_⟩
              refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_) <;> dsimp [splitMap]
              · simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                  smul_eq_mul, hw'f, hBalt fK, hBef]
              · simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                  smul_eq_mul, hw'e, hBalt eK, hBfe]
              · simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                  smul_eq_mul, hw'e, hw'f, hBalt eK, hBalt fK, hBef, hBfe]; module
          have hfin_eq := (LinearEquiv.ofBijective splitMap hsplit_bij).finrank_eq
          rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hW_dim] at hfin_eq
          omega
        let nextRem := ffBasisExtract D.ops proj
        have hnext := ffBasisExtract_spec G.hOps G.eF proj
        have hnext_span : Submodule.span K (Set.range (fun i : Fin nextRem.length =>
            fun k : Fin D.d => ρ ((nextRem[i.1]'i.2) k))) = W' := hnext.2.1.trans hspan_proj_eq
        have hnext_len : nextRem.length = 2 * fuel := by
          have h1 := finrank_span_eq_card hnext.1
          rw [Fintype.card_fin, hnext_span, hW'_dim] at h1
          exact h1.symm
        have hnext_nd : ∀ u ∈ Submodule.span K (Set.range (fun i : Fin nextRem.length =>
            fun k : Fin D.d => ρ ((nextRem[i.1]'i.2) k))),
            (∀ v ∈ Submodule.span K (Set.range (fun i : Fin nextRem.length =>
              fun k : Fin D.d => ρ ((nextRem[i.1]'i.2) k))), B u v = 0) → u = 0 := by
          rw [hnext_span]; exact hW'_nd
        have hrec := ih nextRem hnext_len hnext.1 hnext_nd
        set E' := buildSympBasisLoop D.ops D.formMat fuel nextRem
        have hloop_eq : buildSympBasisLoop D.ops D.formMat (fuel + 1) (e :: rest) = e :: f :: E' := by
          unfold buildSympBasisLoop
          dsimp only
          rw [hfind_eq]
        rw [hloop_eq]
        have hE'_W' : ∀ i : Fin E'.length, (fun k => ρ ((E'[i.1]'i.2) k)) ∈ W' := fun i => by
          rw [← hnext_span]; exact hrec.2.1 i
        refine ⟨by simp [hrec.1]; omega, fun i => ?_, ?_, fun i j => ?_⟩
        · rcases i with ⟨_ | _ | m, hi⟩
          · exact heK_mem
          · exact hfK_mem
          · exact (hE'_W' ⟨m, by simpa using Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩).1
        · rw [Fintype.linearIndependent_iff]; intro c hc i
          let sE := ∑ m : Fin E'.length,
            c ⟨m.1 + 2, Nat.succ_lt_succ (Nat.succ_lt_succ m.2)⟩ • (fun k => ρ ((E'[m.1]'m.2) k))
          have hsum_split : (∑ m : Fin (e :: f :: E').length,
              c m • (fun k => ρ (((e :: f :: E')[m.1]'m.2) k))) =
              c ⟨0, by simp⟩ • eK + c ⟨1, by simp⟩ • fK + sE := by
            dsimp only [List.length_cons, sE]
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, eK, fK, add_assoc]
            rfl
          rw [hsum_split] at hc
          have hsE_W' : sE ∈ W' :=
            Submodule.sum_mem _ fun m _ => W'.smul_mem _ (hE'_W' m)
          have hc0 : c ⟨0, by simp⟩ = 0 := by
            have h1 := congrArg (fun x => B x fK) hc
            simp only [map_zero, LinearMap.zero_apply, map_add, map_smul, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, hsE_W'.2.2, hBef, hBalt fK, mul_one, mul_zero,
              add_zero] at h1
            exact h1
          have hc1 : c ⟨1, by simp⟩ = 0 := by
            have h1 := congrArg (fun x => B x eK) hc
            simp only [map_zero, LinearMap.zero_apply, map_add, map_smul, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, hsE_W'.2.1, hBalt eK, hBfe, mul_zero, zero_add,
              add_zero] at h1
            exact mul_right_cancel₀ (neg_ne_zero.2 (one_ne_zero (α := K)))
              (by rw [zero_mul]; exact h1)
          have hsE0 : sE = 0 := by
            rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc
            exact hc
          have hLI' := Fintype.linearIndependent_iff.1 hrec.2.2.1
            (fun m : Fin E'.length => c ⟨m.1 + 2, Nat.succ_lt_succ (Nat.succ_lt_succ m.2)⟩) hsE0
          rcases i with ⟨_ | _ | m, hi⟩
          · exact hc0
          · exact hc1
          · exact hLI' ⟨m, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩
        · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
          match i, j with
          | 0, 0 => exact hBalt eK
          | 0, 1 => exact hBef
          | 0, mj + 2 =>
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h1 := (hE'_W' ⟨mj, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)⟩).2.1
            let vmj : Fin D.d → K := fun k => ρ ((E'[mj]'(Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))) k)
            have hskew : B eK vmj + B vmj eK = 0 := by
              have h0 := hBalt (eK + vmj)
              simp only [map_add, LinearMap.add_apply, hBalt eK, hBalt vmj, zero_add, add_zero] at h0
              rw [add_comm] at h0; exact h0
            change B eK vmj = _
            change B vmj eK = 0 at h1
            rw [h1, add_zero] at hskew
            rw [hskew, ite_eq_right_iff.2 (fun h => by omega), ite_eq_right_iff.2 (fun h => by omega)]
          | 1, 0 => exact hBfe
          | 1, 1 => exact hBalt fK
          | 1, mj + 2 =>
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h1 := (hE'_W' ⟨mj, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)⟩).2.2
            let vmj : Fin D.d → K := fun k => ρ ((E'[mj]'(Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))) k)
            have hskew : B fK vmj + B vmj fK = 0 := by
              have h0 := hBalt (fK + vmj)
              simp only [map_add, LinearMap.add_apply, hBalt fK, hBalt vmj, zero_add, add_zero] at h0
              rw [add_comm] at h0; exact h0
            change B fK vmj = _
            change B vmj fK = 0 at h1
            rw [h1, add_zero] at hskew
            rw [hskew, ite_eq_right_iff.2 (fun h => by omega), ite_eq_right_iff.2 (fun h => by omega)]
          | mi + 2, 0 =>
            have h1 := (hE'_W' ⟨mi, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩).2.1
            change B (fun k => ρ ((E'[mi]'(Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))) k)) (fun k => ρ (e k)) = 0 at h1
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [h1, ite_eq_right_iff.2 (fun h => by omega), ite_eq_right_iff.2 (fun h => by omega)]
          | mi + 2, 1 =>
            have h1 := (hE'_W' ⟨mi, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩).2.2
            change B (fun k => ρ ((E'[mi]'(Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))) k)) (fun k => ρ (f k)) = 0 at h1
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [h1, ite_eq_right_iff.2 (fun h => by omega), ite_eq_right_iff.2 (fun h => by omega)]
          | mi + 2, mj + 2 =>
            dsimp only [List.getElem_cons_succ]
            have hij := hrec.2.2.2
              ⟨mi, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩
              ⟨mj, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)⟩
            dsimp only at hij ⊢; rw [hij]
            have h1_iff : (mi % 2 = 0 ∧ mj = mi + 1) ↔ ((mi + 2) % 2 = 0 ∧ mj + 2 = mi + 2 + 1) := by omega
            have h2_iff : (mj % 2 = 0 ∧ mi = mj + 1) ↔ ((mj + 2) % 2 = 0 ∧ mi + 2 = mj + 2 + 1) := by omega
            simp only [h1_iff, h2_iff]
  have hinit := stdVec_linearIndependent_and_span_top G.hOps G.eF (d := D.d)
  let init := (List.finRange D.d).map (ffStdVec D.ops D.d)
  have h2half : 2 * (D.d / 2) = D.d := by obtain ⟨k, hk⟩ := hEven; omega
  have hres := hloop (D.d / 2) init (by rw [hinit.1, h2half]) hinit.2.1 (fun u _ hu => by
    rw [hinit.2.2] at hu
    exact hBnd.1 u fun v => hu v trivial)
  set E := buildSympBasisLoop D.ops D.formMat (D.d / 2) init
  have hElen : E.length = D.d := hres.1.trans h2half
  have hrank : matRank D.ops D.d (E.map Array.ofFn) = D.d := by
    have hrank_iff := matRank_full_iff (M := D.d) D.ops G.hOps (E.map Array.ofFn)
    dsimp only at hrank_iff
    rw [hrank_iff]
    intro w hw
    have hLI_E := hres.2.2.1
    let eVec : Fin D.d → (Fin D.d → K) := fun i k => ρ ((E[i.1]'(by omega : i.1 < E.length)) k)
    have hLI_d : LinearIndependent K eVec := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h0 := Fintype.linearIndependent_iff.1 hLI_E (fun j => c (Fin.cast hElen j)) (by
        rw [← hc]
        refine Finset.sum_equiv (Fin.castOrderIso hElen).toEquiv (fun _ => by simp) (fun j _ => by rfl))
        (Fin.cast hElen.symm i)
      simpa using h0
    have hspan_top : Submodule.span K (Set.range eVec) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hLI_d, Fintype.card_fin, Module.finrank_fin_fun])
    funext k
    have hwk_0 : ρ (w k).val = 0 := by
      have hmem : (Pi.single k (1 : K)) ∈ Submodule.span K (Set.range eVec) := by
        rw [hspan_top]; trivial
      have hsum_single := Submodule.span_induction (p := fun v _ => ∑ j : Fin D.d, v j * ρ (w j).val = 0)
        (by
          rintro _ ⟨i, rfl⟩
          have hrow := hw (Array.ofFn (E[i.1]'(by omega : i.1 < E.length)))
            (List.mem_map.2 ⟨_, List.getElem_mem (by omega : i.1 < E.length), rfl⟩)
          have hrow' := congrArg G.eF hrow
          rw [map_zero, map_sum] at hrow'
          rw [← hrow']
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [PhaseC_HA.getD_ofFn _ j D.ops.zero, map_mul])
        (by simp) (fun u v _ _ hu hv => by simp [add_mul, Finset.sum_add_distrib, hu, hv])
        (fun c u _ hu => by simp [mul_assoc, ← Finset.mul_sum, hu]) hmem
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hsum_single
      exact hsum_single
    exact G.eF.injective (hwk_0.trans (map_zero G.eF).symm)
  have hgram : ((List.finRange D.d).all fun i => (List.finRange D.d).all fun j =>
      evalAltMat D.ops D.formMat (E.getD i.1 (fun _ => D.ops.zero)) (E.getD j.1 (fun _ => D.ops.zero)) ==
        ffStdSympMat D.ops D.d i j) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    intro i j
    apply congrArg FFCarrier.val (G.eF.injective ?_)
    have hev := hevalB (E.getD i.1 (fun _ => D.ops.zero)) (E.getD j.1 (fun _ => D.ops.zero))
    change ρ (evalAltMat D.ops D.formMat _ _) = ρ (ffStdSympMat D.ops D.d i j)
    rw [hev, List.getD_eq_getElem _ _ (by omega : i.1 < E.length),
      List.getD_eq_getElem _ _ (by omega : j.1 < E.length)]
    have hij := hres.2.2.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    dsimp only at hij
    rw [hij]
    unfold ffStdSympMat
    have h1_iff : (i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ↔ (i.1 % 2 == 0 && j.1 == i.1 + 1) = true := by
      simp [Bool.and_eq_true]
    have h2_iff : (j.1 % 2 = 0 ∧ i.1 = j.1 + 1) ↔ (j.1 % 2 == 0 && i.1 == j.1 + 1) = true := by
      simp [Bool.and_eq_true]
    simp only [h1_iff, h2_iff]
    split_ifs
    · exact ((congrArg G.eF (show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl)).trans
        (map_one G.eF)).symm
    · exact (show ρ (D.ops.neg D.ops.one) = -1 from by
        have hneg : (⟨D.ops.neg D.ops.one⟩ : FFCarrier D.q D.ops) = -1 :=
          (checkFieldOps_neg_eq G.hOps D.ops.one).trans rfl
        rw [show ρ (D.ops.neg D.ops.one) = G.eF ⟨D.ops.neg D.ops.one⟩ from rfl, hneg, map_neg, map_one]).symm
    · exact ((congrArg G.eF (show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl)).trans
        (map_zero G.eF)).symm
  have hv_true : verifySympBasisB D.ops D.d D.formMat
      (buildSympBasisLoop D.ops D.formMat (D.d / 2) ((List.finRange D.d).map (ffStdVec D.ops D.d))) = true := by
    change verifySympBasisB D.ops D.d D.formMat E = true
    unfold verifySympBasisB
    simp only [Bool.and_eq_true, beq_iff_eq, hElen, hrank, hgram, and_self]
  exact ⟨E, by dsimp only [buildSympBasis?]; rw [if_pos hv_true]⟩

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer
