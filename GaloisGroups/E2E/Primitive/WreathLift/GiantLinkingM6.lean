import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBfs

/-!
# `m = 6` Graph Linking Soundness and Completeness

Proves `testPairLinkP_m6_sound` and `testPairLinkP_m6_complete` for the `m = 6` branch of
`testPairLinkP` (resolving outer automorphisms of `A_6` via Landau-Labelling on the degree-12
union polynomial and BFS enumeration of `360` graph elements).
-/

set_option autoImplicit false
set_option maxErrors 500

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open scoped commutatorElement

section LinkingM6

/-- Conjugation equivalence `alternatingGroup (Fin m) ≃* alternatingGroup (Fin 6)` for `m = 6`. -/
def altCongr6 {m : ℕ} (hm6 : m = 6) : alternatingGroup (Fin m) ≃* alternatingGroup (Fin 6) where
  toFun t := ⟨Equiv.permCongr (finCongr hm6) t.1, by
    subst hm6
    have heq : Equiv.permCongr (finCongr rfl) t.1 = t.1 := by ext x; simp
    rw [heq]; exact t.2⟩
  invFun t := ⟨Equiv.permCongr (finCongr hm6).symm t.1, by
    subst hm6
    have heq : Equiv.permCongr (finCongr rfl).symm t.1 = t.1 := by ext x; simp
    rw [heq]; exact t.2⟩
  left_inv t := by ext x; simp [Equiv.permCongr_apply]
  right_inv t := by ext x; simp [Equiv.permCongr_apply]
  map_mul' a b := by ext x; simp [Equiv.permCongr_apply]

lemma nat_card_alternating6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
  have h2 := _root_.two_mul_nat_card_alternatingGroup (α := Fin 6)
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h2
  have hf : Nat.factorial 6 = 720 := by decide
  rw [hf] at h2
  rw [Nat.card_eq_fintype_card]; omega

private lemma wr_inv_left_of_fix {m r : ℕ} {w : Wr m r} {c : Fin r} (hwc : w.right c = c) :
    w⁻¹.left c = (w.left c)⁻¹ := by
  have h1 := congrArg (fun u : Wr m r => u.left c) (_root_.inv_mul_cancel w)
  rw [Wr.mul_left_apply, SemidirectProduct.inv_right, inv_inv, hwc,
    SemidirectProduct.one_left, Pi.one_apply] at h1
  exact eq_inv_of_mul_eq_one_left h1

private lemma mem_galPermGroup_F12_h12 {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) {c₁ c₂ : Fin r} (hne : c₁ ≠ c₂)
    (hm6 : m = 6) {F₁₂ : NFData} {h₁₂ : NFPoly}
    (hF₁₂ : F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ)
    (θ₁₂ : Fin 12 → ℂ)
    (hθ₁₂ : ∀ i : Fin 12,
      θ₁₂ i = if h : i.1 < 6 then hs.θ c₁ ⟨i.1, by omega⟩ else hs.θ c₂ ⟨i.1 - 6, by omega⟩)
    (hh₁₂ : h₁₂.toC F₁₂ = ∏ i : Fin 12, (Polynomial.X - Polynomial.C (θ₁₂ i)))
    (e₁₂' : Fin 12 ≃ (h₁₂.toK F₁₂).rootSet ℂ)
    (he₁₂' : ∀ i : Fin 12, (e₁₂' i : ℂ) = θ₁₂ i)
    (π : Perm (Fin 12)) :
    π ∈ galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂' ↔
      ∃ w ∈ G, w.right c₁ = c₁ ∧ w.right c₂ = c₂ ∧
        π = pairPerm6Hom (Equiv.permCongr (finCongr hm6) (w.left c₁),
          Equiv.permCongr (finCongr hm6) (w.left c₂)) := by
  classical
  have hsub := (fixingSubgroup_baseNF_pair_iff hs c₁ c₂ hF₁₂).1
  have hfix := (fixingSubgroup_baseNF_pair_iff hs c₁ c₂ hF₁₂).2
  let _instAlg : Algebra F₁₂.field hs.L := (IntermediateField.inclusion hsub).toAlgebra
  have : IsScalarTower ℚ F₁₂.field hs.L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F₁₂.field hs.L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ℚ hs.L := hs.fin_L
  have : IsGalois ℚ hs.L := hs.gal_L
  have : IsGalois F₁₂.field hs.L := IsGalois.tower_top_of_isGalois ℚ F₁₂.field hs.L
  have : FiniteDimensional F₁₂.field hs.L := FiniteDimensional.right ℚ F₁₂.field hs.L
  have : Fact (((h₁₂.toK F₁₂).map (algebraMap F₁₂.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let v : Fin 12 → hs.L := fun i =>
    ⟨θ₁₂ i, by rw [hθ₁₂ i]; split_ifs; exacts [hs.θ_mem_L c₁ _, hs.θ_mem_L c₂ _]⟩
  have hv_inj : Function.Injective v := fun i j hij => by
    have hval : θ₁₂ i = θ₁₂ j := congrArg Subtype.val hij
    rw [hθ₁₂ i, hθ₁₂ j] at hval
    by_cases hi : i.1 < 6 <;> by_cases hj : j.1 < 6
    · simp only [hi, hj, ↓reduceDIte] at hval
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ)
        (Prod.ext_iff.1 (hs.θ_inj (a₁ := (c₁, ⟨i.1, by omega⟩)) (a₂ := (c₁, ⟨j.1, by omega⟩)) hval)).2)
    · simp only [hi, hj, ↓reduceDIte] at hval
      exact absurd (Prod.ext_iff.1
        (hs.θ_inj (a₁ := (c₁, ⟨i.1, by omega⟩)) (a₂ := (c₂, ⟨j.1 - 6, by omega⟩)) hval)).1 hne
    · simp only [hi, hj, ↓reduceDIte] at hval
      exact absurd (Prod.ext_iff.1
        (hs.θ_inj (a₁ := (c₂, ⟨i.1 - 6, by omega⟩)) (a₂ := (c₁, ⟨j.1, by omega⟩)) hval)).1 hne.symm
    · simp only [hi, hj, ↓reduceDIte] at hval
      have h2 := congrArg (Fin.val : Fin m → ℕ) (Prod.ext_iff.1
        (hs.θ_inj (a₁ := (c₂, ⟨i.1 - 6, by omega⟩)) (a₂ := (c₂, ⟨j.1 - 6, by omega⟩)) hval)).2
      dsimp only at h2; exact Fin.ext (by omega)
  have hφ_c : ∀ (φ : hs.L ≃ₐ[F₁₂.field] hs.L),
      (hs.ρ (φ.restrictScalars ℚ)).right c₁ = c₁ ∧ (hs.ρ (φ.restrictScalars ℚ)).right c₂ = c₂ :=
    fun φ => (hfix (φ.restrictScalars ℚ)).1 fun y hy => congrArg Subtype.val (φ.commutes ⟨y, hy⟩)
  let act : (hs.L ≃ₐ[F₁₂.field] hs.L) →* Perm (Fin 12) :=
    { toFun := fun φ => pairPerm6Hom
        (Equiv.permCongr (finCongr hm6) ((hs.ρ (φ.restrictScalars ℚ)).left c₁),
         Equiv.permCongr (finCongr hm6) ((hs.ρ (φ.restrictScalars ℚ)).left c₂))
      map_one' := by
        change pairPerm6Hom (Equiv.permCongr (finCongr hm6) ((hs.ρ 1).left c₁),
          Equiv.permCongr (finCongr hm6) ((hs.ρ 1).left c₂)) = 1
        rw [map_one, show (1 : Wr m r).left c₁ = 1 from rfl, show (1 : Wr m r).left c₂ = 1 from rfl,
          show Equiv.permCongr (finCongr hm6) (1 : Perm (Fin m)) = 1 from
            map_one (permCongrMulEquiv (finCongr hm6))]
        exact map_one pairPerm6Hom
      map_mul' := fun φ₁ φ₂ => by
        have hm1 : (hs.ρ (φ₁.restrictScalars ℚ * φ₂.restrictScalars ℚ)).left c₁ =
            (hs.ρ (φ₁.restrictScalars ℚ)).left c₁ * (hs.ρ (φ₂.restrictScalars ℚ)).left c₁ := by
          rw [map_mul, Wr.mul_left_apply, Perm.inv_eq_iff_eq.2 (hφ_c φ₁).1.symm]
        have hm2 : (hs.ρ (φ₁.restrictScalars ℚ * φ₂.restrictScalars ℚ)).left c₂ =
            (hs.ρ (φ₁.restrictScalars ℚ)).left c₂ * (hs.ρ (φ₂.restrictScalars ℚ)).left c₂ := by
          rw [map_mul, Wr.mul_left_apply, Perm.inv_eq_iff_eq.2 (hφ_c φ₁).2.symm]
        change pairPerm6Hom
          (Equiv.permCongr (finCongr hm6) ((hs.ρ (φ₁.restrictScalars ℚ * φ₂.restrictScalars ℚ)).left c₁),
           Equiv.permCongr (finCongr hm6) ((hs.ρ (φ₁.restrictScalars ℚ * φ₂.restrictScalars ℚ)).left c₂)) = _
        rw [hm1, hm2,
          show Equiv.permCongr (finCongr hm6)
              ((hs.ρ (φ₁.restrictScalars ℚ)).left c₁ * (hs.ρ (φ₂.restrictScalars ℚ)).left c₁) =
              Equiv.permCongr (finCongr hm6) ((hs.ρ (φ₁.restrictScalars ℚ)).left c₁) *
              Equiv.permCongr (finCongr hm6) ((hs.ρ (φ₂.restrictScalars ℚ)).left c₁) from
            map_mul (permCongrMulEquiv (finCongr hm6)) _ _,
          show Equiv.permCongr (finCongr hm6)
              ((hs.ρ (φ₁.restrictScalars ℚ)).left c₂ * (hs.ρ (φ₂.restrictScalars ℚ)).left c₂) =
              Equiv.permCongr (finCongr hm6) ((hs.ρ (φ₁.restrictScalars ℚ)).left c₂) *
              Equiv.permCongr (finCongr hm6) ((hs.ρ (φ₂.restrictScalars ℚ)).left c₂) from
            map_mul (permCongrMulEquiv (finCongr hm6)) _ _,
          ← map_mul pairPerm6Hom]
        rfl }
  have hveq : ∀ (φ : hs.L ≃ₐ[F₁₂.field] hs.L) (i : Fin 12), v (act φ i) = φ (v i) := fun φ i => by
    apply Subtype.ext
    change θ₁₂ (act φ i) = (φ.restrictScalars ℚ (v i) : ℂ)
    by_cases hi : i.1 < 6
    · let i6 : Fin 6 := ⟨i.1, hi⟩
      have hs' : sumFin6Equiv.symm i = .inl i6 :=
        sumFin6Equiv.symm_apply_eq.2 (by simp [sumFin6Equiv, i6])
      have hid : (act φ i).1 = ((hs.ρ (φ.restrictScalars ℚ)).left c₁ ⟨i.1, by omega⟩).1 := by
        change (sumFin6Equiv (Equiv.sumCongr _ _ (sumFin6Equiv.symm i))).1 = _
        rw [hs']; simp [sumFin6Equiv, Equiv.permCongr_apply, i6]
      have hact_lt : (act φ i).1 < 6 := by
        rw [hid]; have := ((hs.ρ (φ.restrictScalars ℚ)).left c₁ ⟨i.1, by omega⟩).2; omega
      have hL : θ₁₂ (act φ i) = hs.θ c₁ ⟨(act φ i).1, by omega⟩ := by
        rw [hθ₁₂ (act φ i)]; simp only [hact_lt, ↓reduceDIte]
      have hR : (v i : ℂ) = hs.θ c₁ ⟨i.1, by omega⟩ := by
        change θ₁₂ i = _; rw [hθ₁₂ i]; simp only [hi, ↓reduceDIte]
      have hsub1 : (⟨(act φ i).1, by omega⟩ : Fin m) = (hs.ρ (φ.restrictScalars ℚ)).left c₁ ⟨i.1, by omega⟩ := by
        ext; exact hid
      have hrt := hs.ρ_θ (φ.restrictScalars ℚ) c₁ ⟨i.1, by omega⟩
      rw [(hφ_c φ).1] at hrt
      have hvi_eq : v i = ⟨hs.θ c₁ ⟨i.1, by omega⟩, hs.θ_mem_L c₁ _⟩ := Subtype.ext hR
      rw [hL, hsub1, hvi_eq]
      exact hrt.symm
    · let i6 : Fin 6 := ⟨i.1 - 6, by omega⟩
      have hs' : sumFin6Equiv.symm i = .inr i6 :=
        sumFin6Equiv.symm_apply_eq.2 (Fin.ext (by simp [sumFin6Equiv, i6]; omega))
      have hid : (act φ i).1 = 6 + ((hs.ρ (φ.restrictScalars ℚ)).left c₂ ⟨i.1 - 6, by omega⟩).1 := by
        change (sumFin6Equiv (Equiv.sumCongr _ _ (sumFin6Equiv.symm i))).1 = _
        rw [hs']; simp [sumFin6Equiv, Equiv.permCongr_apply, i6]
      have hact_ge : ¬ ((act φ i).1 < 6) := by rw [hid]; omega
      have hL : θ₁₂ (act φ i) = hs.θ c₂ ⟨(act φ i).1 - 6, by omega⟩ := by
        rw [hθ₁₂ (act φ i)]; simp only [hact_ge, ↓reduceDIte]
      have hR : (v i : ℂ) = hs.θ c₂ ⟨i.1 - 6, by omega⟩ := by
        change θ₁₂ i = _; rw [hθ₁₂ i]; simp only [hi, ↓reduceDIte]
      have hsub2 : (⟨(act φ i).1 - 6, by omega⟩ : Fin m) = (hs.ρ (φ.restrictScalars ℚ)).left c₂ ⟨i.1 - 6, by omega⟩ := by
        ext; simp [hid]
      have hrt := hs.ρ_θ (φ.restrictScalars ℚ) c₂ ⟨i.1 - 6, by omega⟩
      rw [(hφ_c φ).2] at hrt
      have hvi_eq : v i = ⟨hs.θ c₂ ⟨i.1 - 6, by omega⟩, hs.θ_mem_L c₂ _⟩ := Subtype.ext hR
      rw [hL, hsub2, hvi_eq]
      exact hrt.symm
  have hP : (h₁₂.toK F₁₂).map (algebraMap F₁₂.field hs.L) = ∏ i : Fin 12, (Polynomial.X - Polynomial.C (v i)) := by
    apply Polynomial.map_injective (algebraMap hs.L ℂ) (algebraMap hs.L ℂ).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F₁₂.field hs.L ℂ, NFPoly.map_toK, hh₁₂,
      Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => by simp [v]
  rw [mem_galPermGroup_resolvent_of_tower act v hv_inj hveq (h₁₂.toK F₁₂) hP (Equiv.refl _) e₁₂' he₁₂']
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨hs.ρ (φ.restrictScalars ℚ),
      Eq.mp (congrArg (fun S : Subgroup (Wr m r) => hs.ρ (φ.restrictScalars ℚ) ∈ S) hs.ρ_range)
        ⟨φ.restrictScalars ℚ, rfl⟩,
      (hφ_c φ).1, (hφ_c φ).2, Equiv.ext fun x => (hφ x).symm⟩
  · rintro ⟨w, hwG, hr₁, hr₂, rfl⟩
    have hwr : w ∈ hs.ρ.range :=
      Eq.mp (congrArg (fun S : Subgroup (Wr m r) => w ∈ S) hs.ρ_range.symm) hwG
    obtain ⟨σ, rfl⟩ := hwr
    let φ := liftAutToSubfield hsub σ ((hfix σ).2 ⟨hr₁, hr₂⟩)
    refine ⟨φ, fun _ => rfl⟩

private lemma prod_X_sub_C_h12 {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) (c₁ c₂ : Fin r) (hm6 : m = 6)
    (F₁₂ : NFData) (h₁' h₂' : NFPoly)
    (hh₁ : h₁'.toC F₁₂ = ∏ x : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₁ x)))
    (hh₂ : h₂'.toC F₁₂ = ∏ y : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₂ y)))
    (θ₁₂ : Fin 12 → ℂ)
    (hθ₁₂ : ∀ i : Fin 12,
      θ₁₂ i = if h : i.1 < 6 then hs.θ c₁ ⟨i.1, by omega⟩ else hs.θ c₂ ⟨i.1 - 6, by omega⟩) :
    (nfPolyMul h₁' h₂').toC F₁₂ = ∏ i : Fin 12, (Polynomial.X - Polynomial.C (θ₁₂ i)) := by
  rw [toC_nfPolyMul_field, hh₁, hh₂]
  have hp1 : (∏ x : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₁ x))) =
      ∏ i : Fin 6, (Polynomial.X - Polynomial.C (θ₁₂ (sumFin6Equiv (.inl i)))) := by
    refine Fintype.prod_equiv (finCongr hm6) _ _ fun x => ?_
    rw [hθ₁₂ (sumFin6Equiv (.inl (finCongr hm6 x)))]
    change _ = Polynomial.X - Polynomial.C (if h : x.1 < 6 then hs.θ c₁ ⟨x.1, by omega⟩ else _)
    have hx6 : x.1 < 6 := by omega
    simp only [hx6, ↓reduceDIte]
  have hp2 : (∏ y : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₂ y))) =
      ∏ j : Fin 6, (Polynomial.X - Polynomial.C (θ₁₂ (sumFin6Equiv (.inr j)))) := by
    refine Fintype.prod_equiv (finCongr hm6) _ _ fun y => ?_
    rw [hθ₁₂ (sumFin6Equiv (.inr (finCongr hm6 y)))]
    change _ = Polynomial.X - Polynomial.C (if h : 6 + y.1 < 6 then _ else hs.θ c₂ ⟨6 + y.1 - 6, by omega⟩)
    have hn6 : ¬ (6 + y.1 < 6) := by omega
    simp only [hn6, ↓reduceDIte]
    congr 3; ext; simp
  rw [hp1, hp2, ← Fintype.prod_sum_type
      (fun s : Fin 6 ⊕ Fin 6 => Polynomial.X - Polynomial.C (θ₁₂ (sumFin6Equiv s))),
    Fintype.prod_equiv sumFin6Equiv _ (fun i => Polynomial.X - Polynomial.C (θ₁₂ i)) (fun _ => rfl)]

private def graph6Subgroup (φ6 : alternatingGroup (Fin 6) ≃* alternatingGroup (Fin 6)) :
    Subgroup (Perm (Fin 12)) where
  carrier := {π : Perm (Fin 12) | ∃ t : alternatingGroup (Fin 6), π = pairPerm6Hom (t.1, (φ6 t).1)}
  one_mem' := ⟨1, by rw [OneMemClass.coe_one, map_one, OneMemClass.coe_one]; exact (map_one pairPerm6Hom).symm⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    refine ⟨t₁ * t₂, ?_⟩
    simp [map_mul, ← map_mul pairPerm6Hom]
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨t⁻¹, ?_⟩
    simp [map_inv, ← map_inv pairPerm6Hom]

private lemma card_graph6Subgroup (φ6 : alternatingGroup (Fin 6) ≃* alternatingGroup (Fin 6)) :
    Nat.card (graph6Subgroup φ6) = 360 := by
  let e : alternatingGroup (Fin 6) ≃ graph6Subgroup φ6 :=
    { toFun := fun t => ⟨pairPerm6Hom (t.1, (φ6 t).1), ⟨t, rfl⟩⟩
      invFun := fun π => Classical.choose π.2
      left_inv := fun t => by
        have hmem : pairPerm6Hom (t.1, (φ6 t).1) ∈ graph6Subgroup φ6 := ⟨t, rfl⟩
        have h := Classical.choose_spec hmem
        exact Subtype.ext (Prod.ext_iff.1 (pairPerm6Hom_injective h.symm)).1
      right_inv := fun π => Subtype.ext (Classical.choose_spec π.2).symm }
  rw [← Nat.card_congr e]
  exact nat_card_alternating6

private lemma mem_alternating_commutator {n : ℕ} (a b : Perm (Fin n)) :
    ⁅a, b⁆ ∈ alternatingGroup (Fin n) := by
  rw [Perm.mem_alternatingGroup, commutatorElement_def, Perm.sign_mul, Perm.sign_mul,
    Perm.sign_mul, Perm.sign_inv, Perm.sign_inv]
  have hsq : ∀ u : ℤˣ, u * u = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  rw [mul_right_comm _ _ (Perm.sign a), hsq (Perm.sign a), one_mul, hsq (Perm.sign b)]

private lemma link_pair_inj {m r : ℕ} {G : Subgroup (Wr m r)}
    (hm : 4 ≤ m) (htop : TopTransitive G) (hA : CondA G) (hC : CondC G)
    {c₁ c₂ : Fin r} {φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m)}
    (hφ : ∀ x ∈ commOfAlt G, x c₂ = φ (x c₁))
    {w₁ w₂ : Wr m r} (hw₁ : w₁ ∈ G) (hw₂ : w₂ ∈ G)
    (hw₁c₁ : w₁.right c₁ = c₁) (hw₁c₂ : w₁.right c₂ = c₂)
    (hw₂c₁ : w₂.right c₁ = c₁) (hw₂c₂ : w₂.right c₂ = c₂)
    (h5 : 5 ≤ m) :
    (w₁.left c₁ = w₂.left c₁ → w₁.left c₂ = w₂.left c₂) ∧
    (w₁.left c₂ = w₂.left c₂ → w₁.left c₁ = w₂.left c₁) := by
  have hsurj := fun c a => commOfAlt_proj_surjective (G := G) h5 htop hA hC c a
  have hcard4 : 4 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; exact hm
  constructor
  · intro heq
    let u := w₂⁻¹ * w₁
    have huG : u ∈ G := G.mul_mem (G.inv_mem hw₂) hw₁
    have huc1 : u.right c₁ = c₁ := by
      change (w₂⁻¹).right (w₁.right c₁) = c₁
      rw [hw₁c₁, SemidirectProduct.inv_right, inv_apply_of_apply hw₂c₁]
    have huc2 : u.right c₂ = c₂ := by
      change (w₂⁻¹).right (w₁.right c₂) = c₂
      rw [hw₁c₂, SemidirectProduct.inv_right, inv_apply_of_apply hw₂c₂]
    have hul1 : u.left c₁ = 1 := by
      dsimp only [u]
      rw [Wr.mul_left_apply, SemidirectProduct.inv_right, inv_inv, hw₂c₁,
        wr_inv_left_of_fix hw₂c₁, heq, _root_.inv_mul_cancel]
    have hcen : ∀ s : Perm (Fin m), s ∈ alternatingGroup (Fin m) → u.left c₂ * s = s * u.left c₂ := by
      intro s hsA
      obtain ⟨t, ht⟩ := φ.surjective ⟨s, hsA⟩
      have hl := link_relation (G := G) hφ (hsurj c₁) huG huc1 huc2 t
      have h3 : (⟨u.left c₁ * t.1 * (u.left c₁)⁻¹,
          (inferInstance : (alternatingGroup (Fin m)).Normal).conj_mem _ t.2 _⟩ :
          alternatingGroup (Fin m)) = t :=
        Subtype.ext (by simp [hul1])
      rw [h3] at hl
      have hteq : (φ t : Perm (Fin m)) = s := congrArg Subtype.val ht
      rw [hteq] at hl
      calc u.left c₂ * s = u.left c₂ * s * (u.left c₂)⁻¹ * u.left c₂ := by group
        _ = s * u.left c₂ := by rw [hl]
    have hu2 := centralizer_alternating_trivial hcard4 hcen
    have hul2 : (w₂.left c₂)⁻¹ * w₁.left c₂ = 1 := by
      have : u.left c₂ = (w₂.left c₂)⁻¹ * w₁.left c₂ := by
        dsimp only [u]
        rw [Wr.mul_left_apply, SemidirectProduct.inv_right, inv_inv, hw₂c₂,
          wr_inv_left_of_fix hw₂c₂]
      rwa [← this]
    exact (eq_of_inv_mul_eq_one hul2).symm
  · intro heq
    let u := w₂⁻¹ * w₁
    have huG : u ∈ G := G.mul_mem (G.inv_mem hw₂) hw₁
    have huc1 : u.right c₁ = c₁ := by
      change (w₂⁻¹).right (w₁.right c₁) = c₁
      rw [hw₁c₁, SemidirectProduct.inv_right, inv_apply_of_apply hw₂c₁]
    have huc2 : u.right c₂ = c₂ := by
      change (w₂⁻¹).right (w₁.right c₂) = c₂
      rw [hw₁c₂, SemidirectProduct.inv_right, inv_apply_of_apply hw₂c₂]
    have hul2 : u.left c₂ = 1 := by
      dsimp only [u]
      rw [Wr.mul_left_apply, SemidirectProduct.inv_right, inv_inv, hw₂c₂,
        wr_inv_left_of_fix hw₂c₂, heq, _root_.inv_mul_cancel]
    have hcen : ∀ t : Perm (Fin m), t ∈ alternatingGroup (Fin m) → u.left c₁ * t = t * u.left c₁ := by
      intro t htA
      have hl := link_relation (G := G) hφ (hsurj c₁) huG huc1 huc2 ⟨t, htA⟩
      have hl1 : u.left c₂ * (φ ⟨t, htA⟩ : Perm (Fin m)) * (u.left c₂)⁻¹ =
          (φ ⟨t, htA⟩ : Perm (Fin m)) := by
        rw [hul2, one_mul, inv_one, mul_one]
      rw [hl1] at hl
      have hinj := φ.injective (Subtype.ext hl.symm)
      have hconj := congrArg Subtype.val hinj
      dsimp only at hconj
      calc u.left c₁ * t = u.left c₁ * t * (u.left c₁)⁻¹ * u.left c₁ := by group
        _ = t * u.left c₁ := by rw [hconj]
    have hu1 := centralizer_alternating_trivial hcard4 hcen
    have hul1 : (w₂.left c₁)⁻¹ * w₁.left c₁ = 1 := by
      have : u.left c₁ = (w₂.left c₁)⁻¹ * w₁.left c₁ := by
        dsimp only [u]
        rw [Wr.mul_left_apply, SemidirectProduct.inv_right, inv_inv, hw₂c₁,
          wr_inv_left_of_fix hw₂c₁]
      rwa [← this]
    exact (eq_of_inv_mul_eq_one hul1).symm

private lemma linked_m6_commutator_eq {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) {c₁ c₂ : Fin r} (hne : c₁ ≠ c₂)
    (hm6 : m = 6) {F₁₂ : NFData} {h₁₂ : NFPoly}
    (hF₁₂ : F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ)
    (θ₁₂ : Fin 12 → ℂ)
    (hθ₁₂ : ∀ i : Fin 12,
      θ₁₂ i = if h : i.1 < 6 then hs.θ c₁ ⟨i.1, by omega⟩ else hs.θ c₂ ⟨i.1 - 6, by omega⟩)
    (hh₁₂ : h₁₂.toC F₁₂ = ∏ i : Fin 12, (Polynomial.X - Polynomial.C (θ₁₂ i)))
    (e₁₂' : Fin 12 ≃ (h₁₂.toK F₁₂).rootSet ℂ)
    (he₁₂' : ∀ i : Fin 12, (e₁₂' i : ℂ) = θ₁₂ i)
    {φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m)}
    (hφ : ∀ x ∈ commOfAlt G, x c₂ = φ (x c₁)) :
    ⁅galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂', galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂'⁆ =
      graph6Subgroup ((altCongr6 hm6).symm.trans (φ.trans (altCongr6 hm6))) := by
  let φ6 := (altCongr6 hm6).symm.trans (φ.trans (altCongr6 hm6))
  let c6 := permCongrMulEquiv (finCongr hm6)
  have hsurj := fun c a => commOfAlt_proj_surjective hs.hm hs.htop hs.hA hs.hC c a
  have hmem12 := mem_galPermGroup_F12_h12 hs hne hm6 hF₁₂ θ₁₂ hθ₁₂ hh₁₂ e₁₂' he₁₂'
  apply le_antisymm
  · rw [Subgroup.commutator_le]
    intro π₁ hπ₁ π₂ hπ₂
    obtain ⟨w₁, hw₁G, hw₁c₁, hw₁c₂, rfl⟩ := (hmem12 π₁).1 hπ₁
    obtain ⟨w₂, hw₂G, hw₂c₁, hw₂c₂, rfl⟩ := (hmem12 π₂).1 hπ₂
    let σ₁ : Perm (Fin 6) := c6 (w₁.left c₁)
    let σ₂ : Perm (Fin 6) := c6 (w₂.left c₁)
    let τ₁ : Perm (Fin 6) := c6 (w₁.left c₂)
    let τ₂ : Perm (Fin 6) := c6 (w₂.left c₂)
    have ht1A : ⁅σ₁, σ₂⁆ ∈ alternatingGroup (Fin 6) := mem_alternating_commutator σ₁ σ₂
    have heq_comm : ⁅pairPerm6Hom (σ₁, τ₁), pairPerm6Hom (σ₂, τ₂)⁆ =
        pairPerm6Hom (⁅σ₁, σ₂⁆, ⁅τ₁, τ₂⁆) := by
      simp only [commutatorElement_def, ← map_inv, ← map_mul, Prod.mk_mul_mk, Prod.inv_mk]
    have hlink_conj : ∀ {w : Wr m r}, w ∈ G → w.right c₁ = c₁ → w.right c₂ = c₂ →
        ∀ u : alternatingGroup (Fin 6),
        let τ := c6 (w.left c₂)
        let σ := c6 (w.left c₁)
        τ * (φ6 u).1 * τ⁻¹ = (φ6 ⟨σ * u.1 * σ⁻¹,
          (inferInstance : (alternatingGroup (Fin 6)).Normal).conj_mem _ u.2 _⟩).1 := by
      intro w hwG hwc1 hwc2 u
      let um := (altCongr6 hm6).symm u
      have hl := link_relation (G := G) hφ (hsurj c₁) hwG hwc1 hwc2 um
      have hcong := congrArg c6 hl
      have hl_lhs : c6 (w.left c₂ * (φ um : Perm (Fin m)) * (w.left c₂)⁻¹) =
          c6 (w.left c₂) * (φ6 u).1 * (c6 (w.left c₂))⁻¹ := by
        rw [map_mul c6, map_mul c6, map_inv c6]; rfl
      have hl_rhs : c6
            (φ ⟨w.left c₁ * um.1 * (w.left c₁)⁻¹,
              (inferInstance : (alternatingGroup (Fin m)).Normal).conj_mem _ um.2 _⟩ : Perm (Fin m)) =
          (φ6 ⟨c6 (w.left c₁) * u.1 * (c6 (w.left c₁))⁻¹,
            (inferInstance : (alternatingGroup (Fin 6)).Normal).conj_mem _ u.2 _⟩).1 := by
        have hin : (altCongr6 hm6).symm
            ⟨c6 (w.left c₁) * u.1 * (c6 (w.left c₁))⁻¹,
              (inferInstance : (alternatingGroup (Fin 6)).Normal).conj_mem _ u.2 _⟩ =
            ⟨w.left c₁ * um.1 * (w.left c₁)⁻¹,
              (inferInstance : (alternatingGroup (Fin m)).Normal).conj_mem _ um.2 _⟩ := by
          apply Subtype.ext
          change c6.symm (c6 (w.left c₁) * u.1 * (c6 (w.left c₁))⁻¹) =
            w.left c₁ * (c6.symm u.1) * (w.left c₁)⁻¹
          rw [map_mul c6.symm, map_mul c6.symm, map_inv c6.symm, c6.symm_apply_apply]
        change _ = c6 ((φ ((altCongr6 hm6).symm _)).1)
        rw [hin]
      rw [hl_lhs, hl_rhs] at hcong
      exact hcong
    have hlink_inv : ∀ {w : Wr m r}, w ∈ G → w.right c₁ = c₁ → w.right c₂ = c₂ →
        ∀ u : alternatingGroup (Fin 6),
        let τ := c6 (w.left c₂)
        let σ := c6 (w.left c₁)
        τ⁻¹ * (φ6 u).1 * τ = (φ6 ⟨σ⁻¹ * u.1 * σ,
          (inferInstance : (alternatingGroup (Fin 6)).Normal).conj_mem _ u.2 _⟩).1 := by
      intro w hwG hwc1 hwc2 u
      have hinv := hlink_conj (G.inv_mem hwG)
        (by rw [SemidirectProduct.inv_right]; exact inv_apply_of_apply hwc1)
        (by rw [SemidirectProduct.inv_right]; exact inv_apply_of_apply hwc2) u
      have hi1 : c6 (w⁻¹.left c₁) = (c6 (w.left c₁))⁻¹ := by
        rw [wr_inv_left_of_fix hwc1, map_inv c6]
      have hi2 : c6 (w⁻¹.left c₂) = (c6 (w.left c₂))⁻¹ := by
        rw [wr_inv_left_of_fix hwc2, map_inv c6]
      have hsub_eq : (⟨c6 (w⁻¹.left c₁) * u.1 * (c6 (w⁻¹.left c₁))⁻¹,
          (inferInstance : (alternatingGroup (Fin 6)).Normal).conj_mem _ u.2 _⟩ : alternatingGroup (Fin 6)) =
          ⟨(c6 (w.left c₁))⁻¹ * u.1 * c6 (w.left c₁),
          (inferInstance : (alternatingGroup (Fin 6)).Normal).conj_mem _ u.2 _⟩ :=
        Subtype.ext (by dsimp only; rw [hi1, inv_inv])
      dsimp only at hinv ⊢
      rw [hi2, inv_inv, hsub_eq] at hinv
      exact hinv
    have hcomm_rel : ∀ u : alternatingGroup (Fin 6),
        ⁅τ₁, τ₂⁆ * (φ6 u).1 * ⁅τ₁, τ₂⁆⁻¹ = (φ6 ⟨⁅σ₁, σ₂⁆ * u.1 * ⁅σ₁, σ₂⁆⁻¹,
          (inferInstance : (alternatingGroup (Fin 6)).Normal).conj_mem _ u.2 _⟩).1 := by
      intro u
      have hconj6 : ∀ (τ : Perm (Fin 6)) {x : Perm (Fin 6)}, x ∈ alternatingGroup (Fin 6) →
          τ * x * τ⁻¹ ∈ alternatingGroup (Fin 6) := fun τ x hx =>
        (inferInstance : (alternatingGroup (Fin 6)).Normal).conj_mem x hx τ
      let u3 : alternatingGroup (Fin 6) := ⟨σ₂⁻¹ * u.1 * σ₂, hconj6 σ₂⁻¹ u.2⟩
      let u2 : alternatingGroup (Fin 6) := ⟨σ₁⁻¹ * u3.1 * σ₁, hconj6 σ₁⁻¹ u3.2⟩
      let u1 : alternatingGroup (Fin 6) := ⟨σ₂ * u2.1 * σ₂⁻¹, hconj6 σ₂ u2.2⟩
      have h4 := hlink_inv hw₂G hw₂c₁ hw₂c₂ u
      have h3 := hlink_inv hw₁G hw₁c₁ hw₁c₂ u3
      have h2 := hlink_conj hw₂G hw₂c₁ hw₂c₂ u2
      have h1 := hlink_conj hw₁G hw₁c₁ hw₁c₂ u1
      have hl : ⁅τ₁, τ₂⁆ * (φ6 u).1 * ⁅τ₁, τ₂⁆⁻¹ =
          τ₁ * (τ₂ * (τ₁⁻¹ * (τ₂⁻¹ * (φ6 u).1 * τ₂) * τ₁) * τ₂⁻¹) * τ₁⁻¹ := by
        rw [commutatorElement_def]; group
      have hr : ⁅σ₁, σ₂⁆ * u.1 * ⁅σ₁, σ₂⁆⁻¹ =
          σ₁ * (σ₂ * (σ₁⁻¹ * (σ₂⁻¹ * u.1 * σ₂) * σ₁) * σ₂⁻¹) * σ₁⁻¹ := by
        rw [commutatorElement_def]; group
      rw [← h4] at h3
      rw [← h3] at h2
      rw [← h2] at h1
      rw [hl, h1]
      exact congrArg (fun z => (φ6 z).1) (Subtype.ext (by dsimp only [u1, u2, u3]; exact hr.symm))
    have hcen : ∀ s ∈ alternatingGroup (Fin 6), (⁅τ₁, τ₂⁆⁻¹ * (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1) * s =
        s * (⁅τ₁, τ₂⁆⁻¹ * (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1) := by
      intro s hsA
      obtain ⟨u, hu⟩ := φ6.surjective ⟨s, hsA⟩
      have hus : (φ6 u : Perm (Fin 6)) = s := congrArg Subtype.val hu
      have hphi_conj : (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1 * s * (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1⁻¹ =
          (φ6 ⟨⁅σ₁, σ₂⁆ * u.1 * ⁅σ₁, σ₂⁆⁻¹,
            (inferInstance : (alternatingGroup (Fin 6)).Normal).conj_mem _ u.2 _⟩).1 := by
        have hm1 : (⟨⁅σ₁, σ₂⁆ * u.1 * ⁅σ₁, σ₂⁆⁻¹,
            (inferInstance : (alternatingGroup (Fin 6)).Normal).conj_mem _ u.2 _⟩ : alternatingGroup (Fin 6)) =
            ⟨⁅σ₁, σ₂⁆, ht1A⟩ * u * (⟨⁅σ₁, σ₂⁆, ht1A⟩)⁻¹ := by apply Subtype.ext; rfl
        rw [hm1, map_mul, map_mul, map_inv]
        simp [Subgroup.coe_mul, hus]
      have hrel_u := hcomm_rel u
      rw [hus] at hrel_u
      have heq_conj : ⁅τ₁, τ₂⁆ * s * ⁅τ₁, τ₂⁆⁻¹ =
          (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1 * s * (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1⁻¹ :=
        hrel_u.trans hphi_conj.symm
      calc (⁅τ₁, τ₂⁆⁻¹ * (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1) * s
          = ⁅τ₁, τ₂⁆⁻¹ * ((φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1 * s * (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1⁻¹) *
              (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1 := by group
        _ = ⁅τ₁, τ₂⁆⁻¹ * (⁅τ₁, τ₂⁆ * s * ⁅τ₁, τ₂⁆⁻¹) * (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1 := by rw [← heq_conj]
        _ = s * (⁅τ₁, τ₂⁆⁻¹ * (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1) := by group
    have htriv := centralizer_alternating_trivial (by rw [Fintype.card_fin]; decide) hcen
    have ht2_eq : ⁅τ₁, τ₂⁆ = (φ6 ⟨⁅σ₁, σ₂⁆, ht1A⟩).1 := eq_of_inv_mul_eq_one htriv
    have httr : ⁅pairPerm6Hom (σ₁, τ₁), pairPerm6Hom (σ₂, τ₂)⁆ ∈ graph6Subgroup φ6 := by
      rw [heq_comm, ht2_eq]
      exact ⟨⟨⁅σ₁, σ₂⁆, ht1A⟩, rfl⟩
    exact httr
  · rintro _ ⟨t, rfl⟩
    let tm := (altCongr6 hm6).symm t
    obtain ⟨n, hn, hnc1⟩ := commOf_proj_surjective hs.hm hs.htop hs.hA hs.hC c₁ tm
    obtain ⟨x, hx, hxeq⟩ := exists_lift (G := G) hn
    have hxc1 : x c₁ = tm := by
      apply Subtype.ext
      have h := congrFun hxeq c₁
      simpa [altIncl_apply, hnc1] using h
    have hxc2 : x c₂ = φ tm := (hφ x hx).trans (by rw [hxc1])
    have hnc2 : n c₂ = (φ tm : Perm (Fin m)) := by
      have h := congrFun hxeq c₂
      simpa [altIncl_apply, hxc2] using h.symm
    let projBase : baseOf G →* Perm (Fin 12) :=
      { toFun := fun b => pairPerm6Hom (c6 (b.1 c₁), c6 (b.1 c₂))
        map_one' := by
          change pairPerm6Hom (c6 1, c6 1) = 1
          rw [map_one c6]
          exact map_one pairPerm6Hom
        map_mul' := fun a b => by
          change pairPerm6Hom (c6 (a.1 c₁ * b.1 c₁), c6 (a.1 c₂ * b.1 c₂)) = _
          rw [map_mul c6, map_mul c6, ← map_mul pairPerm6Hom]
          rfl }
    have hle : projBase.range ≤ galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂' := by
      rintro _ ⟨b, rfl⟩
      exact (hmem12 _).2 ⟨SemidirectProduct.inl b.1, b.2, rfl, rfl, rfl⟩
    have htop_map : (⊤ : Subgroup (baseOf G)).map (baseOf G).subtype = baseOf G := by
      rw [Subgroup.map_top, Subgroup.range_subtype]
    have hcomm_sub : (⁅(⊤ : Subgroup (baseOf G)), (⊤ : Subgroup (baseOf G))⁆).map (baseOf G).subtype =
        commOf G := by
      rw [subgroup_map_commutator, htop_map]; rfl
    have hn_mem_top : ⟨n, commOf_le hn⟩ ∈ ⁅(⊤ : Subgroup (baseOf G)), (⊤ : Subgroup (baseOf G))⁆ := by
      rw [← hcomm_sub, Subgroup.mem_map] at hn
      obtain ⟨y, hy, hy_eq⟩ := hn
      exact (Subtype.ext hy_eq : y = ⟨n, commOf_le hn⟩) ▸ hy
    have hproj_mem : projBase ⟨n, commOf_le hn⟩ ∈
        ⁅(⊤ : Subgroup (baseOf G)).map projBase, (⊤ : Subgroup (baseOf G)).map projBase⁆ := by
      rw [← subgroup_map_commutator]
      exact ⟨⟨n, commOf_le hn⟩, hn_mem_top, rfl⟩
    rw [Subgroup.map_top projBase] at hproj_mem
    have hcomm_mono : ⁅projBase.range, projBase.range⁆ ≤
        ⁅galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂', galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂'⁆ :=
      Subgroup.commutator_mono hle hle
    have hpair_eq : projBase ⟨n, commOf_le hn⟩ = pairPerm6Hom (t.1, (φ6 t).1) := by
      change pairPerm6Hom (c6 (n c₁), c6 (n c₂)) = _
      have hL : c6 (n c₁) = t.1 := by
        rw [hnc1]; exact congrArg Subtype.val ((altCongr6 hm6).apply_symm_apply t)
      have hR : c6 (n c₂) = (φ6 t).1 := by rw [hnc2]; rfl
      rw [hL, hR]
    exact hpair_eq ▸ hcomm_mono hproj_mem

private def permFix0ToFin5 (σ : Perm (Fin 6)) (h0 : σ 0 = 0) : Perm (Fin 5) where
  toFun i := ⟨(σ ⟨i.1 + 1, by omega⟩).1 - 1, by
    have hlt := (σ ⟨i.1 + 1, by omega⟩).2
    have hne : σ ⟨i.1 + 1, by omega⟩ ≠ 0 := fun h => by
      have h0' := congrArg Fin.val (σ.injective (h.trans h0.symm))
      simp at h0'
    have hne0 : (σ ⟨i.1 + 1, by omega⟩).1 ≠ 0 := fun h => hne (Fin.ext h)
    omega⟩
  invFun j := ⟨(σ⁻¹ ⟨j.1 + 1, by omega⟩).1 - 1, by
    have hlt := (σ⁻¹ ⟨j.1 + 1, by omega⟩).2
    have h0inv : σ⁻¹ 0 = 0 := (Equiv.symm_apply_eq σ).2 h0.symm
    have hne : σ⁻¹ ⟨j.1 + 1, by omega⟩ ≠ 0 := fun h => by
      have h0' := congrArg Fin.val (σ⁻¹.injective (h.trans h0inv.symm))
      simp at h0'
    have hne0 : (σ⁻¹ ⟨j.1 + 1, by omega⟩).1 ≠ 0 := fun h => hne (Fin.ext h)
    omega⟩
  left_inv i := by
    ext; dsimp only
    have hne : σ ⟨i.1 + 1, by omega⟩ ≠ 0 := fun h => by
      have h0' := congrArg Fin.val (σ.injective (h.trans h0.symm))
      simp at h0'
    have hpos : 0 < (σ ⟨i.1 + 1, by omega⟩).1 := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
    have hfin : (⟨(σ ⟨i.1 + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin 6) = σ ⟨i.1 + 1, by omega⟩ := by
      ext; dsimp only; omega
    rw [hfin]; simp
  right_inv j := by
    ext; dsimp only
    have h0inv : σ⁻¹ 0 = 0 := (Equiv.symm_apply_eq σ).2 h0.symm
    have hne : σ⁻¹ ⟨j.1 + 1, by omega⟩ ≠ 0 := fun h => by
      have h0' := congrArg Fin.val (σ⁻¹.injective (h.trans h0inv.symm))
      simp at h0'
    have hpos : 0 < (σ⁻¹ ⟨j.1 + 1, by omega⟩).1 := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
    have hfin : (⟨(σ⁻¹ ⟨j.1 + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin 6) = σ⁻¹ ⟨j.1 + 1, by omega⟩ := by
      ext; dsimp only; omega
    rw [hfin]; simp

private lemma permFix0ToFin5_inj {σ₁ σ₂ : Perm (Fin 6)} (h₁ : σ₁ 0 = 0) (h₂ : σ₂ 0 = 0)
    (heq : permFix0ToFin5 σ₁ h₁ = permFix0ToFin5 σ₂ h₂) : σ₁ = σ₂ := by
  ext i
  by_cases hi : i = 0
  · subst hi; rw [h₁, h₂]
  · have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    let j : Fin 5 := ⟨i.1 - 1, by omega⟩
    have hj : (⟨j.1 + 1, by omega⟩ : Fin 6) = i := by ext; simp [j]; omega
    have hval := congrArg Fin.val (congrArg (fun τ : Perm (Fin 5) => τ j) heq)
    dsimp [permFix0ToFin5] at hval
    rw [hj] at hval
    have hne1 : σ₁ i ≠ 0 := fun h => hi (σ₁.injective (h.trans h₁.symm))
    have hne2 : σ₂ i ≠ 0 := fun h => hi (σ₂.injective (h.trans h₂.symm))
    have hp1 : 0 < (σ₁ i).1 := Nat.pos_of_ne_zero fun h => hne1 (Fin.ext h)
    have hp2 : 0 < (σ₂ i).1 := Nat.pos_of_ne_zero fun h => hne2 (Fin.ext h)
    omega

private lemma card_gal_m6_le {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) {c₁ c₂ : Fin r} (hne : c₁ ≠ c₂)
    (hm6 : m = 6) {F₁₂ K₀ : NFData} {h₁₂ h₂₀ : NFPoly}
    (hF₁₂ : F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ)
    (hK₀ : K₀.field = (IntermediateField.adjoin F₁₂.field ({hs.θ c₁ ⟨0, by omega⟩} : Set ℂ)).restrictScalars ℚ)
    (θ₁₂ : Fin 12 → ℂ)
    (hθ₁₂ : ∀ i : Fin 12,
      θ₁₂ i = if h : i.1 < 6 then hs.θ c₁ ⟨i.1, by omega⟩ else hs.θ c₂ ⟨i.1 - 6, by omega⟩)
    (hh₁₂ : h₁₂.toC F₁₂ = ∏ i : Fin 12, (Polynomial.X - Polynomial.C (θ₁₂ i)))
    (e₁₂' : Fin 12 ≃ (h₁₂.toK F₁₂).rootSet ℂ) (he₁₂' : ∀ i : Fin 12, (e₁₂' i : ℂ) = θ₁₂ i)
    (hh₂₀ : h₂₀.toC K₀ = ∏ y : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₂ y)))
    (e₂' : Fin m ≃ (h₂₀.toK K₀).rootSet ℂ) (he₂' : ∀ y : Fin m, (e₂' y : ℂ) = hs.θ c₂ y)
    (hlnk : Linked (commOfAlt G) c₁ c₂) :
    Nat.card (h₂₀.toK K₀).Gal ≤ 120 ∧ Nat.card (h₁₂.toK F₁₂).Gal ≤ 720 := by
  classical
  obtain ⟨φ, hφ⟩ := hlnk
  have h120 : Nat.card (h₂₀.toK K₀).Gal ≤ 120 := by
    rw [Nat.card_congr (galPermGroupEquiv (h₂₀.toK K₀) ℂ e₂').toEquiv]
    have hspec : ∀ π : galPermGroup (h₂₀.toK K₀) ℂ e₂',
        ∃ w ∈ G, w.right c₁ = c₁ ∧ w.right c₂ = c₂ ∧ w.left c₁ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
          w.left c₂ = π.1 :=
      fun π => (mem_galPermGroup_Kx_h2 hs c₁ c₂ ⟨0, by omega⟩ hF₁₂ hK₀ hh₂₀ e₂' he₂' π.1).1 π.2
    let wOf : galPermGroup (h₂₀.toK K₀) ℂ e₂' → Wr m r := fun π => Classical.choose (hspec π)
    have hwOf : ∀ π, wOf π ∈ G ∧ (wOf π).right c₁ = c₁ ∧ (wOf π).right c₂ = c₂ ∧
        (wOf π).left c₁ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ (wOf π).left c₂ = π.1 :=
      fun π => Classical.choose_spec (hspec π)
    let f5 : galPermGroup (h₂₀.toK K₀) ℂ e₂' → Perm (Fin 5) := fun π =>
      permFix0ToFin5 (Equiv.permCongr (finCongr hm6) ((wOf π).left c₁)) (by
        have h0 := (hwOf π).2.2.2.1
        change finCongr hm6 ((wOf π).left c₁ ((finCongr hm6).symm 0)) = 0
        have hs0 : (finCongr hm6).symm 0 = ⟨0, by omega⟩ := rfl
        rw [hs0, h0]; rfl)
    have hf5_inj : Function.Injective f5 := fun π₁ π₂ h => by
      have h6 := permFix0ToFin5_inj _ _ h
      have hleft1 : (wOf π₁).left c₁ = (wOf π₂).left c₁ := by
        ext i
        have := congrArg (fun τ : Perm (Fin 6) => (τ (finCongr hm6 i)).1) h6
        simpa [Equiv.permCongr_apply] using this
      have hleft2 := (link_pair_inj (by omega) hs.htop hs.hA hs.hC hφ
        (hwOf π₁).1 (hwOf π₂).1 (hwOf π₁).2.1 (hwOf π₁).2.2.1
        (hwOf π₂).2.1 (hwOf π₂).2.2.1 hs.hm).1 hleft1
      apply Subtype.ext
      rw [← (hwOf π₁).2.2.2.2, ← (hwOf π₂).2.2.2.2, hleft2]
    have hle5 := Nat.card_le_card_of_injective f5 hf5_inj
    have hc5 : Nat.card (Perm (Fin 5)) = 120 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    omega
  have h720 : Nat.card (h₁₂.toK F₁₂).Gal ≤ 720 := by
    rw [Nat.card_congr (galPermGroupEquiv (h₁₂.toK F₁₂) ℂ e₁₂').toEquiv]
    let f6 : galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂' → Perm (Fin 6) := fun π => restrictPerm6L π.1
    have hspec : ∀ π : galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂',
        ∃ w ∈ G, w.right c₁ = c₁ ∧ w.right c₂ = c₂ ∧
          π.1 = pairPerm6Hom (Equiv.permCongr (finCongr hm6) (w.left c₁),
            Equiv.permCongr (finCongr hm6) (w.left c₂)) :=
      fun π => (mem_galPermGroup_F12_h12 hs hne hm6 hF₁₂ θ₁₂ hθ₁₂ hh₁₂ e₁₂' he₁₂' π.1).1 π.2
    let wOf : galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂' → Wr m r := fun π => Classical.choose (hspec π)
    have hwOf : ∀ π, wOf π ∈ G ∧ (wOf π).right c₁ = c₁ ∧ (wOf π).right c₂ = c₂ ∧
        π.1 = pairPerm6Hom (Equiv.permCongr (finCongr hm6) ((wOf π).left c₁),
          Equiv.permCongr (finCongr hm6) ((wOf π).left c₂)) :=
      fun π => Classical.choose_spec (hspec π)
    have hf6_inj : Function.Injective f6 := fun π₁ π₂ h => by
      dsimp only [f6] at h
      rw [(hwOf π₁).2.2.2, (hwOf π₂).2.2.2, restrictPerm6L_pairPerm6Hom,
        restrictPerm6L_pairPerm6Hom] at h
      have hleft1 : (wOf π₁).left c₁ = (wOf π₂).left c₁ := by
        ext i
        have := congrArg (fun τ : Perm (Fin 6) => (τ (finCongr hm6 i)).1) h
        simpa [Equiv.permCongr_apply] using this
      have hleft2 := (link_pair_inj (by omega) hs.htop hs.hA hs.hC hφ
        (hwOf π₁).1 (hwOf π₂).1 (hwOf π₁).2.1 (hwOf π₁).2.2.1
        (hwOf π₂).2.1 (hwOf π₂).2.2.1 hs.hm).1 hleft1
      apply Subtype.ext
      rw [(hwOf π₁).2.2.2, (hwOf π₂).2.2.2, hleft1, hleft2]
    have hle6 := Nat.card_le_card_of_injective f6 hf6_inj
    have hc6 : Nat.card (Perm (Fin 6)) = 720 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    omega
  exact ⟨h120, h720⟩

private lemma not_linked_m6_card_gt_120 {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) {c₁ c₂ : Fin r} (_hne : c₁ ≠ c₂)
    (hm6 : m = 6) {F₁₂ K₀ : NFData} {h₂₀ : NFPoly}
    (hF₁₂ : F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ)
    (hK₀ : K₀.field = (IntermediateField.adjoin F₁₂.field ({hs.θ c₁ ⟨0, by omega⟩} : Set ℂ)).restrictScalars ℚ)
    (hh₂₀ : h₂₀.toC K₀ = ∏ y : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₂ y)))
    (e₂' : Fin m ≃ (h₂₀.toK K₀).rootSet ℂ) (he₂' : ∀ y : Fin m, (e₂' y : ℂ) = hs.θ c₂ y)
    (hnot : ¬ Linked (commOfAlt G) c₁ c₂) :
    120 < Nat.card (h₂₀.toK K₀).Gal := by
  have : IsSimpleGroup (alternatingGroup (Fin m)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hs.hm)
  let pairHom : (Fin r → alternatingGroup (Fin m)) →*
      alternatingGroup (Fin m) × alternatingGroup (Fin m) :=
    { toFun := fun f => (f c₁, f c₂)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let P := (commOfAlt G).map pairHom
  have h1 : ∀ a : alternatingGroup (Fin m), ∃ b, (a, b) ∈ P := fun a => by
    obtain ⟨x, hx, hxc1⟩ := commOfAlt_proj_surjective hs.hm hs.htop hs.hA hs.hC c₁ a
    exact ⟨x c₂, x, hx, by simp [pairHom, hxc1]⟩
  have h2 : ∀ b : alternatingGroup (Fin m), ∃ a, (a, b) ∈ P := fun b => by
    obtain ⟨x, hx, hxc2⟩ := commOfAlt_proj_surjective hs.hm hs.htop hs.hA hs.hC c₂ b
    exact ⟨x c₁, x, hx, by simp [pairHom, hxc2]⟩
  have hPtop : P = ⊤ := by
    rcases prod_eq_top_or_graph P h1 h2 with h | ⟨φ, hφ⟩
    · exact h
    · exfalso
      apply hnot
      refine ⟨φ, fun x hx => ?_⟩
      exact (hφ (x c₁) (x c₂)).1 ⟨x, hx, rfl⟩
  have hAle : alternatingGroup (Fin m) ≤ galPermGroup (h₂₀.toK K₀) ℂ e₂' := by
    intro b hb
    have hmemP : ((1 : alternatingGroup (Fin m)), (⟨b, hb⟩ : alternatingGroup (Fin m))) ∈ P :=
      hPtop ▸ Subgroup.mem_top _
    obtain ⟨x, hx, hxeq⟩ := hmemP
    have hxc1 : x c₁ = 1 := (Prod.ext_iff.1 hxeq).1
    have hxc2 : x c₂ = ⟨b, hb⟩ := (Prod.ext_iff.1 hxeq).2
    have hn : altIncl m r x ∈ commOf G := hx
    refine (mem_galPermGroup_Kx_h2 hs c₁ c₂ ⟨0, by omega⟩ hF₁₂ hK₀ hh₂₀ e₂' he₂' b).2 ?_
    have hxc1_coe : (altIncl m r x c₁ : Perm (Fin m)) = (1 : Perm (Fin m)) :=
      congrArg (fun t : alternatingGroup (Fin m) => (t : Perm (Fin m))) hxc1
    refine ⟨SemidirectProduct.inl (altIncl m r x), commOf_le hn, rfl, rfl,
      by simp [hxc1_coe], ?_⟩
    · change (x c₂ : Perm (Fin m)) = b; rw [hxc2]
  rw [Nat.card_congr (galPermGroupEquiv (h₂₀.toK K₀) ℂ e₂').toEquiv]
  have hle := Subgroup.card_le_of_le hAle
  have hcard360 : Nat.card (alternatingGroup (Fin m)) = 360 := by
    subst hm6; exact nat_card_alternating6
  omega

set_option maxHeartbeats 800000 in
/-- Setup data for the `m = 6` branch of `testPairLinkP`. -/
private lemma testPairLinkP_m6_step {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    {c₁ c₂ : Fin r} (_hne : c₁ ≠ c₂) (_hm6 : m = 6) :
    let a₁ := relApprox c₁
    let a₂ := relApprox c₂
    ∃ (hlen : a₁.length = m ∧ a₂.length = m) (F₁₂ K₀ : NFData) (h₁' h₂' h₂₀ : NFPoly),
      (joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O =
        (F₁₂, h₁', h₂') ∧
      (nf.primElt F₁₂ h₁' (a₁.getD 0 (0, 0))).run O = (K₀, (nf.primElt F₁₂ h₁' (a₁.getD 0 (0, 0))).run O |>.2) ∧
      h₂₀ = nfPolyLift ((nf.primElt F₁₂ h₁' (a₁.getD 0 (0, 0))).run O).2.1 h₂' ∧
      F₁₂.Valid ∧
      F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ ∧
      (h₁'.toK F₁₂).Monic ∧ (h₂'.toK F₁₂).Monic ∧
      h₁'.toC F₁₂ = ∏ x : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₁ x)) ∧
      h₂'.toC F₁₂ = ∏ y : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₂ y)) ∧
      K₀.Valid ∧
      K₀.field = (IntermediateField.adjoin F₁₂.field ({hs.θ c₁ ⟨0, by omega⟩} : Set ℂ)).restrictScalars ℚ ∧
      (h₂₀.toK K₀).Monic ∧ (h₂₀.toK K₀).Separable ∧
      h₂₀.toC K₀ = ∏ y : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₂ y)) ∧
      (∃ e₂ : Fin a₂.length ≃ (h₂₀.toK K₀).rootSet ℂ,
        LabelledBy (h₂₀.toK K₀) a₂ e₂ ∧
        ∀ i : Fin a₂.length, (e₂ i : ℂ) = hs.θ c₂ ⟨i.1, hlen.2 ▸ i.2⟩) := by
  obtain ⟨_, _, hlab₁₀, hsep₁⟩ := hs.rel_approx c₁
  obtain ⟨_, _, hlab₂₀, hsep₂⟩ := hs.rel_approx c₂
  have hlen1 : (relApprox c₁).length = m := hlab₁₀.1
  have hlen2 : (relApprox c₂).length = m := hlab₂₀.1
  have hj := joinBaseFieldsRefP_spec hO hnf (hs.base_valid c₁) (hs.base_valid c₂)
    (hs.rel_monic c₁) (hs.rel_monic c₂)
  rcases hJ : (joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O with
    ⟨F₁₂, h₁', h₂'⟩
  rw [hJ] at hj
  dsimp only at hj
  rcases hj with ⟨hF₁₂_val, hF₁₂_fld, hh₁_mon, hh₂_mon, hh₁_C_raw, hh₂_C_raw⟩
  have hh₁_C : h₁'.toC F₁₂ = ∏ x : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₁ x)) :=
    hh₁_C_raw.trans (hs.rel_splits c₁)
  have hh₂_C : h₂'.toC F₁₂ = ∏ y : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₂ y)) :=
    hh₂_C_raw.trans (hs.rel_splits c₂)
  have hh₁_irr : Irreducible (h₁'.toK F₁₂) :=
    irred_rel_over_F12 hs c₁ c₂ c₁ hF₁₂_fld hh₁_mon hh₁_C (Or.inl rfl)
  have hθ1_mem : hs.θ c₁ ⟨0, by omega⟩ ∈ (h₁'.toK F₁₂).rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne hh₁_mon.ne_zero, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, NFPoly.map_toK, hh₁_C, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp)
  have hθ1_sep : ∀ β ∈ (h₁'.toK F₁₂).rootSet ℂ, β ≠ hs.θ c₁ ⟨0, by omega⟩ →
      3 * ‖toC ((relApprox c₁).getD 0 (0, 0)) - hs.θ c₁ ⟨0, by omega⟩‖ <
        ‖hs.θ c₁ ⟨0, by omega⟩ - β‖ := by
    intro β hβ hneβ
    rw [Polynomial.mem_rootSet_of_ne hh₁_mon.ne_zero, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, NFPoly.map_toK, hh₁_C, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hβ
    obtain ⟨y, _, hy⟩ := hβ
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hy
    subst hy
    have hne0y' : (c₁, (⟨0, by omega⟩ : Fin m)) ≠ (c₁, y) := fun h =>
      hneβ (congrArg (hs.θ c₁) (Prod.ext_iff.1 h).2 |>.symm)
    simpa using hsep₁ c₁ ⟨0, by omega⟩ y hne0y'
  have hprim := (hnf O hO).1 F₁₂ h₁' ((relApprox c₁).getD 0 (0, 0))
    (hs.θ c₁ ⟨0, by omega⟩) hF₁₂_val hh₁_mon hh₁_irr hθ1_mem hθ1_sep
  rcases hP : (nf.primElt F₁₂ h₁' ((relApprox c₁).getD 0 (0, 0))).run O with ⟨K₀, p₂⟩
  rw [hP] at hprim
  dsimp only at hprim
  rcases hprim with ⟨hK₀_val, hK₀_fld, hemb, _⟩
  let h₂₀ := nfPolyLift p₂.1 h₂'
  have hh₂₀_C : h₂₀.toC K₀ = ∏ y : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₂ y)) := by
    rw [← hh₂_C]
    exact toC_nfPolyLift K₀ F₁₂ p₂.1 hemb h₂'
  have hh₂₀_mon : (h₂₀.toK K₀).Monic := by
    rw [← Polynomial.monic_map_iff (f := algebraMap K₀.field ℂ), NFPoly.map_toK, hh₂₀_C]
    exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hθ2_inj : Function.Injective (hs.θ c₂) := fun x y h =>
    (Prod.ext_iff.1 (hs.θ_inj (a₁ := (c₂, x)) (a₂ := (c₂, y)) h)).2
  have hh₂₀_sep : (h₂₀.toK K₀).Separable := separable_of_toC_prod hθ2_inj hh₂₀_C
  obtain ⟨e₂, he₂, hlab₂'⟩ := labelledBy_of_rootSet_prod hθ2_inj hh₂₀_C hh₂₀_mon.ne_zero hlen2
    (fun x y hxy => hsep₂ c₂ x y (fun h => hxy (Prod.ext_iff.1 h).2))
  exact ⟨⟨hlen1, hlen2⟩, F₁₂, K₀, h₁', h₂', h₂₀, rfl,
    by rw [hP], by rw [hP], hF₁₂_val, hF₁₂_fld, hh₁_mon, hh₂_mon, hh₁_C, hh₂_C,
    hK₀_val, hK₀_fld, hh₂₀_mon, hh₂₀_sep, hh₂₀_C, ⟨e₂, hlab₂', he₂⟩⟩

private lemma labelledBy_union_12 {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) {c₁ c₂ : Fin r} (hne : c₁ ≠ c₂)
    (hm6 : m = 6) (hlen1 : (relApprox c₁).length = m) (hlen2 : (relApprox c₂).length = m)
    {F₁₂ : NFData} {h₁' h₂' : NFPoly}
    (hh₁_mon : (h₁'.toK F₁₂).Monic) (hh₂_mon : (h₂'.toK F₁₂).Monic)
    (hh₁_C : h₁'.toC F₁₂ = ∏ x : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₁ x)))
    (hh₂_C : h₂'.toC F₁₂ = ∏ y : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₂ y))) :
    let h₁₂ := nfPolyMul h₁' h₂'
    let a₁₂ := relApprox c₁ ++ relApprox c₂
    let θ₁₂ : Fin 12 → ℂ := fun i =>
      if h : i.1 < 6 then hs.θ c₁ ⟨i.1, by omega⟩ else hs.θ c₂ ⟨i.1 - 6, by omega⟩
    (h₁₂.toK F₁₂).Separable ∧
    h₁₂.toC F₁₂ = ∏ i : Fin 12, (Polynomial.X - Polynomial.C (θ₁₂ i)) ∧
    ∃ (hlen12 : a₁₂.length = 12) (e₁₂ : Fin a₁₂.length ≃ (h₁₂.toK F₁₂).rootSet ℂ),
      LabelledBy (h₁₂.toK F₁₂) a₁₂ e₁₂ ∧
      ∀ i : Fin 12, (((finCongr hlen12).symm.trans e₁₂) i : ℂ) = θ₁₂ i := by
  intro h₁₂ a₁₂ θ₁₂
  have hlen12 : a₁₂.length = 12 := by simp [a₁₂, hlen1, hlen2, hm6]
  have hh₁₂_C : h₁₂.toC F₁₂ = ∏ i : Fin 12, (Polynomial.X - Polynomial.C (θ₁₂ i)) :=
    prod_X_sub_C_h12 hs c₁ c₂ hm6 F₁₂ h₁' h₂' hh₁_C hh₂_C θ₁₂ (fun _ => rfl)
  have hh₁₂_mon : (h₁₂.toK F₁₂).Monic := by rw [toK_nfPolyMul_field]; exact hh₁_mon.mul hh₂_mon
  let θ₁₂_len : Fin a₁₂.length → ℂ := fun i => θ₁₂ (finCongr hlen12 i)
  have hθ₁₂_inj : Function.Injective θ₁₂ := fun i j hij => by
    dsimp only [θ₁₂] at hij
    by_cases hi : i.1 < 6 <;> by_cases hj : j.1 < 6
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ)
        (Prod.ext_iff.1 (hs.θ_inj (a₁ := (c₁, ⟨i.1, by omega⟩)) (a₂ := (c₁, ⟨j.1, by omega⟩)) hij)).2)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd (Prod.ext_iff.1
        (hs.θ_inj (a₁ := (c₁, ⟨i.1, by omega⟩)) (a₂ := (c₂, ⟨j.1 - 6, by omega⟩)) hij)).1 hne
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd (Prod.ext_iff.1
        (hs.θ_inj (a₁ := (c₂, ⟨i.1 - 6, by omega⟩)) (a₂ := (c₁, ⟨j.1, by omega⟩)) hij)).1 hne.symm
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hpr := congrArg (Fin.val : Fin m → ℕ)
        (Prod.ext_iff.1 (hs.θ_inj (a₁ := (c₂, ⟨i.1 - 6, by omega⟩)) (a₂ := (c₂, ⟨j.1 - 6, by omega⟩)) hij)).2
      dsimp only at hpr; exact Fin.ext (by omega)
  have hθ₁₂_len_inj : Function.Injective θ₁₂_len := hθ₁₂_inj.comp (finCongr hlen12).injective
  have hh₁₂_C_len : h₁₂.toC F₁₂ = ∏ i : Fin a₁₂.length, (Polynomial.X - Polynomial.C (θ₁₂_len i)) := by
    rw [hh₁₂_C]; exact (Fintype.prod_equiv (finCongr hlen12) _ _ (fun _ => rfl)).symm
  have hh₁₂_sep : (h₁₂.toK F₁₂).Separable := separable_of_toC_prod hθ₁₂_len_inj hh₁₂_C_len
  obtain ⟨_, _, _, hsep₁⟩ := hs.rel_approx c₁
  obtain ⟨_, _, _, hsep₂⟩ := hs.rel_approx c₂
  have hsep12 : ∀ x y : Fin a₁₂.length, x ≠ y →
      3 * ‖toC (a₁₂.getD x.1 (0, 0)) - θ₁₂_len x‖ < ‖θ₁₂_len x - θ₁₂_len y‖ := by
    intro x y hxy
    have hlen_a1 : (relApprox c₁).length = 6 := by omega
    have ha_l : ∀ z : Fin a₁₂.length, z.1 < 6 →
        a₁₂.getD z.1 (0, 0) = (relApprox c₁).getD z.1 (0, 0) := fun z hz => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    have ha_r : ∀ z : Fin a₁₂.length, ¬ z.1 < 6 →
        a₁₂.getD z.1 (0, 0) = (relApprox c₂).getD (z.1 - 6) (0, 0) := fun z hz => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_a1, ← List.getD_eq_getElem?_getD]
    have hθ_l : ∀ z : Fin a₁₂.length, (hz : z.1 < 6) →
        θ₁₂_len z = hs.θ c₁ ⟨z.1, by omega⟩ := fun z hz => by
      dsimp only [θ₁₂_len, θ₁₂]
      split_ifs with h
      · rfl
      · exact absurd hz h
    have hθ_r : ∀ z : Fin a₁₂.length, (hz : ¬ z.1 < 6) →
        θ₁₂_len z = hs.θ c₂ ⟨z.1 - 6, by omega⟩ := fun z hz => by
      dsimp only [θ₁₂_len, θ₁₂]
      split_ifs with h
      · exact absurd h hz
      · rfl
    by_cases hx : x.1 < 6 <;> by_cases hy : y.1 < 6
    · rw [ha_l x hx, hθ_l x hx, hθ_l y hy]
      exact hsep₁ c₁ ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ (fun h => hxy (Fin.ext (by
        have := congrArg (Fin.val : Fin m → ℕ) (Prod.ext_iff.1 h).2; dsimp at this; exact this)))
    · rw [ha_l x hx, hθ_l x hx, hθ_r y hy]
      exact hsep₁ c₂ ⟨x.1, by omega⟩ ⟨y.1 - 6, by omega⟩ (fun h => hne (Prod.ext_iff.1 h).1)
    · rw [ha_r x hx, hθ_r x hx, hθ_l y hy]
      exact hsep₂ c₁ ⟨x.1 - 6, by omega⟩ ⟨y.1, by omega⟩ (fun h => hne.symm (Prod.ext_iff.1 h).1)
    · rw [ha_r x hx, hθ_r x hx, hθ_r y hy]
      exact hsep₂ c₂ ⟨x.1 - 6, by omega⟩ ⟨y.1 - 6, by omega⟩ (fun h => hxy (Fin.ext (by
        have := congrArg (Fin.val : Fin m → ℕ) (Prod.ext_iff.1 h).2; dsimp at this; omega)))
  obtain ⟨e₁₂, he₁₂, hlab₁₂⟩ :=
    labelledBy_of_rootSet_prod hθ₁₂_len_inj hh₁₂_C_len hh₁₂_mon.ne_zero rfl hsep12
  refine ⟨hh₁₂_sep, hh₁₂_C, hlen12, e₁₂, hlab₁₂, fun i => ?_⟩
  change (e₁₂ ((finCongr hlen12).symm i) : ℂ) = θ₁₂ i
  rw [he₁₂]
  simp [θ₁₂_len]

set_option maxHeartbeats 800000 in
/-- **Soundness of `testPairLinkP` in the `m = 6` branch.** -/
theorem testPairLinkP_m6_sound {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    {c₁ c₂ : Fin r} (hne : c₁ ≠ c₂) (hm6 : m = 6)
    {iso : LinkAut m}
    (hrun : (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).run O = some iso) :
    Linked (commOfAlt G) c₁ c₂ ∧ LinkAutValid iso ∧
      ∀ n ∈ commOf G, (n c₂ : Perm (Fin m)) = linkApply iso (n c₁) := by
  obtain ⟨⟨hlen1, hlen2⟩, F₁₂, K₀, h₁', h₂', h₂₀, hJ_eq, hP_eq, hh₂₀_eq,
    hF₁₂_val, hF₁₂_fld, hh₁_mon, hh₂_mon, hh₁_C, hh₂_C, hK₀_val, hK₀_fld, hh₂₀_mon, hh₂₀_sep,
    hh₂₀_C, ⟨e₂, hlab₂, he₂⟩⟩ := testPairLinkP_m6_step hO hnf hs hne hm6
  have hlen12 : ((relApprox c₁) ++ (relApprox c₂)).length = 12 := by simp [hlen1, hlen2, hm6]
  let e₂' : Fin m ≃ (h₂₀.toK K₀).rootSet ℂ := (finCongr hlen2).symm.trans e₂
  have he₂' : ∀ y : Fin m, (e₂' y : ℂ) = hs.θ c₂ y := fun y => by
    change (e₂ ⟨y.1, by omega⟩ : ℂ) = hs.θ c₂ y; exact he₂ ⟨y.1, by omega⟩
  unfold testPairLinkP at hrun
  simp only [hne, hs.hm, hlen1, hlen2, and_self, ↓reduceIte, ↓reduceDIte] at hrun
  rw [Prog.run_bind, hJ_eq] at hrun; dsimp only at hrun
  rw [Prog.run_bind, hP_eq] at hrun; dsimp only at hrun
  simp only [hm6, ↓reduceDIte] at hrun
  rw [← hh₂₀_eq, Prog.run_bind] at hrun
  have hlnk : Linked (commOfAlt G) c₁ c₂ := by
    by_contra hnot
    have hgt := not_linked_m6_card_gt_120 hs hne hm6 hF₁₂_fld hK₀_fld hh₂₀_C e₂' he₂' hnot
    have hnone := (landauLabRel_spec hO hK₀_val hh₂₀_sep hlab₂ (by omega)).2 hgt
    rw [hnone] at hrun
    simp at hrun
  obtain ⟨φ, hφ⟩ := hlnk
  cases hlan1 : (landauLabRelP K₀ h₂₀ (relApprox c₂) 120).run O with
  | none => rw [hlan1] at hrun; simp at hrun
  | some _ =>
    rw [hlan1] at hrun; dsimp only at hrun
    simp only [hlen12, ↓reduceDIte] at hrun
    set h₁₂ := nfPolyMul h₁' h₂'
    set a₁₂ := relApprox c₁ ++ relApprox c₂
    let θ₁₂ : Fin 12 → ℂ := fun i =>
      if h : i.1 < 6 then hs.θ c₁ ⟨i.1, by omega⟩ else hs.θ c₂ ⟨i.1 - 6, by omega⟩
    obtain ⟨hh₁₂_sep, hh₁₂_C, hlen12', e₁₂, hlab₁₂, he₁₂'⟩ :=
      labelledBy_union_12 hs hne hm6 hlen1 hlen2 hh₁_mon hh₂_mon hh₁_C hh₂_C
    let e₁₂' : Fin 12 ≃ (h₁₂.toK F₁₂).rootSet ℂ := (finCongr hlen12').symm.trans e₁₂
    have hcle := card_gal_m6_le hs hne hm6 hF₁₂_fld hK₀_fld θ₁₂ (fun _ => rfl) hh₁₂_C e₁₂' he₁₂'
      hh₂₀_C e₂' he₂' ⟨φ, hφ⟩
    obtain ⟨g₁₂, hlan2, hg₁₂_gen⟩ := (landauLabRel_spec hO hF₁₂_val hh₁₂_sep hlab₁₂ (by omega)).1 hcle.2
    rw [Prog.run_bind, hlan2] at hrun; dsimp only at hrun
    simp only [Prog.run_bind] at hrun
    set m₁₂ := (derivedSubgroupP a₁₂.length g₁₂).run O
    set m₁₂' := m₁₂.map (Equiv.permCongr (finCongr hlen12'))
    set elems := bfsGroupElems 360 m₁₂'
    set tbl := elems.map fun π => (restrictPerm6L π, restrictPerm6R π)
    have : Fact (((h₁₂.toK F₁₂).map (algebraMap F₁₂.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    have hm₁₂'_gen : genGroup m₁₂' =
        ⁅galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂', galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂'⁆ := by
      have hder := (derivedSubgroupP_spec O a₁₂.length g₁₂).1
      change genGroup (m₁₂.map (permCongrHom (finCongr hlen12'))) = _
      rw [genGroup_map_hom, hder, hg₁₂_gen, subgroup_map_commutator,
        galPermGroup_map_permCongrHom]
    let φ6 := (altCongr6 hm6).symm.trans (φ.trans (altCongr6 hm6))
    have hgr : genGroup m₁₂' = graph6Subgroup φ6 := by
      rw [hm₁₂'_gen]
      exact linked_m6_commutator_eq hs hne hm6 hF₁₂_fld θ₁₂ (fun _ => rfl) hh₁₂_C e₁₂' he₁₂' hφ
    have hcard_elems : Nat.card (genGroup m₁₂') = 360 := by
      rw [hgr]; exact card_graph6Subgroup φ6
    obtain ⟨_, _, _, helem_iff⟩ := bfsGroupElems_spec (cap := 360) (by decide) m₁₂' hcard_elems
    have htbl_cond : (tbl.length == 360) = true := by
      by_contra hne360
      simp only [hne360, ↓reduceIte] at hrun
      simp at hrun
    simp only [htbl_cond, ↓reduceIte] at hrun
    injection hrun with hiso
    subst hiso
    have hlink_all : ∀ t : alternatingGroup (Fin m),
        (φ t : Perm (Fin m)) = linkApply (LinkAut.table6 hm6 tbl) t.1 := by
      intro t
      let t₆ : alternatingGroup (Fin 6) := altCongr6 hm6 t
      have hmem_ele : pairPerm6Hom (t₆.1, (φ6 t₆).1) ∈ elems := by
        rw [helem_iff, hgr]; exact ⟨t₆, rfl⟩
      have hmem_tbl : (t₆.1, (φ6 t₆).1) ∈ tbl := by
        refine List.mem_map.2 ⟨pairPerm6Hom (t₆.1, (φ6 t₆).1), hmem_ele, ?_⟩
        rw [restrictPerm6L_pairPerm6Hom, restrictPerm6R_pairPerm6Hom]
      have hfind_ne : tbl.find? (fun p => decide (p.1 = t₆.1)) ≠ none := by
        intro hno
        have hf := List.find?_eq_none.1 hno (t₆.1, (φ6 t₆).1) hmem_tbl
        simp at hf
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hfind_ne
      have hpmem : p ∈ tbl := List.mem_of_find?_eq_some hp
      have hpeq : p.1 = t₆.1 :=
        of_decide_eq_true (List.find?_some (p := fun p : Perm (Fin 6) × Perm (Fin 6) => decide (p.1 = t₆.1)) hp)
      obtain ⟨π, hπ, hπ_eq⟩ := List.mem_map.1 hpmem
      have hπ_gr : π ∈ graph6Subgroup φ6 := hgr ▸ (helem_iff π).1 hπ
      obtain ⟨s₆, rfl⟩ := hπ_gr
      have hpeq2 : p = (s₆.1, (φ6 s₆).1) := by
        rw [← hπ_eq, restrictPerm6L_pairPerm6Hom, restrictPerm6R_pairPerm6Hom]
      have hs_eq : s₆ = t₆ := Subtype.ext (by rw [← hpeq, hpeq2])
      have hp2 : p.2 = (φ6 t₆).1 := by rw [hpeq2, hs_eq]
      have hp' : List.find? (fun p : Perm (Fin 6) × Perm (Fin 6) =>
          decide (p.1 = Equiv.permCongr (finCongr hm6) t.1)) tbl = some p := hp
      dsimp only [linkApply]
      rw [hp', Option.map_some, Option.getD_some, hp2]
      symm
      change Equiv.permCongr (finCongr hm6).symm ((altCongr6 hm6 (φ ((altCongr6 hm6).symm (altCongr6 hm6 t)))).1) = _
      rw [(altCongr6 hm6).symm_apply_apply t]
      change Equiv.permCongr (finCongr hm6).symm (Equiv.permCongr (finCongr hm6) (φ t).1) = (φ t).1
      ext x; simp [Equiv.permCongr_apply]
    refine ⟨⟨φ, hφ⟩, ⟨φ, hlink_all⟩, fun n hn => ?_⟩
    obtain ⟨x, hx, hxeq⟩ := exists_lift (G := G) hn
    have h1 : (n c₁ : Perm (Fin m)) = (x c₁ : Perm (Fin m)) := by
      have := congrFun hxeq c₁; simpa [altIncl_apply] using this.symm
    have h2 : (n c₂ : Perm (Fin m)) = (x c₂ : Perm (Fin m)) := by
      have := congrFun hxeq c₂; simpa [altIncl_apply] using this.symm
    rw [h2, hφ x hx, h1]
    exact hlink_all (x c₁)

set_option maxHeartbeats 800000 in
/-- **Completeness of `testPairLinkP` in the `m = 6` branch.** -/
theorem testPairLinkP_m6_complete {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    {c₁ c₂ : Fin r} (hne : c₁ ≠ c₂) (hm6 : m = 6)
    (hlnk : Linked (commOfAlt G) c₁ c₂) :
    ∃ iso, (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).run O = some iso := by
  obtain ⟨⟨hlen1, hlen2⟩, F₁₂, K₀, h₁', h₂', h₂₀, hJ_eq, hP_eq, hh₂₀_eq,
    hF₁₂_val, hF₁₂_fld, hh₁_mon, hh₂_mon, hh₁_C, hh₂_C, hK₀_val, hK₀_fld, hh₂₀_mon, hh₂₀_sep,
    hh₂₀_C, ⟨e₂, hlab₂, he₂⟩⟩ := testPairLinkP_m6_step hO hnf hs hne hm6
  have hlen12 : ((relApprox c₁) ++ (relApprox c₂)).length = 12 := by simp [hlen1, hlen2, hm6]
  let e₂' : Fin m ≃ (h₂₀.toK K₀).rootSet ℂ := (finCongr hlen2).symm.trans e₂
  have he₂' : ∀ y : Fin m, (e₂' y : ℂ) = hs.θ c₂ y := fun y => by
    change (e₂ ⟨y.1, by omega⟩ : ℂ) = hs.θ c₂ y; exact he₂ ⟨y.1, by omega⟩
  obtain ⟨φ, hφ⟩ := hlnk
  set h₁₂ := nfPolyMul h₁' h₂'
  set a₁₂ := relApprox c₁ ++ relApprox c₂
  let θ₁₂ : Fin 12 → ℂ := fun i =>
    if h : i.1 < 6 then hs.θ c₁ ⟨i.1, by omega⟩ else hs.θ c₂ ⟨i.1 - 6, by omega⟩
  obtain ⟨hh₁₂_sep, hh₁₂_C, hlen12', e₁₂, hlab₁₂, he₁₂'⟩ :=
    labelledBy_union_12 hs hne hm6 hlen1 hlen2 hh₁_mon hh₂_mon hh₁_C hh₂_C
  let e₁₂' : Fin 12 ≃ (h₁₂.toK F₁₂).rootSet ℂ := (finCongr hlen12').symm.trans e₁₂
  have hcle := card_gal_m6_le hs hne hm6 hF₁₂_fld hK₀_fld θ₁₂ (fun _ => rfl) hh₁₂_C e₁₂' he₁₂'
    hh₂₀_C e₂' he₂' ⟨φ, hφ⟩
  obtain ⟨g₁, hlan1, _⟩ := (landauLabRel_spec hO hK₀_val hh₂₀_sep hlab₂ (by omega)).1 hcle.1
  obtain ⟨g₁₂, hlan2, hg₁₂_gen⟩ := (landauLabRel_spec hO hF₁₂_val hh₁₂_sep hlab₁₂ (by omega)).1 hcle.2
  set m₁₂ := (derivedSubgroupP a₁₂.length g₁₂).run O
  set m₁₂' := m₁₂.map (Equiv.permCongr (finCongr hlen12'))
  set elems := bfsGroupElems 360 m₁₂'
  set tbl := elems.map fun π => (restrictPerm6L π, restrictPerm6R π)
  have : Fact (((h₁₂.toK F₁₂).map (algebraMap F₁₂.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hm₁₂'_gen : genGroup m₁₂' =
      ⁅galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂', galPermGroup (h₁₂.toK F₁₂) ℂ e₁₂'⁆ := by
    have hder := (derivedSubgroupP_spec O a₁₂.length g₁₂).1
    change genGroup (m₁₂.map (permCongrHom (finCongr hlen12'))) = _
    rw [genGroup_map_hom, hder, hg₁₂_gen, subgroup_map_commutator,
      galPermGroup_map_permCongrHom]
  let φ6 := (altCongr6 hm6).symm.trans (φ.trans (altCongr6 hm6))
  have hgr : genGroup m₁₂' = graph6Subgroup φ6 := by
    rw [hm₁₂'_gen]
    exact linked_m6_commutator_eq hs hne hm6 hF₁₂_fld θ₁₂ (fun _ => rfl) hh₁₂_C e₁₂' he₁₂' hφ
  have hcard_elems : Nat.card (genGroup m₁₂') = 360 := by
    rw [hgr]; exact card_graph6Subgroup φ6
  have helem_len : elems.length = 360 := (bfsGroupElems_spec (cap := 360) (by decide) m₁₂' hcard_elems).2.2.1
  have htbl_len : (tbl.length == 360) = true := by simp [tbl, List.length_map, helem_len]
  refine ⟨LinkAut.table6 hm6 tbl, ?_⟩
  unfold testPairLinkP
  simp only [hne, hs.hm, hlen1, hlen2, and_self, ↓reduceIte, ↓reduceDIte]
  rw [Prog.run_bind, hJ_eq]; dsimp only
  rw [Prog.run_bind, hP_eq]; dsimp only
  simp only [hm6, ↓reduceDIte]
  rw [← hh₂₀_eq, Prog.run_bind, hlan1]; dsimp only
  simp only [hlen12', ↓reduceDIte]
  rw [Prog.run_bind, hlan2]; dsimp only
  rw [Prog.run_bind]
  split_ifs with h360
  · simp only [Prog.run_bind, Prog.run_pure']
    rfl
  · exact absurd htbl_len h360

end LinkingM6

end GaloisGroups.E2E.Primitive
