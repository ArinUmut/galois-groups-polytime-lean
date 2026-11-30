import Mathlib
import GaloisGroups.E2E.Galois.Lemma23
import GaloisGroups.E2E.Galois.Labels
import GaloisGroups.E2E.Cameron.Certify
import GaloisGroups.E2E.CameronGalois.Action

/-!
# The Galois translations of Lemma 3.5 (inventory C.12, C.14)

Let `L/K` be a finite Galois extension (in the paper `K = ℚ` and `L` the splitting field of `f`),
`ρ : Gal(L/K) →* S_m ≀ S_r` injective (the action of `G` on the sets `W_{c,x}`, §3.3), and
`θ : [r] × [m] → L`, `η : [r] → L` injective and equivariant: `σ(θ_p) = θ_{ρ(σ) p}` and
`σ(η_c) = η_{ρ(σ) c}` (`CoordSetting`). Write `G = ρ(Gal(L/K))`.

* `L_top = K(η_1, …, η_r)` is the fixed field of the kernel `N` of the top action
  (`fixingSubgroup_Ltop`, `Ltop_eq_fixedField`); `condC_iff`: condition (c) of Lemma 3.5 ("`h` does
  not split into linear factors over `L_top`", i.e. some `θ_p ∉ L_top`) is `CondC G`.
* `F_c = K(η_c)` is the fixed field of the stabilizer `G_c` (`fixingSubgroup_Fc`); the coordinate
  polynomial `h_c = ∏_x (X - θ_{c,x})` has coefficients in `F_c` (`hc`, `map_hc`), its roots are
  labelled by `x ↦ θ_{c,x}` (`ec`), and `Gal(h_c/F_c) = π_c(G_c)` on these labels
  (`mem_galPermGroup_hc`); `condA_iff`: condition (a) of Lemma 3.5 is `CondA G`.
-/

namespace GaloisGroups

open Polynomial IntermediateField Equiv

/-- The data of §3.3 in a Galois extension `L/K`: the embedding `ρ` of `Gal(L/K)` into
`S_m ≀ S_r`, and the injective equivariant values `θ_{c,x}` and `η_c`. -/
structure CoordSetting (K L : Type*) [Field K] [Field L] [Algebra K L] (m r : ℕ) where
  ρ : Gal(L/K) →* Wr m r
  ρ_inj : Function.Injective ρ
  θ : Fin r × Fin m → L
  θ_inj : Function.Injective θ
  θ_eq : ∀ σ p, θ (Wr.blockAct (ρ σ) p) = σ (θ p)
  η : Fin r → L
  η_inj : Function.Injective η
  η_eq : ∀ σ c, η ((ρ σ).right c) = σ (η c)

namespace CoordSetting

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m r : ℕ} (D : CoordSetting K L m r)

/-- The group `G ≤ S_m ≀ S_r`. -/
def G : Subgroup (Wr m r) := D.ρ.range

/-- The kernel `N` of the action on the coordinates. -/
def topKer : Subgroup Gal(L/K) := ((SemidirectProduct.rightHom).comp D.ρ).ker

theorem mem_topKer {σ : Gal(L/K)} : σ ∈ D.topKer ↔ (D.ρ σ).right = 1 := Iff.rfl

/-- `L_top = K(η_1, …, η_r)`, the splitting field of `∏_c (X - η_c)`. -/
def Ltop : IntermediateField K L := adjoin K (Set.range D.η)

/-- `F_c = K(η_c)`. -/
def Fc (c : Fin r) : IntermediateField K L := adjoin K {D.η c}

theorem θ_eq_of_right (σ : Gal(L/K)) {c : Fin r} (hc : (D.ρ σ).right c = c) (x : Fin m) :
    σ (D.θ (c, x)) = D.θ (c, (D.ρ σ).left c x) := by
  rw [← D.θ_eq]
  simp [Wr.blockAct, hc]

theorem fixingSubgroup_Ltop : D.Ltop.fixingSubgroup = D.topKer := by
  ext σ
  rw [Ltop, GaloisGroups.fixingSubgroup_adjoin, _root_.mem_fixingSubgroup_iff,
    Set.forall_mem_range, mem_topKer]
  constructor
  · intro h
    exact Equiv.ext fun c => D.η_inj ((D.η_eq σ c).trans (h c))
  · intro h c
    change σ (D.η c) = D.η c
    rw [← D.η_eq, h]
    rfl

theorem fixingSubgroup_Fc (c : Fin r) (σ : Gal(L/K)) :
    σ ∈ (D.Fc c).fixingSubgroup ↔ (D.ρ σ).right c = c := by
  rw [Fc, GaloisGroups.fixingSubgroup_adjoin, _root_.mem_fixingSubgroup_iff,
    Set.forall_mem_singleton]
  change σ (D.η c) = D.η c ↔ _
  rw [← D.η_eq]
  exact D.η_inj.eq_iff

variable [FiniteDimensional K L] [IsGalois K L]

/-- **`L_top` is the fixed field of `N`** (proof of Lemma 3.5). -/
theorem Ltop_eq_fixedField : D.Ltop = fixedField D.topKer := by
  rw [← D.fixingSubgroup_Ltop, IsGalois.fixedField_fixingSubgroup]

/-- **Condition (c) of Lemma 3.5.** `h = ∏_p (X - θ_p)` fails to split into linear factors over
`L_top` (some root `θ_p` lies outside `L_top`) iff the kernel of the top action is nontrivial. -/
theorem condC_iff (hm : 0 < m) : CondC D.G ↔ ¬ ∀ p, D.θ p ∈ D.Ltop := by
  rw [Ltop_eq_fixedField]
  constructor
  · rintro ⟨w, ⟨σ, rfl⟩, hw1, hne⟩ hall
    apply hne
    have h1 : D.ρ σ = 1 := Wr.blockAct_injective hm fun p => by
      apply D.θ_inj
      rw [D.θ_eq, Wr.blockAct_one]
      exact (mem_fixedField_iff _ _).1 (hall p) σ hw1
    exact h1
  · intro hnot
    by_contra hC
    apply hnot
    intro p
    rw [mem_fixedField_iff]
    intro σ hσ
    have h1 : D.ρ σ = 1 := by
      by_contra hne
      exact hC ⟨_, ⟨σ, rfl⟩, hσ, hne⟩
    rw [← D.θ_eq, h1, Wr.blockAct_one]

/-! ### The coordinate polynomial and condition (a) -/

/-- `h_c = ∏_x (X - θ_{c,x})` over `L`. -/
noncomputable def hcL (c : Fin r) : L[X] := ∏ x : Fin m, (X - Polynomial.C (D.θ (c, x)))

omit [FiniteDimensional K L] [IsGalois K L] in
theorem hcL_map (c : Fin r) (σ : Gal(L/K)) (hσ : (D.ρ σ).right c = c) :
    (D.hcL c).map (σ : L →+* L) = D.hcL c := by
  rw [hcL, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
  exact Fintype.prod_equiv ((D.ρ σ).left c) _ _ fun x => by rw [D.θ_eq_of_right σ hσ]

theorem exists_hc (c : Fin r) :
    ∃ q : (D.Fc c)[X], q.map (algebraMap (D.Fc c) L) = D.hcL c := by
  have hmem : D.hcL c ∈ lifts (algebraMap (D.Fc c) L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have hn : (D.hcL c).coeff n ∈ D.Fc c := by
      rw [← IsGalois.fixedField_fixingSubgroup (D.Fc c), mem_fixedField_iff]
      intro σ hσ
      have h := congrArg (fun R : L[X] => R.coeff n)
        (D.hcL_map c σ ((D.fixingSubgroup_Fc c σ).1 hσ))
      simpa only [coeff_map, RingHom.coe_coe] using h
    exact ⟨⟨_, hn⟩, rfl⟩
  exact (mem_lifts _).1 hmem

/-- **`h_c ∈ F_c[X]`** (§3.3). -/
noncomputable def hc (c : Fin r) : (D.Fc c)[X] := (D.exists_hc c).choose

theorem map_hc (c : Fin r) : (D.hc c).map (algebraMap (D.Fc c) L) = D.hcL c :=
  (D.exists_hc c).choose_spec

omit [FiniteDimensional K L] [IsGalois K L] in
theorem hcL_monic (c : Fin r) : (D.hcL c).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem hc_monic (c : Fin r) : (D.hc c).Monic :=
  monic_map_iff.1 (D.map_hc c ▸ D.hcL_monic c)

omit [FiniteDimensional K L] [IsGalois K L] in
theorem hcL_splits (c : Fin r) : (D.hcL c).Splits :=
  Splits.prod fun _ _ => Splits.X_sub_C _

instance hc_fact (c : Fin r) : Fact (((D.hc c).map (algebraMap (D.Fc c) L)).Splits) :=
  ⟨by rw [map_hc]; exact D.hcL_splits c⟩

theorem aeval_hc (c : Fin r) (a : L) :
    aeval a (D.hc c) = ∏ x : Fin m, (a - D.θ (c, x)) := by
  rw [aeval_def, eval₂_eq_eval_map, map_hc, hcL, eval_prod]
  simp

theorem mem_rootSet_hc (c : Fin r) (a : L) :
    a ∈ (D.hc c).rootSet L ↔ ∃ x, a = D.θ (c, x) := by
  rw [mem_rootSet, aeval_hc, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨(D.hc_monic c).ne_zero, h⟩⟩

/-- The labelling `x ↦ θ_{c,x}` of the roots of `h_c`. -/
noncomputable def ec (c : Fin r) : Fin m ≃ (D.hc c).rootSet L :=
  Equiv.ofBijective (fun x => ⟨D.θ (c, x), (D.mem_rootSet_hc c _).2 ⟨x, rfl⟩⟩)
    ⟨fun x y h => by
      have h' := D.θ_inj (congrArg Subtype.val h)
      exact (Prod.ext_iff.1 h').2,
     fun a => by
      obtain ⟨x, hx⟩ := (D.mem_rootSet_hc c a).1 a.2
      exact ⟨x, Subtype.ext hx.symm⟩⟩

@[simp] theorem ec_val (c : Fin r) (x : Fin m) : (D.ec c x : L) = D.θ (c, x) := rfl

/-- **`Gal(h_c/F_c) = π_c(G_c)`** (proof of Lemma 3.5), on the labels `x ↦ θ_{c,x}`. -/
theorem mem_galPermGroup_hc (c : Fin r) (π : Perm (Fin m)) :
    π ∈ galPermGroup (D.hc c) L (D.ec c) ↔ ∃ w ∈ D.G, w.right c = c ∧ w.left c = π := by
  rw [mem_galPermGroup_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨φ, rfl⟩ := Gal.restrict_surjective (D.hc c) L τ
    set σ : Gal(L/K) := φ.restrictScalars K
    have hσ : σ ∈ (D.Fc c).fixingSubgroup := ((D.Fc c).fixingSubgroupEquiv).symm φ |>.2
    have hright := (D.fixingSubgroup_Fc c σ).1 hσ
    refine ⟨D.ρ σ, ⟨σ, rfl⟩, hright, Equiv.ext fun x => ?_⟩
    have h := congrArg Subtype.val (hτ x)
    rw [Gal.restrict_smul, ec_val, ec_val] at h
    have h2 : σ (D.θ (c, x)) = D.θ (c, π x) := h
    rw [D.θ_eq_of_right σ hright] at h2
    exact (Prod.ext_iff.1 (D.θ_inj h2)).2
  · rintro ⟨_, ⟨σ, rfl⟩, hright, hleft⟩
    have hσ : σ ∈ (D.Fc c).fixingSubgroup := (D.fixingSubgroup_Fc c σ).2 hright
    refine ⟨Gal.restrict (D.hc c) L ((D.Fc c).fixingSubgroupEquiv ⟨σ, hσ⟩), fun x => ?_⟩
    apply Subtype.ext
    rw [Gal.restrict_smul, ec_val, ec_val]
    change σ (D.θ (c, x)) = _
    rw [D.θ_eq_of_right σ hright, hleft]

/-- **Condition (a) of Lemma 3.5**: `Gal(h_c/F_c) ⊇ A_m` for every `c` iff `CondA G`. -/
theorem condA_iff :
    CondA D.G ↔ ∀ c, alternatingGroup (Fin m) ≤ galPermGroup (D.hc c) L (D.ec c) := by
  constructor
  · intro hA c t ht
    obtain ⟨w, hw, h1, h2⟩ := hA c t ht
    exact (D.mem_galPermGroup_hc c t).2 ⟨w, hw, h1, h2⟩
  · intro h c t ht
    exact (D.mem_galPermGroup_hc c t).1 (h c ht)

/-! ### Condition (b) -/

/-- `E_{c,c'} = K(η_{c'}, θ_{c,x_1}, …, θ_{c,x_4})`. -/
def Ecc (c c' : Fin r) (x : Fin 4 ↪ Fin m) : IntermediateField K L :=
  adjoin K (insert (D.η c') (Set.range fun i => D.θ (c, x i)))

omit [FiniteDimensional K L] [IsGalois K L] in
/-- `Gal(L/E_{c,c'})` is `H = G_{c'} ∩ G_{(c,x_1)} ∩ ⋯ ∩ G_{(c,x_4)}`. -/
theorem fixingSubgroup_Ecc (c c' : Fin r) (x : Fin 4 ↪ Fin m) (σ : Gal(L/K)) :
    σ ∈ (D.Ecc c c' x).fixingSubgroup ↔
      (D.ρ σ).right c' = c' ∧ (D.ρ σ).right c = c ∧ ∀ i, (D.ρ σ).left c (x i) = x i := by
  rw [Ecc, GaloisGroups.fixingSubgroup_adjoin, _root_.mem_fixingSubgroup_iff,
    Set.forall_mem_insert, Set.forall_mem_range]
  change (σ (D.η c') = D.η c' ∧ ∀ i, σ (D.θ (c, x i)) = D.θ (c, x i)) ↔ _
  rw [← D.η_eq, D.η_inj.eq_iff]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun ⟨h1, h2⟩ i => ?_⟩
  · have h0 := h 0
    rw [← D.θ_eq, D.θ_inj.eq_iff] at h0
    have hc : (D.ρ σ).right c = c := congrArg Prod.fst h0
    refine ⟨hc, fun i => ?_⟩
    have hi := h i
    rw [D.θ_eq_of_right σ hc, D.θ_inj.eq_iff] at hi
    exact congrArg Prod.snd hi
  · rw [D.θ_eq_of_right σ h1, h2]

/-- A polynomial over `L` fixed by `Gal(L/E)` has coefficients in `E`. -/
theorem exists_lift_of_fixed (E : IntermediateField K L) (P : L[X])
    (hP : ∀ σ ∈ E.fixingSubgroup, P.map ((σ : Gal(L/K)) : L →+* L) = P) :
    ∃ q : E[X], q.map (algebraMap E L) = P := by
  have hmem : P ∈ lifts (algebraMap E L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have hn : P.coeff n ∈ E := by
      rw [← IsGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
      intro σ hσ
      have h := congrArg (fun R : L[X] => R.coeff n) (hP σ hσ)
      simpa only [coeff_map, RingHom.coe_coe] using h
    exact ⟨⟨_, hn⟩, rfl⟩
  exact (mem_lifts _).1 hmem

theorem exists_hcE (c c' : Fin r) (x : Fin 4 ↪ Fin m) :
    ∃ q : (D.Ecc c c' x)[X], q.map (algebraMap (D.Ecc c c' x) L) = D.hcL c' :=
  exists_lift_of_fixed _ _ fun σ hσ => D.hcL_map c' σ ((D.fixingSubgroup_Ecc c c' x σ).1 hσ).1

/-- `h_{c'}` over `E_{c,c'}`. -/
noncomputable def hcE (c c' : Fin r) (x : Fin 4 ↪ Fin m) : (D.Ecc c c' x)[X] :=
  (D.exists_hcE c c' x).choose

theorem map_hcE (c c' : Fin r) (x : Fin 4 ↪ Fin m) :
    (D.hcE c c' x).map (algebraMap (D.Ecc c c' x) L) = D.hcL c' :=
  (D.exists_hcE c c' x).choose_spec

theorem hcE_monic (c c' : Fin r) (x : Fin 4 ↪ Fin m) : (D.hcE c c' x).Monic :=
  monic_map_iff.1 (D.map_hcE c c' x ▸ D.hcL_monic c')

instance hcE_fact (c c' : Fin r) (x : Fin 4 ↪ Fin m) :
    Fact (((D.hcE c c' x).map (algebraMap (D.Ecc c c' x) L)).Splits) :=
  ⟨by rw [map_hcE]; exact D.hcL_splits c'⟩

theorem aeval_hcE (c c' : Fin r) (x : Fin 4 ↪ Fin m) (a : L) :
    aeval a (D.hcE c c' x) = ∏ y : Fin m, (a - D.θ (c', y)) := by
  rw [aeval_def, eval₂_eq_eval_map, map_hcE, hcL, eval_prod]
  simp

theorem θ_mem_rootSet_hcE (c c' : Fin r) (x : Fin 4 ↪ Fin m) (y : Fin m) :
    D.θ (c', y) ∈ (D.hcE c c' x).rootSet L := by
  rw [mem_rootSet, aeval_hcE]
  exact ⟨(D.hcE_monic c c' x).ne_zero,
    Finset.prod_eq_zero (Finset.mem_univ y) (sub_self _)⟩

/-- **Condition (b) of Lemma 3.5, one instance.** `h_{c'}` is irreducible over `E_{c,c'}` iff
`H = G_{c'} ∩ G_{(c,x_1)} ∩ ⋯ ∩ G_{(c,x_4)}` is transitive on the coordinate `c'`. -/
theorem irreducible_hcE_iff (c c' : Fin r) (x : Fin 4 ↪ Fin m) :
    Irreducible (D.hcE c c' x) ↔ ∀ y y' : Fin m, ∃ w ∈ D.G, w.right c = c ∧ w.right c' = c' ∧
      (∀ i, w.left c (x i) = x i) ∧ w.left c' y = y' := by
  set E := D.Ecc c c' x
  constructor
  · intro hirr y y'
    have htr := Gal.galAction_isPretransitive (D.hcE c c' x) L hirr
    obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (D.hcE c c' x).Gal
      (⟨D.θ (c', y), D.θ_mem_rootSet_hcE c c' x y⟩ : (D.hcE c c' x).rootSet L)
      ⟨D.θ (c', y'), D.θ_mem_rootSet_hcE c c' x y'⟩
    obtain ⟨φ, rfl⟩ := Gal.restrict_surjective (D.hcE c c' x) L τ
    set σ : Gal(L/K) := φ.restrictScalars K
    have hσ : σ ∈ E.fixingSubgroup := (E.fixingSubgroupEquiv).symm φ |>.2
    obtain ⟨h1, h2, h3⟩ := (D.fixingSubgroup_Ecc c c' x σ).1 hσ
    refine ⟨D.ρ σ, ⟨σ, rfl⟩, h2, h1, h3, ?_⟩
    have h := congrArg Subtype.val hτ
    rw [Gal.restrict_smul] at h
    have h4 : σ (D.θ (c', y)) = D.θ (c', y') := h
    rw [D.θ_eq_of_right σ h1] at h4
    exact (Prod.ext_iff.1 (D.θ_inj h4)).2
  · intro htr
    set y₀ : Fin m := x 0
    set a : L := D.θ (c', y₀)
    have hint : IsIntegral E a := (Algebra.IsIntegral.isIntegral (R := K) a).tower_top
    set μ := minpoly E a
    have h1 : μ ∣ D.hcE c c' x := by
      apply minpoly.dvd
      rw [aeval_hcE]
      exact Finset.prod_eq_zero (Finset.mem_univ y₀) (sub_self _)
    have hroot : ∀ y, X - Polynomial.C (D.θ (c', y)) ∣ μ.map (algebraMap E L) := by
      intro y
      obtain ⟨_, ⟨σ, rfl⟩, hc, hc', hx, hy⟩ := htr y₀ y
      have hσ : σ ∈ E.fixingSubgroup := (D.fixingSubgroup_Ecc c c' x σ).2 ⟨hc', hc, hx⟩
      set φ : Gal(L/E) := E.fixingSubgroupEquiv ⟨σ, hσ⟩
      have hφa : φ a = D.θ (c', y) := by
        change σ (D.θ (c', y₀)) = _
        rw [D.θ_eq_of_right σ hc', hy]
      rw [dvd_iff_isRoot, IsRoot.def, eval_map_algebraMap, ← hφa]
      exact minpoly.aeval_algHom (f := φ.toAlgHom) (x := a)
    have h2 : D.hcL c' ∣ μ.map (algebraMap E L) := by
      refine Finset.prod_dvd_of_coprime ?_ fun y _ => hroot y
      exact (pairwise_coprime_X_sub_C fun y y' h =>
        (Prod.ext_iff.1 (D.θ_inj h)).2).set_pairwise _
    have h3 : D.hcE c c' x ∣ μ := by
      rw [← map_dvd_map (algebraMap E L) (algebraMap E L).injective (D.hcE_monic c c' x),
        map_hcE]
      exact h2
    have heq : D.hcE c c' x = μ :=
      eq_of_monic_of_associated (D.hcE_monic c c' x) (minpoly.monic hint)
        (associated_of_dvd_dvd h3 h1)
    rw [heq]
    exact minpoly.irreducible hint

/-- **Condition (b) of Lemma 3.5**: `h_{c'}` is irreducible over every `E_{c,c'}` iff `CondB G`. -/
theorem condB_iff : CondB D.G ↔
    ∀ c c' : Fin r, c ≠ c' → ∀ x : Fin 4 ↪ Fin m, Irreducible (D.hcE c c' x) := by
  constructor
  · intro hB c c' hcc' x
    exact (D.irreducible_hcE_iff c c' x).2 (hB c c' hcc' x)
  · intro h c c' hcc' x
    exact (D.irreducible_hcE_iff c c' x).1 (h c c' hcc' x)

end CoordSetting

end GaloisGroups
