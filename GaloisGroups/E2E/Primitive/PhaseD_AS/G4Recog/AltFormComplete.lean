import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ProjCoord
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Bounds

/-!
# Symplectic Basis & Alternating-Form Solver Completeness (`exists_symp_basis`, `solveAltForm?`)
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.AltFormComplete`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4AltFormComplete

/-! ## 2. Symplectic Basis & `solveAltForm?` Completeness -/

/-- Every nondegenerate alternating bilinear form `B` on `Fin (2 * m) → K` is isometric to
`stdSympEven K m`. -/
theorem exists_symp_basis {K : Type*} [Field K] :
    ∀ (m : ℕ) (B : LinearMap.BilinForm K (Fin (2 * m) → K)),
      B.IsAlt → B.Nondegenerate →
      ∃ eL : (Fin (2 * m) → K) ≃ₗ[K] (Fin (2 * m) → K),
        ∀ x y, stdSympEven K m (eL x) (eL y) = B x y
  | 0, B, _, _ =>
    ⟨LinearEquiv.refl K _, fun x y => by
      have hx : x = 0 := funext fun i => Fin.elim0 i
      have hy : y = 0 := funext fun i => Fin.elim0 i
      subst hx; subst hy; simp [stdSympEven]⟩
  | m + 1, B, hAlt, hNd => by
    classical
    let V := Fin (2 * (m + 1)) → K
    let e0 : V := Pi.single ⟨0, by omega⟩ 1
    have he0 : e0 ≠ 0 := fun h => one_ne_zero (by have h1 := congrFun h ⟨0, by omega⟩; simp only [e0, Pi.single_eq_same] at h1; exact h1)
    have hex_f0 : ∃ f0 : V, B e0 f0 = 1 := by
      have hex : ∃ z, B e0 z ≠ 0 := by by_contra h; push Not at h; exact he0 (hNd.1 e0 h)
      obtain ⟨z, hz⟩ := hex
      exact ⟨(B e0 z)⁻¹ • z, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]⟩
    obtain ⟨f0, hBef⟩ := hex_f0
    have hBfe : B f0 e0 = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt, hBef]
    let W : Submodule K V := LinearMap.ker (B e0) ⊓ LinearMap.ker (B f0)
    have hdimW : Module.finrank K W = 2 * m := by
      let ev : V →ₗ[K] (K × K) := LinearMap.prod (B e0) (B f0)
      have hsurj : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.2 fun ⟨a, b⟩ =>
        ⟨(-b) • e0 + a • f0, Prod.ext
          (by change B e0 _ = a; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hAlt e0, hBef]; ring)
          (by change B f0 _ = b; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hBfe, hAlt f0]; ring)⟩
      have hker : LinearMap.ker ev = W := by ext v; exact Prod.ext_iff
      have hrk := LinearMap.finrank_range_add_finrank_ker ev
      rw [hsurj, hker, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at hrk
      omega
    let eW : (Fin (2 * m) → K) ≃ₗ[K] W :=
      (LinearEquiv.ofFinrankEq (Fin (2 * m) → K) W (by rw [Module.finrank_fin_fun, hdimW]))
    let BW : LinearMap.BilinForm K (Fin (2 * m) → K) :=
      B.comp (W.subtype.comp eW.toLinearMap) (W.subtype.comp eW.toLinearMap)
    have hBW_alt : BW.IsAlt := fun x => hAlt (eW x).1
    have hBW_nd : BW.Nondegenerate := by
      have hsep : ∀ x, (∀ y, BW x y = 0) → x = 0 := fun x hx => by
        apply eW.injective; rw [map_zero]; apply Subtype.ext; apply hNd.1 (eW x).1; intro v
        let a := B e0 v; let b := B f0 v
        let v0 : W := ⟨v + b • e0 - a • f0, ⟨by
          change B e0 _ = 0; simp only [map_sub, map_add, map_smul, smul_eq_mul, hAlt e0, hBef]; ring, by
          change B f0 _ = 0; simp only [map_sub, map_add, map_smul, smul_eq_mul, hBfe, hAlt f0]; ring⟩⟩
        have hv : v = v0.1 - b • e0 + a • f0 := by simp [v0]; abel
        have hxe : B (eW x).1 e0 = 0 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt, (eW x).2.1, neg_zero]
        have hxf : B (eW x).1 f0 = 0 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt, (eW x).2.2, neg_zero]
        rw [hv, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxe, hxf,
          mul_zero, mul_zero, sub_zero, add_zero]
        have h1 := hx (eW.symm v0); simpa [BW] using h1
      exact ⟨hsep, fun x hx => hsep x fun y => by rw [← LinearMap.BilinForm.IsAlt.neg_eq hBW_alt, hx y, neg_zero]⟩
    obtain ⟨eL_m, heL_m⟩ := exists_symp_basis m BW hBW_alt hBW_nd
    let splitV : V ≃ₗ[K] (K × K × (Fin (2 * m) → K)) :=
      { toFun := fun v =>
          let a := B e0 v; let b := B f0 v
          (-b, a, eL_m (eW.symm ⟨v + b • e0 - a • f0, ⟨by
            change B e0 _ = 0; simp only [map_sub, map_add, map_smul, smul_eq_mul, hAlt e0, hBef]; ring, by
            change B f0 _ = 0; simp only [map_sub, map_add, map_smul, smul_eq_mul, hBfe, hAlt f0]; ring⟩⟩))
        invFun := fun ⟨c₁, c₂, w⟩ => c₁ • e0 + c₂ • f0 + (eW (eL_m.symm w)).1
        map_add' := fun x y => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only [Prod.fst_add, map_add]; ring
          · simp only [Prod.snd_add, Prod.fst_add, map_add]
          · simp only [Prod.snd_add]
            rw [← eL_m.map_add, ← eW.symm.map_add]
            apply congrArg eL_m; apply congrArg eW.symm; apply Subtype.ext
            change (x + y) + B f0 (x + y) • e0 - B e0 (x + y) • f0 =
              (x + B f0 x • e0 - B e0 x • f0) + (y + B f0 y • e0 - B e0 y • f0)
            simp only [map_add, add_smul]; abel
        map_smul' := fun r x => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only [Prod.smul_fst, map_smul, smul_eq_mul, RingHom.id_apply]; ring
          · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_eq_mul, RingHom.id_apply]
          · simp only [Prod.smul_snd, RingHom.id_apply]
            rw [← eL_m.map_smul, ← eW.symm.map_smul]
            apply congrArg eL_m; apply congrArg eW.symm; apply Subtype.ext
            change r • x + B f0 (r • x) • e0 - B e0 (r • x) • f0 = r • (x + B f0 x • e0 - B e0 x • f0)
            simp only [map_smul, smul_eq_mul, smul_sub, smul_add, smul_smul]
        left_inv := fun v => by
          dsimp only; rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
          change (-B f0 v) • e0 + B e0 v • f0 + (v + B f0 v • e0 - B e0 v • f0) = v
          rw [neg_smul]; abel
        right_inv := fun ⟨c₁, c₂, w⟩ => by
          dsimp only
          have hew : B e0 (eW (eL_m.symm w)).1 = 0 := (eW (eL_m.symm w)).2.1
          have hfw : B f0 (eW (eL_m.symm w)).1 = 0 := (eW (eL_m.symm w)).2.2
          have ha : B e0 (c₁ • e0 + c₂ • f0 + (eW (eL_m.symm w)).1) = c₂ := by
            simp only [map_add, map_smul, smul_eq_mul, hAlt e0, hBef, hew]; ring
          have hb : B f0 (c₁ • e0 + c₂ • f0 + (eW (eL_m.symm w)).1) = -c₁ := by
            simp only [map_add, map_smul, smul_eq_mul, hBfe, hAlt f0, hfw]; ring
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · dsimp only; rw [hb, neg_neg]
          · exact ha
          · dsimp only
            have hsub : (⟨c₁ • e0 + c₂ • f0 + (eW (eL_m.symm w)).1 +
                B f0 (c₁ • e0 + c₂ • f0 + (eW (eL_m.symm w)).1) • e0 -
                B e0 (c₁ • e0 + c₂ • f0 + (eW (eL_m.symm w)).1) • f0, ⟨by
                  change B e0 _ = 0; simp only [map_sub, map_add, map_smul, smul_eq_mul, hAlt e0, hBef]; ring, by
                  change B f0 _ = 0; simp only [map_sub, map_add, map_smul, smul_eq_mul, hBfe, hAlt f0]; ring⟩⟩ : W) =
                eW (eL_m.symm w) := by
              apply Subtype.ext; dsimp only; rw [ha, hb, neg_smul]; abel
            rw [hsub, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      }
    let packV : (K × K × (Fin (2 * m) → K)) ≃ₗ[K] V :=
      { toFun := fun ⟨c₁, c₂, w⟩ i =>
          if h0 : i.1 = 0 then c₁ else if h1 : i.1 = 1 then c₂ else w ⟨i.1 - 2, by omega⟩
        invFun := fun v => (v ⟨0, by omega⟩, v ⟨1, by omega⟩, fun j => v ⟨j.1 + 2, by omega⟩)
        map_add' := fun ⟨a₁, a₂, wa⟩ ⟨b₁, b₂, wb⟩ => funext fun i => by
          dsimp only [V]; change (if h0 : i.1 = 0 then a₁ + b₁ else if h1 : i.1 = 1 then a₂ + b₂ else (wa + wb) ⟨i.1 - 2, by omega⟩) =
            (if h0 : i.1 = 0 then a₁ else if h1 : i.1 = 1 then a₂ else wa ⟨i.1 - 2, by omega⟩) +
            (if h0 : i.1 = 0 then b₁ else if h1 : i.1 = 1 then b₂ else wb ⟨i.1 - 2, by omega⟩)
          split_ifs <;> rfl
        map_smul' := fun r ⟨a₁, a₂, wa⟩ => funext fun i => by
          dsimp only [V]; change (if h0 : i.1 = 0 then r * a₁ else if h1 : i.1 = 1 then r * a₂ else (r • wa) ⟨i.1 - 2, by omega⟩) =
            r * (if h0 : i.1 = 0 then a₁ else if h1 : i.1 = 1 then a₂ else wa ⟨i.1 - 2, by omega⟩)
          split_ifs <;> rfl
        left_inv := fun ⟨c₁, c₂, w⟩ => by
          ext1
          · simp
          · ext1
            · simp
            · funext j; simp
        right_inv := fun v => funext fun i => by
          dsimp only; split_ifs with h0 h1
          · congr 1; exact Fin.ext h0.symm
          · congr 1; exact Fin.ext h1.symm
          · congr 1; exact Fin.ext (by simp; omega)
      }
    refine ⟨splitV.trans packV, fun x y => ?_⟩
    obtain ⟨⟨cx₁, cx₂, wx⟩, rfl⟩ := splitV.symm.surjective x
    obtain ⟨⟨cy₁, cy₂, wy⟩, rfl⟩ := splitV.symm.surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    have hLHS : stdSympEven K (m + 1) (packV (cx₁, cx₂, wx)) (packV (cy₁, cy₂, wy)) =
        (cx₁ * cy₂ - cx₂ * cy₁) + stdSympEven K m wx wy := by
      simp only [stdSympEven, LinearMap.mk₂_apply, Fin.sum_univ_succ]
      congr 1
    have hBW_eq : stdSympEven K m wx wy = BW (eL_m.symm wx) (eL_m.symm wy) := by
      simpa only [LinearEquiv.apply_symm_apply] using heL_m (eL_m.symm wx) (eL_m.symm wy)
    rw [hLHS, hBW_eq]
    simp only [splitV, LinearEquiv.coe_symm_mk, BW, LinearMap.BilinForm.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype]
    have hwe1 : B e0 (eW (eL_m.symm wy)).1 = 0 := (eW _).2.1
    have hwf1 : B f0 (eW (eL_m.symm wy)).1 = 0 := (eW _).2.2
    have hwe2 : B (eW (eL_m.symm wx)).1 e0 = 0 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt, (eW _).2.1, neg_zero]
    have hwf2 : B (eW (eL_m.symm wx)).1 f0 = 0 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt, (eW _).2.2, neg_zero]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hAlt e0, hAlt f0, hBef, hBfe, hwe1, hwf1, hwe2, hwf2]
    ring

/-- Uniqueness of an alternating form vanishing on all `B`-orthogonal pairs (`d ≥ 4`). -/
private theorem altForm_unique_of_vanish {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (B : LinearMap.BilinForm K (Fin d → K)) (_hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (B' : LinearMap.BilinForm K (Fin d → K)) (_hAlt' : B'.IsAlt)
    (hvan : ∀ u v : Fin d → K, B u v = 0 → B' u v = 0) :
    ∃ c : K, ∀ u v, B' u v = c * B u v := by
  classical
  let V := Fin d → K
  have hcollin : ∀ u : V, u ≠ 0 → ∃ c : K, B' u = c • B u := fun u hu0 => by
    have hex : ∃ z, B u z ≠ 0 := by by_contra h; push Not at h; exact hu0 (hNd.1 u h)
    obtain ⟨z, hz⟩ := hex
    refine ⟨B' u z / B u z, LinearMap.ext fun y => ?_⟩
    let a := B u y / B u z
    have h0 : B u (y - a • z) = 0 := by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hz, sub_self]
    have h0' : B' u (y - a • z) = 0 := hvan u (y - a • z) h0
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0'
    simp only [LinearMap.smul_apply, smul_eq_mul, h0', a]; field_simp [hz]
  let e0 : V := Pi.single ⟨0, by omega⟩ 1
  have he0 : e0 ≠ 0 := fun h => one_ne_zero (by have h1 := congrFun h ⟨0, by omega⟩; simp only [e0, Pi.single_eq_same] at h1; exact h1)
  obtain ⟨c0, hc0⟩ := hcollin e0 he0
  have hconst_indep : ∀ u v : V, u ≠ 0 → v ≠ 0 → (∀ a : K, v ≠ a • u) →
      ∀ c₁ c₂ : K, B' u = c₁ • B u → B' v = c₂ • B v → c₁ = c₂ := fun u v hu0 hv0 hind c₁ c₂ h1 h2 => by
    have huv0 : u + v ≠ 0 := fun h0 => hind (-1) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h0)
    obtain ⟨c₃, hc₃⟩ := hcollin (u + v) huv0
    have heq : (c₃ - c₁) • B u + (c₃ - c₂) • B v = 0 := by
      have hsum : B' (u + v) = B' u + B' v := map_add B' u v
      rw [hc₃, h1, h2, map_add, smul_add] at hsum
      apply LinearMap.ext; intro w; have hw := LinearMap.congr_fun hsum w
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hw ⊢
      linear_combination hw
    have hvec : (c₃ - c₁) • u + (c₃ - c₂) • v = 0 := hNd.1 _ fun w => by
      have hw := LinearMap.congr_fun heq w
      simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] using hw
    have h1eq : c₃ - c₁ = 0 := by
      by_contra hne
      have h2ne : c₃ - c₂ ≠ 0 := fun h20 => hu0 ((smul_eq_zero.1 (by simpa [h20] using hvec)).resolve_left hne)
      exact hind (-(c₃ - c₁) / (c₃ - c₂)) (by
        have h3 : (c₃ - c₂) • v = (-(c₃ - c₁)) • u := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hvec
        rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ h2ne, one_smul])
    have h2eq : c₃ - c₂ = 0 := by
      rw [h1eq, zero_smul, zero_add] at hvec
      exact (smul_eq_zero.1 hvec).resolve_right hv0
    linear_combination h2eq - h1eq
  refine ⟨c0, fun u v => ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; simp
  · obtain ⟨cu, hcu⟩ := hcollin u hu0
    have hcu_eq : cu = c0 := by
      by_cases hind : ∀ a : K, u ≠ a • e0
      · exact (hconst_indep e0 u he0 hu0 hind c0 cu hc0 hcu).symm
      · push Not at hind; obtain ⟨a, rfl⟩ := hind
        let e1 : V := Pi.single ⟨1, by omega⟩ 1
        have he1 : e1 ≠ 0 := fun h => one_ne_zero (by have h1 := congrFun h ⟨1, by omega⟩; simp only [e1, Pi.single_eq_same] at h1; exact h1)
        have h01 : ∀ t : K, e1 ≠ t • e0 := fun t h => by
          have h1 := congrFun h ⟨1, by omega⟩
          have hne01 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
          change (Pi.single (⟨1, by omega⟩ : Fin d) (1 : K) : Fin d → K) ⟨1, by omega⟩ =
            t * (Pi.single (⟨0, by omega⟩ : Fin d) (1 : K) : Fin d → K) ⟨1, by omega⟩ at h1
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hne01, mul_zero] at h1
          exact one_ne_zero h1
        have ha0 : a ≠ 0 := fun h0 => hu0 (by rw [h0, zero_smul])
        have h1u : ∀ t : K, e1 ≠ t • (a • e0) := fun t h => h01 (t * a) (by simpa [smul_smul] using h)
        obtain ⟨c1, hc1⟩ := hcollin e1 he1
        exact (hconst_indep (a • e0) e1 hu0 he1 h1u cu c1 hcu hc1).trans
          (hconst_indep e0 e1 he0 he1 h01 c0 c1 hc0 hc1).symm
    rw [hcu_eq] at hcu; exact LinearMap.congr_fun hcu v

private theorem strictPairs_mem_g4 {d : ℕ} (i j : Fin d) :
    (i, j) ∈ PhaseC_HA.strictPairs d ↔ i.1 < j.1 := by
  simp [PhaseC_HA.strictPairs]

private theorem strictPairs_nodup_g4 (d : ℕ) : (PhaseC_HA.strictPairs d).Nodup := by
  unfold PhaseC_HA.strictPairs
  refine List.nodup_flatMap.2 ⟨fun i _ =>
    (List.Nodup.filter _ (List.nodup_finRange d)).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange d).imp fun {i₁ i₂} hi x hx hy => ?_
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx hy
  obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, hEq⟩ := hy; exact hi (Prod.mk.inj hEq).1.symm

private theorem altRow_dot_eq {p e q d M : ℕ} [Fact p.Prime]
    (ops : PhaseC_HA.FFOps q) (hOps : PhaseC_HA.checkFieldOps q ops = true)
    (coord : Fin M → Fin d → Fin q)
    (eF : let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
      PhaseC_HA.FFCarrier q ops ≃+* GaloisField p e)
    (x y : Fin M) (w : Fin (PhaseC_HA.strictPairs d).length → PhaseC_HA.FFCarrier q ops) :
    let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
    let ρ : Fin q → GaloisField p e := fun a => eF ⟨a⟩
    let sp := PhaseC_HA.strictPairs d
    let aMat : Fin d → Fin d → Fin q := aMatOfVec ops sp (Array.ofFn fun k : Fin sp.length => (w k).val)
    eF (∑ k : Fin sp.length, (⟨(altRow ops sp (coord x) (coord y)).getD k.1 ops.zero⟩ : PhaseC_HA.FFCarrier q ops) * w k) =
      altFormOfMat ρ aMat (fun k => ρ (coord x k)) (fun k => ρ (coord y k)) := by
  classical
  intro _ ρ sp aMat
  let K := GaloisField p e
  let V := sp.length
  have hsp_nd : sp.Nodup := strictPairs_nodup_g4 d
  rw [map_sum]
  have hsp_idx : ∀ (i j : Fin d) (hij : i.1 < j.1),
      let idx := sp.findIdx fun pr => pr.1 == i && pr.2 == j
      ∃ hk : idx < V, sp[idx]'hk = (i, j) := by
    intro i j hij idx
    have hmem : (i, j) ∈ sp := (strictPairs_mem_g4 i j).2 hij
    have hlt : idx < V := List.findIdx_lt_length_of_exists ⟨(i, j), hmem, by simp⟩
    refine ⟨hlt, ?_⟩
    have hsat := List.findIdx_getElem (w := hlt)
    simp only [Bool.and_eq_true, beq_iff_eq] at hsat
    exact Prod.ext hsat.1 hsat.2
  have hsp_uniq : ∀ (k : Fin V), (sp.findIdx fun pr => pr.1 == (sp[k.1]'k.2).1 && pr.2 == (sp[k.1]'k.2).2) = k.1 := by
    intro k
    obtain ⟨hk, hget⟩ := hsp_idx (sp[k.1]'k.2).1 (sp[k.1]'k.2).2
      ((strictPairs_mem_g4 _ _).1 (List.getElem_mem k.2))
    exact (List.Nodup.getElem_inj_iff hsp_nd).1 hget
  have hterm : ∀ k : Fin V,
      let pr := sp[k.1]'k.2
      eF ((⟨(altRow ops sp (coord x) (coord y)).getD k.1 ops.zero⟩ : PhaseC_HA.FFCarrier q ops) * w k) =
        eF (w k) * (ρ (coord x pr.1) * ρ (coord y pr.2) - ρ (coord x pr.2) * ρ (coord y pr.1)) := by
    intro k pr
    have hg : (altRow ops sp (coord x) (coord y)).getD k.1 ops.zero =
        ops.sub (ops.mul (coord x pr.1) (coord y pr.2)) (ops.mul (coord x pr.2) (coord y pr.1)) := by
      simp [altRow, Array.getD, show k.1 < sp.length from k.2, pr]
    rw [hg, map_mul]
    have hsub : eF ⟨ops.sub (ops.mul (coord x pr.1) (coord y pr.2)) (ops.mul (coord x pr.2) (coord y pr.1))⟩ =
        ρ (coord x pr.1) * ρ (coord y pr.2) - ρ (coord x pr.2) * ρ (coord y pr.1) := by
      change eF (⟨coord x pr.1⟩ * ⟨coord y pr.2⟩ - ⟨coord x pr.2⟩ * ⟨coord y pr.1⟩) = _
      rw [map_sub, map_mul, map_mul]
    rw [hsub]; ring
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  change _ = ∑ i : Fin d, ∑ j : Fin d, ρ (aMat i j) * (ρ (coord x i) * ρ (coord y j))
  have haMat_lt : ∀ i j : Fin d, (hij : i.1 < j.1) →
      ρ (aMat i j) = eF (w ⟨sp.findIdx fun pr => pr.1 == i && pr.2 == j, (hsp_idx i j hij).1⟩) := by
    intro i j hij
    have hne : (i == j) = false := beq_eq_false_iff_ne.2 (fun h => by subst h; omega)
    have hmem : (i, j) ∈ sp := (strictPairs_mem_g4 i j).2 hij
    have hval : aMat i j = (w ⟨sp.findIdx fun pr => pr.1 == i && pr.2 == j, (hsp_idx i j hij).1⟩).val := by
      simp [aMat, aMatOfVec, hne, hij, Array.getD, hmem]
    simp only [ρ, hval]
  have haMat_gt : ∀ i j : Fin d, (hji : j.1 < i.1) →
      ρ (aMat i j) = -eF (w ⟨sp.findIdx fun pr => pr.1 == j && pr.2 == i, (hsp_idx j i hji).1⟩) := by
    intro i j hji
    have hne : (i == j) = false := beq_eq_false_iff_ne.2 (fun h => by subst h; omega)
    have hnotlt : ¬ i.1 < j.1 := by omega
    have hmem : (j, i) ∈ sp := (strictPairs_mem_g4 j i).2 hji
    have hval : aMat i j = ops.neg (w ⟨sp.findIdx fun pr => pr.1 == j && pr.2 == i, (hsp_idx j i hji).1⟩).val := by
      simp [aMat, aMatOfVec, hne, hnotlt, Array.getD, hmem]
    simp only [ρ, hval]
    change eF (-w ⟨sp.findIdx fun pr => pr.1 == j && pr.2 == i, (hsp_idx j i hji).1⟩) = _
    rw [map_neg]
  have haMat_eq : ∀ i : Fin d, ρ (aMat i i) = 0 := fun i => by
    simp only [aMat, aMatOfVec, beq_self_eq_true, ↓reduceIte, ρ]; exact map_zero eF
  have hsplit_sum : ∀ f : Fin d → Fin d → K, (∀ i, f i i = 0) →
      ∑ i : Fin d, ∑ j : Fin d, f i j =
        ∑ k : Fin V, (f (sp[k.1]'k.2).1 (sp[k.1]'k.2).2 + f (sp[k.1]'k.2).2 (sp[k.1]'k.2).1) := by
    intro f hf0
    rw [← Fintype.sum_prod_type']
    have hpart : (Finset.univ : Finset (Fin d × Fin d)) =
        (Finset.univ.filter fun p : Fin d × Fin d => p.1.1 < p.2.1) ∪
        (Finset.univ.filter fun p : Fin d × Fin d => p.2.1 < p.1.1) ∪
        (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) := by
      ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Fin.ext h)
      · exact Or.inl (Or.inr h)
    have hd12 : Disjoint (Finset.univ.filter fun p : Fin d × Fin d => p.1.1 < p.2.1)
        (Finset.univ.filter fun p : Fin d × Fin d => p.2.1 < p.1.1) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
    have hd123 : Disjoint ((Finset.univ.filter fun p : Fin d × Fin d => p.1.1 < p.2.1) ∪
        (Finset.univ.filter fun p : Fin d × Fin d => p.2.1 < p.1.1))
        (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) :=
      Finset.disjoint_left.2 fun p hp1 hp2 => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rcases hp1 with h | h <;> (rw [hp2] at h; omega)
    rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
    have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2), f p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.1 hp).2]; exact hf0 p.2
    rw [hdiag, add_zero, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_bij (fun p hp => ⟨sp.findIdx fun pr => pr.1 == p.1 && pr.2 == p.2,
          (hsp_idx p.1 p.2 (Finset.mem_filter.1 hp).2).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p1 hp1 p2 hp2 h => by
          have h1 := (hsp_idx p1.1 p1.2 (Finset.mem_filter.1 hp1).2).2
          have h2 := (hsp_idx p2.1 p2.2 (Finset.mem_filter.1 hp2).2).2
          have hv : (sp.findIdx fun pr => pr.1 == p1.1 && pr.2 == p1.2) =
              sp.findIdx fun pr => pr.1 == p2.1 && pr.2 == p2.2 := congrArg Fin.val h
          have h1' : sp[sp.findIdx fun pr => pr.1 == p2.1 && pr.2 == p2.2]'(hv ▸ (hsp_idx p1.1 p1.2 (Finset.mem_filter.1 hp1).2).1) = (p1.1, p1.2) := by
            simpa only [hv] using h1
          exact h1'.symm.trans h2)
        (fun k _ => ⟨sp[k.1]'k.2, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (strictPairs_mem_g4 _ _).1 (List.getElem_mem k.2)⟩, Fin.ext (hsp_uniq k)⟩)
        (fun p hp => by
          have h1 := (hsp_idx p.1 p.2 (Finset.mem_filter.1 hp).2).2
          simp only [h1])
    · refine Finset.sum_bij (fun p hp => ⟨sp.findIdx fun pr => pr.1 == p.2 && pr.2 == p.1,
          (hsp_idx p.2 p.1 (Finset.mem_filter.1 hp).2).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p1 hp1 p2 hp2 h => by
          have h1 := (hsp_idx p1.2 p1.1 (Finset.mem_filter.1 hp1).2).2
          have h2 := (hsp_idx p2.2 p2.1 (Finset.mem_filter.1 hp2).2).2
          have hv : (sp.findIdx fun pr => pr.1 == p1.2 && pr.2 == p1.1) =
              sp.findIdx fun pr => pr.1 == p2.2 && pr.2 == p2.1 := congrArg Fin.val h
          have h1' : sp[sp.findIdx fun pr => pr.1 == p2.2 && pr.2 == p2.1]'(hv ▸ (hsp_idx p1.2 p1.1 (Finset.mem_filter.1 hp1).2).1) = (p1.2, p1.1) := by
            simpa only [hv] using h1
          have hpair := h1'.symm.trans h2
          exact Prod.ext (congrArg Prod.snd hpair) (congrArg Prod.fst hpair))
        (fun k _ => ⟨((sp[k.1]'k.2).2, (sp[k.1]'k.2).1), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (strictPairs_mem_g4 _ _).1 (List.getElem_mem k.2)⟩, Fin.ext (hsp_uniq k)⟩)
        (fun p hp => by
          have h1 := (hsp_idx p.2 p.1 (Finset.mem_filter.1 hp).2).2
          simp only [h1])
  rw [hsplit_sum (fun i j => ρ (aMat i j) * (ρ (coord x i) * ρ (coord y j)))
    (fun i => by rw [haMat_eq i, zero_mul])]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hklt : (sp[k.1]'k.2).1.1 < (sp[k.1]'k.2).2.1 :=
    (strictPairs_mem_g4 _ _).1 (List.getElem_mem k.2)
  rw [haMat_lt _ _ hklt, haMat_gt _ _ hklt]
  have hidx_eq : (⟨sp.findIdx fun pr => pr.1 == (sp[k.1]'k.2).1 && pr.2 == (sp[k.1]'k.2).2,
      (hsp_idx _ _ hklt).1⟩ : Fin V) = k := Fin.ext (hsp_uniq k)
  rw [hidx_eq]; ring

/-- Completeness of `solveAltForm?`: if `(ops, coord)` coordinatizes `ℙ K V` (`d ≥ 4`) and `perpS`
matches a nondegenerate alternating form `B`, then `solveAltForm? ops coord perpS` returns `some aMat`
with `isAltMatB = true`, full rank `d`, and `evalAltMat = 0 ↔ perpS = true`. -/
theorem solveAltForm?_complete {p e q d M : ℕ} [Fact p.Prime] (hd4 : 4 ≤ d)
    (ops : PhaseC_HA.FFOps q) (hOps : PhaseC_HA.checkFieldOps q ops = true)
    (coord : Fin M → Fin d → Fin q) (perpS : Fin M → Fin M → Bool)
    (eF : let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
      PhaseC_HA.FFCarrier q ops ≃+* GaloisField p e)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (hsurj : ∀ v : Fin d → GaloisField p e, v ≠ 0 →
      ∃ (x : Fin M) (c : (GaloisField p e)ˣ), (fun k => eF ⟨coord x k⟩) = (c : GaloisField p e) • v)
    (hperp : ∀ x y : Fin M, perpS x y = true ↔
      B (fun k => eF ⟨coord x k⟩) (fun k => eF ⟨coord y k⟩) = 0) :
    ∃ aMat, solveAltForm? ops coord perpS = some aMat ∧
      isAltMatB ops aMat = true ∧
      PhaseC_HA.matRank ops d (altRows d aMat) = d ∧
      ∀ x y : Fin M, perpS x y = (evalAltMat ops aMat (coord x) (coord y) == ops.zero) := by
  classical
  let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p e
  let ρ : Fin q → K := fun a => eF ⟨a⟩
  set sp := PhaseC_HA.strictPairs d
  set V := sp.length
  have hsp_nd : sp.Nodup := strictPairs_nodup_g4 d
  have hVpos : 1 ≤ V := by
    have hmem : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ sp :=
      (strictPairs_mem_g4 ⟨0, by omega⟩ ⟨1, by omega⟩).2 (by simp)
    exact List.length_pos_of_mem hmem
  let perpPairs : List (Fin M × Fin M) :=
    (List.finRange M).flatMap fun x =>
      ((List.finRange M).filter fun y => decide (x.1 < y.1) && perpS x y).map fun y => (x, y)
  let rowsList : List (Array (Fin q)) :=
    perpPairs.map fun p => altRow ops sp (coord p.1) (coord p.2)
  have hdot_eq : ∀ (x y : Fin M) (w : Fin V → PhaseC_HA.FFCarrier q ops),
      let aMat : Fin d → Fin d → Fin q := aMatOfVec ops sp (Array.ofFn fun k : Fin V => (w k).val)
      eF (∑ k : Fin V, (⟨(altRow ops sp (coord x) (coord y)).getD k.1 ops.zero⟩ : PhaseC_HA.FFCarrier q ops) * w k) =
        altFormOfMat ρ aMat (fun k => ρ (coord x k)) (fun k => ρ (coord y k)) :=
    fun x y w => altRow_dot_eq ops hOps coord eF x y w
  -- Construct `wB : Fin V → FFCarrier q ops` representing `B`.
  let wB : Fin V → PhaseC_HA.FFCarrier q ops := fun k =>
    let pr := sp[k.1]'k.2; eF.symm (B (Pi.single pr.1 1) (Pi.single pr.2 1))
  have haMat_wB_eq : ∀ u v : Fin d → K,
      altFormOfMat ρ (aMatOfVec ops sp (Array.ofFn fun k : Fin V => (wB k).val)) u v = B u v := by
    intro u v
    have hpi : ∀ x : Fin d → K, x = ∑ i : Fin d, x i • Pi.single i (1 : K) := fun x => by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hpi u, hpi v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    change ∑ i : Fin d, ∑ j : Fin d, ρ (aMatOfVec ops sp (Array.ofFn fun k : Fin V => (wB k).val) i j) * (u i * v j) = _
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij_val : ρ (aMatOfVec ops sp (Array.ofFn fun k : Fin V => (wB k).val) i j) =
        B (Pi.single i 1) (Pi.single j 1) := by
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hne : (i == j) = false := beq_eq_false_iff_ne.2 (fun h => by subst h; omega)
        have hmem : (i, j) ∈ sp := (strictPairs_mem_g4 i j).2 hlt
        have hidx_lt : (sp.findIdx fun pr => pr.1 == i && pr.2 == j) < V :=
          List.findIdx_lt_length_of_exists ⟨(i, j), hmem, by simp⟩
        have hsat := List.findIdx_getElem (w := hidx_lt)
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hval : aMatOfVec ops sp (Array.ofFn fun k : Fin V => (wB k).val) i j =
            (wB ⟨sp.findIdx fun pr => pr.1 == i && pr.2 == j, hidx_lt⟩).val := by
          simp [aMatOfVec, hne, hlt, Array.getD, hidx_lt]
        simp only [ρ, hval, wB, hsat.1, hsat.2, eF.apply_symm_apply]
      · have hij : i = j := Fin.ext heq; subst hij
        simp only [aMatOfVec, beq_self_eq_true, ↓reduceIte, ρ,
          show (⟨ops.zero⟩ : PhaseC_HA.FFCarrier q ops) = 0 from rfl, map_zero]
        exact (hAlt (Pi.single i 1)).symm
      · have hne : (i == j) = false := beq_eq_false_iff_ne.2 (fun h => by subst h; omega)
        have hnotlt : ¬ i.1 < j.1 := by omega
        have hmem : (j, i) ∈ sp := (strictPairs_mem_g4 j i).2 hgt
        have hidx_lt : (sp.findIdx fun pr => pr.1 == j && pr.2 == i) < V :=
          List.findIdx_lt_length_of_exists ⟨(j, i), hmem, by simp⟩
        have hsat := List.findIdx_getElem (w := hidx_lt)
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hval : aMatOfVec ops sp (Array.ofFn fun k : Fin V => (wB k).val) i j =
            ops.neg (wB ⟨sp.findIdx fun pr => pr.1 == j && pr.2 == i, hidx_lt⟩).val := by
          simp [aMatOfVec, hne, hnotlt, Array.getD, hidx_lt]
        simp only [ρ, hval]
        change eF (-wB _) = _
        simp only [wB, map_neg, hsat.1, hsat.2, eF.apply_symm_apply, LinearMap.BilinForm.IsAlt.neg_eq hAlt]
    rw [hij_val]; ring
  have hwB_ne : wB ≠ 0 := by
    intro h0
    have hB0 : ∀ u v, B u v = 0 := fun u v => by
      rw [← haMat_wB_eq u v]
      change ∑ i : Fin d, ∑ j : Fin d, _ = 0
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        have hzero : ∀ k : Fin V, (wB k).val = ops.zero := fun k => congrArg PhaseC_HA.FFCarrier.val (congrFun h0 k)
        have hgetD0 : ∀ m : ℕ, (Array.ofFn fun k : Fin V => (wB k).val).getD m ops.zero = ops.zero := fun m => by
          rw [Array.getD]; split_ifs with hlt
          · simp [hzero]
          · rfl
        have ha0 : aMatOfVec ops sp (Array.ofFn fun k : Fin V => (wB k).val) i j = ops.zero := by
          unfold aMatOfVec; split_ifs
          · rfl
          · exact hgetD0 _
          · dsimp only; rw [hgetD0]
            exact congrArg PhaseC_HA.FFCarrier.val (neg_zero : -(0 : PhaseC_HA.FFCarrier q ops) = 0)
        rw [ha0]; simp only [ρ, show (⟨ops.zero⟩ : PhaseC_HA.FFCarrier q ops) = 0 from rfl, map_zero, zero_mul]
    have he0 : (Pi.single (⟨0, by omega⟩ : Fin d) (1 : K) : Fin d → K) ≠ 0 :=
      fun h => one_ne_zero (by have h1 := congrFun h ⟨0, by omega⟩; simp only [Pi.single_eq_same] at h1; exact h1)
    exact he0 (hNd.1 _ (hB0 _))
  have hwB_null : ∀ r ∈ rowsList, ∑ k : Fin V, (⟨r.getD k.1 ops.zero⟩ : PhaseC_HA.FFCarrier q ops) * wB k = 0 := by
    intro r hr
    simp only [rowsList, perpPairs, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨x, y⟩, ⟨x', y', ⟨_, hxy⟩, hpair⟩, rfl⟩ := hr
    have hpxy : perpS x y = true := by cases hpair; exact hxy
    apply eF.injective
    rw [hdot_eq x y wB, haMat_wB_eq, (hperp x y).1 hpxy, map_zero]
  have huniq : ∀ w₁ w₂ : Fin V → PhaseC_HA.FFCarrier q ops,
      (∀ _ : Fin V, True) → (∀ _ : Fin V, True) →
      (∀ r ∈ rowsList, ∑ k : Fin V, (⟨r.getD k.1 ops.zero⟩ : PhaseC_HA.FFCarrier q ops) * w₁ k = 0) →
      (∀ r ∈ rowsList, ∑ k : Fin V, (⟨r.getD k.1 ops.zero⟩ : PhaseC_HA.FFCarrier q ops) * w₂ k = 0) →
      w₂ ≠ 0 → ∃ c : PhaseC_HA.FFCarrier q ops, ∀ k, w₁ k = c * w₂ k := by
    intro w₁ w₂ _ _ h1 h2 hw2ne
    have hmult : ∀ w : Fin V → PhaseC_HA.FFCarrier q ops,
        (∀ r ∈ rowsList, ∑ k : Fin V, (⟨r.getD k.1 ops.zero⟩ : PhaseC_HA.FFCarrier q ops) * w k = 0) →
        ∃ c : PhaseC_HA.FFCarrier q ops, ∀ k, w k = c * wB k := fun w hw => by
      let aM := aMatOfVec ops sp (Array.ofFn fun k : Fin V => (w k).val)
      have haM_alt : (altFormOfMat ρ aM).IsAlt := fun u => by
        change ∑ i : Fin d, ∑ j : Fin d, ρ (aM i j) * (u i * u j) = 0
        have hpair : ∀ i j : Fin d, ρ (aM i j) = -ρ (aM j i) ∧ ρ (aM i i) = 0 := fun i j => by
          refine ⟨?_, by simp only [aM, aMatOfVec, beq_self_eq_true, ↓reduceIte, ρ]; exact map_zero eF⟩
          rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
          · have hne1 : (i == j) = false := beq_eq_false_iff_ne.2 (fun h => by subst h; omega)
            have hne2 : (j == i) = false := beq_eq_false_iff_ne.2 (fun h => by subst h; omega)
            have hnot : ¬ j.1 < i.1 := by omega
            simp only [aM, aMatOfVec, hne1, hne2, Bool.false_eq_true, ↓reduceIte, hlt, hnot, ρ]
            let x := (Array.ofFn fun k : Fin V => (w k).val).getD (sp.findIdx fun p => p.1 == i && p.2 == j) ops.zero
            change eF ⟨x⟩ = -eF (-⟨x⟩); rw [map_neg, neg_neg]
          · have hij : i = j := Fin.ext heq; subst hij
            simp only [aM, aMatOfVec, beq_self_eq_true, ↓reduceIte, ρ,
              show (⟨ops.zero⟩ : PhaseC_HA.FFCarrier q ops) = 0 from rfl, map_zero, neg_zero]
          · have hne1 : (i == j) = false := beq_eq_false_iff_ne.2 (fun h => by subst h; omega)
            have hne2 : (j == i) = false := beq_eq_false_iff_ne.2 (fun h => by subst h; omega)
            have hnot : ¬ i.1 < j.1 := by omega
            simp only [aM, aMatOfVec, hne1, hne2, Bool.false_eq_true, ↓reduceIte, hgt, hnot, ρ]
            let x := (Array.ofFn fun k : Fin V => (w k).val).getD (sp.findIdx fun p => p.1 == j && p.2 == i) ops.zero
            change eF (-⟨x⟩) = -eF ⟨x⟩; rw [map_neg]
        -- Pair `(i, j)` with `(j, i)` (`i < j`): each contributes `(a + (-a)) * u_i * u_j = 0`.
        have hdiag0 : ∀ i : Fin d, ρ (aM i i) * (u i * u i) = 0 := fun i => by rw [(hpair i i).2, zero_mul]
        have hskew : ∀ i j : Fin d, ρ (aM i j) * (u i * u j) + ρ (aM j i) * (u j * u i) = 0 := fun i j => by
          rw [(hpair i j).1]; ring
        -- Split via `2`? No, char 2 needs direct pairing! Use `Finset.sum_comm` on `i < j`!
        rw [← Fintype.sum_prod_type']
        have hpart : (Finset.univ : Finset (Fin d × Fin d)) =
            (Finset.univ.filter fun p : Fin d × Fin d => p.1.1 < p.2.1) ∪
            (Finset.univ.filter fun p : Fin d × Fin d => p.2.1 < p.1.1) ∪
            (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) := by
          ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          rcases lt_trichotomy i.1 j.1 with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Fin.ext h)
          · exact Or.inl (Or.inr h)
        have hd12 : Disjoint (Finset.univ.filter fun p : Fin d × Fin d => p.1.1 < p.2.1)
            (Finset.univ.filter fun p : Fin d × Fin d => p.2.1 < p.1.1) :=
          Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
        have hd123 : Disjoint ((Finset.univ.filter fun p : Fin d × Fin d => p.1.1 < p.2.1) ∪
            (Finset.univ.filter fun p : Fin d × Fin d => p.2.1 < p.1.1))
            (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) :=
          Finset.disjoint_left.2 fun p hp1 hp2 => by
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            rcases hp1 with h | h <;> (rw [hp2] at h; omega)
        rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
        have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2), ρ (aM p.1 p.2) * (u p.1 * u p.2) = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.1 hp).2]; exact hdiag0 p.2
        rw [h3, add_zero]
        have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.2.1 < p.1.1), ρ (aM p.1 p.2) * (u p.1 * u p.2) =
            ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1.1 < p.2.1), ρ (aM p.2 p.1) * (u p.2 * u p.1) :=
          Finset.sum_bij (fun p _ => (p.2, p.1)) (fun p hp => by simpa using hp)
            (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun p hp => ⟨(p.2, p.1), by simpa using hp, rfl⟩) (fun _ _ => rfl)
        rw [hswap, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun p _ => hskew p.1 p.2
      have hvan : ∀ u v : Fin d → K, B u v = 0 → altFormOfMat ρ aM u v = 0 := fun u v huv => by
        by_cases hu0 : u = 0
        · subst hu0; simp
        · by_cases hv0 : v = 0
          · subst hv0; simp
          · obtain ⟨x, cx, hcx⟩ := hsurj u hu0
            obtain ⟨y, cy, hcy⟩ := hsurj v hv0
            rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
            · have hpxy : perpS x y = true := (hperp x y).2 (by
                rw [hcx, hcy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, huv, mul_zero, mul_zero])
              have hr_mem : altRow ops sp (coord x) (coord y) ∈ rowsList := by
                simp only [rowsList, perpPairs, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and,
                  List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨(x, y), ⟨x, y, ⟨hlt, hpxy⟩, rfl⟩, rfl⟩
              have h0 := congrArg eF (hw _ hr_mem)
              rw [hdot_eq x y w, map_zero, hcx, hcy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at h0
              exact (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left cx.ne_zero)).resolve_left cy.ne_zero
            · have hxy : x = y := Fin.ext heq; subst hxy
              have h0 : altFormOfMat ρ aM (fun k => ρ (coord x k)) (fun k => ρ (coord x k)) = 0 := haM_alt _
              rw [hcx] at h0
              have h0' : altFormOfMat ρ aM ((cx : K) • u) ((cy : K) • v) = 0 := by
                rw [← hcx, ← hcy]; exact haM_alt _
              rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at h0'
              exact (mul_eq_zero.1 ((mul_eq_zero.1 h0').resolve_left cx.ne_zero)).resolve_left cy.ne_zero
            · have hvu : B v u = 0 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt, huv, neg_zero]
              have hpyx : perpS y x = true := (hperp y x).2 (by
                rw [hcy, hcx, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hvu, mul_zero, mul_zero])
              have hr_mem : altRow ops sp (coord y) (coord x) ∈ rowsList := by
                simp only [rowsList, perpPairs, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and,
                  List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨(y, x), ⟨y, x, ⟨hgt, hpyx⟩, rfl⟩, rfl⟩
              have h0 := congrArg eF (hw _ hr_mem)
              rw [hdot_eq y x w, map_zero, hcy, hcx, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at h0
              have hvu' := (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left cy.ne_zero)).resolve_left cx.ne_zero
              rw [← LinearMap.BilinForm.IsAlt.neg_eq haM_alt, hvu', neg_zero]
      obtain ⟨c, hc⟩ := altForm_unique_of_vanish (by omega) B hAlt hNd (altFormOfMat ρ aM) haM_alt hvan
      refine ⟨eF.symm c, fun k => eF.injective ?_⟩
      rw [map_mul, eF.apply_symm_apply]
      have hklt : (sp[k.1]'k.2).1.1 < (sp[k.1]'k.2).2.1 :=
        (strictPairs_mem_g4 _ _).1 (List.getElem_mem k.2)
      have hval := hc (Pi.single (sp[k.1]'k.2).1 1) (Pi.single (sp[k.1]'k.2).2 1)
      have hLHS : altFormOfMat ρ aM (Pi.single (sp[k.1]'k.2).1 1) (Pi.single (sp[k.1]'k.2).2 1) = eF (w k) := by
        change ∑ i : Fin d, ∑ j : Fin d,
          ρ (aM i j) * (Pi.single (M := fun _ => K) (sp[k.1]'k.2).1 1 i *
            Pi.single (M := fun _ => K) (sp[k.1]'k.2).2 1 j) = _
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hne : ((sp[k.1]'k.2).1 == (sp[k.1]'k.2).2) = false :=
          beq_eq_false_iff_ne.2 (fun h => by rw [h] at hklt; omega)
        have hidx : (sp.findIdx fun pr => pr.1 == (sp[k.1]'k.2).1 && pr.2 == (sp[k.1]'k.2).2) = k.1 := by
          have hmem : sp[k.1]'k.2 ∈ sp := List.getElem_mem k.2
          have hlt : (sp.findIdx fun pr => pr.1 == (sp[k.1]'k.2).1 && pr.2 == (sp[k.1]'k.2).2) < sp.length :=
            List.findIdx_lt_length_of_exists ⟨sp[k.1]'k.2, hmem, by simp⟩
          have hsat := List.findIdx_getElem (w := hlt)
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          exact (List.Nodup.getElem_inj_iff hsp_nd).1 (Prod.ext hsat.1 hsat.2)
        have hval : aM (sp[k.1]'k.2).1 (sp[k.1]'k.2).2 = (w k).val := by
          simp [aM, aMatOfVec, hne, hklt, hidx, Array.getD, k.2]
        simp only [ρ, hval]
      rw [hLHS] at hval; simpa [wB] using hval
    obtain ⟨c1, hc1⟩ := hmult w₁ h1
    obtain ⟨c2, hc2⟩ := hmult w₂ h2
    have hc20 : c2 ≠ 0 := fun h0 => hw2ne (funext fun k => by rw [hc2 k, h0, zero_mul]; rfl)
    exact ⟨c1 / c2, fun k => by rw [hc1 k, hc2 k]; field_simp [hc20]⟩
  obtain ⟨hpiv_len, cVec, hextr, hnz, -, hnull⟩ :=
    PhaseC_HA.rref_complete_dim_one ops hOps hVpos (fun _ => True) trivial trivial
      (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
      rowsList (fun _ _ _ => trivial) ⟨wB, hwB_ne, hwB_null⟩ huniq
  let wC : Fin V → PhaseC_HA.FFCarrier q ops := fun k => ⟨cVec.getD k.1 ops.zero⟩
  have hwC_ne : wC ≠ 0 := by
    obtain ⟨k, hk, hknz⟩ := hnz
    intro h0; exact hknz (congrArg PhaseC_HA.FFCarrier.val (congrFun h0 ⟨k, hk⟩))
  obtain ⟨c0, hc0⟩ := huniq wC wB (fun _ => trivial) (fun _ => trivial) hnull hwB_null hwB_ne
  have hc0_ne : c0 ≠ 0 := fun h0 => hwC_ne (funext fun k => by rw [hc0 k, h0, zero_mul]; rfl)
  let aMat := aMatOfVec ops sp cVec
  have haMat_eq : ∀ u v : Fin d → K, altFormOfMat ρ aMat u v = eF c0 * B u v := fun u v => by
    have hEqVec : aMat = aMatOfVec ops sp (Array.ofFn fun k : Fin V => (wC k).val) := by
      funext i j; unfold aMat aMatOfVec
      split_ifs with h1 h2
      · rfl
      · have hlt : (sp.findIdx fun p => p.1 == i && p.2 == j) < V :=
          List.findIdx_lt_length_of_exists ⟨(i, j), (strictPairs_mem_g4 i j).2 h2, by simp⟩
        simp [Array.getD, hlt, wC]
      · have hne : i ≠ j := by simpa [beq_iff_eq] using h1
        have hji : j.1 < i.1 := by have := Fin.val_ne_of_ne hne; omega
        have hlt : (sp.findIdx fun p => p.1 == j && p.2 == i) < V :=
          List.findIdx_lt_length_of_exists ⟨(j, i), (strictPairs_mem_g4 j i).2 hji, by simp⟩
        simp [Array.getD, hlt, wC]
    have hpi : ∀ x : Fin d → K, x = ∑ i : Fin d, x i • Pi.single i (1 : K) := fun x => by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hentry : ∀ i j : Fin d, ρ (aMat i j) = eF c0 * B (Pi.single i 1) (Pi.single j 1) := fun i j => by
      rw [hEqVec]
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hne : (i == j) = false := beq_eq_false_iff_ne.2 (fun h => by subst h; omega)
        have hidx_lt : (sp.findIdx fun pr => pr.1 == i && pr.2 == j) < V :=
          List.findIdx_lt_length_of_exists ⟨(i, j), (strictPairs_mem_g4 i j).2 hlt, by simp⟩
        have hsat := List.findIdx_getElem (w := hidx_lt)
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hval : aMatOfVec ops sp (Array.ofFn fun k : Fin V => (wC k).val) i j =
            (wC ⟨sp.findIdx fun pr => pr.1 == i && pr.2 == j, hidx_lt⟩).val := by
          simp [aMatOfVec, hne, hlt, Array.getD, hidx_lt]
        rw [hval]
        simp only [ρ, hc0, wB, hsat.1, hsat.2]
        change eF (c0 * eF.symm (B (Pi.single i 1) (Pi.single j 1))) = _
        rw [map_mul, eF.apply_symm_apply]
      · have hij : i = j := Fin.ext heq; subst hij
        simp only [aMatOfVec, beq_self_eq_true, ↓reduceIte, ρ,
          show (⟨ops.zero⟩ : PhaseC_HA.FFCarrier q ops) = 0 from rfl, map_zero]
        rw [hAlt (Pi.single i 1), mul_zero]
      · have hne : (i == j) = false := beq_eq_false_iff_ne.2 (fun h => by subst h; omega)
        have hnotlt : ¬ i.1 < j.1 := by omega
        have hidx_lt : (sp.findIdx fun pr => pr.1 == j && pr.2 == i) < V :=
          List.findIdx_lt_length_of_exists ⟨(j, i), (strictPairs_mem_g4 j i).2 hgt, by simp⟩
        have hsat := List.findIdx_getElem (w := hidx_lt)
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hval : aMatOfVec ops sp (Array.ofFn fun k : Fin V => (wC k).val) i j =
            ops.neg (wC ⟨sp.findIdx fun pr => pr.1 == j && pr.2 == i, hidx_lt⟩).val := by
          simp [aMatOfVec, hne, hnotlt, Array.getD, hidx_lt]
        rw [hval]
        change eF (-wC _) = _
        rw [map_neg, hc0, map_mul]
        simp only [wB, hsat.1, hsat.2, eF.apply_symm_apply]
        rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt (Pi.single i 1) (Pi.single j 1)]; ring
    conv_rhs => rw [hpi u, hpi v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    change ∑ i : Fin d, ∑ j : Fin d, ρ (aMat i j) * (u i * v j) = _
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hentry i j]; ring
  have haltB : isAltMatB ops aMat = true := by
    unfold isAltMatB
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    refine ⟨fun i => by simp [aMat, aMatOfVec], fun i j => ?_⟩
    change (⟨aMat i j⟩ + ⟨aMat j i⟩ : PhaseC_HA.FFCarrier q ops).val = (0 : PhaseC_HA.FFCarrier q ops).val
    apply congrArg PhaseC_HA.FFCarrier.val; apply eF.injective
    rw [map_add, map_zero]
    have h1 : eF ⟨aMat i j⟩ = altFormOfMat ρ aMat (Pi.single i 1) (Pi.single j 1) := by
      change _ = ∑ r, ∑ s, ρ (aMat r s) * (Pi.single (M := fun _ => K) i 1 r * Pi.single (M := fun _ => K) j 1 s)
      simp [Pi.single_apply, ρ]
    have h2 : eF ⟨aMat j i⟩ = altFormOfMat ρ aMat (Pi.single j 1) (Pi.single i 1) := by
      change _ = ∑ r, ∑ s, ρ (aMat r s) * (Pi.single (M := fun _ => K) j 1 r * Pi.single (M := fun _ => K) i 1 s)
      simp [Pi.single_apply, ρ]
    rw [h1, h2, haMat_eq, haMat_eq, ← LinearMap.BilinForm.IsAlt.neg_eq hAlt]; ring
  have hrk : PhaseC_HA.matRank ops d (altRows d aMat) = d := by
    refine (PhaseC_HA.matRank_full_iff ops hOps (altRows d aMat)).2 fun u hu => ?_
    have huK : (fun k => eF (u k)) = 0 := hNd.1 _ fun v => by
      have h0 : eF c0 * B (fun k => eF (u k)) v = 0 := by
        rw [← haMat_eq]; change ∑ i, ∑ j, ρ (aMat i j) * (eF (u i) * v j) = 0
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := congrArg eF (hu (Array.ofFn fun i : Fin d => aMat j i) (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))
        rw [map_sum, map_zero] at hj
        have hrow : ∑ i : Fin d, ρ (aMat i j) * (eF (u i) * v j) =
            -(v j * ∑ i : Fin d, eF (⟨(Array.ofFn fun k : Fin d => aMat j k).getD i.1 ops.zero⟩ * u i)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hg : (Array.ofFn fun k : Fin d => aMat j k).getD i.1 ops.zero = aMat j i := by
            rw [Array.getD]; simp [i.2]
          rw [hg, map_mul]
          have hskew : ρ (aMat i j) = -ρ (aMat j i) := by
            have h1 := ((Bool.and_eq_true _ _).mp haltB).2
            simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h1
            have h2 : eF (⟨aMat i j⟩ + ⟨aMat j i⟩) = 0 := by
              change eF ⟨ops.add (aMat i j) (aMat j i)⟩ = 0; rw [h1 i j]; exact map_zero eF
            rw [map_add] at h2; exact eq_neg_of_add_eq_zero_left h2
          rw [hskew]; change -ρ (aMat j i) * (eF (u i) * v j) = -(v j * (ρ (aMat j i) * eF (u i))); ring
        rw [hrow, hj, mul_zero, neg_zero]
      exact (mul_eq_zero.1 h0).resolve_left (fun h => hc0_ne (eF.injective (h.trans (map_zero eF).symm)))
    funext k; exact eF.injective ((congrFun huK k).trans (map_zero eF).symm)
  have hperp_eq : ∀ x y : Fin M, perpS x y = (evalAltMat ops aMat (coord x) (coord y) == ops.zero) := fun x y => by
    apply Bool.eq_iff_iff.2
    rw [hperp x y, beq_iff_eq]
    have hev : eF ⟨evalAltMat ops aMat (coord x) (coord y)⟩ =
        altFormOfMat ρ aMat (fun i => ρ (coord x i)) (fun j => ρ (coord y j)) := by
      have h0 : eF.toRingHom ⟨ops.zero⟩ = 0 := by change eF 0 = 0; exact map_zero eF
      have hA : ∀ a b : Fin q, eF.toRingHom ⟨ops.add a b⟩ = eF.toRingHom ⟨a⟩ + eF.toRingHom ⟨b⟩ :=
        fun a b => by change eF (⟨a⟩ + ⟨b⟩) = eF ⟨a⟩ + eF ⟨b⟩; exact map_add eF ⟨a⟩ ⟨b⟩
      have hM : ∀ a b : Fin q, eF.toRingHom ⟨ops.mul a b⟩ = eF.toRingHom ⟨a⟩ * eF.toRingHom ⟨b⟩ :=
        fun a b => by change eF (⟨a⟩ * ⟨b⟩) = eF ⟨a⟩ * eF ⟨b⟩; exact map_mul eF ⟨a⟩ ⟨b⟩
      exact evalAltMat_eq ops eF.toRingHom h0 hA hM aMat (coord x) (coord y)
    have hzeq : evalAltMat ops aMat (coord x) (coord y) = ops.zero ↔
        eF ⟨evalAltMat ops aMat (coord x) (coord y)⟩ = 0 :=
      ⟨fun h => by rw [h]; exact map_zero eF, fun h => congrArg PhaseC_HA.FFCarrier.val (eF.injective (h.trans (map_zero eF).symm))⟩
    rw [hzeq, hev, haMat_eq, mul_eq_zero, or_iff_right
      (fun h => hc0_ne (eF.injective (h.trans (map_zero eF).symm)))]
  refine ⟨aMat, ?_, haltB, hrk, hperp_eq⟩
  have hfold_eq : perpPairs.foldl (fun acc p =>
      PhaseC_HA.insertRREF ops V acc (altRow ops sp (coord p.1) (coord p.2))) [] =
      rowsList.foldl (PhaseC_HA.insertRREF ops V) [] := by
    simp only [rowsList, List.foldl_map]
  unfold solveAltForm?
  dsimp only
  have hVne : ((PhaseC_HA.strictPairs d).length == 0) ≠ true := by
    change (V == 0) ≠ true
    rw [beq_eq_false_iff_ne.2 (by omega)]
    exact Bool.false_ne_true
  rw [ite_eq_right hVne]
  change (let pivs := perpPairs.foldl (fun acc p =>
      PhaseC_HA.insertRREF ops V acc (altRow ops sp (coord p.1) (coord p.2))) []
    if pivs.length != V - 1 then none
    else match PhaseC_HA.extractNullVec ops V pivs with
      | none => none
      | some cVec =>
        let aMat := aMatOfVec ops sp cVec
        if !isAltMatB ops aMat then none
        else if PhaseC_HA.matRank ops d (altRows d aMat) != d then none
        else if !(List.finRange M).all (fun x => (List.finRange M).all fun y =>
            perpS x y == (evalAltMat ops aMat (coord x) (coord y) == ops.zero)) then none
        else some aMat) = some aMat
  dsimp only
  rw [hfold_eq, hpiv_len, bne_self_eq_false, ite_eq_right Bool.false_ne_true, hextr]
  change (if !isAltMatB ops aMat then none
    else if PhaseC_HA.matRank ops d (altRows d aMat) != d then none
    else if !(List.finRange M).all (fun x => (List.finRange M).all fun y =>
        perpS x y == (evalAltMat ops aMat (coord x) (coord y) == ops.zero)) then none
    else some aMat) = some aMat
  have hall : (List.finRange M).all (fun x => (List.finRange M).all fun y =>
      perpS x y == (evalAltMat ops aMat (coord x) (coord y) == ops.zero)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]; exact hperp_eq
  simp only [haltB, hrk, hall, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]


end G4AltFormComplete

end GaloisGroups.E2E.Primitive
