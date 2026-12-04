import GaloisGroups.E2E.CameronGalois.BranchComplete
import GaloisGroups.E2E.CameronGalois.StructSound
import GaloisGroups.E2E.CameronGalois.StructComplete
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.Spec

/-!
# Cameron Structure Bridge (`PhaseB_PA_Cameron_F1.CameronStructBridge`)

Layer 2 bridge connecting `CameronGalois` (`ProductStructure`, `blockEnum`, `StructProg`, `CondC`)
with `WreathLift` (`Wr m r`) and `IsPAType`: computable `camSwapEquiv` / `wrToFinPerm` /
`permCongr_camSwapEquiv_wrToFinPerm`, `five_le_m_of_isPAType_isCameron`,
`two_pow_r_le_deg_of_struct`, and `condC_iff_ker_nontrivial`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

open Equiv Polynomial MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped commutatorElement

/-! ## Section 1: Computable Index-Order Bridge (`Fin r × Fin m` ↔ `Fin m × Fin r`) -/

section IndexSwapBridge

/-- Computable index-order swap `Fin (r * m) ≃ Fin (m * r)` from coordinate-first (`Fin r × Fin m`)
to point-first (`Fin m × Fin r`). -/
def camSwapEquiv (r m : ℕ) : Fin (r * m) ≃ Fin (m * r) :=
  (finProdFinEquiv (m := r) (n := m)).symm.trans ((Equiv.prodComm (Fin r) (Fin m)).trans (finProdFinEquiv (m := m) (n := r)))

/-- Point-first permutation action `Wr m r →* Perm (Fin (m * r))` via `Fin m × Fin r`. -/
def wrToFinPerm (m r : ℕ) : Wr m r →* Equiv.Perm (Fin (m * r)) :=
  (Equiv.permCongrHom ((Equiv.prodComm (Fin r) (Fin m)).trans (finProdFinEquiv (m := m) (n := r)))).toMonoidHom.comp (Wr.blockHom m r)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.camSwapEquiv
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.wrToFinPerm

theorem wrToFinPerm_apply (m r : ℕ) (w : Wr m r) (x : Fin m) (c : Fin r) :
    wrToFinPerm m r w (finProdFinEquiv (x, c)) = finProdFinEquiv (w.left (w.right c) x, w.right c) := by
  simp [wrToFinPerm, Wr.blockHom_apply, Wr.blockAct, Equiv.permCongr_apply]

theorem wrToFinPerm_injective {m r : ℕ} (hm : 0 < m) : Function.Injective (wrToFinPerm m r) :=
  (Equiv.permCongrHom _).injective.comp (Wr.blockHom_injective hm)

/-- Conjugating coordinate-first `Fin (r * m)` wreath permutations by `camSwapEquiv r m` yields
point-first `wrToFinPerm m r`. -/
theorem permCongr_camSwapEquiv_wrToFinPerm (r m : ℕ) (w : Wr m r) :
    Equiv.permCongr (camSwapEquiv r m)
      ((Equiv.permCongrHom (finProdFinEquiv (m := r) (n := m))) (Wr.blockHom m r w)) =
      wrToFinPerm m r w := by
  ext j; obtain ⟨⟨x, c⟩, rfl⟩ := (finProdFinEquiv (m := m) (n := r)).surjective j
  simp [camSwapEquiv, wrToFinPerm, Equiv.permCongr_apply, Wr.blockHom_apply, Wr.blockAct]

/-- Inverse direction: conjugating point-first `wrToFinPerm m r w` by `(camSwapEquiv r m).symm`
yields coordinate-first `Perm (Fin (r * m))`. -/
theorem permCongr_camSwapEquiv_symm_wrToFinPerm (r m : ℕ) (w : Wr m r) :
    Equiv.permCongr (camSwapEquiv r m).symm (wrToFinPerm m r w) =
      (Equiv.permCongrHom (finProdFinEquiv (m := r) (n := m))) (Wr.blockHom m r w) := by
  rw [← permCongr_camSwapEquiv_wrToFinPerm r m w]; ext i; simp [Equiv.permCongr_apply]

/-- Specialization of `permCongr_camSwapEquiv_wrToFinPerm` to `blockEnum S`. -/
theorem permCongr_camSwapEquiv_blockEnum {f : ℤ[X]} {Γ : SimpleGraph (Fin f.natDegree)}
    (S : ProductStructure Γ) (w : Wr S.m S.r) :
    Equiv.permCongr (camSwapEquiv S.r S.m)
      (Equiv.permCongr (blockEnum S).symm (Wr.blockHom S.m S.r w)) = wrToFinPerm S.m S.r w :=
  permCongr_camSwapEquiv_wrToFinPerm S.r S.m w

/-- Transporting `GalLab H (hLab ℓ S hc₀ hH)` along `finCongr (natDegree_of_prod hH)` and
`camSwapEquiv S.r S.m` lands inside `wrToFinPerm S.m S.r '' S.pull (GalLab f ℓ)`. -/
theorem mem_galLab_H_iff_wrToFinPerm {f : ℤ[X]} (ℓ : Labelling f)
    {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)
    (hinj : Function.Injective S.toPerm) (hle : galPermGroup (fQ f) ℂ ℓ ≤ S.toPerm.range)
    {c₀ : ℕ} (hc₀ : Function.Injective (thetaOf (fQ f) ℂ ℓ S c₀))
    {H : ℤ[X]} (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (exprVal ℓ (thetaFun S c₀ j))))
    (hsep : (fQ f).Separable) (hm : 0 < S.m) (π : Equiv.Perm (Fin H.natDegree)) :
    π ∈ E2E.GalLab H (hLab ℓ S hc₀ hH) ↔
      ∃ w ∈ S.pull (galPermGroup (fQ f) ℂ ℓ),
        Equiv.permCongr ((finCongr (natDegree_of_prod hH)).trans (camSwapEquiv S.r S.m)) π =
          wrToFinPerm S.m S.r w := by
  rw [mem_galLab_H ℓ S hinj hle hc₀ hH hsep hm π]; constructor
  · rintro ⟨w, hw, hact⟩; refine ⟨w, hw, ?_⟩; rw [← permCongr_camSwapEquiv_blockEnum S w]; ext j
    obtain ⟨i, rfl⟩ := ((finCongr (natDegree_of_prod hH)).trans (camSwapEquiv S.r S.m)).surjective j
    have hact' := hact i
    simp only [hEnum, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, Wr.blockHom_apply] at hact' ⊢
    exact congrArg Fin.val (congrArg (camSwapEquiv S.r S.m) (by rw [Equiv.symm_symm, hact', Equiv.symm_apply_apply]))
  · rintro ⟨w, hw, heq⟩; refine ⟨w, hw, fun i => ?_⟩
    have h1 := congrArg (fun g : Equiv.Perm (Fin (S.m * S.r)) =>
      g (camSwapEquiv S.r S.m (finCongr (natDegree_of_prod hH) i))) heq
    rw [← permCongr_camSwapEquiv_blockEnum S w] at h1
    simp only [Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, Wr.blockHom_apply] at h1
    have h2 : finCongr (natDegree_of_prod hH) (π i) =
        (blockEnum S).symm (w.blockAct (blockEnum S (finCongr (natDegree_of_prod hH) i))) := by
      simpa using (camSwapEquiv S.r S.m).injective h1
    have h3 := congrArg (blockEnum S) h2; simp only [Equiv.apply_symm_apply] at h3
    simpa [hEnum] using h3.symm

end IndexSwapBridge

/-! ## Section 2: `five_le_m_of_isPAType_isCameron` -/

section PAMinDegree

private theorem isSolvable_alternatingGroup_three : Group.IsSolvable (alternatingGroup (Fin 3)) := by
  have hperm : ∀ a b : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → a * b = b * a := by decide
  let _ : CommGroup (alternatingGroup (Fin 3)) :=
    { (inferInstance : Group (alternatingGroup (Fin 3))) with
      mul_comm := fun a b => Subtype.ext (hperm a.1 b.1
        (Equiv.Perm.mem_alternatingGroup.1 a.2) (Equiv.Perm.mem_alternatingGroup.1 b.2)) }
  infer_instance

private theorem isSolvable_alternatingGroup_four : Group.IsSolvable (alternatingGroup (Fin 4)) := by
  let V : Finset (Equiv.Perm (Fin 4)) :=
    {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}
  have hV1 : (1 : Equiv.Perm (Fin 4)) ∈ V := by decide
  have hVm : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by decide
  have hVi : ∀ x ∈ V, x⁻¹ ∈ V := by decide
  have hVc : ∀ a b : Equiv.Perm (Fin 4), Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → a * b * a⁻¹ * b⁻¹ ∈ V := by decide
  have hVa : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x := by decide
  let V4 : Subgroup (alternatingGroup (Fin 4)) :=
    { carrier := {x | x.1 ∈ V}, one_mem' := hV1, mul_mem' := fun hx hy => hVm _ hx _ hy, inv_mem' := fun hx => hVi _ hx }
  have hder1 : Subgroup.derivedSeries (alternatingGroup (Fin 4)) 1 ≤ V4 := by
    rw [Subgroup.derivedSeries_one]
    exact Subgroup.commutator_le.2 fun a _ b _ => hVc a.1 b.1
      (Equiv.Perm.mem_alternatingGroup.1 a.2) (Equiv.Perm.mem_alternatingGroup.1 b.2)
  have hder2 : Subgroup.derivedSeries (alternatingGroup (Fin 4)) 2 = ⊥ := by
    rw [Subgroup.derivedSeries_succ, eq_bot_iff]
    refine (Subgroup.commutator_mono hder1 hder1).trans (Subgroup.commutator_le.2 fun x hx y hy => ?_)
    have hxy : x * y = y * x := Subtype.ext (hVa x.1 hx y.1 hy)
    rw [Subgroup.mem_bot, commutatorElement_def, hxy, mul_inv_cancel_right, mul_inv_cancel]
  exact ⟨⟨2, hder2⟩⟩

private theorem derivedSeries_map_le' {A B : Type*} [Group A] [Group B] (f : A →* B) :
    ∀ n a, a ∈ Subgroup.derivedSeries A n → f a ∈ Subgroup.derivedSeries B n
  | 0, _, _ => Subgroup.mem_top _
  | n + 1, a, ha => by
    rw [Subgroup.derivedSeries_succ, Subgroup.commutator_def] at ha ⊢
    refine Subgroup.closure_induction (fun _ ⟨h, hh, k, hk, hhk⟩ => Subgroup.subset_closure
        ⟨f h, derivedSeries_map_le' f n h hh, f k, derivedSeries_map_le' f n k hk, by rw [← map_commutatorElement, hhk]⟩)
      (by rw [map_one]; exact Subgroup.one_mem _)
      (fun _ _ _ _ ihx ihy => by rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy)
      (fun _ _ ih => by rw [map_inv]; exact Subgroup.inv_mem _ ih) ha

private theorem isSolvable_of_inj {A B : Type*} [Group A] [Group B] [Group.IsSolvable B]
    (f : A →* B) (hf : Function.Injective f) : Group.IsSolvable A := by
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable B›.solvable
  exact ⟨⟨n, eq_bot_iff.2 fun a ha => Subgroup.mem_bot.2 (hf <| by
    have hfa := derivedSeries_map_le' f n a ha
    rw [hn, Subgroup.mem_bot] at hfa; exact hfa.trans (map_one f).symm)⟩⟩

private theorem isSolvable_pi_fin {A : Type*} [Group A] [Group.IsSolvable A] (r : ℕ) :
    Group.IsSolvable (Fin r → A) := by
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable A›.solvable
  exact ⟨⟨n, eq_bot_iff.2 fun f hf => Subgroup.mem_bot.2 (funext fun i => by
    have hfi := derivedSeries_map_le' (Pi.evalMonoidHom (fun _ : Fin r => A) i) n f hf
    rw [hn, Subgroup.mem_bot] at hfi; exact hfi)⟩⟩

private theorem baseGroup_normal_of_le_productGroup {Δ : Type} {H S : Subgroup (Equiv.Perm Δ)}
    {r : ℕ} {G' : Subgroup (Equiv.Perm (Fin r → Δ))} (htop : G' ≤ productGroup H r)
    (hSH : S ≤ H) (hSn : (S.subgroupOf H).Normal) : ((baseGroup S r).subgroupOf G').Normal := by
  refine ⟨fun ⟨n, hnG⟩ ⟨σ, hσ, hσeq⟩ ⟨g, hgG⟩ => ?_⟩
  rw [Subgroup.mem_subgroupOf]
  have hσl : ∀ l, σ l ∈ S := fun l => hσ l (Set.mem_univ l)
  obtain ⟨τ, ρ, hρ, hform⟩ := htop hgG
  have hconj : g * baseHom Δ r σ * g⁻¹ = baseHom Δ r fun l => ρ (τ⁻¹ l) * σ (τ⁻¹ l) * (ρ (τ⁻¹ l))⁻¹ := by
    ext z l
    have h1 := hform (baseHom Δ r σ (g⁻¹ z)) (τ⁻¹ l)
    have h2 : g⁻¹ z (τ⁻¹ l) = (ρ (τ⁻¹ l))⁻¹ (z l) := by
      have hz := hform (g⁻¹ z) (τ⁻¹ l); have hgg : g (g⁻¹ z) (τ (τ⁻¹ l)) = z l := by simp
      rw [hgg] at hz; exact ((congrArg (fun a => (ρ (τ⁻¹ l))⁻¹ a) hz).trans (by simp)).symm
    have hτl : τ (τ⁻¹ l) = l := τ.apply_symm_apply l
    change g (baseHom Δ r σ (g⁻¹ z)) l = _
    rw [← hτl, h1, baseHom_apply, h2, hτl]; rfl
  change g * n * g⁻¹ ∈ baseGroup S r
  rw [show n = baseHom Δ r σ from hσeq.symm, hconj]
  exact mem_baseGroup.2 ⟨_, fun l => hSn.conj_mem ⟨_, hSH (hσl (τ⁻¹ l))⟩ (hσl (τ⁻¹ l)) ⟨ρ (τ⁻¹ l), hρ _⟩, rfl⟩

private theorem pa_no_nontrivial_solvable_normal {Δ : Type} {r : ℕ}
    {G' : Subgroup (Equiv.Perm (Fin r → Δ))} {H0 S0 : Subgroup (Equiv.Perm Δ)}
    (hS0_le : S0 ≤ H0) (hS0_norm : (S0.subgroupOf H0).Normal)
    (hS0_simp : IsSimpleGroup S0) (hS0_nonab : ∃ x y : S0, x * y ≠ y * x)
    (hH0_AS : IsAlmostSimple H0) (hBase : baseGroup S0 r ≤ G') (hTop : G' ≤ productGroup H0 r)
    {M : Subgroup (Equiv.Perm (Fin r → Δ))} (hM_le : M ≤ G') (hM_norm : (M.subgroupOf G').Normal)
    (hM_solv : Group.IsSolvable M) : M = ⊥ := by
  classical
  have hntΔ : Nontrivial Δ := by
    obtain ⟨x, y, hxy⟩ := hS0_nonab; by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact hxy (Subtype.ext (Equiv.ext fun _ => Subsingleton.elim _ _))
  obtain ⟨T0, hT0_le, hT0_norm, hT0_simp, _, hT0_cent⟩ := hH0_AS
  have hS0_eq_T0 : S0 = T0 := by
    let I : Subgroup S0 := (S0 ⊓ T0).subgroupOf S0
    have : I.Normal := ⟨fun ⟨n, _⟩ ⟨hnS, hnT⟩ ⟨s, hsS⟩ =>
      ⟨S0.mul_mem (S0.mul_mem hsS hnS) (S0.inv_mem hsS), hT0_norm.conj_mem ⟨n, hT0_le hnT⟩ hnT ⟨s, hS0_le hsS⟩⟩⟩
    rcases hS0_simp.eq_bot_or_eq_top_of_normal I with hbot | htop
    · exfalso
      have hcomm : S0 ≤ Subgroup.centralizer (T0 : Set (Equiv.Perm Δ)) := fun s hs t ht => by
        have h1 : s * t * s⁻¹ * t⁻¹ ∈ S0 := by
          simpa [mul_assoc] using S0.mul_mem hs (hS0_norm.conj_mem ⟨s⁻¹, hS0_le (S0.inv_mem hs)⟩ (S0.inv_mem hs) ⟨t, hT0_le ht⟩)
        have h2 : s * t * s⁻¹ * t⁻¹ ∈ T0 := T0.mul_mem (hT0_norm.conj_mem ⟨t, hT0_le ht⟩ ht ⟨s, hS0_le hs⟩) (T0.inv_mem ht)
        have hm : (⟨s * t * s⁻¹ * t⁻¹, h1⟩ : S0) ∈ (⊥ : Subgroup S0) := hbot ▸ (⟨h1, h2⟩ : _ ∈ I)
        rw [Subgroup.mem_bot] at hm; have heq : s * t * s⁻¹ * t⁻¹ = 1 := congrArg Subtype.val hm
        calc t * s = (s * t * s⁻¹ * t⁻¹)⁻¹ * (s * t) := by group
          _ = s * t := by rw [heq, inv_one, one_mul]
      obtain ⟨x, y, hxy⟩ := hS0_nonab
      have hx : x.1 ∈ (⊥ : Subgroup (Equiv.Perm Δ)) := hT0_cent ▸ ⟨hcomm x.2, hS0_le x.2⟩
      have hy : y.1 ∈ (⊥ : Subgroup (Equiv.Perm Δ)) := hT0_cent ▸ ⟨hcomm y.2, hS0_le y.2⟩
      exact hxy (Subtype.ext (by simp [Subgroup.mem_bot.1 hx, Subgroup.mem_bot.1 hy]))
    · have hST : S0 ≤ T0 := fun s hs => (htop.symm ▸ Subgroup.mem_top (⟨s, hs⟩ : S0) : _ ∈ I).2
      let J : Subgroup T0 := S0.subgroupOf T0
      have : J.Normal := ⟨fun ⟨n, _⟩ hnS ⟨t, htT⟩ => hS0_norm.conj_mem ⟨n, hS0_le hnS⟩ hnS ⟨t, hT0_le htT⟩⟩
      rcases hT0_simp.eq_bot_or_eq_top_of_normal J with hbot | htop'
      · exfalso; obtain ⟨x, y, hxy⟩ := hS0_nonab
        have hx : (⟨x.1, hST x.2⟩ : T0) ∈ (⊥ : Subgroup T0) := hbot ▸ (x.2 : _ ∈ J)
        have hy : (⟨y.1, hST y.2⟩ : T0) ∈ (⊥ : Subgroup T0) := hbot ▸ (y.2 : _ ∈ J)
        rw [Subgroup.mem_bot] at hx hy
        have hx1 : (x : Equiv.Perm Δ) = 1 := congrArg Subtype.val hx
        have hy1 : (y : Equiv.Perm Δ) = 1 := congrArg Subtype.val hy
        exact hxy (Subtype.ext (by simp [hx1, hy1]))
      · exact le_antisymm hST fun t ht => (htop'.symm ▸ Subgroup.mem_top (⟨t, ht⟩ : T0) : _ ∈ J)
  have hS0_cent : Subgroup.centralizer (S0 : Set (Equiv.Perm Δ)) ⊓ H0 = ⊥ := hS0_eq_T0 ▸ hT0_cent
  have hBase_norm : ((baseGroup S0 r).subgroupOf G').Normal := baseGroup_normal_of_le_productGroup hTop hS0_le hS0_norm
  let K : Subgroup (Equiv.Perm (Fin r → Δ)) := M ⊓ baseGroup S0 r
  by_cases hK_bot : K = ⊥
  · rw [eq_bot_iff]; intro m hm
    have hcomm_base : ∀ b ∈ baseGroup S0 r, m * b = b * m := fun b hb => by
      have h1 : m * b * m⁻¹ * b⁻¹ ∈ M := by simpa [mul_assoc] using M.mul_mem hm (hM_norm.conj_mem ⟨m⁻¹, hM_le (M.inv_mem hm)⟩ (M.inv_mem hm) ⟨b, hBase hb⟩)
      have h2 : m * b * m⁻¹ * b⁻¹ ∈ baseGroup S0 r := (baseGroup S0 r).mul_mem (hBase_norm.conj_mem ⟨b, hBase hb⟩ hb ⟨m, hM_le hm⟩) ((baseGroup S0 r).inv_mem hb)
      have hbot_mem : m * b * m⁻¹ * b⁻¹ ∈ (⊥ : Subgroup _) := hK_bot ▸ (⟨h1, h2⟩ : _ ∈ K)
      rw [Subgroup.mem_bot] at hbot_mem
      calc m * b = (m * b * m⁻¹ * b⁻¹) * (b * m) := by group
        _ = b * m := by rw [hbot_mem, one_mul]
    have hb_single : ∀ l s, s ∈ S0 → baseHom Δ r (Pi.mulSingle l s) ∈ baseGroup S0 r := fun l s hs =>
      mem_baseGroup.2 ⟨Pi.mulSingle l s, fun j => by
        by_cases hj : j = l; · subst hj; simpa using hs
        · rw [Pi.mulSingle_eq_of_ne hj]; exact S0.one_mem, rfl⟩
    obtain ⟨τ, σ, hσ, hm_form⟩ := hTop (hM_le hm)
    have hτ : τ = 1 := Equiv.ext fun l => by
      by_contra htl; obtain ⟨x, y, hxy⟩ := hS0_nonab
      obtain ⟨s, hsS, hsne⟩ : ∃ s ∈ S0, s ≠ 1 := by
        by_cases hx : (x.1 : Equiv.Perm Δ) = 1
        · exact ⟨y.1, y.2, fun hy => hxy (Subtype.ext (by simp [hx, hy]))⟩
        · exact ⟨x.1, x.2, hx⟩
      obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Δ, s a₀ ≠ a₀ := by by_contra h; push Not at h; exact hsne (Equiv.ext h)
      let b := baseHom Δ r (Pi.mulSingle l s)
      have hev := congrArg (fun g : Equiv.Perm (Fin r → Δ) => g (fun _ => a₀) (τ l)) (hcomm_base b (hb_single l s hsS))
      simp only [Equiv.Perm.mul_apply] at hev
      rw [hm_form _ l, show b (m (fun _ => a₀)) (τ l) = m (fun _ => a₀) (τ l) by simp [b, baseHom_apply, Pi.mulSingle_eq_of_ne (show τ l ≠ l from htl)],
        hm_form _ l, show b (fun _ => a₀) l = s a₀ by simp [b, baseHom_apply, Pi.mulSingle_eq_same]] at hev
      exact ha₀ ((σ l).injective hev)
    subst hτ
    have hm_base : m = baseHom Δ r σ := Equiv.ext fun z => funext fun l => by simpa [baseHom_apply] using hm_form z l
    have hσ_one : ∀ l, σ l = 1 := fun l => by
      rw [← Subgroup.mem_bot, ← hS0_cent]; refine ⟨fun s hs => ?_, hσ l⟩; ext a
      simpa [Equiv.Perm.mul_apply, hm_base, baseHom_apply, Pi.mulSingle_eq_same] using
        congrArg (fun g : Equiv.Perm (Fin r → Δ) => g (fun _ => a) l) (hcomm_base _ (hb_single l s hs)).symm
    rw [hm_base]; exact Equiv.ext fun z => funext fun l => by simp [hσ_one l]
  · exfalso; obtain ⟨⟨k, hkK⟩, hkne⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hK_bot; obtain ⟨σ, hσ, hσeq⟩ := mem_baseGroup.1 hkK.2
    obtain ⟨c, hc⟩ : ∃ c : Fin r, σ c ≠ 1 := by
      by_contra h; push Not at h; apply hkne; ext1; dsimp only [Subtype.coe_mk]
      rw [← hσeq]; exact Equiv.ext fun z => funext fun c => by simp [h c]
    let emb : (Fin r → S0) →* Equiv.Perm (Fin r → Δ) := (baseHom Δ r).comp ⟨⟨fun f j => (f j).1, rfl⟩, fun _ _ => rfl⟩
    let Mpi : Subgroup (Fin r → S0) := K.comap emb
    have hMpi_norm : Mpi.Normal := ⟨fun f hf g => by
      change emb (g * f * g⁻¹) ∈ K; have hgB : emb g ∈ baseGroup S0 r := mem_baseGroup.2 ⟨_, fun j => (g j).2, rfl⟩
      rw [map_mul, map_mul, map_inv]
      exact ⟨hM_norm.conj_mem ⟨emb f, hM_le hf.1⟩ hf.1 ⟨emb g, hBase hgB⟩, (baseGroup S0 r).mul_mem ((baseGroup S0 r).mul_mem hgB hf.2) ((baseGroup S0 r).inv_mem hgB)⟩⟩
    let Pc : Subgroup S0 := Mpi.map (Pi.evalMonoidHom (fun _ : Fin r => S0) c)
    have : Pc.Normal := ⟨fun _ ⟨f, hf, hfe⟩ s => ⟨(fun _ => s) * f * (fun _ => s)⁻¹, hMpi_norm.conj_mem f hf _, by simp [← hfe]⟩⟩
    have hPc_ne : Pc ≠ ⊥ := fun hbot => hc <| by
      have hf_mem : (fun j => (⟨σ j, hσ j⟩ : S0)) ∈ Mpi := by show (baseHom Δ r) σ ∈ K; rw [hσeq]; exact hkK
      have hmem : (⟨σ c, hσ c⟩ : S0) ∈ (⊥ : Subgroup S0) := hbot ▸ (⟨_, hf_mem, rfl⟩ : (⟨σ c, hσ c⟩ : S0) ∈ Pc)
      exact congrArg Subtype.val (Subgroup.mem_bot.1 hmem)
    have hPc_top : Pc = ⊤ := (hS0_simp.eq_bot_or_eq_top_of_normal Pc).resolve_left hPc_ne
    have hφ_inj : Function.Injective ((emb.comp Mpi.subtype).codRestrict K fun x => x.2) := fun f₁ f₂ h => by
      obtain ⟨a₀⟩ := hntΔ.to_nonempty; refine Subtype.ext (funext fun j => Subtype.ext (Equiv.ext fun a => ?_))
      have hv : (emb f₁.1) (Function.update (fun _ => a₀) j a) j = (emb f₂.1) (Function.update (fun _ => a₀) j a) j :=
        congrArg (fun x : K => (x : Equiv.Perm (Fin r → Δ)) (Function.update (fun _ => a₀) j a) j) h
      simpa [emb, baseHom_apply] using hv
    have _ : Group.IsSolvable K := isSolvable_of_inj (Subgroup.inclusion (inf_le_left : K ≤ M)) (Subgroup.inclusion_injective _)
    have _ : Group.IsSolvable Mpi := isSolvable_of_inj _ hφ_inj
    have _ : Group.IsSolvable Pc := Group.isSolvable_of_surjective
      (f := (Pi.evalMonoidHom (fun _ : Fin r => S0) c).subgroupMap Mpi) fun ⟨_, f, hf, rfl⟩ => ⟨⟨f, hf⟩, rfl⟩
    have hS0_solv : Group.IsSolvable S0 := isSolvable_of_inj
      (MulEquiv.ofBijective Pc.subtype ⟨Subtype.val_injective, fun s => ⟨⟨s, hPc_top ▸ Subgroup.mem_top s⟩, rfl⟩⟩).symm.toMonoidHom (MulEquiv.injective _)
    obtain ⟨n, hn⟩ := hS0_solv.solvable
    have hder : ∀ m : ℕ, Subgroup.derivedSeries S0 m = ⊤ := fun m => by
      induction m with
      | zero => exact Subgroup.derivedSeries_zero S0
      | succ m ih =>
        rw [Subgroup.derivedSeries_succ, ih]; refine (hS0_simp.eq_bot_or_eq_top_of_normal _).resolve_left fun hbot => ?_
        obtain ⟨x, y, hxy⟩ := hS0_nonab
        have hc : ⁅x, y⁆ ∈ (⊥ : Subgroup S0) := hbot ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
        rw [Subgroup.mem_bot, commutatorElement_def] at hc
        exact hxy (by calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
          _ = y * x := by rw [hc, one_mul])
    obtain ⟨x, y, hxy⟩ := hS0_nonab; have hbotS := (hder n).symm.trans hn
    have hx : x ∈ (⊥ : Subgroup S0) := hbotS ▸ Subgroup.mem_top x; have hy : y ∈ (⊥ : Subgroup S0) := hbotS ▸ Subgroup.mem_top y
    rw [Subgroup.mem_bot] at hx hy; exact hxy (by simp [hx, hy])

/-- **Every `PA` group that is also a Cameron group of type `(m, k, r)` has `5 ≤ m`.** -/
theorem five_le_m_of_isPAType_isCameron {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Equiv.Perm Ω)} (hPA : IsPAType G) {m k r : ℕ}
    (hCam : E2E.IsCameron G m k r) : 5 ≤ m := by
  by_contra hm5; obtain ⟨hk1, hkm, hr1, _, e, hCamBase, hCamTop⟩ := hCam
  have _ : Group.IsSolvable (alternatingGroup (Fin m)) := by
    rcases (by omega : m = 3 ∨ m = 4) with rfl | rfl
    · exact isSolvable_alternatingGroup_three
    · exact isSolvable_alternatingGroup_four
  have _ : Group.IsSolvable (Fin r → alternatingGroup (Fin m)) := isSolvable_pi_fin r
  let embA : (Fin r → alternatingGroup (Fin m)) →* Equiv.Perm (Fin r → KSet m k) :=
    (baseHom (KSet m k) r).comp ⟨⟨fun f c => ksetHom (Fin m) k (f c).1, funext fun _ => map_one _⟩,
      fun _ _ => funext fun _ => map_mul _ _ _⟩
  have hembA_range : embA.range = cameronBase m k r := by
    ext g; simp only [MonoidHom.mem_range, cameronBase, mem_baseGroup]; constructor
    · rintro ⟨f, rfl⟩; exact ⟨fun c => ksetHom (Fin m) k (f c).1, fun c => ⟨_, (f c).2, rfl⟩, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩; choose t ht hteq using hσ
      exact ⟨fun c => ⟨t c, ht c⟩, Equiv.ext fun z => funext fun c => by simp [embA, hteq c]⟩
  have _ : Group.IsSolvable (cameronBase m k r) :=
    hembA_range ▸ Group.isSolvable_of_surjective embA.rangeRestrict_surjective
  have hBase_ne : cameronBase m k r ≠ ⊥ := fun hbot => by
    let a0 : Fin m := ⟨0, by omega⟩; let a1 : Fin m := ⟨1, by omega⟩; let a2 : Fin m := ⟨2, by omega⟩
    have h01 : a0 ≠ a1 := by simp [a0, a1];
    have h02 : a0 ≠ a2 := by simp [a0, a2]
    let t := Equiv.swap a0 a1 * Equiv.swap a0 a2
    have ht_alt : t ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h02]; decide
    obtain ⟨A, hA1, hA0⟩ := ProductStructure.exists_kset_mem_not_mem hk1 (by omega : k < m) h01.symm
    let c0 : Fin r := ⟨0, hr1⟩; let g := baseHom (KSet m k) r (Pi.mulSingle c0 (ksetHom (Fin m) k t))
    have hg_mem : g ∈ cameronBase m k r := mem_baseGroup.2 ⟨Pi.mulSingle c0 _, fun c => by
      by_cases hc : c = c0; · subst hc; simpa using ⟨t, ht_alt, rfl⟩
      · rw [Pi.mulSingle_eq_of_ne hc]; exact Subgroup.one_mem _, rfl⟩
    have h0 := congrArg (fun π : Equiv.Perm (Fin r → KSet m k) => a0 ∈ (π (fun _ => A) c0).1) (Subgroup.mem_bot.1 (hbot ▸ hg_mem))
    exact hA0 (h0 ▸ by
      simp only [g, baseHom_apply, Pi.mulSingle_eq_same, ksetHom_apply_val, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨a1, hA1, by simp [t, a0, a1, a2, Equiv.swap_apply_def]⟩)
  have hBase_norm : ((cameronBase m k r).subgroupOf (G.map (Equiv.permCongrHom e).toMonoidHom)).Normal :=
    baseGroup_normal_of_le_productGroup hCamTop (fun _ ⟨a, _, ha⟩ => ⟨a, ha⟩) ⟨fun ⟨x, _⟩ ⟨a, haA, hax⟩ ⟨y, b, hby⟩ => by
      rw [Subgroup.mem_subgroupOf]
      refine ⟨b * a * b⁻¹, (inferInstance : (alternatingGroup (Fin m)).Normal).conj_mem a haA b, ?_⟩
      change ksetHom (Fin m) k (b * a * b⁻¹) = y * x * y⁻¹; have hax' : ksetHom (Fin m) k a = x := hax; rw [map_mul, map_mul, map_inv, hby, hax']⟩
  let M : Subgroup (Equiv.Perm Ω) := (cameronBase m k r).comap (Equiv.permCongrHom e).toMonoidHom
  have hM_le : M ≤ G := fun g hg => by obtain ⟨g', hg', hgg'⟩ := hCamBase hg; rwa [← (Equiv.permCongrHom e).injective hgg']
  have hM_norm : (M.subgroupOf G).Normal := ⟨fun ⟨x, _⟩ hxM ⟨g, hg⟩ => by
    rw [Subgroup.mem_subgroupOf]; change (Equiv.permCongrHom e).toMonoidHom (g * x * g⁻¹) ∈ cameronBase m k r
    rw [map_mul, map_mul, map_inv]; exact hBase_norm.conj_mem ⟨_, hCamBase hxM⟩ hxM ⟨_, ⟨g, hg, rfl⟩⟩⟩
  have hM_ne : M ≠ ⊥ := fun hbot => hBase_ne <| eq_bot_iff.2 fun y hy => by
    obtain ⟨g, hg, rfl⟩ := hCamBase hy; have hgM : g ∈ (⊥ : Subgroup (Equiv.Perm Ω)) := hbot ▸ (hy : g ∈ M)
    rw [Subgroup.mem_bot.1 hgM, map_one]; exact Subgroup.mem_bot.2 rfl
  have _ : Group.IsSolvable M := isSolvable_of_inj ((Equiv.permCongrHom e).toMonoidHom.comp M.subtype |>.codRestrict (cameronBase m k r) fun x => x.2)
    fun a b h => Subtype.ext ((Equiv.permCongrHom e).injective (congrArg Subtype.val h))
  obtain ⟨Δ, _, _, r', H0, S0, _, _, hH0_AS, hS0_le, hS0_norm, hS0_simp, hS0_nonab, ι, hPA_base, hPA_top, _⟩ := hPA
  let M' := M.map (Equiv.permCongrHom ι).toMonoidHom
  have hM'_norm : (M'.subgroupOf (G.map (Equiv.permCongrHom ι).toMonoidHom)).Normal := ⟨fun ⟨_, _⟩ ⟨m, hmM, hm_eq⟩ ⟨_, g, hgG, hg_eq⟩ => by
    rw [Subgroup.mem_subgroupOf]
    refine ⟨g * m * g⁻¹, hM_norm.conj_mem ⟨m, hM_le hmM⟩ hmM ⟨g, hgG⟩, ?_⟩
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]; rw [hg_eq, hm_eq]; rfl⟩
  have _ : Group.IsSolvable M' := isSolvable_of_inj
    (Subgroup.equivMapOfInjective M (Equiv.permCongrHom ι).toMonoidHom (Equiv.permCongrHom ι).injective).symm.toMonoidHom (MulEquiv.injective _)
  have hM'_bot := pa_no_nontrivial_solvable_normal hS0_le hS0_norm hS0_simp hS0_nonab hH0_AS hPA_base hPA_top (Subgroup.map_mono hM_le) hM'_norm inferInstance
  exact hM_ne (eq_bot_iff.2 fun m hmM => Subgroup.mem_bot.2 <| (Equiv.permCongrHom ι).injective <| by
    have hmem : (Equiv.permCongrHom ι).toMonoidHom m ∈ (⊥ : Subgroup (Equiv.Perm (Fin r' → Δ))) := hM'_bot ▸ ⟨m, hmM, rfl⟩
    have h1 : Equiv.permCongrHom ι m = 1 := Subgroup.mem_bot.1 hmem
    exact h1.trans (map_one _).symm)

end PAMinDegree

/-! ## Section 3: Uniform Degree Bound & Condition (c) Kernel Equivalence -/

section DegreeAndCondC

/-- Uniform exponential guard `2 ^ S.r ≤ f.natDegree` (`5 ^ r ≤ C(m, k) ^ r = f.natDegree`). -/
theorem two_pow_r_le_deg_of_struct {f : ℤ[X]} {Γ : SimpleGraph (Fin f.natDegree)}
    (S : ProductStructure Γ) (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) :
    2 ^ S.r ≤ f.natDegree := by
  have hchoose_mono : ∀ j, 2 * (j + 1) ≤ S.m → S.m.choose j ≤ S.m.choose (j + 1) := fun j hj => by
    have heq := Nat.choose_succ_right_eq S.m j; by_contra hlt; push Not at hlt
    have h1 := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < S.m - j)
    have h2 : (j + 1) * S.m.choose (j + 1) ≤ (S.m - j) * S.m.choose (j + 1) := Nat.mul_le_mul_right _ (by omega); linarith
  have h5_ch : 5 ≤ S.m.choose S.k := by
    have h1 : 5 ≤ S.m.choose 1 := by rw [Nat.choose_one_right]; exact h5
    have hid : ∀ d, 1 + d ≤ S.k → S.m.choose 1 ≤ S.m.choose (1 + d) := fun d hd => by
      induction d with | zero => exact le_rfl | succ d ih => exact (ih (by omega)).trans (hchoose_mono (1 + d) (by omega))
    have hk_le := hid (S.k - 1) (by omega); rw [Nat.add_sub_cancel' hk] at hk_le; exact h1.trans hk_le
  calc 2 ^ S.r ≤ 5 ^ S.r := Nat.pow_le_pow_left (by omega) _
    _ ≤ (S.m.choose S.k) ^ S.r := Nat.pow_le_pow_left h5_ch _
    _ = Fintype.card (Fin S.r → KSet S.m S.k) := by simp [Fintype.card_fin, KSet, Fintype.card_subtype]
    _ = f.natDegree := by simpa using (Fintype.card_congr S.ι.toEquiv).symm

/-- **Condition (c) iff top-action kernel is nontrivial** on `G ≤ Wr m r`. -/
theorem condC_iff_ker_nontrivial {m r : ℕ} (G : Subgroup (Wr m r)) :
    CondC G ↔ (SemidirectProduct.rightHom.comp G.subtype).ker ≠ ⊥ := by
  constructor
  · rintro ⟨w, hw, hw1, hne⟩ hbot; apply hne
    have hmem : (⟨w, hw⟩ : G) ∈ (⊥ : Subgroup G) := hbot ▸ hw1
    exact congrArg Subtype.val (Subgroup.mem_bot.1 hmem)
  · intro hne; obtain ⟨⟨⟨w, hw⟩, hwk⟩, hwne⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
    exact ⟨w, hw, hwk, fun h => hwne (Subtype.ext (Subtype.ext h))⟩

/-- Variant of `condC_iff_ker_nontrivial` as `G ⊓ SemidirectProduct.rightHom.ker ≠ ⊥`. -/
theorem condC_iff_inf_rightHom_ker_ne_bot {m r : ℕ} (G : Subgroup (Wr m r)) :
    CondC G ↔ G ⊓ SemidirectProduct.rightHom.ker ≠ ⊥ := by
  rw [condC_iff_ker_nontrivial]; constructor
  · intro hne hbot; apply hne; rw [eq_bot_iff]; rintro ⟨w, hw⟩ hwker
    have hmem : w ∈ (⊥ : Subgroup (Wr m r)) := hbot ▸ (⟨hw, hwker⟩ : w ∈ G ⊓ SemidirectProduct.rightHom.ker)
    exact Subgroup.mem_bot.2 (Subtype.ext (Subgroup.mem_bot.1 hmem))
  · intro hne hbot; apply hne; rw [eq_bot_iff]; intro w ⟨hw, hwker⟩
    have hmem : (⟨w, hw⟩ : G) ∈ (⊥ : Subgroup G) := hbot ▸ hwker
    exact Subgroup.mem_bot.2 (congrArg Subtype.val (Subgroup.mem_bot.1 hmem))

/-- Coordinate-polynomial kernel characterization of Condition (c): `CondC (S.pull Gal(f))` holds
iff `GalLab H (hLab ℓ S hc₀ hH)` contains a nontrivial element preserving every block `{c} × [m]`. -/
theorem condC_pull_iff_galLab_ker_nontrivial {f : ℤ[X]} (ℓ : Labelling f)
    {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)
    (hinj : Function.Injective S.toPerm) (hle : galPermGroup (fQ f) ℂ ℓ ≤ S.toPerm.range)
    {c₀ : ℕ} (hc₀ : Function.Injective (thetaOf (fQ f) ℂ ℓ S c₀))
    {H : ℤ[X]} (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (exprVal ℓ (thetaFun S c₀ j))))
    (hsep : (fQ f).Separable) (hm : 0 < S.m) :
    CondC (S.pull (galPermGroup (fQ f) ℂ ℓ)) ↔
      ∃ π ∈ E2E.GalLab H (hLab ℓ S hc₀ hH), π ≠ 1 ∧
        ∀ i : Fin H.natDegree, (hEnum ℓ S hH (π i)).1 = (hEnum ℓ S hH i).1 := by
  constructor
  · rintro ⟨w, hw, hwr, hwne⟩
    let π : Equiv.Perm (Fin H.natDegree) :=
      (hEnum ℓ S hH).trans ((Wr.blockHom S.m S.r w).trans (hEnum ℓ S hH).symm)
    refine ⟨π, (mem_galLab_H ℓ S hinj hle hc₀ hH hsep hm π).2 ⟨w, hw, fun i => by
        simp [π, Wr.blockHom_apply]⟩, fun hπ1 => hwne ?_, fun i => ?_⟩
    · apply Wr.blockHom_injective hm; ext p : 1
      simpa [π, Wr.blockHom_apply] using congrArg (fun g : Equiv.Perm (Fin H.natDegree) =>
        hEnum ℓ S hH (g ((hEnum ℓ S hH).symm p))) hπ1
    · simp [π, Wr.blockHom_apply, Wr.blockAct, hwr]
  · rintro ⟨π, hπ, hπne, hblk⟩
    obtain ⟨w, hw, hact⟩ := (mem_galLab_H ℓ S hinj hle hc₀ hH hsep hm π).1 hπ
    have hwr : w.right = 1 := Equiv.ext fun c => by
      let i : Fin H.natDegree := (hEnum ℓ S hH).symm (c, ⟨0, hm⟩)
      have h1 := congrArg Prod.fst (hact i)
      simp only [i, Equiv.apply_symm_apply, Wr.blockAct] at h1
      exact h1.trans (by simpa [i] using hblk i)
    refine ⟨w, hw, hwr, fun hw1 => hπne (Equiv.ext fun i => ?_)⟩
    have h1 := hact i; rw [hw1, Wr.blockAct_one] at h1
    exact (hEnum ℓ S hH).injective h1.symm

end DegreeAndCondC

end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1
