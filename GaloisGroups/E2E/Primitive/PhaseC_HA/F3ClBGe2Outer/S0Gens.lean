import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.BasisOrth

/-!
# `F3.cl b ≥ 2` Affine Outer `S₀` Generators (`PhaseC_HA/F3ClBGe2Outer/S0Gens.lean`)

Proves `c2S0Gens?_spec` for all four `C2XType` cases (`.sl`, `.sp`, `.su`, and odd-`p` `.orth`),
showing existence, exact generation `genGroup s0Gens = C.S₀`, and `s0Gens.length ≤ n * n`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section

section S0Gens

/-! ### Shared List, Normalization, and Tensor-Lift Helpers -/

private lemma c2_length_mapM_eq {α β : Type*} (g : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM g = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | x :: xs, r, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hx : g x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM g with
      | none => simp [hx, hxs] at h
      | some ys =>
        simp [hx, hxs] at h; subst h; simp [c2_length_mapM_eq g xs ys hxs]

private lemma c2_length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hk x List.mem_cons_self
    have hxs := ih fun y hy => hk y (List.mem_cons_of_mem x hy)
    nlinarith

private lemma c2_normalize_allNorm {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (u : Fin M.a₀ → GaloisField M.p M.dQ) (hu : u ≠ 0) :
    ∃ u₀ ∈ allNormVecsListQ C.ops (List.finRange (M.p ^ M.dQ)) M.a₀,
      ∃ α : GaloisField M.p M.dQ, α ≠ 0 ∧ u = α • vecOf C.ρ u₀ := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < M.a₀, u ⟨i, hi⟩ ≠ 0 := by
    by_contra h; push Not at h; apply hu; funext i; exact h i.1 i.2
  let i₀ := Nat.find hex
  have hi₀_spec : ∃ hi : i₀ < M.a₀, u ⟨i₀, hi⟩ ≠ 0 := Nat.find_spec hex
  let hi₀ : i₀ < M.a₀ := hi₀_spec.1
  have hu_i₀ : u ⟨i₀, hi₀⟩ ≠ 0 := hi₀_spec.2
  have hlt : ∀ j : Fin M.a₀, j < ⟨i₀, hi₀⟩ → u j = 0 := fun j hj => by
    by_contra hne
    exact Nat.find_min hex (Fin.lt_def.1 hj) ⟨j.2, hne⟩
  let α := u ⟨i₀, hi₀⟩
  let u₀ : Fin M.a₀ → Fin (M.p ^ M.dQ) := fun j => C.ρ.symm (α⁻¹ * u j)
  have hu₀_mem : u₀ ∈ allNormVecsListQ C.ops (List.finRange (M.p ^ M.dQ)) M.a₀ := by
    rw [mem_allNormVecsListQ (List.mem_finRange _) (List.mem_finRange _) C.h01]
    refine ⟨⟨i₀, hi₀⟩, fun j hj => ?_, ?_, fun j => List.mem_finRange _⟩
    · apply C.ρ.injective; rw [show C.ρ (u₀ j) = α⁻¹ * u j from C.ρ.apply_symm_apply _, hlt j hj, mul_zero, C.hT.1]
    · apply C.ρ.injective; rw [show C.ρ (u₀ ⟨i₀, hi₀⟩) = α⁻¹ * u ⟨i₀, hi₀⟩ from C.ρ.apply_symm_apply _,
        inv_mul_cancel₀ hu_i₀, C.hT.2.1]
  refine ⟨u₀, hu₀_mem, α, hu_i₀, funext fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, vecOf, u₀, Equiv.apply_symm_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hu_i₀, one_mul]

private lemma c2X_linEquiv {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hfX : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      fA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) :
    ∃ L : (Fin M.a₀ → GaloisField M.p M.dQ) ≃ₗ[GaloisField M.p M.dQ]
      (Fin M.a₀ → GaloisField M.p M.dQ), L.toEquiv = fA := by
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  have hpol := C.hXpol
  cases hxt : M.polar.xType
  · rw [hxt] at hpol; dsimp only at hpol; rw [hpol] at hfX
    exact ⟨hfX.choose, Equiv.ext fun x => DFunLike.congr_fun hfX.choose_spec.2 x⟩
  · rw [hxt] at hpol; dsimp only at hpol; rcases hpol with ⟨_, _, _, _, _, _, hSp, _⟩
    rw [hSp] at hfX; exact ⟨hfX.choose, Equiv.ext fun x => DFunLike.congr_fun hfX.choose_spec.2 x⟩
  · rw [hxt] at hpol; dsimp only at hpol; rcases hpol with ⟨_, _, _, _, _, _, _, _, _, hSU, _⟩
    rw [hSU] at hfX; exact ⟨hfX.1.choose, hfX.1.choose_spec.1.symm⟩
  · rw [hxt] at hpol; dsimp only at hpol; rcases hpol with ⟨_, _, Q, _, _, hOm, _⟩
    rw [hOm] at hfX; have hgov := OmegaV_le_GOV Q hfX
    exact ⟨hgov.choose, hgov.choose_spec.1.symm⟩

private lemma c2X_mem_X_pullback {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hfX : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      fA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) :
    letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    C.eA.toEquiv.symm.permCongr fA ∈ C.X := by
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  obtain ⟨x, hx, hxeq⟩ := hfX
  have h1 : fA = C.eA.toEquiv.permCongr x := hxeq.symm
  have heq : C.eA.toEquiv.symm.permCongr fA = x := by
    rw [h1]; ext u; simp [Equiv.permCongr_apply]
  rwa [heq]

private def c2XToS0Hom {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) :
    (letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
     C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) →* Perm (Fin f.natDegree) :=
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  { toFun := fun h =>
      (C.φ.trans C.ι.toEquiv).symm.permCongr
        (C.ψ ⟨C.eA.toEquiv.symm.permCongr h.1, c2X_mem_X_pullback C h.2⟩ : Perm _)
    map_one' := by
      let oneV : Perm (Fin M.a₀ → GaloisField M.p M.dQ) := 1
      have h1 : (⟨C.eA.toEquiv.symm.permCongr oneV, c2X_mem_X_pullback C (Subgroup.one_mem _)⟩ : C.X) = 1 :=
        Subtype.ext (Equiv.ext fun u => by simp [oneV, Equiv.permCongr_apply])
      change (C.φ.trans C.ι.toEquiv).symm.permCongr
        (C.ψ ⟨C.eA.toEquiv.symm.permCongr oneV, c2X_mem_X_pullback C (Subgroup.one_mem _)⟩ : Perm _) = 1
      rw [h1, map_one]
      exact Equiv.ext fun x => by simp [Equiv.permCongr_apply]
    map_mul' := fun h₁ h₂ => by
      have hm : (⟨C.eA.toEquiv.symm.permCongr (h₁ * h₂).1, c2X_mem_X_pullback C (h₁ * h₂).2⟩ : C.X) =
          ⟨C.eA.toEquiv.symm.permCongr h₁.1, c2X_mem_X_pullback C h₁.2⟩ *
          ⟨C.eA.toEquiv.symm.permCongr h₂.1, c2X_mem_X_pullback C h₂.2⟩ := by
        apply Subtype.ext; apply Equiv.ext; intro u
        change C.eA.toEquiv.symm.permCongr (h₁.1 * h₂.1) u =
          C.eA.toEquiv.symm.permCongr h₁.1 (C.eA.toEquiv.symm.permCongr h₂.1 u)
        simp [Equiv.permCongr_apply]
      change (C.φ.trans C.ι.toEquiv).symm.permCongr
        (C.ψ ⟨C.eA.toEquiv.symm.permCongr (h₁ * h₂).1, c2X_mem_X_pullback C (h₁ * h₂).2⟩ : Perm _) =
        (C.φ.trans C.ι.toEquiv).symm.permCongr
          (C.ψ ⟨C.eA.toEquiv.symm.permCongr h₁.1, c2X_mem_X_pullback C h₁.2⟩ : Perm _) *
        (C.φ.trans C.ι.toEquiv).symm.permCongr
          (C.ψ ⟨C.eA.toEquiv.symm.permCongr h₂.1, c2X_mem_X_pullback C h₂.2⟩ : Perm _)
      rw [hm, map_mul]
      exact Equiv.ext fun x => by simp [Equiv.permCongr_apply] }

private lemma c2XToS0Hom_mem_S0 {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (h : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) :
    c2XToS0Hom C h ∈ C.S₀ := by
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  exact ⟨_, (C.ψ _).2, rfl⟩

private lemma c2XToS0Hom_surj_S0 {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {π : Perm (Fin f.natDegree)} (hπ : π ∈ C.S₀) :
    ∃ h : (letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom), c2XToS0Hom C h = π := by
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  rcases hπ with ⟨Ls, hLs, rfl⟩
  obtain ⟨x, hx⟩ := C.hψ_bij.2 ⟨Ls, hLs⟩
  refine ⟨⟨C.eA.toEquiv.permCongr x.1, x.1, x.2, rfl⟩, ?_⟩
  have hx' : (⟨C.eA.toEquiv.symm.permCongr (C.eA.toEquiv.permCongr x.1),
      c2X_mem_X_pullback C ⟨x.1, x.2, rfl⟩⟩ : C.X) = x :=
    Subtype.ext (Equiv.ext fun u => by simp [Equiv.permCongr_apply])
  dsimp only [c2XToS0Hom]
  change (C.φ.trans C.ι.toEquiv).symm.permCongr (C.ψ _ : Perm _) = _
  rw [hx', Subtype.ext_iff.1 hx]; rfl

private lemma c2TensorPerm_eq_toS0 {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {TA : (Fin M.a₀ → Fin (M.p ^ M.dQ)) → (Fin M.a₀ → Fin (M.p ^ M.dQ))}
    (fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hfX : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      fA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom)
    (hTA : ∀ u i, C.ρ (TA u i) = fA (vecOf C.ρ u) i) :
    c2TensorPerm? C.eT M C.ops TA (idMatQ C.ops M.b) = some (c2XToS0Hom C ⟨fA, hfX⟩) := by
  classical
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  obtain ⟨fAL, hfAL⟩ := c2X_linEquiv C fA hfX
  have hfA_add : ∀ u v, fA (u + v) = fA u + fA v := by rw [← hfAL]; exact fAL.map_add
  have hfA_smul : ∀ (c : K_Q) u, fA (c • u) = c • fA u := by rw [← hfAL]; exact fAL.map_smul
  let Bmat : Fin M.b → Fin M.b → K_q := fun m' m => if m' = m then 1 else 0
  have hLB : ∀ m' m, C.ρ (idMatQ C.ops M.b m' m) = @algebraMap _ _ _ _ C.alg (Bmat m' m) := fun m' m => by
    simp only [idMatQ, Bmat]; by_cases h : m' = m
    · simp [h, C.hT.2.1]
    · simp [h, C.hT.1]
  obtain ⟨π, hπ_some, -, hL_add, hπ_tmul⟩ := c2TensorPerm?_spec_full C.hV C.eT_spec.1 C.eF C.he0 C.he1
    C.heAdd C.heMul C.alg C.eA C.eB C.φ C.ι C.hφ C.hι_mat (RingEquiv.refl K_Q) (RingEquiv.refl K_q)
    (fun _ => rfl) fA hfA_add hfA_smul hTA Bmat hLB 1 (fun _ _ => by simp [Bmat]; rfl)
  let s := c2XToS0Hom C ⟨fA, hfX⟩
  let xs : C.X := ⟨C.eA.toEquiv.symm.permCongr fA, c2X_mem_X_pullback C hfX⟩
  have hs_eval : ∀ t, (C.ι.toEquiv.permCongr (C.φ.permCongr s)) t = (C.ψ xs : Perm _) t := fun t => by
    change C.ι (C.φ ((C.φ.trans C.ι.toEquiv).symm ((C.ψ xs : Perm _) ((C.φ.trans C.ι.toEquiv) (C.φ.symm (C.ι.symm t)))))) = _
    simp [Equiv.trans_apply]
  have hs_add : ∀ t₁ t₂, (C.ι.toEquiv.permCongr (C.φ.permCongr s)) (t₁ + t₂) =
      (C.ι.toEquiv.permCongr (C.φ.permCongr s)) t₁ + (C.ι.toEquiv.permCongr (C.φ.permCongr s)) t₂ := by
    have hG := (C.hG0_le_Gam (C.hXt_le (C.ψ xs).2)).choose_spec.1
    intro t₁ t₂; rw [hs_eval, hs_eval, hs_eval]; exact hG t₁ t₂
  have hpi_s : π = s := by
    apply (permCongrHom C.φ).injective
    apply (permCongrHom C.ι.toEquiv).injective
    change C.ι.toEquiv.permCongr (C.φ.permCongr π) = C.ι.toEquiv.permCongr (C.φ.permCongr s)
    ext t
    induction t using TensorProduct.inductionOn with
    | tmul u w =>
      let x := C.φ.symm (C.ι.symm (u ⊗ₜ[K_q] w))
      have hx : C.ι (M.vecIdx x) = C.eA.symm (C.eA u) ⊗ₜ[K_q] C.eB.symm (C.eB w) := by
        rw [← C.hφ x, C.φ.apply_symm_apply, C.ι.apply_symm_apply, C.eA.symm_apply_apply, C.eB.symm_apply_apply]
      have h1 := hπ_tmul x (C.eA u) (C.eB w) hx
      have hpi_ev : (C.ι.toEquiv.permCongr (C.φ.permCongr π)) (u ⊗ₜ[K_q] w) = C.ι (M.vecIdx (π x)) := by
        simp [Equiv.permCongr_apply, C.hφ, x]
      rw [hpi_ev, h1, hs_eval, C.hψ_tmul]
      simp [xs, Equiv.permCongr_apply]
    | add a b ha hb => rw [hL_add, hs_add, ha, hb]
  dsimp only [s] at hpi_s
  rw [← hpi_s]; exact hπ_some

private lemma c2S0Gens_of_genSet {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {α : Type*} (pairs : List α)
    (act : α → (Fin M.a₀ → Fin (M.p ^ M.dQ)) → Fin M.a₀ → Fin (M.p ^ M.dQ))
    (fA_fn : α → Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hAct : ∀ p ∈ pairs,
      (letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
       fA_fn p ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) ∧
      ∀ u i, C.ρ (act p u i) = fA_fn p (vecOf C.ρ u) i) :
    let mkP := fun TA => c2TensorPerm? C.eT M C.ops TA (idMatQ C.ops M.b)
    (∃ gens, pairs.mapM (fun p => mkP (act p)) = some gens) ∧
    (∀ gens, pairs.mapM (fun p => mkP (act p)) = some gens →
      gens.length = pairs.length ∧ genGroup gens ≤ C.S₀ ∧
      ∀ x (hxm : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
        x ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom),
        x ∈ Subgroup.closure (fA_fn '' {p | p ∈ pairs}) →
        c2XToS0Hom C ⟨x, hxm⟩ ∈ genGroup gens) := by
  classical
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  let mkP := fun TA => c2TensorPerm? C.eT M C.ops TA (idMatQ C.ops M.b)
  have hmap := list_mapM_prop (fun p => mkP (act p)) (fun p π =>
    ∃ hmem : fA_fn p ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom, π = c2XToS0Hom C ⟨fA_fn p, hmem⟩)
    pairs (fun p hp => ⟨c2XToS0Hom C ⟨fA_fn p, (hAct p hp).1⟩,
      c2TensorPerm_eq_toS0 C (fA_fn p) (hAct p hp).1 (hAct p hp).2, (hAct p hp).1, rfl⟩)
  refine ⟨hmap.1, fun gens hgens => ?_⟩
  obtain ⟨hmem, hcov⟩ := hmap.2 gens hgens
  have hlen : gens.length = pairs.length := c2_length_mapM_eq _ pairs gens hgens
  have hle : genGroup gens ≤ C.S₀ := by
    rw [genGroup, Subgroup.closure_le]
    intro π hπ
    rcases hmem π hπ with ⟨p, _, _, hmemp, hpeq⟩
    rw [hpeq]
    exact c2XToS0Hom_mem_S0 C ⟨fA_fn p, hmemp⟩
  have hSub : Subgroup.closure (fA_fn '' {p | p ∈ pairs}) ≤
      C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom :=
    (Subgroup.closure_le _).2 fun z ⟨p, hp, hpe⟩ => hpe ▸ (hAct p hp).1
  refine ⟨hlen, hle, fun x hxm hx_cl => ?_⟩
  have hmem_ind : ∀ y, y ∈ Subgroup.closure (fA_fn '' {p | p ∈ pairs}) →
      ∀ hym : y ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom, c2XToS0Hom C ⟨y, hym⟩ ∈ genGroup gens := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨p, hp, rfl⟩
      intro hym
      rcases hcov p hp with ⟨π, hπ, _, _, hpeq⟩
      rw [← hpeq]; exact Subgroup.subset_closure hπ
    | one =>
      intro hym
      rw [show (⟨1, hym⟩ : C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) = 1 from rfl, map_one]
      exact (genGroup gens).one_mem
    | mul a b ha hb iha ihb =>
      intro hym
      have ham := hSub ha; have hbm := hSub hb
      rw [show (⟨a * b, hym⟩ : C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) =
        ⟨a, ham⟩ * ⟨b, hbm⟩ from rfl, map_mul]
      exact (genGroup gens).mul_mem (iha ham) (ihb hbm)
    | inv a ha iha =>
      intro hym
      have ham := hSub ha
      rw [show (⟨a⁻¹, hym⟩ : C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) =
        (⟨a, ham⟩ : C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom)⁻¹ from rfl, map_inv]
      exact (genGroup gens).inv_mem (iha ham)
  exact hmem_ind x hx_cl hxm

private lemma c2S0Gens_eq_S0_of_clos {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {α : Type*} (pairs : List α)
    (act : α → (Fin M.a₀ → Fin (M.p ^ M.dQ)) → Fin M.a₀ → Fin (M.p ^ M.dQ))
    (fA_fn : α → Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hAct : ∀ p ∈ pairs,
      (letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
       fA_fn p ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) ∧
      ∀ u i, C.ρ (act p u i) = fA_fn p (vecOf C.ρ u) i)
    (hClos : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      Subgroup.closure (fA_fn '' {p | p ∈ pairs}) =
        C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) :
    let mkP := fun TA => c2TensorPerm? C.eT M C.ops TA (idMatQ C.ops M.b)
    (∃ gens, pairs.mapM (fun p => mkP (act p)) = some gens) ∧
    (∀ gens, pairs.mapM (fun p => mkP (act p)) = some gens →
      gens.length = pairs.length ∧ genGroup gens = C.S₀) := by
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  have h := c2S0Gens_of_genSet C pairs act fA_fn hAct
  refine ⟨h.1, fun gens hg => ?_⟩
  obtain ⟨hlen, hle, hcov⟩ := h.2 gens hg
  refine ⟨hlen, le_antisymm hle fun π hπ => ?_⟩
  obtain ⟨⟨x, hxm⟩, rfl⟩ := c2XToS0Hom_surj_S0 C hπ
  exact hcov x hxm (hClos.symm ▸ hxm)

/-! ### Case 1: `.sl` -/

private lemma c2S0Gens?_sl {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hxt : M.polar.xType = .sl) (ζ dOrth : Fin (M.p ^ M.dQ)) :
    (∃ gens, c2S0Gens? C.eT M C.ops ζ dOrth = some gens) ∧
    (∀ gens, c2S0Gens? C.eT M C.ops ζ dOrth = some gens →
      gens.length ≤ M.a₀ * M.a₀ * (M.p ^ M.dQ) ∧ genGroup gens = C.S₀) := by
  classical
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  let Q := M.p ^ M.dQ; let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
  let ijList := (List.finRange M.a₀).flatMap fun i =>
    (List.finRange M.a₀).filterMap fun j => if i != j then some (i, j) else none
  let pairs := ijList.flatMap fun (i, j) => (List.finRange Q).map fun c => (i, j, c)
  let act : Fin M.a₀ × Fin M.a₀ × Fin Q → (Fin M.a₀ → Fin Q) → Fin M.a₀ → Fin Q :=
    fun (i, j, c) v k => if k == i then C.ops.add (v k) (C.ops.mul c (v j)) else v k
  let fA_fn : Fin M.a₀ × Fin M.a₀ × Fin Q → Perm V := fun (i, j, c) =>
    if h : i ≠ j then elemTransv K_Q M.a₀ h (C.ρ c) else 1
  have hSL : C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom = SLV K_Q V := by
    have hpol := C.hXpol; rw [hxt] at hpol; exact hpol
  have h2a0 : 2 ≤ M.a₀ := by have := C.hV.2.2.2.2.1; omega
  have hSL_eq := SLV_eq_closure_elemTransvections (K := K_Q) (d := M.a₀) h2a0
  have hij_mem : ∀ i j : Fin M.a₀, i ≠ j → (i, j) ∈ ijList := fun i j hij =>
    List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_filterMap.2 ⟨j, List.mem_finRange j, by simp [hij]⟩⟩
  have hAct : ∀ p ∈ pairs, fA_fn p ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom ∧
      ∀ u k, C.ρ (act p u k) = fA_fn p (vecOf C.ρ u) k := by
    rintro ⟨i, j, c⟩ hp
    rcases List.mem_flatMap.1 hp with ⟨⟨i', j'⟩, hij', hc⟩
    rcases List.mem_map.1 hc with ⟨c', _, heqc⟩; cases heqc
    rcases List.mem_flatMap.1 hij' with ⟨i'', _, hj'⟩
    rcases List.mem_filterMap.1 hj' with ⟨j'', _, hfm⟩
    split_ifs at hfm with hne
    cases hfm
    have hne' : i ≠ j := bne_iff_ne.1 hne
    refine ⟨?_, fun u k => ?_⟩
    · rw [hSL, hSL_eq]
      exact Subgroup.subset_closure ⟨i, j, hne', C.ρ c, by simp [fA_fn, hne']⟩
    · have hf_eq : fA_fn (i, j, c) = elemTransv K_Q M.a₀ hne' (C.ρ c) := by simp [fA_fn, hne']
      rw [hf_eq, elemTransv_apply_coord]
      dsimp only [act, vecOf]
      by_cases hki : k = i
      · subst hki; simp [C.hT.2.2.1, C.hT.2.2.2.2.1]
      · simp [hki]
  have hClos : Subgroup.closure (fA_fn '' {p | p ∈ pairs}) =
      C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by
    rw [hSL, hSL_eq]; apply le_antisymm
    · rw [Subgroup.closure_le]; rintro _ ⟨p, hp, rfl⟩
      rw [← hSL_eq, ← hSL]; exact (hAct p hp).1
    · rw [Subgroup.closure_le]; rintro _ ⟨i, j, hij, t, rfl⟩
      refine Subgroup.subset_closure ⟨(i, j, C.ρ.symm t), ?_, ?_⟩
      · exact List.mem_flatMap.2 ⟨(i, j), hij_mem i j hij, List.mem_map.2 ⟨C.ρ.symm t, List.mem_finRange _, rfl⟩⟩
      · simp [fA_fn, hij]
  have hMain := c2S0Gens_eq_S0_of_clos C pairs act fA_fn hAct hClos
  have hdef : c2S0Gens? C.eT M C.ops ζ dOrth = pairs.mapM fun p =>
      c2TensorPerm? C.eT M C.ops (act p) (idMatQ C.ops M.b) := by
    dsimp only [c2S0Gens?]; rw [hxt]
  refine ⟨by rw [hdef]; exact hMain.1, fun gens hgens => ?_⟩
  rw [hdef] at hgens
  obtain ⟨hlen, hEq⟩ := hMain.2 gens hgens
  refine ⟨?_, hEq⟩
  rw [hlen]
  have hij_len : ijList.length ≤ M.a₀ * M.a₀ := by
    calc ijList.length ≤ (List.finRange M.a₀).length * M.a₀ :=
          c2_length_flatMap_le _ _ _ fun i _ => (List.length_filterMap_le _ _).trans (by simp)
      _ = M.a₀ * M.a₀ := by simp
  calc pairs.length ≤ ijList.length * Q :=
        c2_length_flatMap_le _ _ _ fun x _ => by simp
    _ ≤ (M.a₀ * M.a₀) * Q := Nat.mul_le_mul_right Q hij_len

/-! ### Case 2: `.sp` -/

private def c2SpTrans {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hAlt : B.IsAlt) (v : V) (c : K) : Perm V :=
  let L : V ≃ₗ[K] V :=
    { toFun := fun x => x + (c * B v x) • v
      invFun := fun x => x + ((-c) * B v x) • v
      map_add' := fun x y => by rw [map_add]; module
      map_smul' := fun a x => by rw [map_smul, smul_eq_mul, RingHom.id_apply]; module
      left_inv := fun x => by
        have hBx : B v (x + (c * B v x) • v) = B v x := by
          rw [map_add, map_smul, smul_eq_mul, hAlt v, mul_zero, add_zero]
        dsimp only; rw [hBx]; module
      right_inv := fun x => by
        have hBx : B v (x + ((-c) * B v x) • v) = B v x := by
          rw [map_add, map_smul, smul_eq_mul, hAlt v, mul_zero, add_zero]
        dsimp only; rw [hBx]; module }
  L.toEquiv

private lemma c2SpTrans_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hAlt : B.IsAlt) (v : V) (c₁ c₂ : K) :
    c2SpTrans B hAlt v c₁ * c2SpTrans B hAlt v c₂ = c2SpTrans B hAlt v (c₁ + c₂) :=
  Equiv.ext fun x => by
    change (x + (c₂ * B v x) • v) + (c₁ * B v (x + (c₂ * B v x) • v)) • v = x + ((c₁ + c₂) * B v x) • v
    rw [map_add, map_smul, smul_eq_mul, hAlt v, mul_zero, add_zero]; module

private lemma c2S0Gens?_sp {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hxt : M.polar.xType = .sp) (ζ dOrth : Fin (M.p ^ M.dQ)) :
    (∃ gens, c2S0Gens? C.eT M C.ops ζ dOrth = some gens) ∧
    (∀ gens, c2S0Gens? C.eT M C.ops ζ dOrth = some gens →
      gens.length ≤ (M.p ^ M.dQ) ^ M.a₀ * (M.p ^ M.dQ) ∧ genGroup gens = C.S₀) := by
  classical
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  let Q := M.p ^ M.dQ; let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
  have hpol := C.hXpol; rw [hxt] at hpol; dsimp only at hpol
  rcases hpol with ⟨Bmat, hspB, Bform, hAlt, hNd, hBform, hSp, _⟩
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let bMatQ : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (Bmat i j)
  let Bf := ffMatBilin C.ops bMatQ
  have hBeq : ∀ u v, C.ρ (Bf u v) = Bform (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
    have hfm := foldl_mat_sum C.ρ C.hT.1 C.hT.2.2.1 (fun _ _ => true)
      fun i j => C.ops.mul (u i) (C.ops.mul (bMatQ i j) (v j))
    dsimp only [Bf, ffMatBilin]
    simp only [C.hT.2.2.2.2.1, ite_true] at hfm
    rw [hfm, hBform]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hce : C.ρ (eZ (Bmat i j)) = C.eF (Bmat i j) := by simp [C2Ctx.ρ, eZ]
    simp [vecOf, bMatQ, hce, mul_assoc]
  let lines := allNormVecsListQ C.ops (List.finRange Q) M.a₀
  let fpB := ffFpBasis M.p C.ops (List.finRange Q)
  let pairs := lines.flatMap fun v => fpB.map fun μ => (v, μ)
  let act : (Fin M.a₀ → Fin Q) × Fin Q → (Fin M.a₀ → Fin Q) → Fin M.a₀ → Fin Q :=
    fun (v, μ) x => vAdd C.ops x (vScale C.ops (C.ops.mul μ (Bf v x)) v)
  let fA_fn : (Fin M.a₀ → Fin Q) × Fin Q → Perm V :=
    fun (v, μ) => c2SpTrans Bform hAlt (vecOf C.ρ v) (C.ρ μ)
  have hSp_cl := Sp_eq_closure_symplecticTransvections_proved Bform hAlt hNd
  have hSp_mem : ∀ v c, c2SpTrans Bform hAlt v c ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := fun v c => by
    rw [hSp, hSp_cl]; exact Subgroup.subset_closure ⟨v, c, fun _ => rfl⟩
  have hAct : ∀ p ∈ pairs, fA_fn p ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom ∧
      ∀ u k, C.ρ (act p u k) = fA_fn p (vecOf C.ρ u) k := fun ⟨v, μ⟩ _ => by
    refine ⟨hSp_mem _ _, fun u k => ?_⟩
    simp only [act, vAdd, vScale, C.hT.2.2.1, C.hT.2.2.2.2.1, hBeq, fA_fn, c2SpTrans]
    rfl
  have hfpB := ffFpBasis_spec (p := M.p) C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.1 C.hT.2.2.2.2.1 (List.finRange Q)
  have hClos : Subgroup.closure (fA_fn '' {p | p ∈ pairs}) =
      C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by
    rw [hSp, hSp_cl]; apply le_antisymm
    · rw [Subgroup.closure_le]; rintro _ ⟨p, hp, rfl⟩; rw [← hSp_cl, ← hSp]; exact (hAct p hp).1
    · rw [Subgroup.closure_le]; rintro g ⟨v, c, hg⟩
      have heq : g = c2SpTrans Bform hAlt v c := Equiv.ext hg
      rw [heq]
      by_cases hv : v = 0
      · subst hv
        have : c2SpTrans Bform hAlt 0 c = 1 := Equiv.ext fun x => by simp [c2SpTrans]
        rw [this]; exact (Subgroup.closure _).one_mem
      · obtain ⟨v₀, hv₀, α, _, rfl⟩ := c2_normalize_allNorm C v hv
        have hsc : c2SpTrans Bform hAlt (α • vecOf C.ρ v₀) c =
            c2SpTrans Bform hAlt (vecOf C.ρ v₀) (α * α * c) := Equiv.ext fun x => by
          change x + (c * Bform (α • vecOf C.ρ v₀) x) • (α • vecOf C.ρ v₀) =
            x + (α * α * c * Bform (vecOf C.ρ v₀) x) • vecOf C.ρ v₀
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]; congr 2; ring
        rw [hsc]
        have hcl : α * α * c ∈ AddSubgroup.closure (C.ρ '' {b : Fin Q | b ∈ fpB}) := by
          simpa using hfpB.2 (C.ρ.symm (α * α * c)) (List.mem_finRange _)
        have hcl_mem : ∀ t ∈ AddSubgroup.closure (C.ρ '' {b : Fin Q | b ∈ fpB}),
            c2SpTrans Bform hAlt (vecOf C.ρ v₀) t ∈ Subgroup.closure (fA_fn '' {p | p ∈ pairs}) := by
          intro t ht
          induction ht using AddSubgroup.closure_induction with
          | mem _ h =>
            rcases h with ⟨μ, hμ, rfl⟩
            exact Subgroup.subset_closure ⟨(v₀, μ),
              List.mem_flatMap.2 ⟨v₀, hv₀, List.mem_map.2 ⟨μ, hμ, rfl⟩⟩, rfl⟩
          | zero =>
            have : c2SpTrans Bform hAlt (vecOf C.ρ v₀) 0 = 1 := Equiv.ext fun x => by simp [c2SpTrans]
            rw [this]; exact (Subgroup.closure _).one_mem
          | add a b _ _ ha hb =>
            rw [← c2SpTrans_add]; exact (Subgroup.closure _).mul_mem ha hb
          | neg a _ ha =>
            have hinv : c2SpTrans Bform hAlt (vecOf C.ρ v₀) (-a) =
                (c2SpTrans Bform hAlt (vecOf C.ρ v₀) a)⁻¹ :=
              eq_inv_of_mul_eq_one_left (by rw [c2SpTrans_add, neg_add_cancel]; exact Equiv.ext fun x => by simp [c2SpTrans])
            rw [hinv]; exact (Subgroup.closure _).inv_mem ha
        exact hcl_mem (α * α * c) hcl
  have hMain := c2S0Gens_eq_S0_of_clos C pairs act fA_fn hAct hClos
  have hdef : c2S0Gens? C.eT M C.ops ζ dOrth = pairs.mapM fun p =>
      c2TensorPerm? C.eT M C.ops (act p) (idMatQ C.ops M.b) := by
    dsimp only [c2S0Gens?]; rw [hxt]; dsimp only; rw [hspB]; rfl
  refine ⟨by rw [hdef]; exact hMain.1, fun gens hg => ?_⟩
  rw [hdef] at hg
  obtain ⟨hlen, hEq⟩ := hMain.2 gens hg
  refine ⟨?_, hEq⟩
  rw [hlen]
  calc pairs.length ≤ lines.length * fpB.length :=
        c2_length_flatMap_le _ _ _ fun _ _ => by simp
    _ ≤ Q ^ M.a₀ * Q := Nat.mul_le_mul (c2AllNormVecsListQ_length C M.a₀)
        ((c2FfFpBasis_length_le M.p Q C.ops (List.finRange Q)).trans (by simp))

/-! ### Case 3: `.su` -/

private def c2SuTransL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hHerm : IsHermitianForm σ B)
    (s : V) (c : K) (hss : B s s = 0) (_hcc : σ c + c = 0) : V ≃ₗ[K] V where
  toFun := fun x => x + (c * B s x) • s
  invFun := fun x => x + ((-c) * B s x) • s
  map_add' := fun x y => by rw [hHerm.1 s x y]; module
  map_smul' := fun a x => by rw [hHerm.2.1 a s x, RingHom.id_apply]; module
  left_inv := fun x => by
    have hBx : B s (x + (c * B s x) • s) = B s x := by
      rw [hHerm.1 s x _, hHerm.2.1 _ s s, hss, mul_zero, add_zero]
    dsimp only; rw [hBx]; module
  right_inv := fun x => by
    have hBx : B s (x + ((-c) * B s x) • s) = B s x := by
      rw [hHerm.1 s x _, hHerm.2.1 _ s s, hss, mul_zero, add_zero]
    dsimp only; rw [hBx]; module

private def c2SuTrans {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hHerm : IsHermitianForm σ B)
    (s : V) (c : K) (hss : B s s = 0) (hcc : σ c + c = 0) : Perm V :=
  (c2SuTransL hHerm s c hss hcc).toEquiv

private lemma c2SuTrans_mem_SU {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {σ : K ≃+* K} {B : V → V → K} (hHerm : IsHermitianForm σ B)
    (s : V) (c : K) (hss : B s s = 0) (hcc : σ c + c = 0) :
    c2SuTrans hHerm s c hss hcc ∈ SUV K V B := by
  refine ⟨⟨c2SuTransL hHerm s c hss hcc, rfl, fun x y => ?_⟩,
    transvections_subset_SLV K V ⟨c •
      { toFun := fun x => B s x, map_add' := hHerm.1 s, map_smul' := fun a x => hHerm.2.1 a s x },
      s, by simp [hss], fun _ => rfl⟩⟩
  change B (x + (c * B s x) • s) (y + (c * B s y) • s) = B x y
  rw [herm_add_left hHerm, herm_smul_left hHerm, hHerm.1 x y _, hHerm.2.1 _ x s,
    hHerm.1 s y _, hHerm.2.1 _ s s, hss, mul_zero, add_zero]
  have hσc : σ c = -c := eq_neg_of_add_eq_zero_right (by rw [add_comm]; exact hcc)
  rw [hHerm.2.2.1 x s, map_mul, hσc]
  ring

private lemma c2SuTrans_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hHerm : IsHermitianForm σ B)
    (s : V) (hss : B s s = 0) (c₁ c₂ : K) h1 h2 h12 :
    c2SuTrans hHerm s c₁ hss h1 * c2SuTrans hHerm s c₂ hss h2 =
      c2SuTrans hHerm s (c₁ + c₂) hss h12 :=
  Equiv.ext fun x => by
    change (x + (c₂ * B s x) • s) + (c₁ * B s (x + (c₂ * B s x) • s)) • s = x + ((c₁ + c₂) * B s x) • s
    rw [hHerm.1 s x _, hHerm.2.1 _ s s, hss, mul_zero, add_zero]; module

private lemma c2S0Gens?_su {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hxt : M.polar.xType = .su) (ζ dOrth : Fin (M.p ^ M.dQ)) :
    (∃ gens, c2S0Gens? C.eT M C.ops ζ dOrth = some gens) ∧
    (∀ gens, c2S0Gens? C.eT M C.ops ζ dOrth = some gens →
      gens.length ≤ (M.p ^ M.dQ) ^ M.a₀ * (M.p ^ M.dQ) ∧
      (PrimitiveLiterature → genGroup gens = C.S₀)) := by
  classical
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  let Q := M.p ^ M.dQ; let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
  have hpol := C.hXpol; rw [hxt] at hpol; dsimp only at hpol
  rcases hpol with ⟨Hmat, hsuH, fu, σ, hdu, hσ2, hσne, hσpow, hHerm, hSU, _⟩
  let H : V → V → K_Q := fun u v => ∑ i : Fin M.a₀, ∑ j : Fin M.a₀, σ (u i) * C.eF (Hmat i j) * v j
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let hMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (Hmat i j)
  let frobSU : Fin Q → Fin Q := fun x => C.ops.pow x (M.p ^ (M.dQ / 2))
  have hσ_ff : ∀ x, C.ρ (frobSU x) = σ (C.ρ x) := fun x => by
    have hdiv : M.dQ / 2 = fu := by omega
    dsimp only [frobSU]; rw [hdiv, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, hσpow]
  have hH_eq : H = hermFormOfMat σ C.ρ hMat := by
    funext u v; simp only [H, hermFormOfMat]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hce : C.ρ (eZ (Hmat i j)) = C.eF (Hmat i j) := by simp [C2Ctx.ρ, eZ]
    simp [hMat, hce]
  have hB_ff : ∀ u v, C.ρ (ffHermBilin C.ops frobSU hMat u v) = H (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
    rw [hH_eq]
    exact ffHermBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 (fun x => (hσ_ff x).symm) hMat u v
  have hE_ff : ∀ u, C.ρ (evalHermMat C.ops frobSU M.a₀ hMat u) = H (vecOf C.ρ u) (vecOf C.ρ u) := fun u =>
    hB_ff u u
  have hσσ : ∀ x, σ (σ x) = x := fun x => by have h := σ.symm_apply_apply x; rwa [hσ2] at h
  obtain ⟨c0, hc0, hc0n, hc0s⟩ : ∃ c0 : Fin Q,
      ((List.finRange Q).find? fun c => c != C.ops.zero && C.ops.add (frobSU c) c == C.ops.zero) = some c0 ∧
      C.ρ c0 ≠ 0 ∧ σ (C.ρ c0) + C.ρ c0 = 0 := by
    obtain ⟨w, hw0, hws⟩ : ∃ w : K_Q, w ≠ 0 ∧ σ w + w = 0 := by
      by_cases hp2 : M.p = 2
      · have hchar2 : CharP K_Q 2 := by rw [← hp2]; infer_instance
        refine ⟨1, one_ne_zero, ?_⟩
        rw [map_one, ← two_mul, show (2 : K_Q) = 0 from CharP.cast_eq_zero K_Q 2, zero_mul]
      · have hzex : ∃ z : K_Q, σ z ≠ z := by
          by_contra h; push Not at h; exact hσne (RingEquiv.ext h)
        obtain ⟨z, hz⟩ := hzex
        refine ⟨z - σ z, sub_ne_zero.2 hz.symm, ?_⟩
        rw [map_sub, hσσ]; ring
    obtain ⟨c0, hc0, hpc⟩ := find?_finRange_some_of_ex
      (p := fun c => c != C.ops.zero && C.ops.add (frobSU c) c == C.ops.zero)
      ⟨C.ρ.symm w, by
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        refine ⟨fun h => hw0 (by simpa [C.hT.1] using congrArg C.ρ h), ?_⟩
        apply C.ρ.injective; rw [C.hT.2.2.1, hσ_ff, Equiv.apply_symm_apply, C.hT.1]; exact hws⟩
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hpc
    exact ⟨c0, hc0, fun h => hpc.1 (C.ρ.injective (h.trans C.hT.1.symm)),
      by rw [← hσ_ff, ← C.hT.2.2.1, hpc.2, C.hT.1]⟩
  let fpB := ffFpBasis M.p C.ops ((List.finRange Q).filter fun x => frobSU x == x)
  let sLines := (allNormVecsListQ C.ops (List.finRange Q) M.a₀).filter fun s =>
    evalHermMat C.ops frobSU M.a₀ hMat s == C.ops.zero
  let pairs := sLines.flatMap fun s => fpB.map fun μ => (s, C.ops.mul μ c0)
  let act : (Fin M.a₀ → Fin Q) × Fin Q → (Fin M.a₀ → Fin Q) → Fin M.a₀ → Fin Q :=
    fun (s, lam) x => vAdd C.ops x (vScale C.ops (C.ops.mul lam (ffHermBilin C.ops frobSU hMat s x)) s)
  have hfpB := ffFpBasis_spec (p := M.p) C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.1 C.hT.2.2.2.2.1
    ((List.finRange Q).filter fun x => frobSU x == x)
  have hfp_fix : ∀ μ ∈ fpB, σ (C.ρ μ) = C.ρ μ := fun μ hμ => by
    have hm := hfpB.1 μ hμ; rw [List.mem_filter] at hm; rw [← hσ_ff, beq_iff_eq.1 hm.2]
  let fA_fn : (Fin M.a₀ → Fin Q) × Fin Q → Perm V := fun p =>
    if h : H (vecOf C.ρ p.1) (vecOf C.ρ p.1) = 0 ∧ σ (C.ρ p.2) + C.ρ p.2 = 0 then
      c2SuTrans hHerm (vecOf C.ρ p.1) (C.ρ p.2) h.1 h.2
    else 1
  have hp_cond : ∀ p ∈ pairs, H (vecOf C.ρ p.1) (vecOf C.ρ p.1) = 0 ∧ σ (C.ρ p.2) + C.ρ p.2 = 0 := by
    rintro ⟨s, lam⟩ hsl
    rcases List.mem_flatMap.1 hsl with ⟨s', hs', hμs⟩
    rcases List.mem_map.1 hμs with ⟨μ, hμ, hlam⟩; cases hlam
    rw [List.mem_filter] at hs'
    refine ⟨?_, ?_⟩
    · have h0 := congrArg C.ρ (beq_iff_eq.1 hs'.2); rw [hE_ff, C.hT.1] at h0; exact h0
    · rw [C.hT.2.2.2.2.1, map_mul, hfp_fix μ hμ]; linear_combination C.ρ μ * hc0s
  have hAct : ∀ p ∈ pairs, fA_fn p ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom ∧
      ∀ u k, C.ρ (act p u k) = fA_fn p (vecOf C.ρ u) k := fun p hp => by
    have hc := hp_cond p hp
    refine ⟨?_, fun u k => ?_⟩
    · rw [hSU]; simp only [fA_fn, dif_pos hc]; exact c2SuTrans_mem_SU hHerm _ _ hc.1 hc.2
    · simp only [act, vAdd, vScale, C.hT.2.2.1, C.hT.2.2.2.2.1, hB_ff, fA_fn, dif_pos hc, c2SuTrans, c2SuTransL]
      rfl
  have hMain := c2S0Gens_of_genSet C pairs act fA_fn hAct
  have hdef : c2S0Gens? C.eT M C.ops ζ dOrth = pairs.mapM fun p =>
      c2TensorPerm? C.eT M C.ops (act p) (idMatQ C.ops M.b) := by
    dsimp only [c2S0Gens?]; rw [hxt]; dsimp only; rw [hsuH]
    change ((List.finRange Q).find? fun c => c != C.ops.zero && C.ops.add (frobSU c) c == C.ops.zero).bind _ = _
    rw [hc0]; rfl
  refine ⟨by rw [hdef]; exact hMain.1, fun gens hgens => ?_⟩
  rw [hdef] at hgens
  obtain ⟨hlen, hle, hcov⟩ := hMain.2 gens hgens
  refine ⟨?_, fun hLit => le_antisymm hle ?_⟩
  · rw [hlen]
    calc pairs.length ≤ sLines.length * fpB.length :=
          c2_length_flatMap_le _ _ _ fun _ _ => by simp
      _ ≤ (allNormVecsListQ C.ops (List.finRange Q) M.a₀).length *
            ((List.finRange Q).filter fun x => frobSU x == x).length :=
          Nat.mul_le_mul (List.length_filter_le _ _) (c2FfFpBasis_length_le M.p Q C.ops _)
      _ ≤ Q ^ M.a₀ * Q := Nat.mul_le_mul (c2AllNormVecsListQ_length C M.a₀)
          ((List.length_filter_le _ _).trans (by simp))
  · have hClos : Subgroup.closure (fA_fn '' {p | p ∈ pairs}) =
        C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by
      have hfu1 : 1 ≤ fu := by have := C.hdQ1; omega
      have ha4 : 4 ≤ M.a₀ := by have := C.hV.2.2.2.2.1; omega
      have hSU_cl := unitary_SUV_eq_closure hLit hdu σ H hfu1 ha4 hσ2 hσne hHerm
      rw [hSU, hSU_cl]; apply le_antisymm
      · rw [Subgroup.closure_le]; rintro _ ⟨p, hp, rfl⟩; rw [← hSU_cl, ← hSU]; exact (hAct p hp).1
      · rw [Subgroup.closure_le]; rintro g ⟨s, c, hs0, hss, hcc, hgx⟩
        obtain ⟨s₀, hs₀m, α, hα0, rfl⟩ := c2_normalize_allNorm C s hs0
        have hσα : σ α ≠ 0 := (map_ne_zero σ).2 hα0
        have hs₀0 : H (vecOf C.ρ s₀) (vecOf C.ρ s₀) = 0 := by
          have h1 : H (α • vecOf C.ρ s₀) (α • vecOf C.ρ s₀) =
              σ α * (α * H (vecOf C.ρ s₀) (vecOf C.ρ s₀)) :=
            (herm_smul_left hHerm α _ _).trans (congrArg (σ α * ·) (hHerm.2.1 α _ _))
          have h2 : σ α * (α * H (vecOf C.ρ s₀) (vecOf C.ρ s₀)) = 0 := h1.symm.trans hss
          exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hσα)).resolve_left hα0
        let c' := α * σ α * c
        have hcc' : σ c' + c' = 0 := by
          have := congrArg ((α * σ α) * ·) hcc; rw [mul_zero] at this
          rw [show c' = α * σ α * c from rfl, map_mul, map_mul, hσσ]; linear_combination this
        have hgeq : g = c2SuTrans hHerm (vecOf C.ρ s₀) c' hs₀0 hcc' := Equiv.ext fun x => by
          rw [hgx x]
          change x + (c * H (α • vecOf C.ρ s₀) x) • (α • vecOf C.ρ s₀) =
            x + (c' * H (vecOf C.ρ s₀) x) • vecOf C.ρ s₀
          rw [show H (α • vecOf C.ρ s₀) x = σ α * H (vecOf C.ρ s₀) x from herm_smul_left hHerm _ _ _, smul_smul]
          congr 2; simp only [c']; ring
        rw [hgeq]
        let lam := c' / C.ρ c0
        have hlam_fix : σ lam = lam := by
          rw [map_div₀, eq_neg_of_add_eq_zero_left hcc', eq_neg_of_add_eq_zero_left hc0s, neg_div_neg_eq]
        have hlam_mem : lam ∈ AddSubgroup.closure (C.ρ '' {b : Fin Q | b ∈ fpB}) := by
          have h := hfpB.2 (C.ρ.symm lam) (List.mem_filter.2 ⟨List.mem_finRange _,
            beq_iff_eq.2 (C.ρ.injective (by rw [hσ_ff, Equiv.apply_symm_apply, hlam_fix]))⟩)
          rwa [Equiv.apply_symm_apply] at h
        have hs₀_sing : s₀ ∈ sLines := List.mem_filter.2 ⟨hs₀m, beq_iff_eq.2 (C.ρ.injective (by
          rw [hE_ff, C.hT.1]; exact hs₀0))⟩
        have hcl_gen : ∀ y ∈ AddSubgroup.closure (C.ρ '' {b : Fin Q | b ∈ fpB}), σ y = y ∧
            ∀ hcy : σ (y * C.ρ c0) + y * C.ρ c0 = 0,
              c2SuTrans hHerm (vecOf C.ρ s₀) (y * C.ρ c0) hs₀0 hcy ∈ Subgroup.closure (fA_fn '' {p | p ∈ pairs}) := by
          intro y hy
          induction hy using AddSubgroup.closure_induction with
          | mem _ hmemμ =>
            rcases hmemμ with ⟨μ, hμ, rfl⟩
            refine ⟨hfp_fix μ hμ, fun hcy => ?_⟩
            have hp_in : (s₀, C.ops.mul μ c0) ∈ pairs :=
              List.mem_flatMap.2 ⟨s₀, hs₀_sing, List.mem_map.2 ⟨μ, hμ, rfl⟩⟩
            have hfeq : fA_fn (s₀, C.ops.mul μ c0) =
                c2SuTrans hHerm (vecOf C.ρ s₀) (C.ρ μ * C.ρ c0) hs₀0 hcy := by
              have hcond := hp_cond _ hp_in
              simp only [fA_fn, dif_pos hcond]
              exact Equiv.ext fun x => by simp [c2SuTrans, c2SuTransL, C.hT.2.2.2.2.1]
            rw [← hfeq]; exact Subgroup.subset_closure ⟨_, hp_in, rfl⟩
          | zero =>
            refine ⟨map_zero σ, fun hcy => ?_⟩
            have : c2SuTrans hHerm (vecOf C.ρ s₀) (0 * C.ρ c0) hs₀0 hcy = 1 :=
              Equiv.ext fun x => by simp [c2SuTrans, c2SuTransL]
            rw [this]; exact (Subgroup.closure _).one_mem
          | add x y _ _ hx' hy' =>
            obtain ⟨hx, hgx⟩ := hx'; obtain ⟨hy, hgy⟩ := hy'
            refine ⟨by rw [map_add, hx, hy], fun hcy => ?_⟩
            have hcx : σ (x * C.ρ c0) + x * C.ρ c0 = 0 := by rw [map_mul, hx]; linear_combination x * hc0s
            have hcy' : σ (y * C.ρ c0) + y * C.ρ c0 = 0 := by rw [map_mul, hy]; linear_combination y * hc0s
            have h1 := c2SuTrans_add hHerm (vecOf C.ρ s₀) hs₀0 (x * C.ρ c0) (y * C.ρ c0) hcx hcy'
              (by rw [← add_mul]; exact hcy)
            have heq : c2SuTrans hHerm (vecOf C.ρ s₀) ((x + y) * C.ρ c0) hs₀0 hcy =
                c2SuTrans hHerm (vecOf C.ρ s₀) (x * C.ρ c0) hs₀0 hcx *
                c2SuTrans hHerm (vecOf C.ρ s₀) (y * C.ρ c0) hs₀0 hcy' := by rw [h1]; congr 1; ring
            rw [heq]; exact (Subgroup.closure _).mul_mem (hgx hcx) (hgy hcy')
          | neg x _ hx' =>
            obtain ⟨hx, hgx⟩ := hx'; refine ⟨by rw [map_neg, hx], fun hcy => ?_⟩
            have hcx : σ (x * C.ρ c0) + x * C.ρ c0 = 0 := by rw [map_mul, hx]; linear_combination x * hc0s
            have h1 := c2SuTrans_add hHerm (vecOf C.ρ s₀) hs₀0 ((-x) * C.ρ c0) (x * C.ρ c0) hcy hcx
              (by rw [← add_mul, neg_add_cancel, zero_mul, map_zero, add_zero])
            have hmul1 : c2SuTrans hHerm (vecOf C.ρ s₀) ((-x) * C.ρ c0) hs₀0 hcy *
                c2SuTrans hHerm (vecOf C.ρ s₀) (x * C.ρ c0) hs₀0 hcx = 1 := by
              rw [h1]; exact Equiv.ext fun z => by simp [c2SuTrans, c2SuTransL, ← add_mul]
            rw [eq_inv_of_mul_eq_one_left hmul1]; exact (Subgroup.closure _).inv_mem (hgx hcx)
        have hccl : σ (lam * C.ρ c0) + lam * C.ρ c0 = 0 := by rw [map_mul, hlam_fix]; linear_combination lam * hc0s
        have hc'_eq : c2SuTrans hHerm (vecOf C.ρ s₀) c' hs₀0 hcc' =
            c2SuTrans hHerm (vecOf C.ρ s₀) (lam * C.ρ c0) hs₀0 hccl := by
          congr 1; exact (div_mul_cancel₀ c' hc0n).symm
        rw [hc'_eq]; exact (hcl_gen lam hlam_mem).2 hccl
    intro π hπ
    obtain ⟨⟨x, hxm⟩, rfl⟩ := c2XToS0Hom_surj_S0 C hπ
    exact hcov x hxm (hClos.symm ▸ hxm)

/-! ### Case 4: `.orth` (`M.p ≠ 2`) -/

private lemma c2Quad_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (a b : V) :
    Q (a + b) = Q a + Q b + QuadraticMap.polarBilin Q a b := by
  change Q (a + b) = Q a + Q b + (Q (a + b) - Q a - Q b); ring

private def c2EichlerFn {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (u w x : V) : V :=
  x + QuadraticMap.polarBilin Q u x • w - (QuadraticMap.polarBilin Q w x + Q w * QuadraticMap.polarBilin Q u x) • u

private lemma c2EichlerFn_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (u w₁ w₂ : V) (hqu : Q u = 0)
    (hu1 : QuadraticMap.polarBilin Q u w₁ = 0) (hu2 : QuadraticMap.polarBilin Q u w₂ = 0) (x : V) :
    c2EichlerFn Q u w₁ (c2EichlerFn Q u w₂ x) = c2EichlerFn Q u (w₁ + w₂) x := by
  let B := QuadraticMap.polarBilin Q
  have huu : B u u = 0 := by
    change QuadraticMap.polar Q u u = 0; rw [QuadraticMap.polar_self, hqu, smul_zero]
  have hBu : B u (c2EichlerFn Q u w₂ x) = B u x := by
    change B u (x + B u x • w₂ - (B w₂ x + Q w₂ * B u x) • u) = B u x
    rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu2, huu]; ring
  have hBw : B w₁ (c2EichlerFn Q u w₂ x) = B w₁ x + B w₁ w₂ * B u x := by
    have h1 : B w₁ u = 0 := by
      change QuadraticMap.polar Q w₁ u = 0; rw [QuadraticMap.polar_comm Q w₁ u]; exact hu1
    change B w₁ (x + B u x • w₂ - (B w₂ x + Q w₂ * B u x) • u) = B w₁ x + B w₁ w₂ * B u x
    rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1]; ring
  have hQw : Q (w₁ + w₂) = Q w₁ + Q w₂ + B w₁ w₂ := c2Quad_add Q w₁ w₂
  change (c2EichlerFn Q u w₂ x) + B u (c2EichlerFn Q u w₂ x) • w₁ -
      (B w₁ (c2EichlerFn Q u w₂ x) + Q w₁ * B u (c2EichlerFn Q u w₂ x)) • u =
    x + B u x • (w₁ + w₂) - (B (w₁ + w₂) x + Q (w₁ + w₂) * B u x) • u
  rw [hBu, hBw, hQw, map_add, LinearMap.add_apply]; dsimp only [c2EichlerFn]; module

private def c2EichlerL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (u w : V) (hqu : Q u = 0) (huw : QuadraticMap.polarBilin Q u w = 0) :
    V ≃ₗ[K] V where
  toFun := c2EichlerFn Q u w
  invFun := c2EichlerFn Q u (-w)
  map_add' := fun x y => by simp only [c2EichlerFn, map_add]; module
  map_smul' := fun a x => by simp only [c2EichlerFn, map_smul, smul_eq_mul, RingHom.id_apply]; module
  left_inv := fun x => by
    rw [c2EichlerFn_add Q u (-w) w hqu (by rw [map_neg, huw, neg_zero]) huw x, neg_add_cancel]; simp [c2EichlerFn]
  right_inv := fun x => by
    rw [c2EichlerFn_add Q u w (-w) hqu huw (by rw [map_neg, huw, neg_zero]) x, add_neg_cancel]; simp [c2EichlerFn]

private lemma c2Eichler_Q {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (u w : V) (hqu : Q u = 0) (huw : QuadraticMap.polarBilin Q u w = 0) (x : V) :
    Q (c2EichlerFn Q u w x) = Q x := by
  let B := QuadraticMap.polarBilin Q
  have h1 : Q (c2EichlerFn Q u w x) = Q x + Q (B u x • w - (B w x + Q w * B u x) • u) +
      B x (B u x • w - (B w x + Q w * B u x) • u) := by
    simpa [c2EichlerFn, add_sub_assoc, B] using c2Quad_add Q x (B u x • w - (B w x + Q w * B u x) • u)
  have h2 : Q (B u x • w - (B w x + Q w * B u x) • u) = B u x ^ 2 * Q w := by
    have hBwu : B w u = 0 := by rw [show B w u = B u w from QuadraticMap.polar_comm Q _ _]; exact huw
    rw [sub_eq_add_neg, ← neg_smul, c2Quad_add, QuadraticMap.map_smul, QuadraticMap.map_smul,
      smul_eq_mul, smul_eq_mul, hqu, mul_zero, add_zero]
    simp only [B, map_smul, LinearMap.smul_apply, smul_eq_mul, map_neg, hBwu, mul_zero, neg_zero, add_zero]
    ring
  have h3 : B x (B u x • w - (B w x + Q w * B u x) • u) = -(B u x ^ 2 * Q w) := by
    simp only [map_sub, map_smul, smul_eq_mul,
      show B x w = B w x from QuadraticMap.polar_comm Q x w,
      show B x u = B u x from QuadraticMap.polar_comm Q x u]
    ring
  rw [h1, h2, h3]; ring

private lemma c2Orth_perp_nonsing_exists {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {a₀ : ℕ} (ha₀ : 5 ≤ a₀) (hdim : Module.finrank K V = a₀)
    (Q : QuadraticForm K V) (hNd : (QuadraticMap.polarBilin Q).Nondegenerate) (u w : V) :
    ∃ z : V, QuadraticMap.polarBilin Q u z = 0 ∧ QuadraticMap.polarBilin Q w z = 0 ∧ Q z ≠ 0 := by
  let B := QuadraticMap.polarBilin Q
  let U : Submodule K V := LinearMap.ker (B u) ⊓ LinearMap.ker (B w)
  have hU_ker : U = LinearMap.ker ((B u).prod (B w)) := by ext z; simp [U]
  have hfinU : a₀ ≤ Module.finrank K U + 2 := by
    have hrk : Module.finrank K (LinearMap.range ((B u).prod (B w))) +
        Module.finrank K (LinearMap.ker ((B u).prod (B w))) = a₀ := by
      have h := LinearMap.finrank_range_add_finrank_ker ((B u).prod (B w))
      rwa [hdim] at h
    have hle : Module.finrank K (LinearMap.range ((B u).prod (B w))) ≤ 2 := by
      have h1 : Module.finrank K (LinearMap.range ((B u).prod (B w))) ≤ Module.finrank K (K × K) :=
        Submodule.finrank_le _
      have h2 : Module.finrank K (K × K) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
      omega
    have hker : Module.finrank K U = Module.finrank K (LinearMap.ker ((B u).prod (B w))) := by rw [hU_ker]
    omega
  have hexB : ∃ x ∈ U, ∃ y ∈ U, B x y ≠ 0 := by
    by_contra hno; push Not at hno
    let φ : U →ₗ[K] Module.Dual K (V ⧸ U) :=
      { toFun := fun x => U.liftQ (B x.1) fun y hy => LinearMap.mem_ker.2 (hno x.1 x.2 y hy)
        map_add' := fun x y => LinearMap.ext fun q =>
          Submodule.Quotient.induction_on (p := U) q fun v => by simp [Submodule.liftQ_apply]
        map_smul' := fun a x => LinearMap.ext fun q =>
          Submodule.Quotient.induction_on (p := U) q fun v => by simp [Submodule.liftQ_apply] }
    have hinj : LinearMap.ker φ = ⊥ := eq_bot_iff.2 fun ⟨x, hx⟩ hfx => Subtype.ext (hNd.1 x fun y => by
      have := congrArg (fun f => f (U.mkQ y)) (LinearMap.mem_ker.1 hfx)
      simpa [φ, B, Submodule.liftQ_apply, Submodule.mkQ_apply] using this)
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hinj)
    have hdual : Module.finrank K (Module.Dual K (V ⧸ U)) = Module.finrank K (V ⧸ U) := Subspace.dual_finrank_eq
    have hqdim := Submodule.finrank_quotient_add_finrank U
    rw [hdim] at hqdim; rw [hdual] at hle; omega
  obtain ⟨x, hxU, y, hyU, hxy⟩ := hexB
  by_cases hqx : Q x ≠ 0; · exact ⟨x, hxU.1, hxU.2, hqx⟩
  · by_cases hqy : Q y ≠ 0; · exact ⟨y, hyU.1, hyU.2, hqy⟩
    · refine ⟨x + y, by rw [map_add, hxU.1, hyU.1, add_zero], by rw [map_add, hxU.2, hyU.2, add_zero], ?_⟩
      rw [c2Quad_add, not_not.1 hqx, not_not.1 hqy, zero_add, zero_add]; exact hxy

private lemma c2Eichler_mem_Om {p dQ a₀ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hdQ : 1 ≤ dQ) (ha₀ : 5 ≤ a₀)
    (hLit : PrimitiveLiterature)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (u w : Fin a₀ → GaloisField p dQ) (hqu : Q u = 0) (huw : QuadraticMap.polarBilin Q u w = 0) :
    (c2EichlerL Q u w hqu huw).toEquiv ∈ OmegaV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Q := by
  let K := GaloisField p dQ; let V := Fin a₀ → K; let B := QuadraticMap.polarBilin Q
  have hdim : Module.finrank K V = a₀ := Module.finrank_fin_fun K
  have hns : ∀ (w' : V) (huw' : B u w' = 0), Q w' ≠ 0 → (c2EichlerL Q u w' hqu huw').toEquiv ∈ OmegaV K V Q :=
    fun w' huw' hqw' => by
      have hQwu : Q (w' + Q w' • u) = Q w' := by
        have hp : QuadraticMap.polar Q w' u = 0 := by
          rw [QuadraticMap.polar_comm Q w' u, ← QuadraticMap.polarBilin_apply_apply Q u w']; exact huw'
        rw [c2Quad_add, QuadraticMap.map_smul, QuadraticMap.polarBilin_apply_apply,
          QuadraticMap.polar_smul_right, hqu, hp]; simp
      obtain ⟨_, _, _, _, _, hodd⟩ := hLit.classicalPolarTrans.2 p dQ a₀ Q hdQ ha₀ hNd
      obtain ⟨_, _, hR⟩ := hodd hp2
      obtain ⟨r, _, hrf, hrm⟩ := hR w' (w' + Q w' • u) hqw' (hQwu.symm ▸ hqw')
      have hrOm : r ∈ OmegaV K V Q := hrm.2 (by rw [hQwu, div_self hqw']; exact ⟨1, (mul_one 1).symm⟩)
      have heq_r : r = (c2EichlerL Q u w' hqu huw').toEquiv := Equiv.ext fun x => by
        rw [hrf x]; change _ = c2EichlerFn Q u w' x
        have hBself : ∀ z : V, B z z = 2 * Q z := fun z => by
          change QuadraticMap.polar Q z z = 2 * Q z; rw [QuadraticMap.polar_self, two_smul, two_mul]
        have hBw : B (w' + Q w' • u) w' = 2 * Q w' := by
          simp [B, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, huw', hBself]
        have hBx : B (x - (B x (w' + Q w' • u) / Q w') • (w' + Q w' • u)) w' =
            B x w' - (B x (w' + Q w' • u) / Q w') * (2 * Q w') := by
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hBw]
        rw [hQwu, hBx, show B x (w' + Q w' • u) = B x w' + Q w' * B x u from by
          simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]]
        have hBux : B x u = B u x := QuadraticMap.polar_comm Q x u
        have hBwx : B x w' = B w' x := QuadraticMap.polar_comm Q x w'
        rw [hBux, hBwx]
        dsimp only [c2EichlerFn]
        rw [show QuadraticMap.polarBilin Q u x = B u x from rfl,
          show QuadraticMap.polarBilin Q w' x = B w' x from rfl]
        have h2ne : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2)
          (Fact.out : p.Prime).ne_one).1 ((CharP.cast_eq_zero_iff K p 2).1 h)).symm
        match_scalars <;> (try field_simp [hqw', h2ne]) <;> ring
      exact heq_r ▸ hrOm
  by_cases hqw : Q w ≠ 0
  · exact hns w huw hqw
  · obtain ⟨z, huz, hwz, hqz⟩ := c2Orth_perp_nonsing_exists ha₀ hdim Q hNd u w
    have hqwz : Q (w + z) ≠ 0 := by
      rw [c2Quad_add, not_not.1 hqw, zero_add]
      have hBz : QuadraticMap.polar Q w z = 0 := hwz
      simpa [hBz] using hqz
    have heq : (c2EichlerL Q u w hqu huw).toEquiv =
        (c2EichlerL Q u (w + z) hqu (by rw [map_add, huw, huz, add_zero])).toEquiv *
        (c2EichlerL Q u (-z) hqu (by rw [map_neg, huz, neg_zero])).toEquiv := Equiv.ext fun x => by
      change c2EichlerFn Q u w x = c2EichlerFn Q u (w + z) (c2EichlerFn Q u (-z) x)
      rw [c2EichlerFn_add Q u (w + z) (-z) hqu (by rw [map_add, huw, huz, add_zero])
        (by rw [map_neg, huz, neg_zero])]; simp
    rw [heq]; exact (OmegaV K V Q).mul_mem (hns (w + z) (by rw [map_add, huw, huz, add_zero]) hqwz)
      (hns (-z) (by rw [map_neg, huz, neg_zero]) (by simpa using hqz))

private lemma c2Eichler_conj {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (g : Perm V) (L : V ≃ₗ[K] V) (hL : g = L.toEquiv) (hQL : ∀ x, Q (L x) = Q x)
    (u w : V) (hqu : Q u = 0) (huw : QuadraticMap.polarBilin Q u w = 0) :
    let hqu' : Q (g u) = 0 := by rw [hL]; change Q (L u) = 0; rw [hQL]; exact hqu
    let huw' : QuadraticMap.polarBilin Q (g u) (g w) = 0 := by
      change QuadraticMap.polar Q (g u) (g w) = 0
      simp only [QuadraticMap.polar, hL]
      change Q (L u + L w) - Q (L u) - Q (L w) = 0
      rw [← map_add, hQL, hQL, hQL]; exact huw
    g * (c2EichlerL Q u w hqu huw).toEquiv * g⁻¹ = (c2EichlerL Q (g u) (g w) hqu' huw').toEquiv := by
  intro hqu' huw'; apply Equiv.ext; intro x
  have hB : ∀ a b, QuadraticMap.polarBilin Q (L a) (L b) = QuadraticMap.polarBilin Q a b := fun a b => by
    change QuadraticMap.polar Q (L a) (L b) = QuadraticMap.polar Q a b
    simp only [QuadraticMap.polar, ← map_add, hQL]
  have hLinv : g⁻¹ = L.symm.toEquiv := by rw [hL]; rfl
  have hmul : (g * (c2EichlerL Q u w hqu huw).toEquiv * g⁻¹) x = g (c2EichlerFn Q u w (g⁻¹ x)) := rfl
  have hg_app : ∀ y, g y = L y := fun y => by rw [hL]; rfl
  have hginv_app : ∀ y, g⁻¹ y = L.symm y := fun y => by rw [hLinv]; rfl
  rw [hmul, hg_app, hginv_app]
  change L (c2EichlerFn Q u w (L.symm x)) = c2EichlerFn Q (g u) (g w) x
  have hgu : g u = L u := hg_app u
  have hgw : g w = L w := hg_app w
  simp only [c2EichlerFn, map_sub, map_add, map_smul, hQL, hgu, hgw, L.apply_symm_apply,
    show ∀ y, QuadraticMap.polarBilin Q (L u) y = QuadraticMap.polarBilin Q u (L.symm y) from
      fun y => by rw [← hB u (L.symm y), L.apply_symm_apply],
    show ∀ y, QuadraticMap.polarBilin Q (L w) y = QuadraticMap.polarBilin Q w (L.symm y) from
      fun y => by rw [← hB w (L.symm y), L.apply_symm_apply]]

open Classical in
private lemma c2S0Gens?_orth_gen_Eall {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hp2 : M.p ≠ 2) (hLit : PrimitiveLiterature)
    (Qmat : Fin M.a₀ → Fin M.a₀ → Fin M.dQ → ZMod M.p)
    (Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hQeq : ∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0)
    (hOm : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom = OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q) :
    let eZ := zvecEquivFin M.p M.dQ M.hp
    let qMat : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => eZ (Qmat i j)
    let fpB := ffFpBasis M.p C.ops (List.finRange (M.p ^ M.dQ))
    let sLines := (allNormVecsListQ C.ops (List.finRange (M.p ^ M.dQ)) M.a₀).filter fun u =>
      evalQuadMat C.ops M.a₀ qMat u == C.ops.zero
    let pairs := sLines.flatMap fun u =>
      (c2PerpBasisQ M.hp M.fqData C.ops qMat u).flatMap fun w => fpB.map fun μ => (u, vScale C.ops μ w)
    let act := fun (uw : (Fin M.a₀ → Fin (M.p ^ M.dQ)) × (Fin M.a₀ → Fin (M.p ^ M.dQ))) =>
      eichlerVec C.ops qMat uw.1 uw.2
    let fA_fn := fun (uw : (Fin M.a₀ → Fin (M.p ^ M.dQ)) × (Fin M.a₀ → Fin (M.p ^ M.dQ))) =>
      if h : Q (vecOf C.ρ uw.1) = 0 ∧ QuadraticMap.polarBilin Q (vecOf C.ρ uw.1) (vecOf C.ρ uw.2) = 0 then
        (c2EichlerL Q (vecOf C.ρ uw.1) (vecOf C.ρ uw.2) h.1 h.2).toEquiv
      else 1
    (∀ p ∈ pairs,
      (letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
       fA_fn p ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) ∧
      ∀ v k, C.ρ (act p v k) = fA_fn p (vecOf C.ρ v) k) ∧
    (Subgroup.closure {g | ∃ (u w : Fin M.a₀ → GaloisField M.p M.dQ)
        (hqu : Q u = 0) (huw : QuadraticMap.polarBilin Q u w = 0),
        g = (c2EichlerL Q u w hqu huw).toEquiv} ≤
      Subgroup.closure (fA_fn '' {p | p ∈ pairs})) := by
  classical
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  let q := M.p ^ M.dQ; let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  let B := QuadraticMap.polarBilin Q
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let qMat : Fin M.a₀ → Fin M.a₀ → Fin q := fun i j => eZ (Qmat i j)
  have hQ_qm : Q = quadFormOfMat C.ρ qMat := QuadraticMap.ext fun v => by
    rw [hQeq, quadFormOfMat]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp only [qMat, C2Ctx.ρ, eZ, Equiv.trans_apply, Equiv.symm_apply_apply]; ring
    · rfl
  have hQ_ff : ∀ u, C.ρ (evalQuadMat C.ops M.a₀ qMat u) = Q (vecOf C.ρ u) := fun u => by
    rw [hQ_qm]; exact evalQuadMat_eq_Q C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMat u
  have hB_ff : ∀ u v, C.ρ (ffPolarBilin C.ops qMat u v) = B (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
    change _ = QuadraticMap.polarBilin Q _ _; rw [hQ_qm]
    exact ffPolarBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMat u v
  let fpB := ffFpBasis M.p C.ops (List.finRange q)
  let sLines := (allNormVecsListQ C.ops (List.finRange q) M.a₀).filter fun u =>
    evalQuadMat C.ops M.a₀ qMat u == C.ops.zero
  let pairs := sLines.flatMap fun u =>
    (c2PerpBasisQ M.hp M.fqData C.ops qMat u).flatMap fun w => fpB.map fun μ => (u, vScale C.ops μ w)
  let act := fun (uw : (Fin M.a₀ → Fin q) × (Fin M.a₀ → Fin q)) => eichlerVec C.ops qMat uw.1 uw.2
  let fA_fn := fun (uw : (Fin M.a₀ → Fin q) × (Fin M.a₀ → Fin q)) =>
    if h : Q (vecOf C.ρ uw.1) = 0 ∧ B (vecOf C.ρ uw.1) (vecOf C.ρ uw.2) = 0 then
      (c2EichlerL Q (vecOf C.ρ uw.1) (vecOf C.ρ uw.2) h.1 h.2).toEquiv
    else 1
  have hfpB := ffFpBasis_spec (p := M.p) C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.1 C.hT.2.2.2.2.1 (List.finRange q)
  have ha5 : 5 ≤ M.a₀ := by have := C.hV.2.2.2.2.1; omega
  have hp_cond : ∀ p ∈ pairs, Q (vecOf C.ρ p.1) = 0 ∧ B (vecOf C.ρ p.1) (vecOf C.ρ p.2) = 0 := by
    rintro ⟨u, w'⟩ hmem
    rcases List.mem_flatMap.1 hmem with ⟨u', hu', hw'⟩
    rcases List.mem_flatMap.1 hw' with ⟨w, hw, hμ⟩
    rcases List.mem_map.1 hμ with ⟨μ, _, heq⟩; cases heq
    rw [List.mem_filter] at hu'
    have hqu : Q (vecOf C.ρ u) = 0 := by
      have h0 := congrArg C.ρ (beq_iff_eq.1 hu'.2); rw [hQ_ff, C.hT.1] at h0; exact h0
    have hperp := (c2PerpBasisQ_spec C Q hQeq u).1 w hw
    have huw : B (vecOf C.ρ u) (vecOf C.ρ (vScale C.ops μ w)) = 0 := by
      rw [vecOf_vScale C.ρ C.hT.2.2.2.2.1, map_smul, smul_eq_mul, hperp, mul_zero]
    exact ⟨hqu, huw⟩
  have hAct : ∀ p ∈ pairs, fA_fn p ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom ∧
      ∀ v k, C.ρ (act p v k) = fA_fn p (vecOf C.ρ v) k := fun ⟨u, w⟩ hp => by
    have hc := hp_cond ⟨u, w⟩ hp
    refine ⟨?_, fun v k => ?_⟩
    · rw [hOm]; simp only [fA_fn, dif_pos hc]
      exact c2Eichler_mem_Om hp2 C.hdQ1 ha5 hLit Q hNd _ _ hc.1 hc.2
    · simp only [act, eichlerVec, vAdd, vScale, C.hT.2.2.1, ffNeg_eq C.ρ C.hT.1 C.hT.2.2.1,
        C.hT.2.2.2.2.1, hB_ff, hQ_ff, fA_fn, dif_pos hc, c2EichlerL]
      change vecOf C.ρ v k + (B (vecOf C.ρ u) (vecOf C.ρ v) * vecOf C.ρ w k +
        -(B (vecOf C.ρ w) (vecOf C.ρ v) + Q (vecOf C.ρ w) * B (vecOf C.ρ u) (vecOf C.ρ v)) * vecOf C.ρ u k) =
        c2EichlerFn Q (vecOf C.ρ u) (vecOf C.ρ w) (vecOf C.ρ v) k
      simp only [c2EichlerFn, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show QuadraticMap.polarBilin Q = B from rfl]; ring
  refine ⟨hAct, (Subgroup.closure_le _).2 ?_⟩
  rintro _ ⟨u, w, hqu, huw, rfl⟩
  by_cases hu0 : u = 0
  · subst hu0
    have : (c2EichlerL Q 0 w hqu huw).toEquiv = 1 := Equiv.ext fun x => by simp [c2EichlerL, c2EichlerFn]
    rw [this]; exact (Subgroup.closure _).one_mem
  · obtain ⟨u₀, hu₀m, α, hα0, rfl⟩ := c2_normalize_allNorm C u hu0
    have hqu₀ : Q (vecOf C.ρ u₀) = 0 := by
      have := hqu; rw [QuadraticMap.map_smul, smul_eq_mul] at this
      exact mul_left_cancel₀ (pow_ne_zero 2 hα0) (by simpa using this)
    have hu₀_sing : u₀ ∈ sLines := List.mem_filter.2 ⟨hu₀m, beq_iff_eq.2 (C.ρ.injective (by
      rw [hQ_ff, C.hT.1]; exact hqu₀))⟩
    have hu₀w : B (vecOf C.ρ u₀) w = 0 := by
      have h := huw; rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hα0
    have hdw : B (vecOf C.ρ u₀) (α • w) = 0 := by rw [map_smul, smul_eq_mul, hu₀w, mul_zero]
    have heq_sc : (c2EichlerL Q (α • vecOf C.ρ u₀) w hqu huw).toEquiv =
        (c2EichlerL Q (vecOf C.ρ u₀) (α • w) hqu₀ hdw).toEquiv := Equiv.ext fun x => by
      change c2EichlerFn Q (α • vecOf C.ρ u₀) w x = c2EichlerFn Q (vecOf C.ρ u₀) (α • w) x
      have hB1 : B (α • vecOf C.ρ u₀) x = α * B (vecOf C.ρ u₀) x := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hB2 : B (α • w) x = α * B w x := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hQ2 : Q (α • w) = α * α * Q w := by rw [QuadraticMap.map_smul, smul_eq_mul]
      simp only [c2EichlerFn, show QuadraticMap.polarBilin Q = B from rfl, hB1, hB2, hQ2]; module
    rw [heq_sc]
    have hperp_spec := c2PerpBasisQ_spec C Q hQeq u₀
    have hw_sp : α • w ∈ Submodule.span K (vecOf C.ρ '' {r | r ∈ c2PerpBasisQ M.hp M.fqData C.ops qMat u₀}) :=
      hperp_spec.2.1 (α • w) hdw
    have hmem_ind : ∀ y ∈ Submodule.span K (vecOf C.ρ '' {r | r ∈ c2PerpBasisQ M.hp M.fqData C.ops qMat u₀}),
        ∀ d : K, ∀ hdy : B (vecOf C.ρ u₀) (d • y) = 0,
          (c2EichlerL Q (vecOf C.ρ u₀) (d • y) hqu₀ hdy).toEquiv ∈ Subgroup.closure (fA_fn '' {p | p ∈ pairs}) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hmemw =>
        rcases hmemw with ⟨w₀, hw₀, rfl⟩; intro d hdy
        have hd_cl : d ∈ AddSubgroup.closure (C.ρ '' {b : Fin q | b ∈ fpB}) := by
          simpa using hfpB.2 (C.ρ.symm d) (List.mem_finRange _)
        induction hd_cl using AddSubgroup.closure_induction with
        | mem _ hmemμ =>
          rcases hmemμ with ⟨μ, hμ, rfl⟩
          have hp_in : (u₀, vScale C.ops μ w₀) ∈ pairs :=
            List.mem_flatMap.2 ⟨u₀, hu₀_sing, List.mem_flatMap.2 ⟨w₀, hw₀, List.mem_map.2 ⟨μ, hμ, rfl⟩⟩⟩
          have hfeq : fA_fn (u₀, vScale C.ops μ w₀) =
              (c2EichlerL Q (vecOf C.ρ u₀) (C.ρ μ • vecOf C.ρ w₀) hqu₀ hdy).toEquiv := by
            have hcond := hp_cond _ hp_in
            simp only [fA_fn, dif_pos hcond]
            exact Equiv.ext fun z => by simp [c2EichlerL, c2EichlerFn, vecOf_vScale C.ρ C.hT.2.2.2.2.1]
          rw [← hfeq]; exact Subgroup.subset_closure ⟨_, hp_in, rfl⟩
        | zero =>
          have h0 : (c2EichlerL Q (vecOf C.ρ u₀) ((0 : K) • vecOf C.ρ w₀) hqu₀ hdy).toEquiv = 1 :=
            Equiv.ext fun z => by simp [c2EichlerL, c2EichlerFn]
          rw [h0]; exact (Subgroup.closure _).one_mem
        | add x y _ _ hx hy =>
          have hx0 : B (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) = 0 := by
            rw [map_smul, smul_eq_mul, hperp_spec.1 w₀ hw₀, mul_zero]
          have hy0 : B (vecOf C.ρ u₀) (y • vecOf C.ρ w₀) = 0 := by
            rw [map_smul, smul_eq_mul, hperp_spec.1 w₀ hw₀, mul_zero]
          have heq : (c2EichlerL Q (vecOf C.ρ u₀) ((x + y) • vecOf C.ρ w₀) hqu₀ hdy).toEquiv =
              (c2EichlerL Q (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) hqu₀ hx0).toEquiv *
              (c2EichlerL Q (vecOf C.ρ u₀) (y • vecOf C.ρ w₀) hqu₀ hy0).toEquiv := Equiv.ext fun z => by
            change c2EichlerFn Q _ ((x + y) • _) z = c2EichlerFn Q _ (x • _) (c2EichlerFn Q _ (y • _) z)
            rw [c2EichlerFn_add Q _ _ _ hqu₀ hx0 hy0, add_smul]
          rw [heq]; exact (Subgroup.closure _).mul_mem (hx hx0) (hy hy0)
        | neg x _ hx =>
          have hx0 : B (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) = 0 := by
            rw [map_smul, smul_eq_mul, hperp_spec.1 w₀ hw₀, mul_zero]
          have hmul1 : (c2EichlerL Q (vecOf C.ρ u₀) ((-x) • vecOf C.ρ w₀) hqu₀ hdy).toEquiv *
              (c2EichlerL Q (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) hqu₀ hx0).toEquiv = 1 := Equiv.ext fun z => by
            change c2EichlerFn Q _ ((-x) • _) (c2EichlerFn Q _ (x • _) z) = z
            rw [c2EichlerFn_add Q _ _ _ hqu₀ hdy hx0, ← add_smul, neg_add_cancel, zero_smul]
            simp [c2EichlerFn]
          rw [eq_inv_of_mul_eq_one_left hmul1]; exact (Subgroup.closure _).inv_mem (hx hx0)
      | zero =>
        intro d hd0
        have h0 : (c2EichlerL Q (vecOf C.ρ u₀) (d • (0 : V)) hqu₀ hd0).toEquiv = 1 :=
          Equiv.ext fun z => by simp [c2EichlerL, c2EichlerFn]
        rw [h0]; exact (Subgroup.closure _).one_mem
      | add a b ha hb hia hib =>
        intro d hab
        have hbot : ∀ z ∈ Submodule.span K (vecOf C.ρ '' {r | r ∈ c2PerpBasisQ M.hp M.fqData C.ops qMat u₀}),
            B (vecOf C.ρ u₀) z = 0 := fun z hz => by
          induction hz using Submodule.span_induction with
          | mem _ hm => rcases hm with ⟨w₀, hw₀, rfl⟩; exact hperp_spec.1 w₀ hw₀
          | zero => simp | add _ _ _ _ ix iy => simp [map_add, ix, iy] | smul _ _ _ ix => simp [map_smul, ix]
        have hda : B (vecOf C.ρ u₀) (d • a) = 0 := by rw [map_smul, smul_eq_mul, hbot a ha, mul_zero]
        have hdb : B (vecOf C.ρ u₀) (d • b) = 0 := by rw [map_smul, smul_eq_mul, hbot b hb, mul_zero]
        have heq : (c2EichlerL Q (vecOf C.ρ u₀) (d • (a + b)) hqu₀ hab).toEquiv =
            (c2EichlerL Q (vecOf C.ρ u₀) (d • a) hqu₀ hda).toEquiv *
            (c2EichlerL Q (vecOf C.ρ u₀) (d • b) hqu₀ hdb).toEquiv := Equiv.ext fun z => by
          change c2EichlerFn Q _ (d • (a + b)) z = c2EichlerFn Q _ (d • a) (c2EichlerFn Q _ (d • b) z)
          rw [c2EichlerFn_add Q _ _ _ hqu₀ hda hdb, smul_add]
        rw [heq]; exact (Subgroup.closure _).mul_mem (hia d hda) (hib d hdb)
      | smul c a _ hia =>
        intro d hca
        have h1 : B (vecOf C.ρ u₀) ((d * c) • a) = 0 := by rwa [mul_smul]
        have heq : (c2EichlerL Q (vecOf C.ρ u₀) (d • c • a) hqu₀ hca).toEquiv =
            (c2EichlerL Q (vecOf C.ρ u₀) ((d * c) • a) hqu₀ h1).toEquiv := Equiv.ext fun z => by
          change c2EichlerFn Q _ (d • c • a) z = c2EichlerFn Q _ ((d * c) • a) z
          rw [mul_smul]
        rw [heq]; exact hia (d * c) h1
    have h1w := hmem_ind (α • w) hw_sp 1 (by rw [map_smul, smul_eq_mul, hdw, mul_zero])
    exact (show (c2EichlerL Q (vecOf C.ρ u₀) ((1 : K) • (α • w)) hqu₀ (by rw [map_smul, smul_eq_mul, hdw, mul_zero])).toEquiv =
      (c2EichlerL Q (vecOf C.ρ u₀) (α • w) hqu₀ hdw).toEquiv from Equiv.ext fun z => by
        change c2EichlerFn _ _ _ _ = c2EichlerFn _ _ _ _; rw [one_smul]) ▸ h1w

private lemma c2S0Gens?_orth_Eall_surj {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hp2 : M.p ≠ 2) (hLit : PrimitiveLiterature)
    (Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {g : Perm (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hgOm : g ∈ OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q) :
    ∃ e ∈ Subgroup.closure {g | ∃ (u w : Fin M.a₀ → GaloisField M.p M.dQ)
        (hqu : Q u = 0) (huw : QuadraticMap.polarBilin Q u w = 0),
        g = (c2EichlerL Q u w hqu huw).toEquiv},
      e = g ∨
      g = e * ((scalarHom (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) (-1) :
        GammaL (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)) :
        Perm (Fin M.a₀ → GaloisField M.p M.dQ)) := by
  classical
  letI := C.hpF
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K; let B := QuadraticMap.polarBilin Q
  have ha5 : 5 ≤ M.a₀ := by have := C.hV.2.2.2.2.1; omega
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let E_all : Subgroup (Perm V) := Subgroup.closure {g | ∃ (u w : V) (hqu : Q u = 0)
    (huw : B u w = 0), g = (c2EichlerL Q u w hqu huw).toEquiv}
  have hE_all_Om : E_all ≤ OmegaV K V Q := by
    rw [Subgroup.closure_le]
    rintro _ ⟨u, w, hqu, huw, rfl⟩
    exact c2Eichler_mem_Om hp2 C.hdQ1 ha5 hLit Q hNd u w hqu huw
  have hE_norm : (E_all.subgroupOf (OmegaV K V Q)).Normal := by
    refine ⟨fun ⟨e, heOm⟩ he ⟨g', hg'Om⟩ => ?_⟩
    change g' * e * g'⁻¹ ∈ E_all
    have hgOm' := OmegaV_le_GOV Q hg'Om
    change e ∈ E_all at he; clear heOm
    induction he using Subgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨u, w, hqu, huw, rfl⟩
      obtain ⟨L, hL, hQL⟩ := hgOm'
      rw [c2Eichler_conj Q g' L hL hQL u w hqu huw]
      exact Subgroup.subset_closure ⟨g' u, g' w, _, _, rfl⟩
    | one => simp [(Subgroup.closure _).one_mem]
    | mul a b _ _ ha hb =>
      have : g' * (a * b) * g'⁻¹ = (g' * a * g'⁻¹) * (g' * b * g'⁻¹) := by group
      rw [this]; exact E_all.mul_mem ha hb
    | inv a _ ha =>
      have : g' * a⁻¹ * g'⁻¹ = (g' * a * g'⁻¹)⁻¹ := by group
      rw [this]; exact E_all.inv_mem ha
  have hΩΓ : OmegaV K V Q ≤ GammaL K V := fun _ hx => GLV_le_GammaL K V (OmegaV_le_GLV K V Q hx)
  let fOm : OmegaV K V Q →* POmega K V Q :=
    { toFun := fun g' => ⟨projHom K V ⟨g'.1, hΩΓ g'.2⟩, by
        rw [POmega, projImage_eq_map _ hΩΓ]; exact ⟨⟨g'.1, hΩΓ g'.2⟩, g'.2, rfl⟩⟩
      map_one' := Subtype.ext (projHom K V).map_one
      map_mul' := fun a b => Subtype.ext ((projHom K V).map_mul ⟨a.1, hΩΓ a.2⟩ ⟨b.1, hΩΓ b.2⟩) }
  have hfOm_surj : Function.Surjective fOm := fun ⟨π', hπ'⟩ => by
    rw [POmega, projImage_eq_map _ hΩΓ] at hπ'; rcases hπ' with ⟨g', hg', rfl⟩; exact ⟨⟨g'.1, hg'⟩, rfl⟩
  have hH_norm : ((E_all.subgroupOf (OmegaV K V Q)).map fOm).Normal := Subgroup.Normal.map hE_norm fOm hfOm_surj
  have hH_ne : (E_all.subgroupOf (OmegaV K V Q)).map fOm ≠ ⊥ := by
    have hdim : Module.finrank K V = M.a₀ := Module.finrank_fin_fun K
    obtain ⟨e₀, _, _, hqe₀⟩ := c2Orth_perp_nonsing_exists ha5 hdim Q hNd 0 0
    obtain ⟨e₁, he₀1, _, hqe₁⟩ := c2Orth_perp_nonsing_exists ha5 hdim Q hNd e₀ 0
    obtain ⟨e₂, he₀2, he₁2, hqe₂⟩ := c2Orth_perp_nonsing_exists ha5 hdim Q hNd e₀ e₁
    obtain ⟨x, y, _, hxy⟩ := ffSumSqRep?_exists C.hdQ1 rfl hp2 C.ρ C.hT.2.2.1 C.hT.2.2.2.2.1
      (a := C.ρ.symm (Q e₀)) (b := C.ρ.symm (Q e₁)) (by rw [Equiv.apply_symm_apply]; exact hqe₀)
      (by rw [Equiv.apply_symm_apply]; exact hqe₁) (C.ρ.symm (-Q e₂))
    simp only [Equiv.apply_symm_apply] at hxy
    have h2ne : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2)
      (Fact.out : M.p.Prime).ne_one).1 ((CharP.cast_eq_zero_iff K M.p 2).1 h)).symm
    have hb20 : B e₂ e₀ = 0 := by rw [show B e₂ e₀ = B e₀ e₂ from QuadraticMap.polar_comm Q _ _]; exact he₀2
    have hb21 : B e₂ e₁ = 0 := by rw [show B e₂ e₁ = B e₁ e₂ from QuadraticMap.polar_comm Q _ _]; exact he₁2
    have hBself : ∀ z : V, B z z = 2 * Q z := fun z => by
      change QuadraticMap.polar Q z z = 2 * Q z; rw [QuadraticMap.polar_self, two_smul, two_mul]
    let u₀ : V := C.ρ x • e₀ + C.ρ y • e₁ + e₂
    have hu₀ne : u₀ ≠ 0 := fun h0 => by
      have h2 : B e₂ u₀ = 0 := by rw [h0, map_zero]
      rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hb20, hb21, hBself] at h2
      exact mul_ne_zero h2ne hqe₂ (by linear_combination h2)
    have hqu₀ : Q u₀ = 0 := by
      have hQadd := c2Quad_add Q
      have hQsm : ∀ (c : K) (a : V), Q (c • a) = c * c * Q a := fun c a => by
        rw [QuadraticMap.map_smul, smul_eq_mul]
      have hb10 : B e₁ e₀ = 0 := by rw [show B e₁ e₀ = B e₀ e₁ from QuadraticMap.polar_comm Q _ _]; exact he₀1
      change Q (C.ρ x • e₀ + C.ρ y • e₁ + e₂) = 0
      rw [hQadd, hQadd, hQsm, hQsm]
      simp only [B, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [show QuadraticMap.polarBilin Q e₀ e₁ = B e₀ e₁ from rfl, he₀1,
        show QuadraticMap.polarBilin Q e₀ e₂ = B e₀ e₂ from rfl, he₀2,
        show QuadraticMap.polarBilin Q e₁ e₂ = B e₁ e₂ from rfl, he₁2]
      linear_combination hxy
    obtain ⟨w₀, huw₀, _, hqw₀⟩ := c2Orth_perp_nonsing_exists ha5 hdim Q hNd u₀ 0
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, B u₀ v₀ ≠ 0 := by
      by_contra h; push Not at h; exact hu₀ne (hNd.1 u₀ fun z => by simpa [B] using h z)
    let e := (c2EichlerL Q u₀ w₀ hqu₀ huw₀).toEquiv
    have heE : e ∈ E_all := Subgroup.subset_closure ⟨u₀, w₀, hqu₀, huw₀, rfl⟩
    intro hbot
    have he1 : fOm ⟨e, hE_all_Om heE⟩ = 1 := by
      have hm : fOm ⟨e, hE_all_Om heE⟩ ∈ (E_all.subgroupOf (OmegaV K V Q)).map fOm := ⟨⟨e, hE_all_Om heE⟩, heE, rfl⟩
      rwa [hbot] at hm
    have he_proj1 : projHom K V ⟨e, hΩΓ (hE_all_Om heE)⟩ = 1 := congrArg Subtype.val he1
    obtain ⟨c, hc⟩ := ker_projHom_eq_scalars (by omega) ⟨e, hΩΓ (hE_all_Om heE)⟩ he_proj1
    obtain ⟨x₀, hux₀, hwx₀, hqx₀⟩ := c2Orth_perp_nonsing_exists ha5 hdim Q hNd u₀ w₀
    have hx₀ : x₀ ≠ 0 := fun h => hqx₀ (by rw [h, QuadraticMap.map_zero])
    have hex₀ : e x₀ = x₀ := by simp [e, c2EichlerL, c2EichlerFn, hux₀, hwx₀]
    have hc1 : c = 1 := by
      have h1 : e x₀ = ((scalarHom K V c : GammaL K V) : Perm V) x₀ :=
        congrArg (fun g' : GammaL K V => (g' : Perm V) x₀) hc
      rw [scalarHom_apply, hex₀] at h1
      exact Units.ext (smul_left_injective K hx₀ (by simpa [Units.smul_def] using h1.symm))
    have hev₀ : e v₀ = v₀ := by
      have h1 := congrArg (fun g' : GammaL K V => (g' : Perm V) v₀) hc
      rw [hc1, scalarHom_apply, Units.smul_def, Units.val_one, one_smul] at h1; exact h1
    have hdiff0 : B u₀ v₀ • w₀ - (B w₀ v₀ + Q w₀ * B u₀ v₀) • u₀ = 0 := by
      have hsub : e v₀ - v₀ = 0 := by rw [hev₀, sub_self]
      dsimp only [B]
      simpa [e, c2EichlerL, c2EichlerFn, add_sub_assoc] using hsub
    have hB0 : B w₀ u₀ = 0 := by rw [show B w₀ u₀ = B u₀ w₀ from QuadraticMap.polar_comm Q _ _]; exact huw₀
    have hQdiff : Q (B u₀ v₀ • w₀ - (B w₀ v₀ + Q w₀ * B u₀ v₀) • u₀) = B u₀ v₀ ^ 2 * Q w₀ := by
      have hQsm : ∀ (c : K) (a : V), Q (c • a) = c * c * Q a := fun c a => by
        rw [QuadraticMap.map_smul, smul_eq_mul]
      rw [sub_eq_add_neg, ← neg_smul, c2Quad_add, hQsm, hQsm, hqu₀]
      simp only [B, map_smul, LinearMap.smul_apply, smul_eq_mul, hB0]; ring
    have h0q := congrArg Q hdiff0; rw [hQdiff, QuadraticMap.map_zero] at h0q
    exact mul_ne_zero (pow_ne_zero 2 hv₀) hqw₀ h0q
  have hH_top : (E_all.subgroupOf (OmegaV K V Q)).map fOm = ⊤ := by
    haveI := (hLit.classicalPolarTrans.2 M.p M.dQ M.a₀ Q C.hdQ1 ha5 hNd).2.2.1
    haveI := hH_norm
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left hH_ne
  obtain ⟨⟨e, heOm⟩, heE, heq⟩ := hH_top ▸ Subgroup.mem_top (fOm ⟨g, hgOm⟩)
  have hker : projHom K V ⟨e⁻¹ * g, hΩΓ ((OmegaV K V Q).mul_mem ((OmegaV K V Q).inv_mem heOm) hgOm)⟩ = 1 := by
    have h1 : projHom K V ⟨e, hΩΓ heOm⟩ = projHom K V ⟨g, hΩΓ hgOm⟩ := congrArg Subtype.val heq
    show projHom K V ((⟨e, hΩΓ heOm⟩ : GammaL K V)⁻¹ * ⟨g, hΩΓ hgOm⟩) = 1
    rw [map_mul, map_inv, h1, inv_mul_cancel]
  obtain ⟨c, hc⟩ := ker_projHom_eq_scalars (by omega) _ hker
  have hcOm : ((scalarHom K V c : GammaL K V) : Perm V) ∈ OmegaV K V Q := by
    have := congrArg (fun x : GammaL K V => (x : Perm V)) hc
    rw [← this]; exact (OmegaV K V Q).mul_mem ((OmegaV K V Q).inv_mem heOm) hgOm
  obtain ⟨z, _, _, hqz⟩ := c2Orth_perp_nonsing_exists ha5 (Module.finrank_fin_fun K) Q hNd 0 0
  have hc2 : (c : K) ^ 2 = 1 := by
    obtain ⟨L, hL, hQL⟩ := OmegaV_le_GOV Q hcOm
    have hLz : L z = (c : K) • z := by
      have h := congrArg (fun p : Perm V => p z) hL
      rw [scalarHom_apply, Units.smul_def] at h; exact h.symm
    have h1 : Q ((c : K) • z) = Q z := by rw [← hLz]; exact hQL z
    rw [QuadraticMap.map_smul, smul_eq_mul] at h1
    rw [sq]; exact mul_right_cancel₀ hqz (by rw [one_mul]; exact h1)
  refine ⟨e, heE, ?_⟩
  rcases sq_eq_one_iff.1 hc2 with hc1 | hcn1
  · left
    have hc_one : c = 1 := Units.ext hc1
    exact inv_mul_eq_one.1 (by have := congrArg Subtype.val hc; rw [hc_one, map_one] at this; exact this)
  · right
    have hcm1 : c = -1 := Units.ext hcn1
    have h : e⁻¹ * g = ((scalarHom K V (-1) : GammaL K V) : Perm V) := by
      have := congrArg Subtype.val hc; rw [hcm1] at this; exact this
    rw [← h]; exact (mul_inv_cancel_left e g).symm

open Classical in
private lemma c2S0Gens?_orth {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hxt : M.polar.xType = .orth) (hp2 : M.p ≠ 2) (ζ dOrth : Fin (M.p ^ M.dQ))
    (hdOrth : ∀ Qmat Q, M.polar.omegaQ = some Qmat →
      (QuadraticMap.polarBilin Q).Nondegenerate →
      (∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) →
      (letI := C.hpF
       ((scalarHom (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) (-1) :
         GammaL (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)) :
         Perm (Fin M.a₀ → GaloisField M.p M.dQ)) ∈
         OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q ↔
       M.a₀ % 2 = 0 ∧ dOrth = C.ops.one)) :
    (∃ gens, c2S0Gens? C.eT M C.ops ζ dOrth = some gens) ∧
    (∀ gens, c2S0Gens? C.eT M C.ops ζ dOrth = some gens →
      gens.length ≤ (M.p ^ M.dQ) ^ M.a₀ * M.a₀ * (M.p ^ M.dQ) + 1 ∧
      (PrimitiveLiterature → genGroup gens = C.S₀)) := by
  classical
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  let _ := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let q := M.p ^ M.dQ; let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  have ha14 : 14 ≤ M.a₀ := C.hV.2.2.2.2.1
  have : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hpol := C.hXpol; rw [hxt] at hpol; dsimp only at hpol
  rcases hpol with ⟨Qmat, hω, Q, hNd, hQeq, hOm, _⟩
  let B := QuadraticMap.polarBilin Q
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let qMat : Fin M.a₀ → Fin M.a₀ → Fin q := fun i j => eZ (Qmat i j)
  let fpB := ffFpBasis M.p C.ops (List.finRange q)
  let sLines := (allNormVecsListQ C.ops (List.finRange q) M.a₀).filter fun u =>
    evalQuadMat C.ops M.a₀ qMat u == C.ops.zero
  let pairs := sLines.flatMap fun u =>
    (c2PerpBasisQ M.hp M.fqData C.ops qMat u).flatMap fun w => fpB.map fun μ => (u, vScale C.ops μ w)
  let act := fun (uw : (Fin M.a₀ → Fin q) × (Fin M.a₀ → Fin q)) => eichlerVec C.ops qMat uw.1 uw.2
  let fA_fn := fun (uw : (Fin M.a₀ → Fin q) × (Fin M.a₀ → Fin q)) =>
    if h : Q (vecOf C.ρ uw.1) = 0 ∧ B (vecOf C.ρ uw.1) (vecOf C.ρ uw.2) = 0 then
      (c2EichlerL Q (vecOf C.ρ uw.1) (vecOf C.ρ uw.2) h.1 h.2).toEquiv
    else 1
  let negI_K : Perm V := ((scalarHom K V (-1) : GammaL K V) : Perm V)
  have hnegv : ∀ x : V, negI_K x = -x := fun x => by
    rw [scalarHom_apply, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
  have hneg_TA : ∀ u k, C.ρ (vNeg C.ops u k) = negI_K (vecOf C.ρ u) k := fun u k => by
    simp only [vNeg, ffNeg_eq C.ρ C.hT.1 C.hT.2.2.1, hnegv]; rfl
  have hlen_pairs : pairs.length ≤ (M.p ^ M.dQ) ^ M.a₀ * M.a₀ * (M.p ^ M.dQ) := by
    have hperp_len : ∀ u, (c2PerpBasisQ M.hp M.fqData C.ops qMat u).length ≤ M.a₀ :=
      fun u => (c2PerpBasisQ_spec C Q hQeq u).2.2
    have hfp_len : fpB.length ≤ q :=
      (c2FfFpBasis_length_le M.p q C.ops (List.finRange q)).trans (by simp)
    have h1 : ∀ u, ((c2PerpBasisQ M.hp M.fqData C.ops qMat u).flatMap fun w =>
        fpB.map fun μ => (u, vScale C.ops μ w)).length ≤ M.a₀ * q := fun u => by
      calc ((c2PerpBasisQ M.hp M.fqData C.ops qMat u).flatMap fun w =>
              fpB.map fun μ => (u, vScale C.ops μ w)).length
          ≤ (c2PerpBasisQ M.hp M.fqData C.ops qMat u).length * q :=
            c2_length_flatMap_le _ _ _ fun w _ => by simpa using hfp_len
        _ ≤ M.a₀ * q := Nat.mul_le_mul_right q (hperp_len u)
    calc pairs.length ≤ sLines.length * (M.a₀ * q) := c2_length_flatMap_le _ _ _ fun u _ => h1 u
      _ ≤ (allNormVecsListQ C.ops (List.finRange q) M.a₀).length * (M.a₀ * q) :=
          Nat.mul_le_mul_right _ (List.length_filter_le _ _)
      _ ≤ q ^ M.a₀ * (M.a₀ * q) := Nat.mul_le_mul_right _ (c2AllNormVecsListQ_length C M.a₀)
      _ = (M.p ^ M.dQ) ^ M.a₀ * M.a₀ * (M.p ^ M.dQ) := by dsimp only [q]; rw [mul_assoc]
  have hQ_qm : Q = quadFormOfMat C.ρ qMat := QuadraticMap.ext fun v => by
    rw [hQeq, quadFormOfMat]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp only [qMat, C2Ctx.ρ, eZ, Equiv.trans_apply, Equiv.symm_apply_apply]; ring
    · rfl
  have hQ_ff : ∀ u, C.ρ (evalQuadMat C.ops M.a₀ qMat u) = Q (vecOf C.ρ u) := fun u => by
    rw [hQ_qm]; exact evalQuadMat_eq_Q C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMat u
  have hB_ff : ∀ u v, C.ρ (ffPolarBilin C.ops qMat u v) = B (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
    change _ = QuadraticMap.polarBilin Q _ _; rw [hQ_qm]
    exact ffPolarBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMat u v
  have hex_es : ∃ es, (pairs.mapM fun p => c2TensorPerm? C.eT M C.ops (act p) (idMatQ C.ops M.b)) = some es := by
    have hperm_one : ∀ p ∈ pairs, ∃ π, c2TensorPerm? C.eT M C.ops (act p) (idMatQ C.ops M.b) = some π := by
      intro ⟨u, w⟩ hp
      rcases List.mem_flatMap.1 hp with ⟨u', hu', hw'⟩
      rcases List.mem_flatMap.1 hw' with ⟨w', hw'', hμ⟩
      rcases List.mem_map.1 hμ with ⟨μ, _, heq⟩; cases heq
      rw [List.mem_filter] at hu'
      have hqu : Q (vecOf C.ρ u) = 0 := by
        have h0 := congrArg C.ρ (beq_iff_eq.1 hu'.2); rw [hQ_ff, C.hT.1] at h0; exact h0
      have hperp := (c2PerpBasisQ_spec C Q hQeq u).1 w' hw''
      have huw : B (vecOf C.ρ u) (vecOf C.ρ (vScale C.ops μ w')) = 0 := by
        rw [vecOf_vScale C.ρ C.hT.2.2.2.2.1, map_smul, smul_eq_mul, hperp, mul_zero]
      let L := c2EichlerL Q (vecOf C.ρ u) (vecOf C.ρ (vScale C.ops μ w')) hqu huw
      have hTA : ∀ v k, C.ρ (act (u, vScale C.ops μ w') v k) = L.toEquiv (vecOf C.ρ v) k := fun v k => by
        dsimp only [act, eichlerVec, vAdd, vScale, q]
        simp only [C.hT.2.2.1, C.hT.2.2.2.2.1, ffNeg_eq C.ρ C.hT.1 C.hT.2.2.1, hB_ff, hQ_ff]
        change _ = c2EichlerFn Q (vecOf C.ρ u) (vecOf C.ρ (vScale C.ops μ w')) (vecOf C.ρ v) k
        simp only [c2EichlerFn, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          vecOf, vScale, C.hT.2.2.2.2.1]
        rw [show QuadraticMap.polarBilin Q = B from rfl]; ring
      let Bmat : Fin M.b → Fin M.b → GaloisField M.p M.f₀ := fun m' m => if m' = m then 1 else 0
      have hLB : ∀ m' m, C.ρ (idMatQ C.ops M.b m' m) = @algebraMap _ _ _ _ C.alg (Bmat m' m) := fun m' m => by
        simp only [idMatQ, Bmat]; by_cases h : m' = m <;> simp [h, C.hT.2.1, C.hT.1]
      obtain ⟨π, hπ, -⟩ := c2TensorPerm?_spec_full C.hV C.eT_spec.1 C.eF C.he0 C.he1
        C.heAdd C.heMul C.alg C.eA C.eB C.φ C.ι C.hφ C.hι_mat (RingEquiv.refl K)
        (RingEquiv.refl (GaloisField M.p M.f₀)) (fun _ => rfl) L.toEquiv L.map_add' L.map_smul'
        hTA Bmat hLB 1 (fun _ _ => by simp [Bmat])
      exact ⟨π, hπ⟩
    exact (list_mapM_prop _ (fun _ _ => True) pairs fun p hp =>
      let ⟨π, hπ⟩ := hperm_one p hp; ⟨π, hπ, trivial⟩).1
  obtain ⟨es, hes⟩ := hex_es
  have hes_len : es.length = pairs.length := c2_length_mapM_eq _ pairs es hes
  have hNegI := hdOrth Qmat Q hω hNd hQeq
  by_cases hcond : M.a₀ % 2 = 0 ∧ dOrth = C.ops.one
  · have hcond_b : (M.a₀ % 2 == 0 && dOrth == C.ops.one) = true := by simp [hcond.1, hcond.2]
    have hneg_Om : negI_K ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by
      rw [hOm]; exact hNegI.2 hcond
    let negI := c2XToS0Hom C ⟨negI_K, hneg_Om⟩
    have hneg_some : c2TensorPerm? C.eT M C.ops (vNeg C.ops) (idMatQ C.ops M.b) = some negI :=
      c2TensorPerm_eq_toS0 C negI_K hneg_Om hneg_TA
    have hdef : c2S0Gens? C.eT M C.ops ζ dOrth = some (es ++ [negI]) := by
      unfold c2S0Gens?; dsimp only; rw [hxt]; dsimp only; rw [hω]; simp only [Option.bind_some]
      rw [hcond_b]
      change (pairs.mapM fun p => c2TensorPerm? C.eT M C.ops (act p) (idMatQ C.ops M.b)).bind
        (fun es => (c2TensorPerm? C.eT M C.ops (vNeg C.ops) (idMatQ C.ops M.b)).map fun nI => es ++ [nI]) = _
      rw [hes, hneg_some]; rfl
    refine ⟨⟨_, hdef⟩, fun gens hgens => ?_⟩
    have hgens_eq : gens = es ++ [negI] := (Option.some.inj (hdef.symm.trans hgens)).symm
    refine ⟨by rw [hgens_eq, List.length_append, List.length_singleton, hes_len]; omega, fun hLit => ?_⟩
    have ⟨hAct, hE_sub⟩ := c2S0Gens?_orth_gen_Eall C hp2 hLit Qmat Q hNd hQeq hOm
    obtain ⟨-, hle_es, hcov_es⟩ := (c2S0Gens_of_genSet C pairs act fA_fn hAct).2 es hes
    have hE_om : Subgroup.closure {g | ∃ (u w : V) (hqu : Q u = 0)
        (huw : B u w = 0), g = (c2EichlerL Q u w hqu huw).toEquiv} ≤ OmegaV K V Q :=
      (Subgroup.closure_le _).2 (fun _ ⟨u, w, hqu, huw, h⟩ => h ▸ c2Eichler_mem_Om hp2 C.hdQ1 (by omega) hLit Q hNd u w hqu huw)
    have hes_le : genGroup es ≤ genGroup gens := hgens_eq ▸ Subgroup.closure_mono (fun _ => List.mem_append_left _)
    refine le_antisymm (hgens_eq ▸ (Subgroup.closure_le _).2 fun π hπ => by
      rcases List.mem_append.1 hπ with hπ | hπ
      · exact hle_es (Subgroup.subset_closure hπ)
      · rw [List.mem_singleton.1 hπ]; exact c2XToS0Hom_mem_S0 C ⟨negI_K, hneg_Om⟩) fun π hπ => ?_
    obtain ⟨⟨g, hgX⟩, rfl⟩ := c2XToS0Hom_surj_S0 C hπ
    obtain ⟨e, heE, heq | heq⟩ := c2S0Gens?_orth_Eall_surj C hp2 hLit Q hNd (hOm ▸ hgX)
    · have he_X : e ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := hOm ▸ hE_om heE
      rw [show (⟨g, hgX⟩ : C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) = ⟨e, he_X⟩ from Subtype.ext heq.symm]
      exact hes_le (hcov_es e he_X (hE_sub heE))
    · have he_X : e ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := hOm ▸ hE_om heE
      rw [show (⟨g, hgX⟩ : C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) =
        ⟨e, he_X⟩ * ⟨negI_K, hneg_Om⟩ from Subtype.ext heq, map_mul]
      exact (genGroup gens).mul_mem (hes_le (hcov_es e he_X (hE_sub heE)))
        (Subgroup.subset_closure (hgens_eq ▸ List.mem_append_right _ (List.mem_singleton_self _)))
  · have hcond_b : (M.a₀ % 2 == 0 && dOrth == C.ops.one) = false := by
      by_cases ha : M.a₀ % 2 = 0; · simp [ha, show dOrth ≠ C.ops.one from fun h => hcond ⟨ha, h⟩]
      · simp [ha]
    have hdef : c2S0Gens? C.eT M C.ops ζ dOrth = some es := by
      unfold c2S0Gens?; dsimp only; rw [hxt]; dsimp only; rw [hω]; simp only [Option.bind_some]; rw [hcond_b]; exact hes
    refine ⟨⟨es, hdef⟩, fun gens hgens => ?_⟩
    have hgens_eq : gens = es := (Option.some.inj (hdef.symm.trans hgens)).symm
    refine ⟨by rw [hgens_eq, hes_len]; omega, fun hLit => ?_⟩
    have ⟨hAct, hE_sub⟩ := c2S0Gens?_orth_gen_Eall C hp2 hLit Qmat Q hNd hQeq hOm
    obtain ⟨-, hle_es, hcov_es⟩ := (c2S0Gens_of_genSet C pairs act fA_fn hAct).2 es hes
    have hE_om : Subgroup.closure {g | ∃ (u w : V) (hqu : Q u = 0)
        (huw : B u w = 0), g = (c2EichlerL Q u w hqu huw).toEquiv} ≤ OmegaV K V Q :=
      (Subgroup.closure_le _).2 (fun _ ⟨u, w, hqu, huw, h⟩ => h ▸ c2Eichler_mem_Om hp2 C.hdQ1 (by omega) hLit Q hNd u w hqu huw)
    rw [hgens_eq]
    refine le_antisymm hle_es fun π hπ => ?_
    obtain ⟨⟨g, hgX⟩, rfl⟩ := c2XToS0Hom_surj_S0 C hπ
    have hgOm : g ∈ OmegaV K V Q := hOm ▸ hgX
    obtain ⟨e, heE, heq | heq⟩ := c2S0Gens?_orth_Eall_surj C hp2 hLit Q hNd hgOm
    · have he_X : e ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := hOm ▸ hE_om heE
      rw [show (⟨g, hgX⟩ : C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) = ⟨e, he_X⟩ from Subtype.ext heq.symm]
      exact hcov_es e he_X (hE_sub heE)
    · have hneg_in : negI_K ∈ OmegaV K V Q := by
        have h : e⁻¹ * g = negI_K := by rw [heq, inv_mul_cancel_left]
        rw [← h]; exact (OmegaV K V Q).mul_mem ((OmegaV K V Q).inv_mem (hE_om heE)) hgOm
      exact absurd (hNegI.1 hneg_in) hcond

/-! ### Main `c2S0Gens?_spec` -/

lemma c2S0Gens?_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hp2 : M.polar.xType = .orth → M.p ≠ 2) (ζ dOrth : Fin (M.p ^ M.dQ))
    (hdOrth : M.polar.xType = .orth → ∀ Qmat Q, M.polar.omegaQ = some Qmat →
      (QuadraticMap.polarBilin Q).Nondegenerate →
      (∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) →
      (letI := C.hpF
       ((scalarHom (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) (-1) :
         GammaL (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)) :
         Perm (Fin M.a₀ → GaloisField M.p M.dQ)) ∈
         OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q ↔
       M.a₀ % 2 = 0 ∧ dOrth = C.ops.one)) :
    (∃ gens, c2S0Gens? C.eT M C.ops ζ dOrth = some gens) ∧
    (∀ gens, c2S0Gens? C.eT M C.ops ζ dOrth = some gens →
      gens.length ≤ f.natDegree * f.natDegree ∧
      (PrimitiveLiterature → genGroup gens = C.S₀)) := by
  have ha14 : 14 ≤ M.a₀ := C.hV.2.2.2.2.1
  have hb1 : 1 ≤ M.b := by have := M.hb; omega
  have hQ2 : 2 ≤ M.p ^ M.dQ := le_trans M.hp (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  have hQ_n : M.p ^ M.dQ ≤ f.natDegree := by
    simpa using c2_qPow_le_n C (Nat.mul_pos (by omega) hb1)
  have hQa_n : (M.p ^ M.dQ) ^ M.a₀ ≤ f.natDegree := c2_qPow_le_n C (Nat.le_mul_of_pos_right M.a₀ hb1)
  have ha_sq_pow : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      have h2m : 2 * m + 1 ≤ m * m := by nlinarith
      calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
        _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih (h2m.trans ih)
        _ = 2 ^ (m + 1) := by ring
  have hpow2_Q : 2 ^ M.a₀ ≤ (M.p ^ M.dQ) ^ M.a₀ := Nat.pow_le_pow_left hQ2 M.a₀
  have ha_add_pow : ∀ k : ℕ, 4 ≤ k → k + 1 ≤ 2 ^ (k - 1) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      have hm1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
      calc m + 1 + 1 ≤ 2 ^ (m - 1) + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ (m - 1) + 2 ^ (m - 1) := Nat.add_le_add_left hm1 _
        _ = 2 ^ m := by rw [← two_mul, mul_comm, ← pow_succ]; congr 1; omega
  have haQ1_n : M.a₀ * (M.p ^ M.dQ) + 1 ≤ f.natDegree := by
    have h1 : M.a₀ + 1 ≤ (M.p ^ M.dQ) ^ (M.a₀ - 1) :=
      (ha_add_pow M.a₀ (by omega)).trans (Nat.pow_le_pow_left hQ2 (M.a₀ - 1))
    calc M.a₀ * (M.p ^ M.dQ) + 1 ≤ (M.a₀ + 1) * (M.p ^ M.dQ) := by nlinarith
      _ ≤ (M.p ^ M.dQ) ^ (M.a₀ - 1) * (M.p ^ M.dQ) := Nat.mul_le_mul_right _ h1
      _ = (M.p ^ M.dQ) ^ M.a₀ := by rw [← pow_succ]; congr 1; omega
      _ ≤ f.natDegree := hQa_n
  cases hxt : M.polar.xType
  · obtain ⟨hex, hsp⟩ := c2S0Gens?_sl C hxt ζ dOrth
    refine ⟨hex, fun gens hg => let ⟨hlen, hEq⟩ := hsp gens hg; ⟨?_, fun _ => hEq⟩⟩
    calc gens.length ≤ M.a₀ * M.a₀ * (M.p ^ M.dQ) := hlen
      _ ≤ 2 ^ M.a₀ * (M.p ^ M.dQ) := Nat.mul_le_mul_right _ (ha_sq_pow M.a₀ (by omega))
      _ ≤ (M.p ^ M.dQ) ^ M.a₀ * (M.p ^ M.dQ) := Nat.mul_le_mul_right _ hpow2_Q
      _ ≤ f.natDegree * f.natDegree := Nat.mul_le_mul hQa_n hQ_n
  · obtain ⟨hex, hsp⟩ := c2S0Gens?_sp C hxt ζ dOrth
    exact ⟨hex, fun gens hg => let ⟨hlen, hEq⟩ := hsp gens hg; ⟨hlen.trans (Nat.mul_le_mul hQa_n hQ_n), fun _ => hEq⟩⟩
  · obtain ⟨hex, hsp⟩ := c2S0Gens?_su C hxt ζ dOrth
    exact ⟨hex, fun gens hg => let ⟨hlen, hEq⟩ := hsp gens hg; ⟨hlen.trans (Nat.mul_le_mul hQa_n hQ_n), hEq⟩⟩
  · obtain ⟨hex, hsp⟩ := c2S0Gens?_orth C hxt (hp2 hxt) ζ dOrth (hdOrth hxt)
    refine ⟨hex, fun gens hg => let ⟨hlen, hEq⟩ := hsp gens hg; ⟨?_, hEq⟩⟩
    calc gens.length ≤ (M.p ^ M.dQ) ^ M.a₀ * (M.a₀ * (M.p ^ M.dQ)) + 1 := by simpa only [mul_assoc] using hlen
      _ ≤ (M.p ^ M.dQ) ^ M.a₀ * (M.a₀ * (M.p ^ M.dQ)) + (M.p ^ M.dQ) ^ M.a₀ :=
          Nat.add_le_add_left (Nat.one_le_pow _ _ (by positivity)) _
      _ ≤ f.natDegree * f.natDegree := by nlinarith [Nat.mul_le_mul hQa_n haQ1_n]

end S0Gens

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
