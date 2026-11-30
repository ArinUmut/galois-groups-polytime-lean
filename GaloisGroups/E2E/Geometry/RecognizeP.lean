import GaloisGroups.E2E.Geometry.FieldTransport

/-!
# Proposition 4.8, case (P)

The recognition reads the lines off `C_*`: `lineRel G x y z` iff `z ∈ ℓ(x, y)`. In family (P) this is
the line structure of `PG(d - 1, q)` (`isLineIso_P`, from Lemma 4.6). The algorithm chooses a frame
`(e, u)` and third points `yf` (they exist, `exists_frame`, `exists_thirdPts'`), computes von Staudt's
operations on the base line and the coordinates `coordWith`, and identifies the base line with a field
`F₀` by a table isomorphism `σ` (`IsTableIso`; one exists, `exists_tableIso`). The computed
coordinatization is `coordMap x = [σ ∘ coordWith x]`.

`coordMap_eq`: for every such choice, `coordMap = pmap ρ ∘ ψ'` for a field isomorphism `ρ : K ≃ F₀` and
`ψ' = g⁻¹ ψ`, `g ∈ GL_d(K)`. Consequently (`recognizeP`) `coordMap` is a bijection `ι` and
`S = ι⁻¹ PSL_d(F₀) ι`, `A = ι⁻¹ PΓL_d(F₀) ι` are `ψ⁻¹ PSL_d(K) ψ` and `ψ⁻¹ PΓL_d(K) ψ`; so
`S ≤ G ≤ A` (`recognizeP_le`). The Cameron–Kantor theorem is not needed for this step: the family
structure, with `PSL_d(q) ≤ G`, comes from Proposition 4.5.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The line relation read off `C_*`: `z ∈ ℓ(x, y)`. -/
def lineRel (G : Subgroup (Perm Ω)) (x y z : Ω) : Prop :=
  z = x ∨ z = y ∨ ({x, y, z} : Finset Ω) ∈ Cstar G

/-- In family (P), `ℓ` is the line structure of the projective space (Lemma 4.6). -/
theorem isLineIso_P (hPSL : PSLTransNoncollinear) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {d : ℕ} (hd : 3 ≤ d) (ι : Ω ≃ ℙ K (Fin d → K))
    (hS : PSL K (Fin d → K) ≤ tr ι G) (hA : tr ι G ≤ PGammaL K (Fin d → K)) :
    IsLineIso (lineRel G) OnLine ι := by
  intro x y z hxy
  by_cases hzx : z = x
  · subst hzx; simp [lineRel, onLine_left]
  by_cases hzy : z = y
  · subst hzy; simp [lineRel, onLine_right]
  rw [lineRel, or_iff_right hzx, or_iff_right hzy,
    cstar_iff_P hPSL hd ι hS hA hxy (Ne.symm hzx) (Ne.symm hzy)]

section Tables

variable {L : Ω → Ω → Ω → Prop} {k : ℕ}

/-- The points of the base line other than `∞ = e 1`. -/
def OnBase (L : Ω → Ω → Ω → Prop) (e : Fin (k + 3) → Ω) (z : Ω) : Prop :=
  OnJ L (e (i0 k)) (e (i1 k)) z ∧ z ≠ e (i1 k)

/-- `σ` identifies the base line, with von Staudt's operations, with the field `F₀`. -/
structure IsTableIso (L : Ω → Ω → Ω → Prop) (e u : Fin (k + 3) → Ω) {F₀ : Type} [Field F₀]
    (σ : Ω → F₀) : Prop where
  bij : Set.BijOn σ {z | OnBase L e z} Set.univ
  add : ∀ a b, OnBase L e a → OnBase L e b → σ (vsAdd L e u a b) = σ a + σ b
  mul : ∀ a b, OnBase L e a → OnBase L e b → σ (vsMul L e u a b) = σ a * σ b

open Classical in
/-- The computed coordinatization `x ↦ [σ ∘ coordWith x]`. -/
noncomputable def coordMap (L : Ω → Ω → Ω → Prop) (e u : Fin (k + 3) → Ω) (yf : Ω → Ω)
    {F₀ : Type} [Field F₀] (σ : Ω → F₀) (x : Ω) : ℙ F₀ (Fin (k + 3) → F₀) :=
  if h : (fun i => σ (coordWith L e u yf x i)) ≠ 0 then mk F₀ _ h
  else mk F₀ (Pi.single (i0 k) 1) (by simp)

end Tables

section Model

variable {K : Type*} [Field K] {k : ℕ}

theorem stdP_injective : Function.Injective (stdP K k) := by
  intro s t h
  unfold stdP pt at h
  rw [mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have h0 := congrFun hc (i0 k)
  have h1 := congrFun hc (i1 k)
  simp [vec, ev, Pi.single_apply, (i01 k), (i01 k).symm, (i12 k), (i02 k).symm] at h0 h1
  rw [h0] at h1
  simpa using h1.symm

/-- The points of the base line other than `E 1` are the points `P t`. -/
theorem onBase_std {p : ℙ K (Fin (k + 3) → K)} :
    (OnLine (stdE K k (i0 k)) (stdE K k (i1 k)) p ∧ p ≠ stdE K k (i1 k)) ↔ ∃ t, p = stdP K k t := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : OnLine (mk K (ev K k (i0 k)) (ev_ne_zero K k _)) (mk K (ev K k (i1 k))
        (ev_ne_zero K k _)) (mk K p.rep p.rep_ne_zero) := by rw [mk_rep]; exact h1
    obtain ⟨s, t, hst⟩ := (onLine_mk_iff _ _ _).1 h1'
    have hs : s ≠ 0 := by
      rintro rfl
      apply h2
      rw [zero_smul, zero_add] at hst
      rw [← mk_rep p, stdE]
      have ht : t ≠ 0 := by rintro rfl; rw [zero_smul] at hst; exact p.rep_ne_zero hst.symm
      exact mk_eq_mk_of_smul _ _ t hst.symm
    refine ⟨t / s, ?_⟩
    rw [← mk_rep p]
    unfold stdP pt
    refine mk_eq_mk_of_smul _ _ s ?_
    rw [← hst]
    ext i
    simp only [vec, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [stdE0, stdE1]
      exact pt_onLine 1 t (by ring) (by ring) (by ring)
    · rw [stdE1]
      unfold stdP
      exact pt_ne t (-1) 0 (by ring) (by simp)

end Model


section Normal

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem tr_self_of_mem {X : Type*} {π : Perm X} {H : Subgroup (Perm X)} (hπ : π ∈ H) :
    tr π H = H := by
  ext x
  rw [mem_tr]
  have : π.symm.permCongr x = π⁻¹ * x * π := by ext y; simp [Perm.mul_apply]
  rw [this]
  constructor
  · intro h
    have := H.mul_mem (H.mul_mem hπ h) (H.inv_mem hπ)
    simpa [mul_assoc] using this
  · intro h
    exact H.mul_mem (H.mul_mem (H.inv_mem hπ) h) hπ

theorem tr_projPerm_PSL_le (g : V ≃ₗ[K] V) : tr (projPerm g) (PSL K V) ≤ PSL K V := by
  intro π hπ
  obtain ⟨π', ⟨h, ⟨L, hL, rfl⟩, hπ'⟩, rfl⟩ := hπ
  refine ⟨linearToPerm K V (g.symm.trans (L.trans g)), ⟨g.symm.trans (L.trans g), ?_, rfl⟩,
    fun v hv => ?_⟩
  · have hL' : LinearEquiv.det L = 1 := hL
    show LinearEquiv.det (g.symm.trans (L.trans g)) = 1
    have e : g.symm.trans (L.trans g) = g * L * g⁻¹ := rfl
    rw [e, map_mul, map_mul, hL', mul_one, map_inv, mul_inv_cancel]
  · have hv1 : g.symm v ≠ 0 := by simpa using hv
    obtain ⟨hv2, e2⟩ := hπ' (g.symm v) hv1
    refine ⟨(g.map_ne_zero_iff.2 hv2 :), ?_⟩
    · change projPerm g (π' ((projPerm g).symm (mk K v hv))) = _
      have : (projPerm g).symm (mk K v hv) = mk K (g.symm v) hv1 :=
        map_mk (g.symm : V →ₗ[K] V) g.symm.injective v hv
      rw [this, e2, projPerm_mk]
      rfl

theorem projPerm_symm (g : V ≃ₗ[K] V) : (projPerm g).symm = projPerm g.symm := by
  ext p
  induction p using Projectivization.ind with
  | h v hv => rfl

theorem tr_projPerm_PSL (g : V ≃ₗ[K] V) : tr (projPerm g) (PSL K V) = PSL K V := by
  apply le_antisymm (tr_projPerm_PSL_le g)
  rw [le_tr_iff, projPerm_symm]
  exact tr_projPerm_PSL_le g.symm

theorem tr_projPerm_PGammaL (g : V ≃ₗ[K] V) : tr (projPerm g) (PGammaL K V) = PGammaL K V :=
  tr_self_of_mem (PGL_le_PGammaL (projPerm_mem_PGL g))

end Normal

section Main

variable {K : Type} [Field K] [Finite K] {k : ℕ} {L : Ω → Ω → Ω → Prop}

theorem onBase_iff {ψ' : Ω ≃ ℙ K (Fin (k + 3) → K)} (hψ' : IsLineIso L OnLine ψ')
    {e : Fin (k + 3) → Ω} (hE : ∀ i, ψ' (e i) = stdE K k i) (z : Ω) :
    OnBase L e z ↔ ∃ t, z = ψ'.symm (stdP K k t) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (hψ'.onJ _ _ _).1 h1
    rw [hE, hE, onJ_proj_iff] at h1'
    have h2' : ψ' z ≠ stdE K k (i1 k) := by rw [← hE]; exact ψ'.injective.ne h2
    obtain ⟨t, ht⟩ := onBase_std.1 ⟨h1', h2'⟩
    exact ⟨t, by rw [← ht, Equiv.symm_apply_apply]⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨h1, h2⟩ := onBase_std.2 ⟨t, rfl⟩
    refine ⟨(hψ'.onJ _ _ _).2 ?_, fun h => h2 ?_⟩
    · rw [hE, hE, Equiv.apply_symm_apply, onJ_proj_iff]
      exact h1
    · rw [← hE, ← h, Equiv.apply_symm_apply]

/-- **The computed coordinatization.** For every frame, choice of third points and table
isomorphism, `coordMap = pmap ρ ∘ g⁻¹ ψ`. -/
theorem coordMap_eq (ψ : Ω ≃ ℙ K (Fin (k + 3) → K)) (hψ : IsLineIso L OnLine ψ)
    {e u : Fin (k + 3) → Ω} (hfr : IsFrame L e u) {yf : Ω → Ω} (hyf : ThirdPts L e yf)
    {F₀ : Type} [Field F₀] {σ : Ω → F₀} (hσ : IsTableIso L e u σ) :
    ∃ ρ : K ≃+* F₀, ∃ g : (Fin (k + 3) → K) ≃ₗ[K] (Fin (k + 3) → K),
      ∀ x, coordMap L e u yf σ x = pmap ρ (k + 3) ((ψ.trans (projPerm g).symm) x) := by
  obtain ⟨ψ', hψ', ⟨g, hg⟩, hE, -, hadd, hmul, hcoord⟩ := coord_complete ψ hψ hfr hyf
  set τ : K → Ω := fun t => ψ'.symm (stdP K k t) with hτ
  have hτB : ∀ t, OnBase L e (τ t) := fun t => (onBase_iff hψ' hE _).2 ⟨t, rfl⟩
  have hτinj : Function.Injective τ := fun s t h => stdP_injective (ψ'.symm.injective h)
  have hρbij : Function.Bijective (σ ∘ τ) := by
    constructor
    · intro s t h
      exact hτinj (hσ.bij.injOn (hτB s) (hτB t) h)
    · intro c
      obtain ⟨z, hz, hzc⟩ := hσ.bij.surjOn (Set.mem_univ c)
      obtain ⟨t, rfl⟩ := (onBase_iff hψ' hE z).1 hz
      exact ⟨t, hzc⟩
  let ρ : K ≃+* F₀ :=
    { Equiv.ofBijective _ hρbij with
      map_mul' := fun s t => by
        show σ (ψ'.symm (stdP K k (s * t))) = σ (ψ'.symm (stdP K k s)) * σ (ψ'.symm (stdP K k t))
        rw [← hmul, hσ.mul _ _ (hτB s) (hτB t)]
      map_add' := fun s t => by
        show σ (ψ'.symm (stdP K k (s + t))) = σ (ψ'.symm (stdP K k s)) + σ (ψ'.symm (stdP K k t))
        rw [← hadd, hσ.add _ _ (hτB s) (hτB t)] }
  refine ⟨ρ, g, fun x => ?_⟩
  rw [← hg]
  obtain ⟨c, hc, hcx, hci⟩ := hcoord x
  have hvec : (fun i => σ (coordWith L e u yf x i)) = vmap ρ (k + 3) c :=
    funext fun i => by rw [hci]; rfl
  unfold coordMap
  rw [dif_pos (by rw [hvec]; exact vmap_ne_zero ρ _ hc), ← hcx, pmap_mk]
  congr 1

/-- **Proposition 4.8, case (P).** For every choice the algorithm can make, the computed
coordinatization is a bijection `ι`, and `ι⁻¹ PSL_d(F₀) ι = ψ⁻¹ PSL_d(K) ψ`,
`ι⁻¹ PΓL_d(F₀) ι = ψ⁻¹ PΓL_d(K) ψ`. -/
theorem recognizeP (hPSL : PSLTransNoncollinear) {G : Subgroup (Perm Ω)}
    (ψ : Ω ≃ ℙ K (Fin (k + 3) → K)) (hS : PSL K _ ≤ tr ψ G) (hA : tr ψ G ≤ PGammaL K _)
    {e u : Fin (k + 3) → Ω} (hfr : IsFrame (lineRel G) e u) {yf : Ω → Ω}
    (hyf : ThirdPts (lineRel G) e yf) {F₀ : Type} [Field F₀] {σ : Ω → F₀}
    (hσ : IsTableIso (lineRel G) e u σ) :
    ∃ hb : Function.Bijective (coordMap (lineRel G) e u yf σ),
      tr (Equiv.ofBijective _ hb).symm (PSL F₀ (Fin (k + 3) → F₀)) = tr ψ.symm (PSL K _) ∧
      tr (Equiv.ofBijective _ hb).symm (PGammaL F₀ (Fin (k + 3) → F₀)) =
        tr ψ.symm (PGammaL K _) := by
  have hψ := isLineIso_P hPSL (by omega) ψ hS hA
  obtain ⟨ρ, g, h⟩ := coordMap_eq ψ hψ hfr hyf hσ
  have hfun : coordMap (lineRel G) e u yf σ = ((ψ.trans (projPerm g).symm).trans (pmap ρ (k + 3))) :=
    funext h
  have hb : Function.Bijective (coordMap (lineRel G) e u yf σ) := by
    rw [hfun]; exact Equiv.bijective _
  have hι : Equiv.ofBijective _ hb = (ψ.trans (projPerm g).symm).trans (pmap ρ (k + 3)) :=
    Equiv.ext h
  have hs : (Equiv.ofBijective _ hb).symm = (pmap ρ (k + 3)).symm.trans ((projPerm g).trans ψ.symm) := by
    rw [hι]; exact Equiv.ext fun x => rfl
  refine ⟨hb, ?_, ?_⟩
  · rw [hs, ← tr_trans, ← tr_trans, ← (tr_eq_iff).1 (tr_pmap_PSL ρ (k + 3)), tr_projPerm_PSL]
  · rw [hs, ← tr_trans, ← tr_trans, ← (tr_eq_iff).1 (tr_pmap_PGammaL ρ (k + 3)),
      tr_projPerm_PGammaL]

/-- In particular `S ≤ G ≤ A` for the computed `S = ι⁻¹ PSL ι` and `A = ι⁻¹ PΓL ι`. -/
theorem recognizeP_le (hPSL : PSLTransNoncollinear) {G : Subgroup (Perm Ω)}
    (ψ : Ω ≃ ℙ K (Fin (k + 3) → K)) (hS : PSL K _ ≤ tr ψ G) (hA : tr ψ G ≤ PGammaL K _)
    {e u : Fin (k + 3) → Ω} (hfr : IsFrame (lineRel G) e u) {yf : Ω → Ω}
    (hyf : ThirdPts (lineRel G) e yf) {F₀ : Type} [Field F₀] {σ : Ω → F₀}
    (hσ : IsTableIso (lineRel G) e u σ) :
    ∃ hb : Function.Bijective (coordMap (lineRel G) e u yf σ),
      tr (Equiv.ofBijective _ hb).symm (PSL F₀ (Fin (k + 3) → F₀)) ≤ G ∧
      G ≤ tr (Equiv.ofBijective _ hb).symm (PGammaL F₀ (Fin (k + 3) → F₀)) := by
  obtain ⟨hb, h1, h2⟩ := recognizeP hPSL ψ hS hA hfr hyf hσ
  refine ⟨hb, ?_, ?_⟩
  · rw [h1, tr_le_iff, Equiv.symm_symm]; exact hS
  · rw [h2, le_tr_iff, Equiv.symm_symm]; exact hA

end Main

section Algorithm

variable {K : Type} [Field K] [Finite K] {k : ℕ} {L : Ω → Ω → Ω → Prop}

/-- Table isomorphisms with any field isomorphic to `K` exist. -/
theorem exists_tableIso (ψ : Ω ≃ ℙ K (Fin (k + 3) → K)) (hψ : IsLineIso L OnLine ψ)
    {e u : Fin (k + 3) → Ω} (hfr : IsFrame L e u) {F₀ : Type} [Field F₀] (ρ₀ : K ≃+* F₀) :
    ∃ σ : Ω → F₀, IsTableIso L e u σ := by
  classical
  obtain ⟨yf, hyf⟩ := exists_thirdPts' ψ hψ hfr
  obtain ⟨ψ', hψ', -, hE, -, hadd, hmul, -⟩ := coord_complete ψ hψ hfr hyf
  set τ : K → Ω := fun t => ψ'.symm (stdP K k t) with hτ
  have hτinj : Function.Injective τ := fun s t h => stdP_injective (ψ'.symm.injective h)
  let σ : Ω → F₀ := fun z => if h : ∃ t, z = τ t then ρ₀ h.choose else 0
  have hστ : ∀ t, σ (τ t) = ρ₀ t := by
    intro t
    have h : ∃ t', τ t = τ t' := ⟨t, rfl⟩
    simp only [σ, dif_pos h]
    rw [hτinj h.choose_spec.symm]
  refine ⟨σ, ⟨fun z hz => Set.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
  · rintro z₁ hz₁ z₂ hz₂ h
    obtain ⟨t₁, rfl⟩ := (onBase_iff hψ' hE z₁).1 hz₁
    obtain ⟨t₂, rfl⟩ := (onBase_iff hψ' hE z₂).1 hz₂
    change σ (τ t₁) = σ (τ t₂) at h
    rw [hστ, hστ] at h
    rw [ρ₀.injective h]
  · intro c _
    exact ⟨τ (ρ₀.symm c), (onBase_iff hψ' hE _).2 ⟨_, rfl⟩, by rw [hστ]; simp⟩
  · intro a b ha hb
    obtain ⟨s, rfl⟩ := (onBase_iff hψ' hE a).1 ha
    obtain ⟨t, rfl⟩ := (onBase_iff hψ' hE b).1 hb
    change σ (vsAdd L e u (τ s) (τ t)) = σ (τ s) + σ (τ t)
    rw [hτ, hadd]
    change σ (τ (s + t)) = σ (τ s) + σ (τ t)
    rw [hστ, hστ, hστ, map_add]
  · intro a b ha hb
    obtain ⟨s, rfl⟩ := (onBase_iff hψ' hE a).1 ha
    obtain ⟨t, rfl⟩ := (onBase_iff hψ' hE b).1 hb
    change σ (vsMul L e u (τ s) (τ t)) = σ (τ s) * σ (τ t)
    rw [hτ, hmul]
    change σ (τ (s * t)) = σ (τ s) * σ (τ t)
    rw [hστ, hστ, hστ, map_mul]

open Classical in
/-- **The recognition of family (P)**, for dimension `k + 3` and reference field `F₀`: choose a frame,
third points and a table isomorphism of the base line with `F₀`; return `S = ι⁻¹ PSL ι` and
`A = ι⁻¹ PΓL ι` for the computed coordinatization `ι`. -/
noncomputable def recogP (G : Subgroup (Perm Ω)) (k : ℕ) (F₀ : Type) [Field F₀] :
    Option (Subgroup (Perm Ω) × Subgroup (Perm Ω)) :=
  if h1 : ∃ e u : Fin (k + 3) → Ω, IsFrame (lineRel G) e u then
    if h2 : ∃ yf, ThirdPts (lineRel G) h1.choose yf then
      if h3 : ∃ σ : Ω → F₀, IsTableIso (lineRel G) h1.choose h1.choose_spec.choose σ then
        if hb : Function.Bijective
            (coordMap (lineRel G) h1.choose h1.choose_spec.choose h2.choose h3.choose) then
          some (tr (Equiv.ofBijective _ hb).symm (PSL F₀ (Fin (k + 3) → F₀)),
            tr (Equiv.ofBijective _ hb).symm (PGammaL F₀ (Fin (k + 3) → F₀)))
        else none
      else none
    else none
  else none

/-- **Proposition 4.8, case (P)**: in family (P) over `K ≅ F₀`, the recognition succeeds and
returns `S = ψ⁻¹ PSL_d(K) ψ ≤ G` and `A = ψ⁻¹ PΓL_d(K) ψ ≥ G`. -/
theorem recogP_correct (hPSL : PSLTransNoncollinear) {G : Subgroup (Perm Ω)}
    (ψ : Ω ≃ ℙ K (Fin (k + 3) → K)) (hS : PSL K _ ≤ tr ψ G) (hA : tr ψ G ≤ PGammaL K _)
    {F₀ : Type} [Field F₀] (ρ₀ : K ≃+* F₀) :
    recogP G k F₀ = some (tr ψ.symm (PSL K (Fin (k + 3) → K)),
      tr ψ.symm (PGammaL K (Fin (k + 3) → K))) := by
  have hψ := isLineIso_P hPSL (by omega) ψ hS hA
  have h1 : ∃ e u : Fin (k + 3) → Ω, IsFrame (lineRel G) e u := exists_frame ψ hψ
  have hfr := h1.choose_spec.choose_spec
  have h2 : ∃ yf, ThirdPts (lineRel G) h1.choose yf := exists_thirdPts' ψ hψ hfr
  have h3 : ∃ σ : Ω → F₀, IsTableIso (lineRel G) h1.choose h1.choose_spec.choose σ :=
    exists_tableIso ψ hψ hfr ρ₀
  obtain ⟨hb, e1, e2⟩ := recognizeP hPSL ψ hS hA hfr h2.choose_spec h3.choose_spec
  unfold recogP
  rw [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos hb, e1, e2]

end Algorithm
end GaloisGroups.E2E.Geometry
