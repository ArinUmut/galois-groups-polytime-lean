import GaloisGroups.E2E.Geometry.RecognizeY
import GaloisGroups.E2E.Geometry.QAut

/-!
# Proposition 4.8, family (Y) with `q = 2` (`C_* = ∅`)

Over a field `F` with two elements, `V = F^m` and `G = ι⁻¹ (V ⋊ Sp(B)) ι`.

* **Completions** (`isComplG_iff`): for distinct `x, y, z`, the stabilizer `G_{(x,y,z)}` fixes
  `x + y + z` and no other point `w ∉ {x, y, z}`. Affine maps fix `x + y + z`; for any other `w`,
  `p = w - x` lies outside `⟨y - x, z - x⟩`, and the symplectic transvection
  `v ↦ v + B(c, v) c` with `B(c, y - x) = B(c, z - x) = 0 ≠ B(c, p)` (`exists_transvection`),
  conjugated to `x`, fixes `x, y, z` and moves `w`. So the completion `4`-sets `CompSets G` are the
  affine planes, the `4`-subsets of `V` with sum `0` (`compSets_iff`).
* **Collineations of the planes are affine** (`mem_AGL_of_planes`).
* **The recognition** `recogY2 G m`: a bijection `ι' : Ω ≃ 𝔽₂^m` carrying `CompSets G` to the planes,
  and a nondegenerate alternating `B'` with `G`-invariant zero set; output `ι'⁻¹ (V ⋊ Sp(B')) ι'`.
  `recogY2_correct`: in family (Y) with `q = 2` the output is `G` itself. Since `ι'` and the true
  coordinates differ by an affine map, `ι' G ι'⁻¹ = V ⋊ Sp(B'')`, and `B' = B''` by `prop_of_inv`.
  Over `𝔽₂`, `ΓSp = Sp` (`GammaSp_eq_Sp_two`), so `A = S = G`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

section Field

variable {F : Type} [Field F] [Finite F] {m : ℕ}

theorem add_self_two (hF : Nat.card F = 2) (v : Fin m → F) : v + v = 0 := by
  have h := one_add_one_of_card_two hF
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  calc v i + v i = (1 + 1) * v i := by ring
    _ = 0 := by rw [h, zero_mul]

theorem neg_two (hF : Nat.card F = 2) (v : Fin m → F) : -v = v :=
  neg_eq_of_add_eq_zero_left (add_self_two hF v)

theorem sub_two (hF : Nat.card F = 2) (v w : Fin m → F) : v - w = v + w := by
  rw [sub_eq_add_neg, neg_two hF]

theorem eq_of_add_two (hF : Nat.card F = 2) {v w : Fin m → F} (h : v + w = 0) : v = w := by
  rw [← sub_eq_zero, sub_two hF]; exact h

/-- Over `𝔽₂`, `ΓSp(B) = Sp(B)`. -/
theorem GammaSp_eq_Sp_two (hF : Nat.card F = 2) (B : LinearMap.BilinForm F (Fin m → F)) :
    GammaSp F (Fin m → F) B = Sp F (Fin m → F) B := by
  apply le_antisymm _ (Sp_le_GammaSp F B)
  rintro g ⟨σ, c, hc, ha, hs, hb⟩
  have hσ : ∀ a, σ a = a := fun a => by
    rcases eq_zero_or_one_of_card_two hF a with rfl | rfl
    · exact map_zero σ
    · exact map_one σ
  have hc1 : c = 1 := (eq_zero_or_one_of_card_two hF c).resolve_left hc
  let L : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
    { toFun := g, invFun := g.symm, map_add' := ha, map_smul' := fun a x => by rw [hs, hσ]; rfl,
      left_inv := g.left_inv, right_inv := g.right_inv }
  exact ⟨L, fun x y => by
    change B (g x) (g y) = B x y
    rw [hb, hσ, hc1, one_mul], rfl⟩

theorem AGammaSp_eq_ASp_two (hF : Nat.card F = 2) (B : LinearMap.BilinForm F (Fin m → F)) :
    AGammaSp F B = ASp F B := by
  unfold AGammaSp ASp
  exact affineImage_congr (GammaSp_eq_Sp_two hF B) _ _

/-- The planes: `4`-subsets with sum `0`. -/
def Planes (F : Type) [Field F] (m : ℕ) : Set (Finset (Fin m → F)) :=
  {s | s.card = 4 ∧ ∑ v ∈ s, v = 0}

theorem card_eq_four {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 4) :
    ∃ a b c e, a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧ s = {a, b, c, e} := by
  obtain ⟨a, t, hat, rfl, ht⟩ := Finset.card_eq_succ.1 hs
  obtain ⟨b, c, e, hbc, hbe, hce, rfl⟩ := Finset.card_eq_three.1 ht
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat
  exact ⟨a, b, c, e, hat.1, hat.2.1, hat.2.2, hbc, hbe, hce, rfl⟩

theorem sum_four_id {α : Type*} [DecidableEq α] [AddCommMonoid α] {a b e f : α}
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f) :
    ({a, b, e, f} : Finset α).card = 4 ∧ ∑ x ∈ ({a, b, e, f} : Finset α), x = a + b + e + f := by
  have := sum_four (fun x : α => x) hab hae haf hbe hbf hef
  simpa using this

/-- The transvection `v ↦ v + B(c, v) c` is symplectic. -/
noncomputable def transv (B : LinearMap.BilinForm F (Fin m → F)) (hB : B.IsAlt) (c : Fin m → F) :
    (Fin m → F) ≃ₗ[F] (Fin m → F) where
  toFun v := v + B c v • c
  invFun v := v - B c v • c
  map_add' v w := by simp only [map_add, add_smul]; abel
  map_smul' a v := by simp only [map_smul, smul_eq_mul, smul_add, mul_smul, RingHom.id_apply]
  left_inv v := by simp [hB c]
  right_inv v := by simp [hB c]

theorem transv_apply (B : LinearMap.BilinForm F (Fin m → F)) (hB : B.IsAlt) (c v : Fin m → F) :
    transv B hB c v = v + B c v • c := rfl

theorem transv_mem (B : LinearMap.BilinForm F (Fin m → F)) (hB : B.IsAlt) (c : Fin m → F) :
    linearToPerm F _ (transv B hB c) ∈ Sp F (Fin m → F) B := by
  refine ⟨transv B hB c, fun x y => ?_, rfl⟩
  have hxc : B x c = - B c x := (LinearMap.BilinForm.IsAlt.neg_eq hB c x).symm
  simp only [transv_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hB c, hxc]
  ring

/-- A functional vanishing on `y - x`, `z - x` and not on `w - x`, as `B(c, ·)`. -/
theorem exists_transvection (hF : Nat.card F = 2) {B : LinearMap.BilinForm F (Fin m → F)}
    (hBn : B.Nondegenerate) {u v p : Fin m → F} (hp0 : p ≠ 0) (hpu : p ≠ u) (hpv : p ≠ v)
    (hpuv : p ≠ u + v) : ∃ c, B c u = 0 ∧ B c v = 0 ∧ B c p ≠ 0 := by
  have hp : p ∉ Submodule.span F {u, v} := by
    intro h
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 h
    rcases eq_zero_or_one_of_card_two hF s with rfl | rfl <;>
      rcases eq_zero_or_one_of_card_two hF t with rfl | rfl <;> simp at hst
    · exact hp0 hst.symm
    · exact hpv hst.symm
    · exact hpu hst.symm
    · exact hpuv hst.symm
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp inferInstance
  refine ⟨(B.toDual hBn).symm f, ?_, ?_, ?_⟩
  · have : f u = 0 := by
      have h := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span (by simp : u ∈ ({u, v} : Set _)))
      rw [hmap] at h; simpa using h
    rw [← LinearMap.BilinForm.toDual_def hBn, LinearEquiv.apply_symm_apply]; exact this
  · have : f v = 0 := by
      have h := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span (by simp : v ∈ ({u, v} : Set _)))
      rw [hmap] at h; simpa using h
    rw [← LinearMap.BilinForm.toDual_def hBn, LinearEquiv.apply_symm_apply]; exact this
  · rw [← LinearMap.BilinForm.toDual_def hBn, LinearEquiv.apply_symm_apply]; exact hf

/-- Affine maps fix `x + y + z` when they fix `x, y, z` (characteristic `2`). -/
theorem fix_sum_of_affine (hF : Nat.card F = 2) {B : LinearMap.BilinForm F (Fin m → F)}
    {π : Perm (Fin m → F)} (hπ : π ∈ ASp F B) {x y z : Fin m → F} (hx : π x = x) (hy : π y = y)
    (hz : π z = z) : π (x + y + z) = x + y + z := by
  obtain ⟨g, hg, b, hb⟩ := hπ
  have hadd := Sp_add F B hg
  rw [hb] at hx hy hz ⊢
  rw [hadd, hadd]
  calc g x + g y + g z + b = g x + g y + g z + b + (b + b) := by rw [add_self_two hF, add_zero]
    _ = (g x + b) + (g y + b) + (g z + b) := by abel
    _ = x + y + z := by rw [hx, hy, hz]

/-- A point other than `x + y + z` is moved by an element of `V ⋊ Sp(B)` fixing `x, y, z`. -/
theorem exists_move (hF : Nat.card F = 2) {B : LinearMap.BilinForm F (Fin m → F)} (hBa : B.IsAlt)
    (hBn : B.Nondegenerate) {x y z w : Fin m → F} (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hw : w ≠ x + y + z) : ∃ π ∈ ASp F B, π x = x ∧ π y = y ∧ π z = z ∧ π w ≠ w := by
  have hs : ∀ a b : Fin m → F, a - b = a + b := sub_two hF
  obtain ⟨c, hcu, hcv, hcp⟩ := exists_transvection hF hBn (u := y - x) (v := z - x) (p := w - x)
    (by rw [sub_ne_zero]; exact hwx) (by rwa [Ne, sub_left_inj])
    (by rwa [Ne, sub_left_inj])
    (fun h => hw (by
      rw [sub_eq_iff_eq_add] at h
      rw [h, hs, hs, show y + x + (z + x) + x = x + y + z + (x + x) by abel, add_self_two hF,
        add_zero]))
  set τ := linearToPerm F _ (transv B hBa c)
  have hτ : ∀ v, τ v = v + B c v • c := fun _ => rfl
  let π : Perm (Fin m → F) := Equiv.addRight (x - τ x) * τ
  have hπv : ∀ v, π v = τ v + (x - τ x) := fun _ => rfl
  have hπ : π ∈ ASp F B := ⟨τ, transv_mem B hBa c, x - τ x, hπv⟩
  have hfix : ∀ v, B c (v - x) = 0 → π v = v := fun v hv => by
    have : B c v = B c x := by rw [map_sub] at hv; exact sub_eq_zero.1 hv
    rw [hπv, hτ, hτ, this]; abel
  refine ⟨π, hπ, hfix x (by simp), hfix y hcu, hfix z hcv, ?_⟩
  intro h
  have h2 : (B c w - B c x) • c = π w - w := by rw [hπv, hτ, hτ, sub_smul]; abel
  rw [h, sub_self] at h2
  have hc : c ≠ 0 := fun h0 => hcp (by rw [h0]; simp)
  rcases smul_eq_zero.1 h2 with h3 | h3
  · apply hcp; rw [map_sub, h3]
  · exact hc h3

/-- **Collineations of the planes are affine.** -/
theorem mem_AGL_of_planes (hF : Nat.card F = 2) {h : Perm (Fin m → F)}
    (hP : ∀ s ∈ Planes F m, s.map h.toEmbedding ∈ Planes F m) : h ∈ AGL F (Fin m → F) := by
  classical
  have hsum : ∀ v w : Fin m → F, v ≠ 0 → w ≠ 0 → v ≠ w → h (v + w) = h 0 + h v + h w := by
    intro v w hv hw hvw
    have hvw' : v + w ≠ 0 := fun h0 => hvw (eq_of_add_two hF h0)
    have h1 : v + w ≠ v := fun e => hw (by
      have := congrArg (· + v) e; simpa [add_comm v w, add_assoc, add_self_two hF] using this)
    have h2 : v + w ≠ w := fun e => hv (by
      have := congrArg (· + w) e; simpa [add_assoc, add_self_two hF] using this)
    obtain ⟨hc, hs⟩ := sum_four_id (Ne.symm hv) (Ne.symm hw) (Ne.symm hvw') hvw (Ne.symm h1)
      (Ne.symm h2)
    have hmem : ({0, v, w, v + w} : Finset (Fin m → F)) ∈ Planes F m := by
      refine ⟨hc, ?_⟩
      rw [hs, zero_add]
      rw [show v + w + (v + w) = 0 from add_self_two hF _]
    have := hP _ hmem
    have hne : ∀ {a b : Fin m → F}, a ≠ b → h a ≠ h b := fun hab => h.injective.ne hab
    obtain ⟨-, hs'⟩ := sum_four_id (hne (Ne.symm hv)) (hne (Ne.symm hw)) (hne (Ne.symm hvw'))
      (hne hvw) (hne (Ne.symm h1)) (hne (Ne.symm h2))
    have h3 := this.2
    simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] at h3
    rw [hs'] at h3
    exact (eq_of_add_two hF h3).symm
  -- `L(v) = h(v) - h(0) = h(v) + h(0)` is additive
  have hL : ∀ v w : Fin m → F, h (v + w) + h 0 = (h v + h 0) + (h w + h 0) := by
    intro v w
    by_cases hv : v = 0
    · subst hv; rw [zero_add, add_self_two hF, zero_add]
    by_cases hw : w = 0
    · subst hw; rw [add_zero, add_self_two hF, add_zero]
    by_cases hvw : v = w
    · subst hvw; rw [add_self_two hF, add_self_two hF, add_self_two hF]
    rw [hsum v w hv hw hvw]; abel
  let g : Perm (Fin m → F) := Equiv.addRight (-h 0) * h
  have hg : ∀ v, g v = h v + h 0 := fun v => by
    change h v + -h 0 = h v + h 0; rw [neg_two hF]
  let M : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
    { toFun := g, invFun := g.symm,
      map_add' := fun v w => by rw [hg, hg, hg, hL],
      map_smul' := fun a v => by
        rcases eq_zero_or_one_of_card_two hF a with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          rw [hg, add_self_two hF]
        · simp
      left_inv := g.left_inv, right_inv := g.right_inv }
  refine ⟨g, ⟨M, rfl⟩, h 0, fun v => ?_⟩
  change h v = g v + h 0
  rw [hg, add_assoc, add_self_two hF, add_zero]

end Field

section Group

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- `w` is fixed by the pointwise stabilizer of `x, y, z`. -/
def IsComplG (G : Subgroup (Perm Ω)) (x y z w : Ω) : Prop :=
  ∀ g ∈ G, g x = x → g y = y → g z = z → g w = w

/-- The completion `4`-sets `{x, y, z, w}`: `w` is fixed by `G_{(x,y,z)}`. -/
def CompSets (G : Subgroup (Perm Ω)) : Set (Finset Ω) :=
  {s | ∃ x y z w, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ s = {x, y, z, w} ∧
    IsComplG G x y z w}

variable {F : Type} [Field F] [Finite F] {m : ℕ}

theorem isComplG_iff (hF : Nat.card F = 2) {G : Subgroup (Perm Ω)}
    {B : LinearMap.BilinForm F (Fin m → F)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Ω ≃ (Fin m → F)) (hG : tr ι G = ASp F B) {x y z w : Ω} (hwx : w ≠ x) (hwy : w ≠ y)
    (hwz : w ≠ z) : IsComplG G x y z w ↔ ι w = ι x + ι y + ι z := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨π, hπ, hx, hy, hz, hw⟩ := exists_move hF hBa hBn (ι.injective.ne hwx)
      (ι.injective.ne hwy) (ι.injective.ne hwz) hne
    rw [← hG] at hπ
    obtain ⟨g, hg, hgπ⟩ := exists_of_mem_tr hπ
    apply hw
    rw [hgπ, h g hg (ι.injective (by rw [← hgπ, hx])) (ι.injective (by rw [← hgπ, hy]))
      (ι.injective (by rw [← hgπ, hz]))]
  · intro h g hg hx hy hz
    have hπ : ι.permCongr g ∈ ASp F B := hG ▸ permCongr_mem_tr hg
    have hfix := fix_sum_of_affine hF hπ (x := ι x) (y := ι y) (z := ι z) (by simp [hx])
      (by simp [hy]) (by simp [hz])
    rw [← h] at hfix
    simpa using hfix

/-- In family (Y) with `q = 2`, the completion `4`-sets are the planes. -/
theorem compSets_iff (hF : Nat.card F = 2) {G : Subgroup (Perm Ω)}
    {B : LinearMap.BilinForm F (Fin m → F)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Ω ≃ (Fin m → F)) (hG : tr ι G = ASp F B) (s : Finset Ω) :
    s ∈ CompSets G ↔ s.map ι.toEmbedding ∈ Planes F m := by
  classical
  have hne : ∀ {a b : Ω}, a ≠ b → ι a ≠ ι b := fun h => ι.injective.ne h
  constructor
  · rintro ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl, hc⟩
    have hw := (isComplG_iff hF hBa hBn ι hG (Ne.symm hxw) (Ne.symm hyw) (Ne.symm hzw)).1 hc
    obtain ⟨hcard, hs⟩ := sum_four_id (hne hxy) (hne hxz) (hne hxw) (hne hyz) (hne hyw) (hne hzw)
    simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
    refine ⟨hcard, ?_⟩
    rw [hs, hw, add_self_two hF]
  · rintro ⟨hcard, hs⟩
    rw [Finset.card_map] at hcard
    obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ := card_eq_four hcard
    refine ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl, ?_⟩
    rw [isComplG_iff hF hBa hBn ι hG (Ne.symm hxw) (Ne.symm hyw) (Ne.symm hzw)]
    obtain ⟨-, hs'⟩ := sum_four_id (hne hxy) (hne hxz) (hne hxw) (hne hyz) (hne hyw) (hne hzw)
    simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] at hs
    rw [hs'] at hs
    exact (eq_of_add_two hF hs).symm

open Classical in
/-- **The recognition for (Y) with `q = 2`.** -/
noncomputable def recogY2 (G : Subgroup (Perm Ω)) (m : ℕ) :
    Option (Subgroup (Perm Ω) × Subgroup (Perm Ω)) :=
  if h1 : ∃ ι' : Ω ≃ (Fin m → ZMod 2), ∀ s, s ∈ CompSets G ↔ s.map ι'.toEmbedding ∈ Planes (ZMod 2) m
  then
    if h2 : ∃ B' : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2), B'.IsAlt ∧ B'.Nondegenerate ∧
        OrthInvG G h1.choose B' then
      some (tr h1.choose.symm (ASp (ZMod 2) h2.choose), tr h1.choose.symm (ASp (ZMod 2) h2.choose))
    else none
  else none

theorem card_zmod2 : Nat.card (ZMod 2) = 2 := by simp

/-- **Proposition 4.8, family (Y) with `q = 2`**: the recognition returns `(G, G)`. -/
theorem recogY2_correct (hSp : SpTransPairs) (hF : Nat.card F = 2) {G : Subgroup (Perm Ω)}
    {B : LinearMap.BilinForm F (Fin m → F)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Ω ≃ (Fin m → F)) (hS : ASp F B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp F B) :
    recogY2 G m = some (G, G) := by
  classical
  have hG : tr ι G = ASp F B := le_antisymm (hA.trans (AGammaSp_eq_ASp_two hF B).le) hS
  -- coordinates over `ZMod 2`
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = Fintype.card (ZMod 2) := by
    rw [← Nat.card_eq_fintype_card, hF]; simp
  let ρ : F ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq hcard
  set ι₀ := ι.trans (vmap ρ m) with hι₀
  set B₀ := formMap ρ B
  have hB₀a : B₀.IsAlt := formMap_isAlt ρ hBa
  have hB₀n : B₀.Nondegenerate := formMap_nondegenerate ρ hBn
  have hG₀ : tr ι₀ G = ASp (ZMod 2) B₀ := by rw [hι₀, ← tr_trans, hG, tr_vmap_ASp]
  have h1 : ∃ ι' : Ω ≃ (Fin m → ZMod 2),
      ∀ s, s ∈ CompSets G ↔ s.map ι'.toEmbedding ∈ Planes (ZMod 2) m :=
    ⟨ι₀, compSets_iff card_zmod2 hB₀a hB₀n ι₀ hG₀⟩
  set ι' := h1.choose
  have hι' := h1.choose_spec
  -- `ι' ∘ ι₀⁻¹` maps planes to planes, so it is affine
  set hh := ι₀.symm.trans ι'
  have hplanes : ∀ s ∈ Planes (ZMod 2) m, s.map hh.toEmbedding ∈ Planes (ZMod 2) m := by
    intro s hs
    have h0 := (compSets_iff card_zmod2 hB₀a hB₀n ι₀ hG₀ (s.map ι₀.symm.toEmbedding)).2
      (by rw [Finset.map_map]; simpa using hs)
    have := (hι' _).1 h0
    rw [Finset.map_map] at this
    exact this
  have hα : hh ∈ AGL (ZMod 2) (Fin m → ZMod 2) := mem_AGL_of_planes card_zmod2 hplanes
  obtain ⟨M, b, hMb⟩ := exists_lin_of_AGL hα
  have hι'eq : ι' = ι₀.trans (Equiv.addRight b * linearToPerm (ZMod 2) _ M) := by
    rw [← hMb]
    refine Equiv.ext fun x => ?_
    show ι' x = ι' (ι₀.symm (ι₀ x))
    rw [Equiv.symm_apply_apply]
  set B'' := formComp B₀ M
  have hASp : tr ι' G = ASp (ZMod 2) B'' := by
    rw [hι'eq, ← tr_trans, hG₀]
    unfold ASp
    rw [tr_affine_conj]
    exact affineImage_congr (tr_lin_Sp B₀ M) _ _
  have hB''a : B''.IsAlt := formComp_isAlt hB₀a M
  have hB''n : B''.Nondegenerate := formComp_nondegenerate hB₀n M
  have hA'' : tr ι' G ≤ AGammaSp (ZMod 2) B'' := by
    rw [hASp, AGammaSp_eq_ASp_two card_zmod2]
  have h2 : ∃ B' : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2), B'.IsAlt ∧ B'.Nondegenerate ∧
      OrthInvG G ι' B' := ⟨B'', hB''a, hB''n, orthInv_of_le ι' hA''⟩
  obtain ⟨hB'a, hB'n, hinv⟩ := h2.choose_spec
  obtain ⟨c, hc, hcB⟩ := prop_of_inv hSp hB'a hB'n hB''a hB''n (sp_inv_of_le ι' hASp.ge hinv)
  have hout : tr ι'.symm (ASp (ZMod 2) h2.choose) = G := by
    rw [hcB, ASp_smul _ hc, ← hASp, tr_symm_tr]
  unfold recogY2
  rw [dif_pos h1, dif_pos h2]
  exact congrArg some (Prod.ext hout hout)

end Group

end GaloisGroups.E2E.Geometry
