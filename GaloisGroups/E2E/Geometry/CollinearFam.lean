import GaloisGroups.E2E.Geometry.Collinear

/-!
# Lemma 4.6 for the families (P), (L), (Y)

* `onLine_iff_of_mem_PGammaL`, `affOnLine_iff_of_mem_AGammaL`: collineations preserve
  collinearity.
* `cstar_iff_P`: in (P), `C_*` is the set of collinear triples of `PG(d - 1, q)`.
* `cstar_iff_L`, `cstar_iff_Y`: in (L) and (Y), `C_*` is the set of collinear triples of
  `AG(m, q)`; `cstar_empty_Y2`: in (Y) with `q = 2`, `C_* = ∅`.

Counts: a projective line has `q + 1` points and `PG(d - 1, q)` at least `q² + q + 1`
(`card_proj_ge`); an affine line has `q` points (`card_affLine`); for `u ≠ 0` and a nondegenerate
form `B`, the set `{w : B(u, w) = c}` has `q^{m-1}` elements (`card_fiber_bilin`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv MulAction GaloisGroups GaloisGroups.E2E Finset Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### Collineations preserve collinearity -/

section Proj

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem onLine_swap {a b c : ℙ K V} (h : OnLine a b c) : OnLine b a c := by
  unfold OnLine at h ⊢
  rwa [sup_comm]

theorem onLine_swap23 {a b c : ℙ K V} (hab : a ≠ b) (hac : a ≠ c) (h : OnLine a b c) :
    OnLine a c b :=
  (onLine_unique hac hab (onLine_left a b) h b).2 (onLine_right a b)

theorem onLine_of_mem_PGammaL {π : Perm (ℙ K V)} (hπ : π ∈ PGammaL K V) {a b c : ℙ K V}
    (h : OnLine a b c) : OnLine (π a) (π b) (π c) := by
  obtain ⟨g, ⟨σ, hadd, hsmul⟩, hg⟩ := hπ
  obtain ⟨s, t, hst⟩ := onLine_iff.1 h
  obtain ⟨ha, ea⟩ := hg a.rep a.rep_ne_zero
  obtain ⟨hb, eb⟩ := hg b.rep b.rep_ne_zero
  obtain ⟨hc, ec⟩ := hg c.rep c.rep_ne_zero
  rw [mk_rep] at ea eb ec
  rw [ea, eb, ec, onLine_mk_iff]
  exact ⟨σ s, σ t, by rw [← hsmul, ← hsmul, ← hadd, hst]⟩

theorem onLine_iff_of_mem_PGammaL {π : Perm (ℙ K V)} (hπ : π ∈ PGammaL K V) {a b c : ℙ K V} :
    OnLine (π a) (π b) (π c) ↔ OnLine a b c := by
  refine ⟨fun h => ?_, onLine_of_mem_PGammaL hπ⟩
  have := onLine_of_mem_PGammaL ((PGammaL K V).inv_mem hπ) h
  simpa using this

end Proj

section Aff

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem affOnLine_swap {a b c : V} (h : AffOnLine (K := K) a b c) : AffOnLine (K := K) b a c := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨1 - t, by module⟩

theorem affOnLine_swap23 {a b c : V} (hac : a ≠ c) (h : AffOnLine (K := K) a b c) :
    AffOnLine (K := K) a c b := by
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ 0 := by rintro rfl; simp at hac
  exact ⟨t⁻¹, by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul,
    add_sub_cancel]⟩

theorem affOnLine_of_mem_AGammaL {π : Perm V} (hπ : π ∈ AGammaL K V) {a b c : V}
    (h : AffOnLine (K := K) a b c) : AffOnLine (K := K) (π a) (π b) (π c) := by
  obtain ⟨g, ⟨σ, hadd, hsmul⟩, b', hb'⟩ := hπ
  obtain ⟨t, rfl⟩ := h
  have hsub : g (b - a) = g b - g a := by
    have := hadd (b - a) a
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  refine ⟨σ t, ?_⟩
  rw [hb', hb', hb', hadd, hsmul, hsub]
  abel

theorem not_affOnLine_iff {a b c : V} (hab : a ≠ b) :
    ¬ AffOnLine (K := K) a b c ↔ LinearIndependent K ![b - a, c - a] := by
  have hu : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.1 hst).resolve_right hu, rfl⟩
    · exfalso
      apply h
      refine ⟨-(t⁻¹ * s), ?_⟩
      have : c - a = -(t⁻¹ * s) • (b - a) := by
        have h2 : t • (c - a) = -(s • (b - a)) := eq_neg_of_add_eq_zero_right hst
        calc c - a = t⁻¹ • (t • (c - a)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = -(t⁻¹ * s) • (b - a) := by rw [h2, smul_neg, smul_smul, neg_smul]
      rw [← this]
      abel
  · rintro h ⟨t, rfl⟩
    have := h t (-1) (by rw [add_sub_cancel_left]; module)
    exact one_ne_zero (neg_eq_zero.1 this.2)

/-- An affine line has `q` points. -/
theorem card_affLine [Finite K] {a b : V} (hab : a ≠ b) :
    Nat.card {c // AffOnLine (K := K) a b c} = Nat.card K := by
  have hu : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  symm
  refine Nat.card_eq_of_bijective (fun t : K => ⟨a + t • (b - a), t, rfl⟩) ⟨?_, ?_⟩
  · intro s t h
    have := congrArg Subtype.val h
    simp only [add_right_inj] at this
    exact smul_left_injective K hu this
  · rintro ⟨c, t, rfl⟩
    exact ⟨t, rfl⟩

/-- The affine map `t ↦ g (t - x) + x` for an additive `g`: it fixes `x` and moves `x + v` to
`x + g v`. -/
theorem affine_move {g : Perm V} (hg : ∀ x y, g (x + y) = g x + g y) (x v : V) :
    (Equiv.addRight (x - g x) * g) x = x ∧
      (Equiv.addRight (x - g x) * g) (x + v) = x + g v := by
  refine ⟨by simp, ?_⟩
  simp only [Perm.mul_apply, Equiv.coe_addRight, hg]
  abel

end Aff

/-! ### Counting -/

section Count

variable {Ω : Type*} [Fintype Ω]

theorem natCard_add_compl (P : Ω → Prop) :
    Nat.card {z // ¬ P z} + Nat.card {z // P z} = Fintype.card Ω := by
  change Nat.card ↥{z | ¬ P z} + Nat.card ↥{z | P z} = _
  rw [Nat.card_coe_set_eq {z | ¬ P z}, Nat.card_coe_set_eq {z | P z},
    ← Nat.card_eq_fintype_card, add_comm]
  exact Set.ncard_add_ncard_compl {z | P z}

theorem natCard_le_and_not_add (P Q : Ω → Prop) :
    Nat.card {z // P z} ≤ Nat.card {z // P z ∧ ¬ Q z} + Nat.card {z // Q z} := by
  change Nat.card ↥{z | P z} ≤ Nat.card ↥{z | P z ∧ ¬ Q z} + Nat.card ↥{z | Q z}
  rw [Nat.card_coe_set_eq {z | P z}, Nat.card_coe_set_eq {z | P z ∧ ¬ Q z},
    Nat.card_coe_set_eq {z | Q z}]
  exact Set.ncard_le_ncard_sdiff_add_ncard {z | P z} {z | Q z}

/-- Removing two points of a set. -/
theorem natCard_erase_two (P : Ω → Prop) {x y : Ω} (hxy : x ≠ y) (hx : P x)
    (hy : P y) : Nat.card {z // z ≠ x ∧ z ≠ y ∧ P z} + 2 = Nat.card {z // P z} := by
  change Nat.card ↥{z | z ≠ x ∧ z ≠ y ∧ P z} + 2 = Nat.card ↥{z | P z}
  rw [Nat.card_coe_set_eq {z | z ≠ x ∧ z ≠ y ∧ P z}, Nat.card_coe_set_eq {z | P z}]
  have h : {z | z ≠ x ∧ z ≠ y ∧ P z} = {z | P z} \ {x, y} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hsub : ({x, y} : Set Ω) ⊆ {z | P z} := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  rw [h, Set.ncard_sdiff hsub, Set.ncard_pair hxy]
  have := Set.ncard_le_ncard hsub
  rw [Set.ncard_pair hxy] at this
  omega

end Count

/-! ### Family (P) -/

section FamilyP

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem card_proj_ge {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 3 ≤ d) :
    Nat.card K ^ 2 + Nat.card K + 1 ≤ Nat.card (ℙ K (Fin d → K)) := by
  have h := Projectivization.card K (Fin d → K)
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin] at h
  set q := Nat.card K
  have hq : 2 ≤ q := Finite.one_lt_card
  have h3 : q ^ 3 ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd
  have h4 : (q ^ 2 + q + 1) * (q - 1) ≤ Nat.card (ℙ K (Fin d → K)) * (q - 1) := by
    rw [← h]
    have : (q ^ 2 + q + 1) * (q - 1) = q ^ 3 - 1 := by
      obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [hr, Nat.add_sub_cancel]
      apply (Nat.sub_eq_of_eq_add _).symm
      ring
    omega
  exact Nat.le_of_mul_le_mul_right h4 (by omega)

/-- **Lemma 4.6, family (P).** -/
theorem cstar_iff_P (hPSL : PSLTransNoncollinear) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {d : ℕ} (hd : 3 ≤ d) (ι : Ω ≃ ℙ K (Fin d → K))
    (hS : PSL K (Fin d → K) ≤ tr ι G) (hA : tr ι G ≤ PGammaL K (Fin d → K)) {x y z : Ω}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset Ω) ∈ Cstar G ↔ OnLine (ι x) (ι y) (ι z) := by
  set q := Nat.card K
  have hq : 2 ≤ q := Finite.one_lt_card
  have hN : Fintype.card Ω = Nat.card (ℙ K (Fin d → K)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr ι]
  have hNq : q ^ 2 + q + 1 ≤ Fintype.card Ω := hN ▸ card_proj_ge hd
  let col : Ω → Ω → Ω → Prop := fun x y z => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ OnLine (ι x) (ι y) (ι z)
  have hline : ∀ x y : Ω, x ≠ y → Nat.card {z // OnLine (ι x) (ι y) (ι z)} = q + 1 := by
    intro x y hxy
    rw [Nat.card_congr (ι.subtypeEquiv fun z => Iff.rfl :
      {z // OnLine (ι x) (ι y) (ι z)} ≃ {c // OnLine (ι x) (ι y) c}), card_line (ι.injective.ne hxy)]
  have key := cstar_iff_of (col := col) G ?h1 ?h2 ?hinv ?hfew ?hmany hxy hxz hyz
  · rw [key]
    exact ⟨fun h => h.2.2.2, fun h => ⟨hxy, hxz, hyz, h⟩⟩
  case h1 =>
    rintro x y z ⟨h1, h2, h3, h⟩
    exact ⟨Ne.symm h1, h3, h2, onLine_swap h⟩
  case h2 =>
    rintro x y z ⟨h1, h2, h3, h⟩
    exact ⟨h2, h1, Ne.symm h3, onLine_swap23 (ι.injective.ne h1) (ι.injective.ne h2) h⟩
  case hinv =>
    rintro g hg x y z ⟨h1, h2, h3, h⟩
    have hπ : ι.permCongr g ∈ PGammaL K (Fin d → K) := hA (permCongr_mem_tr hg)
    refine ⟨g.injective.ne h1, g.injective.ne h2, g.injective.ne h3, ?_⟩
    have := onLine_of_mem_PGammaL hπ h
    simpa using this
  case hfew =>
    intro x y hxy
    have h1 := natCard_subtype_mono (P := fun z => z ≠ x ∧ z ≠ y ∧ col x y z)
      (Q := fun z => z ≠ x ∧ z ≠ y ∧ OnLine (ι x) (ι y) (ι z)) fun z h => ⟨h.1, h.2.1, h.2.2.2.2.2⟩
    have h2 := natCard_erase_two (fun z => OnLine (ι x) (ι y) (ι z)) hxy (onLine_left _ _)
      (onLine_right _ _)
    beta_reduce at h2
    rw [hline x y hxy] at h2
    calc Nat.card {z // z ≠ x ∧ z ≠ y ∧ col x y z} ^ 2 ≤ (q - 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
      _ ≤ q ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
      _ < Fintype.card Ω := by omega
  case hmany =>
    intro x y z hxy hxz hyz hcol
    have hcol' : ¬ OnLine (ι x) (ι y) (ι z) := fun h => hcol ⟨hxy, hxz, hyz, h⟩
    have h1 := natCard_subtype_mono (P := fun z' => ¬ OnLine (ι x) (ι y) (ι z'))
      (Q := fun z' => z' ≠ x ∧ z' ≠ y ∧ ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z') (by
        intro w hw
        refine ⟨fun h => hw (h ▸ onLine_left _ _), fun h => hw (h ▸ onLine_right _ _), ?_⟩
        obtain ⟨π, hπ, e1, e2, e3⟩ := hPSL K d hd _ _ _ _ _ _ (ι.injective.ne hxy) hcol'
          (ι.injective.ne hxy) hw
        obtain ⟨g, hg, hgπ⟩ := exists_of_mem_tr (hS hπ)
        exact ⟨g, hg, ι.injective (by rw [← hgπ, e1]), ι.injective (by rw [← hgπ, e2]),
          ι.injective (by rw [← hgπ, e3])⟩)
    have h2 := natCard_add_compl (fun z' => OnLine (ι x) (ι y) (ι z'))
    beta_reduce at h2
    rw [hline x y hxy] at h2
    refine le_trans ?_ (Nat.pow_le_pow_left h1 2)
    obtain ⟨M, hM⟩ : ∃ M, Nat.card {z' // ¬ OnLine (ι x) (ι y) (ι z')} = M := ⟨_, rfl⟩
    rw [hM] at h2 ⊢
    have hM2 : q ^ 2 ≤ M := by omega
    have hq2 : 2 * q ≤ q ^ 2 := by nlinarith
    nlinarith

end FamilyP

/-! ### The affine families (L) and (Y) -/

section FamilyAff

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K : Type} [Field K] [Finite K] {m : ℕ}

/-- The fibers of `w ↦ B(u, w)` for `u ≠ 0` and nondegenerate `B` have `q^{m-1}` elements. -/
theorem card_fiber_bilin (B : LinearMap.BilinForm K (Fin m → K)) (hB : B.Nondegenerate)
    {u : Fin m → K} (hu : u ≠ 0) (c : K) :
    Nat.card {w // B u w = c} = Nat.card K ^ (m - 1) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hn⟩ : ∃ n, B u n ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (hB.1 u h)
  set φ : (Fin m → K) →ₗ[K] K := B u
  have hsurj : Function.Surjective φ := fun c =>
    ⟨(c / φ n) • n, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]⟩
  obtain ⟨w₀, hw₀⟩ := hsurj c
  have e : {w // B u w = c} ≃ LinearMap.ker φ :=
    { toFun := fun w => ⟨w.1 - w₀, by
        rw [LinearMap.mem_ker, map_sub]; change B u w.1 - φ w₀ = 0; rw [w.2, hw₀, sub_self]⟩
      invFun := fun v => ⟨v.1 + w₀, by
        change φ (v.1 + w₀) = c; rw [map_add, LinearMap.mem_ker.1 v.2, zero_add, hw₀]⟩
      left_inv := fun w => by simp
      right_inv := fun v => by simp }
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K)]
  congr 1
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
  omega

theorem card_V (ι : Ω ≃ (Fin m → K)) : Fintype.card Ω = Nat.card K ^ m := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr ι, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]

/-- `q^m ≤ (q^m - q)²` for `m ≥ 2`. -/
theorem aff_noncol_bound {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) : q ^ m ≤ (q ^ m - q) ^ 2 := by
  have hX : q ^ 2 ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  have hqq : 2 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq
  obtain ⟨X, hXd⟩ : ∃ X, q ^ m = X := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, q ^ 2 = S := ⟨_, rfl⟩
  rw [hXd] at hX ⊢
  rw [hSd] at hX hqq
  obtain ⟨Y, hY⟩ : ∃ Y, X = Y + q := ⟨X - q, by omega⟩
  rw [hY, Nat.add_sub_cancel]
  have hYq : q ≤ Y := by omega
  have h2 : 2 * Y ≤ Y * Y := Nat.mul_le_mul_right Y (by omega)
  rw [sq]
  omega

/-- `q^m ≤ (q^{m-1} - q)²` for `m ≥ 4`. -/
theorem sp_noncol_bound {q m : ℕ} (hq : 2 ≤ q) (hm : 4 ≤ m) :
    q ^ m ≤ (q ^ (m - 1) - q) ^ 2 := by
  have hY3 : q ^ 3 ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqm : q ^ m = q * q ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hqm]
  obtain ⟨Y, hYd⟩ : ∃ Y, q ^ (m - 1) = Y := ⟨_, rfl⟩
  rw [hYd] at hY3 ⊢
  have h4q : 4 * q ≤ Y := by
    have : 4 * q ≤ q ^ 3 := by
      calc 4 * q ≤ q * q * q := Nat.mul_le_mul_right q (by nlinarith)
        _ = q ^ 3 := by ring
    omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Y = Z + q := ⟨Y - q, by omega⟩
  rw [hZ, Nat.add_sub_cancel]
  -- `q (Z + q) ≤ Z²` from `Z ≥ 3q`
  have hZ3 : 3 * q ≤ Z := by omega
  have h1 : q * Z ≤ Z * Z / 3 := by
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    calc q * Z * 3 = (3 * q) * Z := by ring
      _ ≤ Z * Z := Nat.mul_le_mul_right Z hZ3
  have h2 : q * q ≤ Z * Z / 3 := by
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    calc q * q * 3 ≤ (3 * q) * (3 * q) := by nlinarith
      _ ≤ Z * Z := Nat.mul_le_mul hZ3 hZ3
  have h3 : Z * Z / 3 + Z * Z / 3 ≤ Z * Z := by omega
  calc q * (Z + q) = q * Z + q * q := by ring
    _ ≤ Z * Z := by omega
    _ = Z ^ 2 := by ring

/-- The common part of Lemma 4.6 for the affine families: collinearity is `G`-invariant, and the
collinear third points are few. -/
theorem cstar_iff_aff {G : Subgroup (Perm Ω)} (ι : Ω ≃ (Fin m → K)) (hm : 2 ≤ m)
    (hA : tr ι G ≤ AGammaL K (Fin m → K))
    (hmany : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ¬ AffOnLine (K := K) (ι x) (ι y) (ι z) →
      Fintype.card Ω ≤ Nat.card {z' // z' ≠ x ∧ z' ≠ y ∧
        ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z'} ^ 2)
    {x y z : Ω} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset Ω) ∈ Cstar G ↔ AffOnLine (K := K) (ι x) (ι y) (ι z) := by
  obtain ⟨q, hqK⟩ : ∃ q, Nat.card K = q := ⟨_, rfl⟩
  have hq : 2 ≤ q := hqK ▸ Finite.one_lt_card
  have hN : Fintype.card Ω = q ^ m := hqK ▸ card_V ι
  let col : Ω → Ω → Ω → Prop := fun x y z =>
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ AffOnLine (K := K) (ι x) (ι y) (ι z)
  have key := cstar_iff_of (col := col) G ?h1 ?h2 ?hinv ?hfew ?hmany hxy hxz hyz
  · rw [key]
    exact ⟨fun h => h.2.2.2, fun h => ⟨hxy, hxz, hyz, h⟩⟩
  case h1 =>
    rintro x y z ⟨h1, h2, h3, h⟩
    exact ⟨Ne.symm h1, h3, h2, affOnLine_swap h⟩
  case h2 =>
    rintro x y z ⟨h1, h2, h3, h⟩
    exact ⟨h2, h1, Ne.symm h3, affOnLine_swap23 (ι.injective.ne h2) h⟩
  case hinv =>
    rintro g hg x y z ⟨h1, h2, h3, h⟩
    have hπ : ι.permCongr g ∈ AGammaL K (Fin m → K) := hA (permCongr_mem_tr hg)
    refine ⟨g.injective.ne h1, g.injective.ne h2, g.injective.ne h3, ?_⟩
    have := affOnLine_of_mem_AGammaL hπ h
    simpa using this
  case hfew =>
    intro x y hxy
    have hl : Nat.card {z // AffOnLine (K := K) (ι x) (ι y) (ι z)} = q := by
      rw [Nat.card_congr (ι.subtypeEquiv fun z => Iff.rfl :
        {z // AffOnLine (K := K) (ι x) (ι y) (ι z)} ≃ {c // AffOnLine (K := K) (ι x) (ι y) c}),
        card_affLine (ι.injective.ne hxy), hqK]
    have h1 := natCard_subtype_mono (P := fun z => z ≠ x ∧ z ≠ y ∧ col x y z)
      (Q := fun z => z ≠ x ∧ z ≠ y ∧ AffOnLine (K := K) (ι x) (ι y) (ι z))
      fun z h => ⟨h.1, h.2.1, h.2.2.2.2.2⟩
    have h2 := natCard_erase_two (fun z => AffOnLine (K := K) (ι x) (ι y) (ι z)) hxy
      ⟨0, by simp⟩ ⟨1, by simp⟩
    beta_reduce at h2
    rw [hl] at h2
    have hq2 : q ^ 2 ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
    calc Nat.card {z // z ≠ x ∧ z ≠ y ∧ col x y z} ^ 2 ≤ (q - 2) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
      _ < q ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      _ ≤ Fintype.card Ω := by omega
  case hmany =>
    intro x y z hxy hxz hyz hcol
    exact hmany x y z hxy hxz hyz fun h => hcol ⟨hxy, hxz, hyz, h⟩

/-- **Lemma 4.6, family (L).** -/
theorem cstar_iff_L (hSL : SLTransIndepPairs) {G : Subgroup (Perm Ω)} {a : ℕ} (ha : 3 ≤ a)
    (ι : Ω ≃ (Fin a → K)) (hS : ASL K (Fin a → K) ≤ tr ι G)
    (hA : tr ι G ≤ AGammaL K (Fin a → K)) {x y z : Ω} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    ({x, y, z} : Finset Ω) ∈ Cstar G ↔ AffOnLine (K := K) (ι x) (ι y) (ι z) := by
  refine cstar_iff_aff ι (by omega) hA ?_ hxy hxz hyz
  intro x y z hxy hxz hyz hcol
  obtain ⟨q, hqK⟩ : ∃ q, Nat.card K = q := ⟨_, rfl⟩
  have hq : 2 ≤ q := hqK ▸ Finite.one_lt_card
  have hind := (not_affOnLine_iff (ι.injective.ne hxy)).1 hcol
  have h1 := natCard_subtype_mono (P := fun z' => ¬ AffOnLine (K := K) (ι x) (ι y) (ι z'))
    (Q := fun z' => z' ≠ x ∧ z' ≠ y ∧ ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z') (by
      intro w hw
      refine ⟨fun h => hw (h ▸ ⟨0, by simp⟩), fun h => hw (h ▸ ⟨1, by simp⟩), ?_⟩
      have hind' := (not_affOnLine_iff (ι.injective.ne hxy)).1 hw
      obtain ⟨g, hg, e1, e2⟩ := hSL K a ha _ _ _ _ hind hind'
      have hgadd := GammaL_add K (Fin a → K) (GLV_le_GammaL K _ (SLV_le_GLV K _ hg))
      set π := Equiv.addRight (ι x - g (ι x)) * g
      have hπ : π ∈ tr ι G := hS ((ASL K (Fin a → K)).mul_mem
        (addRight_mem_affineImage _ _ _) (mem_affineImage_of_mem _ _ hg))
      obtain ⟨g', hg', hgπ⟩ := exists_of_mem_tr hπ
      obtain ⟨m1, m2⟩ := affine_move hgadd (ι x) (ι y - ι x)
      obtain ⟨-, m3⟩ := affine_move hgadd (ι x) (ι z - ι x)
      rw [add_sub_cancel, e1, add_sub_cancel] at m2
      rw [add_sub_cancel, e2, add_sub_cancel] at m3
      exact ⟨g', hg', ι.injective (by rw [← hgπ, m1]), ι.injective (by rw [← hgπ, m2]),
        ι.injective (by rw [← hgπ, m3])⟩)
  have h2 := natCard_add_compl (fun z' => AffOnLine (K := K) (ι x) (ι y) (ι z'))
  rw [Nat.card_congr (ι.subtypeEquiv fun z => Iff.rfl :
    {z // AffOnLine (K := K) (ι x) (ι y) (ι z)} ≃ {c // AffOnLine (K := K) (ι x) (ι y) c}),
    card_affLine (ι.injective.ne hxy), card_V ι, hqK] at h2
  beta_reduce at h2
  rw [card_V ι, hqK]
  refine le_trans ?_ (Nat.pow_le_pow_left h1 2)
  have := aff_noncol_bound (q := q) hq (show 2 ≤ a by omega)
  have e : Nat.card {z' // ¬ AffOnLine (K := K) (ι x) (ι y) (ι z')} = q ^ a - q := by omega
  rw [e]
  exact this

/-- **Lemma 4.6, family (Y).** -/
theorem cstar_iff_Y (hSp : SpTransPairs) {G : Subgroup (Perm Ω)} (hm : 4 ≤ m)
    {B : LinearMap.BilinForm K (Fin m → K)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Ω ≃ (Fin m → K)) (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B)
    {x y z : Ω} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset Ω) ∈ Cstar G ↔ AffOnLine (K := K) (ι x) (ι y) (ι z) := by
  have hA' : tr ι G ≤ AGammaL K (Fin m → K) :=
    hA.trans (affineImage_mono _ _ (GammaSp_le_GammaL K B))
  refine cstar_iff_aff ι (by omega) hA' ?_ hxy hxz hyz
  intro x y z hxy hxz hyz hcol
  obtain ⟨q, hqK⟩ : ∃ q, Nat.card K = q := ⟨_, rfl⟩
  have hq : 2 ≤ q := hqK ▸ Finite.one_lt_card
  set u := ι y - ι x
  have hu : u ≠ 0 := sub_ne_zero.2 (ι.injective.ne hxy).symm
  have hind := (not_affOnLine_iff (ι.injective.ne hxy)).1 hcol
  set c := B u (ι z - ι x)
  have h1 := natCard_subtype_mono
    (P := fun z' => B u (ι z' - ι x) = c ∧ ¬ AffOnLine (K := K) (ι x) (ι y) (ι z'))
    (Q := fun z' => z' ≠ x ∧ z' ≠ y ∧ ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z') (by
      rintro w ⟨hwc, hw⟩
      refine ⟨fun h => hw (h ▸ ⟨0, by simp⟩), fun h => hw (h ▸ ⟨1, by simp⟩), ?_⟩
      have hind' := (not_affOnLine_iff (ι.injective.ne hxy)).1 hw
      obtain ⟨g, hg, e1, e2⟩ := hSp K m B hBa hBn _ _ _ _ hind hind' hwc.symm
      have hgadd := Sp_add K B hg
      set π := Equiv.addRight (ι x - g (ι x)) * g
      have hπ : π ∈ tr ι G := hS ((ASp K B).mul_mem
        (addRight_mem_affineImage _ _ _) (mem_affineImage_of_mem _ _ hg))
      obtain ⟨g', hg', hgπ⟩ := exists_of_mem_tr hπ
      obtain ⟨m1, m2⟩ := affine_move hgadd (ι x) (ι y - ι x)
      obtain ⟨-, m3⟩ := affine_move hgadd (ι x) (ι z - ι x)
      rw [add_sub_cancel, e1, add_sub_cancel] at m2
      rw [add_sub_cancel, e2, add_sub_cancel] at m3
      exact ⟨g', hg', ι.injective (by rw [← hgπ, m1]), ι.injective (by rw [← hgπ, m2]),
        ι.injective (by rw [← hgπ, m3])⟩)
  -- the fiber `B(u, z' - x) = c` has `q^{m-1}` points, at most `q` of them on the line `xy`
  have hfib : Nat.card {z' // B u (ι z' - ι x) = c} = q ^ (m - 1) := by
    rw [← hqK, ← card_fiber_bilin B hBn hu c]
    exact Nat.card_congr ((ι.trans (Equiv.subRight (ι x))).subtypeEquiv fun z' => Iff.rfl)
  have hline : Nat.card {z' // AffOnLine (K := K) (ι x) (ι y) (ι z')} = q := by
    rw [Nat.card_congr (ι.subtypeEquiv fun z => Iff.rfl :
      {z // AffOnLine (K := K) (ι x) (ι y) (ι z)} ≃ {c // AffOnLine (K := K) (ι x) (ι y) c}),
      card_affLine (ι.injective.ne hxy), hqK]
  have h2 := natCard_le_and_not_add (fun z' => B u (ι z' - ι x) = c)
    (fun z' => AffOnLine (K := K) (ι x) (ι y) (ι z'))
  beta_reduce at h2
  rw [hfib, hline] at h2
  rw [card_V ι, hqK]
  refine le_trans ?_ (Nat.pow_le_pow_left h1 2)
  refine le_trans (sp_noncol_bound (q := q) hq hm) (Nat.pow_le_pow_left ?_ 2)
  omega

/-- **Lemma 4.6, family (Y) with `q = 2`**: `C_* = ∅`. -/
theorem cstar_empty_Y2 (hSp : SpTransPairs) {G : Subgroup (Perm Ω)} (hm : 4 ≤ m)
    (hK : Nat.card K = 2) {B : LinearMap.BilinForm K (Fin m → K)} (hBa : B.IsAlt)
    (hBn : B.Nondegenerate) (ι : Ω ≃ (Fin m → K)) (hS : ASp K B ≤ tr ι G)
    (hA : tr ι G ≤ AGammaSp K B) (s : Finset Ω) : s ∉ Cstar G := by
  intro hs
  have hs0 := hs
  obtain ⟨h3, x, hx, y, hy, hxy, -⟩ := hs0
  obtain ⟨z, -, hzx, hzy, rfl⟩ := exists_third h3 hx hy hxy
  rw [cstar_iff_Y hSp hm hBa hBn ι hS hA hxy (Ne.symm hzx) (Ne.symm hzy)] at hs
  obtain ⟨t, ht⟩ := hs
  rcases eq_zero_or_one_of_card_two hK t with rfl | rfl
  · exact hzx (ι.injective (by rw [ht]; simp))
  · exact hzy (ι.injective (by rw [ht]; simp))

end FamilyAff

end GaloisGroups.E2E.Geometry
