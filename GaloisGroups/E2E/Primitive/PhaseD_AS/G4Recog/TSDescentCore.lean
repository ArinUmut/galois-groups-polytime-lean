import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Descent
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Bounds

/-!
# Abstract Polar Grassmannian Local & Full Star Recovery (`TS_j`)
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSDescentCore`)

Provides the uniform abstract polar-space context `PolarTSCtx K V` (satisfied by symplectic `Sp`,
Hermitian `SU`, and quadratic `O` forms in all characteristics), basic totally-singular subspace
lemmas, and exact completeness of `starLocalOfEdge` and `starFullOfEdge` for `2 ≤ j`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4TSDescentCore

/-! ## 1. Abstract Polar Space Context, `TSOf`, and Collinearity -/

/-- Uniform abstract polar-space context on a finite-dimensional vector space `V` over a finite
field `K`, satisfied by symplectic (`Sp`), Hermitian (`SU`), and quadratic (`O`) forms. -/
structure PolarTSCtx (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] where
  isSing : V → Prop
  perp : V → V → Prop
  isSing_zero : isSing 0
  isSing_smul : ∀ (c : K) (v : V), isSing v → isSing (c • v)
  isSing_add : ∀ u v : V, isSing u → isSing v → perp u v → isSing (u + v)
  perp_comm : ∀ u v : V, perp u v ↔ perp v u
  perp_self_of_isSing : ∀ u : V, isSing u → perp u u
  perp_zero_right : ∀ u : V, perp u 0
  perp_add_right : ∀ u v w : V, perp u v → perp u w → perp u (v + w)
  perp_smul_right : ∀ (u : V) (c : K) (v : V), perp u v → perp u (c • v)
  /-- Inside the orthogonal complement `A^⊥` of any subspace `A` with `2 * dim A + 3 ≤ dim V`,
  there exists a hyperbolic pair of singular vectors outside `A`. -/
  exists_hyp_pair_in_perp : ∀ A : Submodule K V,
    2 * Module.finrank K A + 3 ≤ Module.finrank K V →
    ∃ x y : V, isSing x ∧ isSing y ∧ ¬ perp x y ∧ x ∉ A ∧ y ∉ A ∧
      (∀ a ∈ A, perp a x) ∧ (∀ a ∈ A, perp a y)
  /-- For any totally singular subspace `PiSub` with `2 * dim PiSub + 3 ≤ dim V` and any singular
  `x ∈ PiSub^⊥ \ PiSub`, there is a singular `y ∈ PiSub^⊥ \ PiSub` not orthogonal to `x`. -/
  exists_nonperp_sing_in_perp : ∀ (PiSub : Submodule K V),
    (∀ v ∈ PiSub, isSing v) → (∀ u ∈ PiSub, ∀ v ∈ PiSub, perp u v) →
    2 * Module.finrank K PiSub + 3 ≤ Module.finrank K V →
    ∀ x : V, isSing x → x ∉ PiSub → (∀ a ∈ PiSub, perp a x) →
    ∃ y : V, isSing y ∧ y ∉ PiSub ∧ (∀ a ∈ PiSub, perp a y) ∧ ¬ perp x y
  /-- Strict star-size lower bound (`|Star(H)| > q^{dim H + 1}`) for monotonicity `|TS_{j-1}| < |TS_j|`. -/
  card_star_gt : ∀ [Fintype K] (H : Submodule K V),
    (∀ v ∈ H, isSing v) → (∀ u ∈ H, ∀ v ∈ H, perp u v) →
    3 * (Module.finrank K H + 1) + 6 ≤ Module.finrank K V →
    (Fintype.card K) ^ (Module.finrank K H + 1) <
      Nat.card {U : SubspaceK K V (Module.finrank K H + 1) //
        (∀ v ∈ U.1, isSing v) ∧ (∀ u ∈ U.1, ∀ v ∈ U.1, perp u v) ∧ H ≤ U.1}

/-- Totally singular / totally isotropic `j`-dimensional subspaces in `ctx`. -/
def TSOf {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (ctx : PolarTSCtx K V) (j : ℕ) :
    Set (SubspaceK K V j) :=
  {W | (∀ v ∈ W.1, ctx.isSing v) ∧ (∀ u ∈ W.1, ∀ v ∈ W.1, ctx.perp u v)}

/-- Subspace collinearity on `TSOf ctx j`: distinct `j`-spaces whose sum has dimension `j + 1`
and is mutually orthogonal (equivalently `dim(U ∩ W) = j - 1` and `W ≤ U^⊥`). -/
def IsCollinearTS {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (ctx : PolarTSCtx K V) {j : ℕ}
    (U W : SubspaceK K V j) : Prop :=
  U ≠ W ∧ Module.finrank K (U.1 ⊔ W.1 : Submodule K V) = j + 1 ∧
    ∀ u ∈ U.1, ∀ w ∈ W.1, ctx.perp u w

/-! ## 2. Basic Linear-Algebra and Totally-Singular Subspace Lemmas -/

section BasicTS

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Nontrivial V]

theorem ts_finite_subspaces [Fintype K] (j : ℕ) : Finite (SubspaceK K V j) := by
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite (Submodule K V) := Finite.of_injective (fun W : Submodule K V => (W : Set V)) SetLike.coe_injective
  exact Subtype.finite

theorem ts_finrank_sup_span_singleton {H : Submodule K V} {x : V} (hx : x ∉ H) :
    Module.finrank K (H ⊔ K ∙ x : Submodule K V) = Module.finrank K H + 1 := by
  have hdisj : H ⊓ (K ∙ x) = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hx
      have := H.smul_mem c⁻¹ hv.1
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hx0 : x ≠ 0 := fun h => hx (h ▸ H.zero_mem)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq H (K ∙ x)
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hx0] at h1
  exact h1

theorem ts_exists_ext_vec {H U : Submodule K V} (hHU : H ≤ U)
    (hdim : Module.finrank K U = Module.finrank K H + 1) :
    ∃ u ∈ U, u ∉ H ∧ U = H ⊔ K ∙ u := by
  have hne : H ≠ U := fun h => by rw [h] at hdim; omega
  have hex : ∃ u ∈ U, u ∉ H := by
    by_contra hall; push Not at hall
    exact hne (le_antisymm hHU hall)
  obtain ⟨u, huU, huH⟩ := hex
  refine ⟨u, huU, huH, ?_⟩
  have hle : H ⊔ K ∙ u ≤ U := sup_le hHU ((Submodule.span_singleton_le_iff_mem u U).2 huU)
  exact (Submodule.eq_of_le_of_finrank_eq hle ((ts_finrank_sup_span_singleton huH).trans hdim.symm)).symm

variable (ctx : PolarTSCtx K V)

theorem ts_perp_of_sup {A B : Submodule K V} {v : V}
    (hA : ∀ a ∈ A, ctx.perp a v) (hB : ∀ b ∈ B, ctx.perp b v) :
    ∀ x ∈ A ⊔ B, ctx.perp x v := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [ctx.perp_comm]
  exact ctx.perp_add_right v a b ((ctx.perp_comm a v).1 (hA a ha)) ((ctx.perp_comm b v).1 (hB b hb))

theorem ts_perp_of_span_singleton {u v : V} (h : ctx.perp u v) :
    ∀ x ∈ K ∙ u, ctx.perp x v := by
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [ctx.perp_comm]
  exact ctx.perp_smul_right v c u ((ctx.perp_comm u v).1 h)

theorem ts_sup_isTS {U W : Submodule K V}
    (hUs : ∀ v ∈ U, ctx.isSing v) (hUp : ∀ a ∈ U, ∀ b ∈ U, ctx.perp a b)
    (hWs : ∀ v ∈ W, ctx.isSing v) (hWp : ∀ a ∈ W, ∀ b ∈ W, ctx.perp a b)
    (hUW : ∀ a ∈ U, ∀ b ∈ W, ctx.perp a b) :
    (∀ v ∈ U ⊔ W, ctx.isSing v) ∧ (∀ a ∈ U ⊔ W, ∀ b ∈ U ⊔ W, ctx.perp a b) := by
  refine ⟨fun v hv => ?_, fun a ha b hb => ?_⟩
  · obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
    exact ctx.isSing_add u w (hUs u hu) (hWs w hw) (hUW u hu w hw)
  · obtain ⟨u₂, hu₂, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 hb
    have h1 : ctx.perp a u₂ := ts_perp_of_sup ctx (fun u hu => hUp u hu u₂ hu₂)
      (fun w hw => (ctx.perp_comm u₂ w).1 (hUW u₂ hu₂ w hw)) a ha
    have h2 : ctx.perp a w₂ := ts_perp_of_sup ctx (fun u hu => hUW u hu w₂ hw₂)
      (fun w hw => hWp w hw w₂ hw₂) a ha
    exact ctx.perp_add_right a u₂ w₂ h1 h2

theorem ts_sup_span_isTS {H : Submodule K V}
    (hHs : ∀ v ∈ H, ctx.isSing v) (hHp : ∀ a ∈ H, ∀ b ∈ H, ctx.perp a b)
    {x : V} (hx : ctx.isSing x) (hpx : ∀ h ∈ H, ctx.perp h x) :
    (∀ v ∈ H ⊔ K ∙ x, ctx.isSing v) ∧ (∀ a ∈ H ⊔ K ∙ x, ∀ b ∈ H ⊔ K ∙ x, ctx.perp a b) := by
  refine ts_sup_isTS ctx hHs hHp
    (fun z hz => by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz; exact ctx.isSing_smul c x hx)
    (fun a ha b hb => by
      obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [ctx.perp_comm]; exact ctx.perp_smul_right (cb • x) ca x
        ((ctx.perp_comm x (cb • x)).1 (ctx.perp_smul_right x cb x (ctx.perp_self_of_isSing x hx))))
    (fun h hh b hb => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb; exact ctx.perp_smul_right h c x (hpx h hh))

theorem isCollinearTS_symm {j : ℕ} {U W : SubspaceK K V j}
    (h : IsCollinearTS ctx U W) : IsCollinearTS ctx W U :=
  ⟨h.1.symm, by rw [sup_comm]; exact h.2.1, fun w hw u hu => (ctx.perp_comm u w).1 (h.2.2 u hu w hw)⟩

theorem finrank_inf_of_collinear {j : ℕ} {U W : SubspaceK K V j}
    (h : IsCollinearTS ctx U W) : Module.finrank K (U.1 ⊓ W.1 : Submodule K V) = j - 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U.1 W.1
  rw [U.2, W.2, h.2.1] at h1; omega

/-- Helper: two distinct `j`-spaces `X, Y` containing a common `(j - 1)`-space `H` with `Y ≤ X^⊥`
are collinear with `X ⊓ Y = H`. -/
theorem ts_collinear_of_common_H {j : ℕ} {H : Submodule K V} (hHdim : Module.finrank K H = j - 1)
    {X Y : SubspaceK K V j} (hne : X ≠ Y) (hHX : H ≤ X.1) (hHY : H ≤ Y.1)
    (hperp : ∀ a ∈ X.1, ∀ b ∈ Y.1, ctx.perp a b) :
    IsCollinearTS ctx X Y ∧ (X.1 ⊓ Y.1 : Submodule K V) = H := by
  have hinf : (X.1 ⊓ Y.1 : Submodule K V) = H := by
    have hHle : H ≤ X.1 ⊓ Y.1 := le_inf hHX hHY
    have hlt : Module.finrank K (X.1 ⊓ Y.1 : Submodule K V) < j := by
      have hle := (Submodule.finrank_mono (inf_le_left : X.1 ⊓ Y.1 ≤ X.1)).trans X.2.le
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso
        have h1 := Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans X.2.symm)
        have h2 := Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans Y.2.symm)
        exact hne (Subtype.ext (h1.symm.trans h2))
    have hge := hHdim ▸ Submodule.finrank_mono hHle
    exact (Submodule.eq_of_le_of_finrank_eq hHle (by rw [hHdim]; omega)).symm
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have hjz : j = 0 := by omega
    have hX0 : X.1 = ⊥ := Submodule.finrank_eq_zero.1 (by rw [X.2, hjz])
    have hY0 : Y.1 = ⊥ := Submodule.finrank_eq_zero.1 (by rw [Y.2, hjz])
    exact hne (Subtype.ext (hX0.trans hY0.symm))
  have hsup : Module.finrank K (X.1 ⊔ Y.1 : Submodule K V) = j + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq X.1 Y.1
    rw [X.2, Y.2, hinf, hHdim] at h1; omega
  exact ⟨⟨hne, hsup, hperp⟩, hinf⟩

/-- Extend a totally singular subspace `T` to a totally singular `k`-space avoiding a given
vector `v ∉ T` (for `2 * k + 3 ≤ dim V`). -/
theorem exists_ts_sup_notMem {k : ℕ} (hkd : 2 * k + 3 ≤ Module.finrank K V) :
    ∀ (r : ℕ) (T : Submodule K V),
      (∀ x ∈ T, ctx.isSing x) → (∀ a ∈ T, ∀ b ∈ T, ctx.perp a b) →
      Module.finrank K T + r = k → ∀ v : V, v ∉ T →
      ∃ U : SubspaceK K V k, U ∈ TSOf ctx k ∧ T ≤ U.1 ∧ v ∉ U.1
  | 0, T, hTs, hTp, hdim, v, hv =>
    ⟨⟨T, by omega⟩, ⟨hTs, hTp⟩, le_rfl, hv⟩
  | r + 1, T, hTs, hTp, hdim, v, hv => by
    let A : Submodule K V := T ⊔ K ∙ v
    have hdimA : Module.finrank K A = Module.finrank K T + 1 := ts_finrank_sup_span_singleton hv
    obtain ⟨x, -, hxs, -, -, hxA, -, hAx, -⟩ := ctx.exists_hyp_pair_in_perp A (by omega)
    have hxT : x ∉ T := fun h => hxA (Submodule.mem_sup_left h)
    let T' : Submodule K V := T ⊔ K ∙ x
    have hT' := ts_sup_span_isTS ctx hTs hTp hxs (fun t ht => hAx t (Submodule.mem_sup_left ht))
    have hT'dim : Module.finrank K T' = Module.finrank K T + 1 := ts_finrank_sup_span_singleton hxT
    have hvT' : v ∉ T' := by
      intro hv'
      obtain ⟨t, ht, y, hy, hty⟩ := Submodule.mem_sup.1 hv'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      by_cases hc : c = 0
      · simp only [hc, zero_smul, add_zero] at hty; exact hv (hty ▸ ht)
      · apply hxA
        have hx_eq : x = c⁻¹ • (v - t) := by
          have h1 : c • x = v - t := eq_sub_of_add_eq' hty
          rw [← h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [hx_eq]
        exact A.smul_mem c⁻¹ (A.sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
          (Submodule.mem_sup_left ht))
    obtain ⟨U, hUs, hTU, hvU⟩ := exists_ts_sup_notMem hkd r T' hT'.1 hT'.2 (by omega) v hvT'
    exact ⟨U, hUs, le_trans le_sup_left hTU, hvU⟩

/-- Existence of a totally singular `r`-subspace containing a given totally singular `T`. -/
theorem exists_ts_sup {r : ℕ} (hrd : 2 * r + 1 ≤ Module.finrank K V) :
    ∀ (t : ℕ) (T : Submodule K V),
      (∀ x ∈ T, ctx.isSing x) → (∀ a ∈ T, ∀ b ∈ T, ctx.perp a b) →
      Module.finrank K T + t = r →
      ∃ U : SubspaceK K V r, U ∈ TSOf ctx r ∧ T ≤ U.1
  | 0, T, hTs, hTp, hdim => ⟨⟨T, by omega⟩, ⟨hTs, hTp⟩, le_rfl⟩
  | t + 1, T, hTs, hTp, hdim => by
    obtain ⟨x, -, hxs, -, -, hxT, -, hTx, -⟩ := ctx.exists_hyp_pair_in_perp T (by omega)
    let T' : Submodule K V := T ⊔ K ∙ x
    have hT' := ts_sup_span_isTS ctx hTs hTp hxs hTx
    have hT'dim : Module.finrank K T' = Module.finrank K T + 1 := ts_finrank_sup_span_singleton hxT
    obtain ⟨U, hUs, hTU⟩ := exists_ts_sup hrd t T' hT'.1 hT'.2 (by omega)
    exact ⟨U, hUs, le_trans le_sup_left hTU⟩

/-- Every `H ∈ TSOf ctx (j - 1)` is `U ∩ W` for a collinear edge `(U, W)` in `TSOf ctx j`. -/
theorem exists_collinear_edge_with_inter {j : ℕ} (hj : 1 ≤ j)
    (hjd : 2 * j + 3 ≤ Module.finrank K V)
    (H : SubspaceK K V (j - 1)) (hH : H ∈ TSOf ctx (j - 1)) :
    ∃ U W : {X : SubspaceK K V j // X ∈ TSOf ctx j},
      IsCollinearTS ctx U.1 W.1 ∧ (U.1.1 ⊓ W.1.1 : Submodule K V) = H.1 := by
  obtain ⟨u, -, hus, -, -, huH, -, hHu, -⟩ :=
    ctx.exists_hyp_pair_in_perp H.1 (by rw [H.2]; omega)
  let U0 : Submodule K V := H.1 ⊔ K ∙ u
  have hU0dim : Module.finrank K U0 = j := by rw [ts_finrank_sup_span_singleton huH, H.2]; omega
  have hU0 := ts_sup_span_isTS ctx hH.1 hH.2 hus hHu
  obtain ⟨w, -, hws, -, -, hwU0, -, hU0w, -⟩ :=
    ctx.exists_hyp_pair_in_perp U0 (by rw [hU0dim]; omega)
  have hwH : w ∉ H.1 := fun h => hwU0 (Submodule.mem_sup_left h)
  let W0 : Submodule K V := H.1 ⊔ K ∙ w
  have hW0dim : Module.finrank K W0 = j := by rw [ts_finrank_sup_span_singleton hwH, H.2]; omega
  have hW0 := ts_sup_span_isTS ctx hH.1 hH.2 hws (fun h hh => hU0w h (Submodule.mem_sup_left hh))
  let U : {X : SubspaceK K V j // X ∈ TSOf ctx j} := ⟨⟨U0, hU0dim⟩, hU0⟩
  let W : {X : SubspaceK K V j // X ∈ TSOf ctx j} := ⟨⟨W0, hW0dim⟩, hW0⟩
  have hUW_ne : U.1 ≠ W.1 := fun h => hwU0 (by
    have h1 : W0 = U0 := (congrArg Subtype.val h).symm
    rw [← h1]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have hperp : ∀ a ∈ U0, ∀ b ∈ W0, ctx.perp a b := fun a ha b hb => by
    obtain ⟨h, hh, y, hy, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ctx.perp_add_right a h (c • w) (hU0.2 a ha h (Submodule.mem_sup_left hh))
      (ctx.perp_smul_right a c w (hU0w a ha))
  obtain ⟨hcol, hinf⟩ := ts_collinear_of_common_H ctx H.2 hUW_ne le_sup_left le_sup_left hperp
  exact ⟨U, W, hcol, hinf⟩

/-! ## 3. Exact `starLocalOfEdge` and `starFullOfEdge` Recovery (`2 ≤ j`) -/

/-- Exact decomposition of `starLocalOfEdge` for a collinear edge `(u, w)` in `TSOf ctx j`
(`2 ≤ j`, `24 ≤ dim V`, `3 * j + 6 ≤ dim V`). -/
theorem starLocalOfEdge_complete_ctx {m j : ℕ} (hj2 : 2 ≤ j)
    (hd24 : 24 ≤ Module.finrank K V) (h3j6 : 3 * j + 6 ≤ Module.finrank K V)
    (eJ : Fin m ≃ {X : SubspaceK K V j // X ∈ TSOf ctx j})
    (adj : Fin m → Fin m → Bool)
    (hadj : ∀ x y : Fin m, adj x y = true ↔ IsCollinearTS ctx (eJ x).1 (eJ y).1)
    {u w : Fin m} (huw : adj u w = true) :
    let U := (eJ u).1
    let W := (eJ w).1
    let H : Submodule K V := U.1 ⊓ W.1
    let PiSub : Submodule K V := U.1 ⊔ W.1
    ∃ s1 st' : List (Fin m),
      starLocalOfEdge adj u w = some (s1, st') ∧
      (∀ x : Fin m, x ∈ s1 ↔ H ≤ (eJ x).1.1 ∧ ∀ p ∈ PiSub, ∀ v ∈ (eJ x).1.1, ctx.perp p v) ∧
      (∀ x : Fin m, x ∈ st' ↔ H ≤ (eJ x).1.1 ∧ ¬ ((eJ x).1.1 ≤ PiSub) ∧
        ∀ p ∈ PiSub, ∀ v ∈ (eJ x).1.1, ctx.perp p v) := by
  classical
  have h2j9 : 2 * j + 9 ≤ Module.finrank K V := by omega
  have hcolUW : IsCollinearTS ctx (eJ u).1 (eJ w).1 := (hadj u w).1 huw
  set U := (eJ u).1
  set W := (eJ w).1
  set H : Submodule K V := U.1 ⊓ W.1
  set PiSub : Submodule K V := U.1 ⊔ W.1
  have hHdim : Module.finrank K H = j - 1 := finrank_inf_of_collinear ctx hcolUW
  have hPdim : Module.finrank K PiSub = j + 1 := hcolUW.2.1
  have hHs : ∀ v ∈ H, ctx.isSing v := fun v hv => (eJ u).2.1 v hv.1
  have hHp : ∀ a ∈ H, ∀ b ∈ H, ctx.perp a b := fun a ha b hb => (eJ u).2.2 a ha.1 b hb.1
  have hPiTS := ts_sup_isTS ctx (eJ u).2.1 (eJ u).2.2 (eJ w).2.1 (eJ w).2.2 hcolUW.2.2
  have mkStarVert : ∀ v : V, ctx.isSing v → v ∉ H → (∀ p ∈ PiSub, ctx.perp p v) →
      ∃ x : Fin m, (eJ x).1.1 = H ⊔ K ∙ v := fun v hvs hvH hpv => by
    have hdim : Module.finrank K (H ⊔ K ∙ v : Submodule K V) = j := by
      rw [ts_finrank_sup_span_singleton hvH, hHdim]; omega
    exact ⟨eJ.symm ⟨⟨H ⊔ K ∙ v, hdim⟩,
      ts_sup_span_isTS ctx hHs hHp hvs (fun h hh => hpv h (Submodule.mem_sup_left hh.1))⟩, by simp⟩
  let C := (List.finRange m).filter fun x => adj u x && adj w x
  let P := C.filter fun x => C.all fun y => (x == y) || adj x y
  let R := C.filter fun x => !decide (x ∈ P)
  have hC_iff : ∀ x : Fin m, x ∈ C ↔ IsCollinearTS ctx U (eJ x).1 ∧ IsCollinearTS ctx W (eJ x).1 := fun x => by
    simp only [C, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, hadj]; rfl
  let P0 (x : Fin m) : Prop := x ∈ C ∧ H ≤ (eJ x).1.1 ∧ (eJ x).1.1 ≤ PiSub
  let Top' (x : Fin m) : Prop := x ∈ C ∧ ¬ (H ≤ (eJ x).1.1)
  let Star' (x : Fin m) : Prop := x ∈ C ∧ H ≤ (eJ x).1.1 ∧ ¬ ((eJ x).1.1 ≤ PiSub)
  have hC_perpP : ∀ x : Fin m, x ∈ C → ∀ p ∈ PiSub, ∀ v ∈ (eJ x).1.1, ctx.perp p v := fun x hx p hp v hv => by
    obtain ⟨hUx, hWx⟩ := (hC_iff x).1 hx
    exact ts_perp_of_sup ctx (fun a ha => hUx.2.2 a ha v hv) (fun b hb => hWx.2.2 b hb v hv) p hp
  have hmemC_of_H : ∀ x : Fin m, x ≠ u → x ≠ w → H ≤ (eJ x).1.1 →
      (∀ p ∈ PiSub, ∀ v ∈ (eJ x).1.1, ctx.perp p v) → x ∈ C := fun x hxu hxw hHx hPx =>
    (hC_iff x).2
      ⟨(ts_collinear_of_common_H ctx hHdim (fun h => hxu (eJ.injective (Subtype.ext h.symm)))
          inf_le_left hHx (fun a ha b hb => hPx a (Submodule.mem_sup_left ha) b hb)).1,
       (ts_collinear_of_common_H ctx hHdim (fun h => hxw (eJ.injective (Subtype.ext h.symm)))
          inf_le_right hHx (fun a ha b hb => hPx a (Submodule.mem_sup_right ha) b hb)).1⟩
  have hTop_le_P : ∀ x : Fin m, Top' x → (eJ x).1.1 ≤ PiSub := by
    intro x ⟨hxC, hnotH⟩
    obtain ⟨hUx, hWx⟩ := (hC_iff x).1 hxC
    set X := (eJ x).1.1
    have hXU := finrank_inf_of_collinear ctx (isCollinearTS_symm ctx hUx)
    have hXW := finrank_inf_of_collinear ctx (isCollinearTS_symm ctx hWx)
    have hinf_eq : (X ⊓ U.1) ⊓ (X ⊓ W.1) = X ⊓ H := by ext v; simp only [Submodule.mem_inf, H]; tauto
    have hXH_lt : Module.finrank K (X ⊓ H : Submodule K V) < j - 1 := by
      have hle := (Submodule.finrank_mono (inf_le_right : X ⊓ H ≤ H)).trans hHdim.le
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso; apply hnotH
        rw [← Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans hHdim.symm)]; exact inf_le_left
    have hsup_dim : Module.finrank K ((X ⊓ U.1) ⊔ (X ⊓ W.1) : Submodule K V) = j := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ U.1) (X ⊓ W.1)
      rw [hXU, hXW, hinf_eq] at h1
      have hle := (Submodule.finrank_mono (sup_le (inf_le_left : X ⊓ U.1 ≤ X) (inf_le_left : X ⊓ W.1 ≤ X))).trans (eJ x).1.2.le
      omega
    have hXeq := Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left) (hsup_dim.trans (eJ x).1.2.symm)
    rw [← hXeq]; exact sup_le (le_trans inf_le_right le_sup_left) (le_trans inf_le_right le_sup_right)
  have hP_clique : ∀ x y : Fin m, x ≠ y → (eJ x).1.1 ≤ PiSub → (eJ y).1.1 ≤ PiSub → adj x y = true := by
    intro x y hxy hxP hyP
    rw [hadj]
    refine ⟨fun h => hxy (eJ.injective (Subtype.ext h)), ?_, fun a ha b hb => hPiTS.2 a (hxP ha) b (hyP hb)⟩
    have hle := (Submodule.finrank_mono (sup_le hxP hyP)).trans hPdim.le
    have hgt : j < Module.finrank K ((eJ x).1.1 ⊔ (eJ y).1.1 : Submodule K V) := by
      by_contra hnot; push Not at hnot
      have hge : j ≤ Module.finrank K ((eJ x).1.1 ⊔ (eJ y).1.1 : Submodule K V) := by
        have h1 := Submodule.finrank_mono (le_sup_left : (eJ x).1.1 ≤ (eJ x).1.1 ⊔ (eJ y).1.1)
        rw [(eJ x).1.2] at h1; exact h1
      have he1 := Submodule.eq_of_le_of_finrank_eq (le_sup_left : (eJ x).1.1 ≤ (eJ x).1.1 ⊔ (eJ y).1.1)
        (by rw [(eJ x).1.2]; omega)
      have he2 := Submodule.eq_of_le_of_finrank_eq (le_sup_right : (eJ y).1.1 ≤ (eJ x).1.1 ⊔ (eJ y).1.1)
        (by rw [(eJ y).1.2]; omega)
      exact hxy (eJ.injective (Subtype.ext (Subtype.ext (he1.trans he2.symm))))
    omega
  have hno_cross : ∀ x y : Fin m, Top' x → Star' y → adj x y = false := by
    intro x y htx hsy
    rw [Bool.eq_false_iff]; intro had; have hcol := (hadj x y).1 had
    have hxP := hTop_le_P x htx
    have hPy : PiSub ⊓ (eJ y).1.1 = H := by
      have hHle : H ≤ PiSub ⊓ (eJ y).1.1 := le_inf (le_trans inf_le_left le_sup_left) hsy.2.1
      have hlt : Module.finrank K (PiSub ⊓ (eJ y).1.1 : Submodule K V) < j := by
        have hle := (Submodule.finrank_mono (inf_le_right : PiSub ⊓ (eJ y).1.1 ≤ (eJ y).1.1)).trans (eJ y).1.2.le
        rcases lt_or_eq_of_le hle with h | heq
        · exact h
        · exfalso; apply hsy.2.2
          rw [← Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans (eJ y).1.2.symm)]; exact inf_le_left
      have := hHdim ▸ Submodule.finrank_mono hHle
      exact (Submodule.eq_of_le_of_finrank_eq hHle (by rw [hHdim]; omega)).symm
    have hxy_eq := Submodule.eq_of_le_of_finrank_eq (by rw [← hPy]; exact inf_le_inf_right _ hxP)
      ((finrank_inf_of_collinear ctx hcol).trans hHdim.symm)
    exact htx.2 (hxy_eq ▸ inf_le_left)
  -- `Top'` is nonempty (drop one basis vector of `H` inside `PiSub`):
  have hTop_ne : ∃ x₀ : Fin m, Top' x₀ := by
    obtain ⟨u0, hu0U, hu0H, hUeq⟩ := ts_exists_ext_vec inf_le_left (by rw [U.2, hHdim]; omega)
    obtain ⟨w0, hw0W, hw0H, hWeq⟩ := ts_exists_ext_vec inf_le_right (by rw [W.2, hHdim]; omega)
    have hHpos : 0 < Module.finrank K H := by omega
    let bH := Module.finBasis K H
    let i0 : Fin (Module.finrank K H) := ⟨0, hHpos⟩
    let H' : Submodule K V := Submodule.span K ((fun i : {i : Fin (Module.finrank K H) // i ≠ i0} => (bH i.1).1) '' Set.univ)
    have hH'_le : H' ≤ H := Submodule.span_le.2 (by rintro _ ⟨i, -, rfl⟩; exact (bH i.1).2)
    have hi0_not : (bH i0).1 ∉ H' := by
      intro hm
      have hle_map : H' ≤ (Submodule.span K (bH '' {i | i ≠ i0})).map H.subtype := by
        rw [Submodule.map_span]; apply Submodule.span_mono
        rintro _ ⟨i, -, rfl⟩; exact ⟨bH i.1, ⟨i.1, i.2, rfl⟩, rfl⟩
      obtain ⟨z, hz, hzeq⟩ := hle_map hm
      have h0 : bH.repr (bH i0) i0 = 0 := by
        rw [← Subtype.ext hzeq]
        refine Submodule.span_induction (p := fun y _ => bH.repr y i0 = 0) ?_ (by simp)
          (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) hz
        rintro _ ⟨i, hi, rfl⟩; have hne : i ≠ i0 := hi; simp [bH.repr_self, Finsupp.single_apply, hne]
      rw [bH.repr_self, Finsupp.single_eq_same] at h0; exact one_ne_zero h0
    have hH'_dim : Module.finrank K H' = j - 2 := by
      have hsup : H' ⊔ K ∙ (bH i0).1 = H := by
        refine le_antisymm (sup_le hH'_le ((Submodule.span_singleton_le_iff_mem _ _).2 (bH i0).2)) ?_
        intro v hv
        have hv_eq : v = ∑ i, (bH.repr ⟨v, hv⟩ i) • (bH i).1 := by
          have h1 := congrArg H.subtype (bH.sum_repr ⟨v, hv⟩)
          rw [map_sum] at h1; simpa [map_smul] using h1.symm
        rw [hv_eq]; refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        by_cases hi : i = i0
        · subst hi; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, hi⟩, trivial, rfl⟩)
      have := ts_finrank_sup_span_singleton hi0_not; rw [hsup, hHdim] at this; omega
    have hu0_not : u0 ∉ H' := fun h => hu0H (hH'_le h)
    have hw0_not : w0 ∉ H' ⊔ K ∙ u0 := fun hw' =>
      hw0H ⟨(sup_le (le_trans hH'_le inf_le_left) ((Submodule.span_singleton_le_iff_mem _ _).2 hu0U)) hw', hw0W⟩
    let X0 : Submodule K V := (H' ⊔ K ∙ u0) ⊔ K ∙ w0
    have hX0_dim : Module.finrank K X0 = j := by
      rw [ts_finrank_sup_span_singleton hw0_not, ts_finrank_sup_span_singleton hu0_not, hH'_dim]; omega
    have hX0_le : X0 ≤ PiSub :=
      sup_le (sup_le (le_trans hH'_le (le_trans inf_le_left le_sup_left))
        ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left hu0U)))
        ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_right hw0W))
    have hnotH : ¬ (H ≤ X0) := fun hHX => by
      have hU_le : U.1 ≤ X0 := hUeq ▸ sup_le hHX
        ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u0))))
      have hW_le : W.1 ≤ X0 := hWeq ▸ sup_le hHX
        ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w0)))
      have := Submodule.finrank_mono (sup_le hU_le hW_le)
      rw [hPdim, hX0_dim] at this; omega
    let x0 : Fin m := eJ.symm ⟨⟨X0, hX0_dim⟩, fun v hv => hPiTS.1 v (hX0_le hv),
      fun a ha b hb => hPiTS.2 a (hX0_le ha) b (hX0_le hb)⟩
    have hx0_eq : (eJ x0).1.1 = X0 := by simp [x0]
    have hx0_neU : x0 ≠ u := fun h => hnotH (by rw [← hx0_eq, h]; exact inf_le_left)
    have hx0_neW : x0 ≠ w := fun h => hnotH (by rw [← hx0_eq, h]; exact inf_le_right)
    have hx0C : x0 ∈ C := by
      rw [hC_iff, ← hadj, ← hadj]
      exact ⟨hP_clique u x0 hx0_neU.symm le_sup_left (hx0_eq ▸ hX0_le),
        hP_clique w x0 hx0_neW.symm le_sup_right (hx0_eq ▸ hX0_le)⟩
    exact ⟨x0, hx0C, hx0_eq ▸ hnotH⟩
  -- `Star'` contains two non-adjacent vertices:
  have hStar_nonclique : ∃ x₁ x₂ : Fin m, Star' x₁ ∧ Star' x₂ ∧ x₁ ≠ x₂ ∧ adj x₁ x₂ = false := by
    obtain ⟨v₁, v₂, hv1s, hv2s, hnp12, hv1P, hv2P, hPv1, hPv2⟩ :=
      ctx.exists_hyp_pair_in_perp PiSub (by rw [hPdim]; omega)
    obtain ⟨x₁, hx1⟩ := mkStarVert v₁ hv1s (fun h => hv1P (Submodule.mem_sup_left h.1)) hPv1
    obtain ⟨x₂, hx2⟩ := mkStarVert v₂ hv2s (fun h => hv2P (Submodule.mem_sup_left h.1)) hPv2
    have hmkS : ∀ (x : Fin m) (v : V), (eJ x).1.1 = H ⊔ K ∙ v → v ∉ PiSub → (∀ p ∈ PiSub, ctx.perp p v) → Star' x := by
      intro x v hx hvP hPv
      have hnotP : ¬ ((eJ x).1.1 ≤ PiSub) := fun h => hvP (h (hx ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
      have hPx : ∀ p ∈ PiSub, ∀ b ∈ (eJ x).1.1, ctx.perp p b := fun p hp b hb => by
        rw [hx] at hb; obtain ⟨h, hh, y, hy, rfl⟩ := Submodule.mem_sup.1 hb
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
        exact ctx.perp_add_right p h (c • v) (hPiTS.2 p hp h (Submodule.mem_sup_left hh.1))
          (ctx.perp_smul_right p c v (hPv p hp))
      exact ⟨hmemC_of_H x (fun h => hnotP (h ▸ le_sup_left)) (fun h => hnotP (h ▸ le_sup_right)) (hx ▸ le_sup_left) hPx,
        hx ▸ le_sup_left, hnotP⟩
    have hs1 := hmkS x₁ v₁ hx1 hv1P hPv1
    have hs2 := hmkS x₂ v₂ hx2 hv2P hPv2
    have hnot_adj : adj x₁ x₂ = false := by
      rw [Bool.eq_false_iff]; intro had; have hcol := (hadj x₁ x₂).1 had
      exact hnp12 (hcol.2.2 v₁ (hx1 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₁))
        v₂ (hx2 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₂)))
    have hne12 : x₁ ≠ x₂ := fun h => hnp12 (by
      subst h
      exact (eJ x₁).2.2 v₁ (hx1 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₁))
        v₂ (hx2 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₂)))
    exact ⟨x₁, x₂, hs1, hs2, hne12, hnot_adj⟩
  -- `P` is EXACTLY `P0`:
  have hP_iff : ∀ x : Fin m, x ∈ P ↔ P0 x := by
    intro x; simp only [P, List.mem_filter, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hxC, huniv⟩
      by_cases hH : H ≤ (eJ x).1.1
      · by_cases hPi : (eJ x).1.1 ≤ PiSub
        · exact ⟨hxC, hH, hPi⟩
        · exfalso; obtain ⟨t0, ht0⟩ := hTop_ne
          rcases huniv t0 ht0.1 with rfl | had
          · exact ht0.2 hH
          · have h1 := hno_cross t0 x ht0 ⟨hxC, hH, hPi⟩
            have h2 := (hadj t0 x).2 (isCollinearTS_symm ctx ((hadj x t0).1 had))
            rw [h2] at h1; exact Bool.noConfusion h1
      · exfalso; obtain ⟨s1, -, hs1, -, -, -⟩ := hStar_nonclique
        rcases huniv s1 hs1.1 with rfl | had
        · exact hH hs1.2.1
        · rw [hno_cross x s1 ⟨hxC, hH⟩ hs1] at had; exact Bool.noConfusion had
    · rintro ⟨hxC, hHx, hxP⟩
      refine ⟨hxC, fun y hyC => ?_⟩
      by_cases hxy : x = y
      · exact Or.inl hxy
      · right
        by_cases hHy : H ≤ (eJ y).1.1
        · exact (hadj x y).2 (ts_collinear_of_common_H ctx hHdim (fun h => hxy (eJ.injective (Subtype.ext h)))
            hHx hHy (fun a ha b hb => hC_perpP y hyC a (hxP ha) b hb)).1
        · exact hP_clique x y hxy hxP (hTop_le_P y ⟨hyC, hHy⟩)
  have hR_iff : ∀ x : Fin m, x ∈ R ↔ Top' x ∨ Star' x := fun x => by
    simp only [R, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, hP_iff, P0, Top', Star']; tauto
  -- `Star'` has diameter ≤ 2 in `adj`:
  have hStar_diam2 : ∀ x y : Fin m, Star' x → Star' y → x ≠ y →
      adj x y = true ∨ ∃ z : Fin m, Star' z ∧ adj x z = true ∧ adj z y = true := by
    intro x y hsx hsy hxy
    by_cases had : adj x y = true
    · exact Or.inl had
    · right
      obtain ⟨vx, hvxX, -, hXeq⟩ := ts_exists_ext_vec hsx.2.1 (by rw [(eJ x).1.2, hHdim]; omega)
      obtain ⟨vy, hvyY, -, hYeq⟩ := ts_exists_ext_vec hsy.2.1 (by rw [(eJ y).1.2, hHdim]; omega)
      let A : Submodule K V := (PiSub ⊔ K ∙ vx) ⊔ K ∙ vy
      have hdimA : Module.finrank K A ≤ j + 3 := by
        have h1 : Module.finrank K (PiSub ⊔ K ∙ vx : Submodule K V) ≤ j + 2 := by
          by_cases hm : vx ∈ PiSub
          · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hm), hPdim]; omega
          · rw [ts_finrank_sup_span_singleton hm, hPdim]
        by_cases hm2 : vy ∈ PiSub ⊔ K ∙ vx
        · rw [show A = PiSub ⊔ K ∙ vx from sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hm2)]; omega
        · rw [show A = (PiSub ⊔ K ∙ vx) ⊔ K ∙ vy from rfl, ts_finrank_sup_span_singleton hm2]; omega
      obtain ⟨vz, -, hvzs, -, -, hvzA, -, hAvz, -⟩ := ctx.exists_hyp_pair_in_perp A (by omega)
      have hvzP : vz ∉ PiSub := fun h => hvzA (Submodule.mem_sup_left (Submodule.mem_sup_left h))
      have hPvz : ∀ p ∈ PiSub, ctx.perp p vz := fun p hp => hAvz p (Submodule.mem_sup_left (Submodule.mem_sup_left hp))
      obtain ⟨z, hz⟩ := mkStarVert vz hvzs (fun h => hvzP (Submodule.mem_sup_left h.1)) hPvz
      have hnotPz : ¬ ((eJ z).1.1 ≤ PiSub) := fun h => hvzP (h (hz ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self vz)))
      have hPz_all : ∀ p ∈ PiSub, ∀ b ∈ (eJ z).1.1, ctx.perp p b := fun p hp b hb => by
        rw [hz] at hb; obtain ⟨h, hh, t, ht, rfl⟩ := Submodule.mem_sup.1 hb
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
        exact ctx.perp_add_right p h (c • vz) (hPiTS.2 p hp h (Submodule.mem_sup_left hh.1))
          (ctx.perp_smul_right p c vz (hPvz p hp))
      have hzStar : Star' z := ⟨hmemC_of_H z (fun h => hnotPz (h ▸ le_sup_left))
        (fun h => hnotPz (h ▸ le_sup_right)) (hz ▸ le_sup_left) hPz_all, hz ▸ le_sup_left, hnotPz⟩
      have had_of : ∀ (a : Fin m) (va : V), (eJ a).1.1 = H ⊔ K ∙ va → va ∈ A → adj a z = true := fun a va ha hva => by
        have hAle : (eJ a).1.1 ≤ A := ha ▸ sup_le (le_trans inf_le_left (le_trans le_sup_left (le_trans le_sup_left le_sup_left)))
          ((Submodule.span_singleton_le_iff_mem _ _).2 hva)
        have hne : a ≠ z := fun h => by
          subst h; exact hvzA (hAle (hz ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self vz)))
        exact (hadj a z).2 (ts_collinear_of_common_H ctx hHdim (fun h => hne (eJ.injective (Subtype.ext h)))
          (ha ▸ le_sup_left) (hz ▸ le_sup_left) (fun p hp q hq => by
            rw [hz] at hq; obtain ⟨h, hh, t, ht, rfl⟩ := Submodule.mem_sup.1 hq
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
            exact ctx.perp_add_right p h (c • vz) ((eJ a).2.2 p hp h (ha ▸ Submodule.mem_sup_left hh))
              (ctx.perp_smul_right p c vz (hAvz p (hAle hp))))).1
      have haxz := had_of x vx hXeq (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self vx)))
      have hayz := had_of y vy hYeq (Submodule.mem_sup_right (Submodule.mem_span_singleton_self vy))
      exact ⟨z, hzStar, haxz, (hadj z y).2 (isCollinearTS_symm ctx ((hadj y z).1 hayz))⟩
  -- Connected components of `GR` on `R` are `[Top', Star']` (or `[Star', Top']`):
  let GR : GraphData := ⟨R.length, fun i j => adj (R.get i) (R.get j)⟩
  let comps := (graphComponents GR).map fun comp => canonFinList (comp.map fun idx => R.get idx)
  have hR_nodup : R.Nodup := ((List.nodup_finRange m).filter _).filter _
  have hGR_sym : ∀ i j : Fin R.length, adj (R.get i) (R.get j) = adj (R.get j) (R.get i) := fun i j =>
    Bool.eq_iff_iff.2 (by rw [hadj, hadj]; exact ⟨isCollinearTS_symm ctx, isCollinearTS_symm ctx⟩)
  have hGR_reach_pres : ∀ i j : Fin R.length, GR.toGraph.Reachable i j → (Top' (R.get i) ↔ Top' (R.get j)) := by
    intro i j hreach
    obtain ⟨walk⟩ := hreach
    induction walk with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have had : adj (R.get a) (R.get b) = true := by
        rcases hab.2 with h | h; · exact h
        · rw [hGR_sym]; exact h
      have hsame : Top' (R.get a) ↔ Top' (R.get b) := by
        rcases (hR_iff (R.get a)).1 (List.get_mem R a) with haT | haS <;>
        rcases (hR_iff (R.get b)).1 (List.get_mem R b) with hbT | hbS
        · exact ⟨fun _ => hbT, fun _ => haT⟩
        · rw [hno_cross _ _ haT hbS] at had; exact Bool.noConfusion had
        · rw [hGR_sym, hno_cross _ _ hbT haS] at had; exact Bool.noConfusion had
        · exact ⟨fun h => absurd h.2 (not_not.2 haS.2.1), fun h => absurd h.2 (not_not.2 hbS.2.1)⟩
      exact hsame.trans ih
  have hTop_reach : ∀ i j : Fin R.length, Top' (R.get i) → Top' (R.get j) → GR.toGraph.Reachable i j := fun i j hi hj => by
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl i
    · have hne : R.get i ≠ R.get j := fun h => hij (Fin.ext ((List.Nodup.getElem_inj_iff hR_nodup).1 h))
      exact SimpleGraph.Adj.reachable ⟨hij, Or.inl (hP_clique _ _ hne (hTop_le_P _ hi) (hTop_le_P _ hj))⟩
  have hStar_reach : ∀ i j : Fin R.length, Star' (R.get i) → Star' (R.get j) → GR.toGraph.Reachable i j := fun i j hi hj => by
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl i
    · have hne : R.get i ≠ R.get j := fun h => hij (Fin.ext ((List.Nodup.getElem_inj_iff hR_nodup).1 h))
      rcases hStar_diam2 (R.get i) (R.get j) hi hj hne with had | ⟨z, hzS, hxz, hzy⟩
      · exact SimpleGraph.Adj.reachable ⟨hij, Or.inl had⟩
      · let k : Fin R.length := ⟨R.idxOf z, List.idxOf_lt_length_of_mem ((hR_iff z).2 (Or.inr hzS))⟩
        have hk : R.get k = z := List.getElem_idxOf _
        have hik : i ≠ k := fun h => by
          subst h; rw [hk] at hxz; exact ((hadj z z).1 hxz).1 rfl
        have hkj : k ≠ j := fun h => by
          subst h; rw [hk] at hzy; exact ((hadj z z).1 hzy).1 rfl
        exact (SimpleGraph.Adj.reachable (show GR.toGraph.Adj i k from
            ⟨hik, Or.inl (by change adj (R.get i) (R.get k) = true; rw [hk]; exact hxz)⟩)).trans
          (SimpleGraph.Adj.reachable (show GR.toGraph.Adj k j from
            ⟨hkj, Or.inl (by change adj (R.get k) (R.get j) = true; rw [hk]; exact hzy)⟩))
  obtain ⟨t0, ht0⟩ := hTop_ne
  obtain ⟨s1v, s2v, hs1v, hs2v, hs12ne, hs12nadj⟩ := hStar_nonclique
  let iT : Fin R.length := ⟨R.idxOf t0, List.idxOf_lt_length_of_mem ((hR_iff t0).2 (Or.inl ht0))⟩
  let iS : Fin R.length := ⟨R.idxOf s1v, List.idxOf_lt_length_of_mem ((hR_iff s1v).2 (Or.inr hs1v))⟩
  have hiT : R.get iT = t0 := List.getElem_idxOf _
  have hiS : R.get iS = s1v := List.getElem_idxOf _
  obtain ⟨cT, hcT, hiTcT⟩ := graphComponents_cover GR iT
  obtain ⟨cS, hcS, hiScS⟩ := graphComponents_cover GR iS
  let topL := canonFinList (cT.map fun idx => R.get idx)
  let starL := canonFinList (cS.map fun idx => R.get idx)
  have htopL_iff : ∀ x : Fin m, x ∈ topL ↔ Top' x := fun x => by
    rw [show (x ∈ topL) ↔ x ∈ cT.map (fun idx => R.get idx) from by
      have := congrArg (x ∈ ·) (canonFinList_toFinset (cT.map fun idx => R.get idx))
      simpa [topL, List.mem_toFinset] using this, List.mem_map]
    constructor
    · rintro ⟨idx, hidx, rfl⟩
      exact (hGR_reach_pres iT idx ((graphComponents_same_iff GR iT idx).1 ⟨cT, hcT, hiTcT, hidx⟩)).1 (hiT ▸ ht0)
    · intro hxT
      let idx : Fin R.length := ⟨R.idxOf x, List.idxOf_lt_length_of_mem ((hR_iff x).2 (Or.inl hxT))⟩
      have hidx : R.get idx = x := List.getElem_idxOf _
      obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff GR iT idx).2 (hTop_reach iT idx (hiT ▸ ht0) (hidx ▸ hxT))
      exact ⟨idx, (graphComponents_disjoint GR c' hc' cT hcT iT h1' hiTcT) ▸ h2', hidx⟩
  have hstarL_iff : ∀ x : Fin m, x ∈ starL ↔ Star' x := fun x => by
    rw [show (x ∈ starL) ↔ x ∈ cS.map (fun idx => R.get idx) from by
      have := congrArg (x ∈ ·) (canonFinList_toFinset (cS.map fun idx => R.get idx))
      simpa [starL, List.mem_toFinset] using this, List.mem_map]
    constructor
    · rintro ⟨idx, hidx, rfl⟩
      have hr := (graphComponents_same_iff GR iS idx).1 ⟨cS, hcS, hiScS, hidx⟩
      rcases (hR_iff (R.get idx)).1 (List.get_mem R idx) with hT | hS
      · exact absurd (hiS ▸ hs1v.2.1) ((hGR_reach_pres iS idx hr).2 hT).2
      · exact hS
    · intro hxS
      let idx : Fin R.length := ⟨R.idxOf x, List.idxOf_lt_length_of_mem ((hR_iff x).2 (Or.inr hxS))⟩
      have hidx : R.get idx = x := List.getElem_idxOf _
      obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff GR iS idx).2 (hStar_reach iS idx (hiS ▸ hs1v) (hidx ▸ hxS))
      exact ⟨idx, (graphComponents_disjoint GR c' hc' cS hcS iS h1' hiScS) ▸ h2', hidx⟩
  have htop_clique : isCliqueAdj adj topL = true := by
    simp only [isCliqueAdj, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, htopL_iff]
    intro x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (hP_clique x y hxy (hTop_le_P x hx) (hTop_le_P y hy))
  have hstar_nclique : isCliqueAdj adj starL = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [isCliqueAdj, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, hstarL_iff] at h
    rcases h s1v hs1v s2v hs2v with rfl | had
    · exact hs12ne rfl
    · rw [hs12nadj] at had; exact Bool.noConfusion had
  have hcTS_ne : cT ≠ cS := fun h =>
    ((hGR_reach_pres iT iS ((graphComponents_same_iff GR iT iS).1 ⟨cT, hcT, hiTcT, h ▸ hiScS⟩)).1 (hiT ▸ ht0)).2 (hiS ▸ hs1v.2.1)
  have hgc_mem : ∀ c ∈ graphComponents GR, c = cT ∨ c = cS := fun c hc => by
    obtain ⟨idx, hidx⟩ := List.exists_mem_of_ne_nil c (graphComponents_nonempty GR c hc)
    rcases (hR_iff (R.get idx)).1 (List.get_mem R idx) with hT | hS
    · obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff GR iT idx).2 (hTop_reach iT idx (hiT ▸ ht0) hT)
      exact Or.inl ((graphComponents_disjoint GR c hc c' hc' idx hidx h2').trans
        (graphComponents_disjoint GR c' hc' cT hcT iT h1' hiTcT))
    · obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff GR iS idx).2 (hStar_reach iS idx (hiS ▸ hs1v) hS)
      exact Or.inr ((graphComponents_disjoint GR c hc c' hc' idx hidx h2').trans
        (graphComponents_disjoint GR c' hc' cS hcS iS h1' hiScS))
  have hgc_nodup : (graphComponents GR).Nodup := by
    have hrep : (compReps GR).Nodup := (List.nodup_finRange GR.N).filter _
    rw [graphComponents_eq, List.nodup_map_iff_inj_on hrep]
    intro a ha b hb hEq
    have h12 : GR.toGraph.Reachable a b :=
      (mem_compBlock_iff GR a b).1 (hEq ▸ (mem_compBlock_iff GR b b).2 (SimpleGraph.Reachable.refl b))
    rw [mem_compReps_iff] at ha hb
    exact Fin.ext (le_antisymm (ha b h12) (hb a h12.symm))
  have hgc_eq : graphComponents GR = [cT, cS] ∨ graphComponents GR = [cS, cT] := by
    cases hgc : graphComponents GR with
    | nil => rw [hgc] at hcT; cases hcT
    | cons a l =>
      cases l with
      | nil => rw [hgc] at hcT hcS; exact absurd ((List.mem_singleton.1 hcT).trans (List.mem_singleton.1 hcS).symm) hcTS_ne
      | cons b l' =>
        cases l' with
        | nil =>
          rw [hgc] at hcT hcS
          rcases List.mem_cons.1 hcT with rfl | hTb
          · rcases List.mem_cons.1 hcS with h | hSb
            · exact absurd h.symm hcTS_ne
            · rw [List.mem_singleton.1 hSb]; exact Or.inl rfl
          · rw [List.mem_singleton.1 hTb]
            rcases List.mem_cons.1 hcS with rfl | hSb
            · exact Or.inr rfl
            · exact absurd ((List.mem_singleton.1 hTb).trans (List.mem_singleton.1 hSb).symm) hcTS_ne
        | cons c rest =>
          exfalso; rw [hgc] at hgc_nodup
          have hnd1 := List.nodup_cons.1 hgc_nodup; have hnd2 := List.nodup_cons.1 hnd1.2
          have hab : a ≠ b := fun h => hnd1.1 (by simp [h])
          have hac : a ≠ c := fun h => hnd1.1 (by simp [h])
          have hbc : b ≠ c := fun h => hnd2.1 (by simp [h])
          rcases hgc_mem a (by rw [hgc]; simp) with rfl | rfl <;>
          rcases hgc_mem b (by rw [hgc]; simp) with h1 | h1 <;>
          rcases hgc_mem c (by rw [hgc]; simp) with h2 | h2 <;>
          first | exact hab h1.symm | exact hac h2.symm | exact hbc (h1.trans h2.symm)
  have hcliques : comps.filter (isCliqueAdj adj) = [topL] := by
    rcases hgc_eq with h | h
    · have h1 : comps = [topL, starL] := by simp [comps, h, topL, starL]
      rw [h1]; simp [htop_clique, hstar_nclique]
    · have h1 : comps = [starL, topL] := by simp [comps, h, topL, starL]
      rw [h1]; simp [htop_clique, hstar_nclique]
  have hnoncliques : comps.filter (fun c => !(isCliqueAdj adj c)) = [starL] := by
    rcases hgc_eq with h | h
    · have h1 : comps = [topL, starL] := by simp [comps, h, topL, starL]
      rw [h1]; simp [htop_clique, hstar_nclique]
    · have h1 : comps = [starL, topL] := by simp [comps, h, topL, starL]
      rw [h1]; simp [htop_clique, hstar_nclique]
  refine ⟨canonFinList (u :: w :: P ++ starL), starL, ?_, ?_, ?_⟩
  · unfold starLocalOfEdge; simp only [huw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (match comps.filter (isCliqueAdj adj), comps.filter (fun c => !(isCliqueAdj adj c)) with
      | [_], [star'] => some (canonFinList (u :: w :: P ++ star'), star')
      | _, _ => none) = _
    rw [hcliques, hnoncliques]
  · intro x
    have hmem_can : x ∈ canonFinList (u :: w :: P ++ starL) ↔ x = u ∨ x = w ∨ x ∈ P ∨ x ∈ starL := by
      have := congrArg (x ∈ ·) (canonFinList_toFinset (u :: w :: P ++ starL))
      simpa [List.mem_toFinset] using this
    rw [hmem_can, hP_iff, hstarL_iff]
    constructor
    · rintro (rfl | rfl | hP0 | hS)
      · exact ⟨inf_le_left, fun p hp v hv => hPiTS.2 p hp v (Submodule.mem_sup_left hv)⟩
      · exact ⟨inf_le_right, fun p hp v hv => hPiTS.2 p hp v (Submodule.mem_sup_right hv)⟩
      · exact ⟨hP0.2.1, hC_perpP x hP0.1⟩
      · exact ⟨hS.2.1, hC_perpP x hS.1⟩
    · rintro ⟨hHx, hPx⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxw : x = w
        · exact Or.inr (Or.inl hxw)
        · have hxC := hmemC_of_H x hxu hxw hHx hPx
          by_cases hxP : (eJ x).1.1 ≤ PiSub
          · exact Or.inr (Or.inr (Or.inl ⟨hxC, hHx, hxP⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hxC, hHx, hxP⟩))
  · intro x; rw [hstarL_iff]
    constructor
    · intro hS; exact ⟨hS.2.1, hS.2.2, hC_perpP x hS.1⟩
    · rintro ⟨hHx, hnotP, hPx⟩
      exact ⟨hmemC_of_H x (fun h => hnotP (h ▸ le_sup_left)) (fun h => hnotP (h ▸ le_sup_right)) hHx hPx, hHx, hnotP⟩

/-- 3-step `starFullOfEdge` recovers the canonical star `Star(U ∩ W)` exactly (`2 ≤ j`). -/
theorem starFullOfEdge_complete_ctx {m j : ℕ} (hj2 : 2 ≤ j)
    (hd24 : 24 ≤ Module.finrank K V) (h3j6 : 3 * j + 6 ≤ Module.finrank K V)
    (eJ : Fin m ≃ {X : SubspaceK K V j // X ∈ TSOf ctx j})
    (adj : Fin m → Fin m → Bool)
    (hadj : ∀ x y : Fin m, adj x y = true ↔ IsCollinearTS ctx (eJ x).1 (eJ y).1)
    {u w : Fin m} (huw : adj u w = true) :
    let H : Submodule K V := (eJ u).1.1 ⊓ (eJ w).1.1
    ∃ S : List (Fin m),
      starFullOfEdge adj u w = some S ∧ S = canonFinList S ∧
      ∀ x : Fin m, x ∈ S ↔ H ≤ (eJ x).1.1 := by
  classical
  have h2j9 : 2 * j + 9 ≤ Module.finrank K V := by omega
  have hcolUW := (hadj u w).1 huw
  set U := (eJ u).1; set W := (eJ w).1
  set H : Submodule K V := U.1 ⊓ W.1
  set PiSub : Submodule K V := U.1 ⊔ W.1
  have hHdim : Module.finrank K H = j - 1 := finrank_inf_of_collinear ctx hcolUW
  have hPdim : Module.finrank K PiSub = j + 1 := hcolUW.2.1
  have hHs : ∀ v ∈ H, ctx.isSing v := fun v hv => (eJ u).2.1 v hv.1
  have hHp : ∀ a ∈ H, ∀ b ∈ H, ctx.perp a b := fun a ha b hb => (eJ u).2.2 a ha.1 b hb.1
  have hPiTS := ts_sup_isTS ctx (eJ u).2.1 (eJ u).2.2 (eJ w).2.1 (eJ w).2.2 hcolUW.2.2
  have hedgeH : ∀ x y : Fin m, x ≠ y → H ≤ (eJ x).1.1 → H ≤ (eJ y).1.1 →
      (∀ a ∈ (eJ x).1.1, ∀ b ∈ (eJ y).1.1, ctx.perp a b) →
      adj x y = true ∧ (eJ x).1.1 ⊓ (eJ y).1.1 = H := fun x y hxy hHx hHy hperp => by
    obtain ⟨hcol, hinf⟩ := ts_collinear_of_common_H ctx hHdim (fun h => hxy (eJ.injective (Subtype.ext h))) hHx hHy hperp
    exact ⟨(hadj x y).2 hcol, hinf⟩
  have hmkH : ∀ v : V, ctx.isSing v → v ∉ H → (∀ h ∈ H, ctx.perp h v) →
      ∃ x : Fin m, (eJ x).1.1 = H ⊔ K ∙ v := fun v hvs hvH hHv => by
    have hdim : Module.finrank K (H ⊔ K ∙ v : Submodule K V) = j := by
      rw [ts_finrank_sup_span_singleton hvH, hHdim]; omega
    exact ⟨eJ.symm ⟨⟨H ⊔ K ∙ v, hdim⟩, ts_sup_span_isTS ctx hHs hHp hvs hHv⟩, by simp⟩
  obtain ⟨s1, st', hloc1, hs1_iff, hst'_iff⟩ := starLocalOfEdge_complete_ctx ctx hj2 hd24 h3j6 eJ adj hadj huw
  have hmem_can : ∀ (L : List (Fin m)) (z : Fin m), z ∈ canonFinList L ↔ z ∈ L := fun L z => by
    have := congrArg (z ∈ ·) (canonFinList_toFinset L); simpa [List.mem_toFinset] using this
  set s2 := canonFinList (s1 ++ st'.flatMap fun z =>
    match starLocalOfEdge adj u z with | some (sz, _) => sz | none => [])
  set s3 := canonFinList (s2 ++ s2.flatMap fun x =>
    if x == u then []
    else match starLocalOfEdge adj u x with
      | some (_, stUX) => stUX.flatMap fun z =>
          match starLocalOfEdge adj x z with | some (sxz, _) => sxz | none => []
      | none => [])
  have hsf_eq : starFullOfEdge adj u w = some s3 := by unfold starFullOfEdge; rw [hloc1]; rfl
  have hs3_can : s3 = canonFinList s3 :=
    (canonFinList_eq_iff _ _).2 (by rw [canonFinList_toFinset])
  refine ⟨s3, hsf_eq, hs3_can, ?_⟩
  -- Characterize `s2 = U^⊥ ∩ Star(H)`:
  have hs2_iff : ∀ x : Fin m, x ∈ s2 ↔ H ≤ (eJ x).1.1 ∧ ∀ a ∈ U.1, ∀ b ∈ (eJ x).1.1, ctx.perp a b := by
    intro x; simp only [s2, hmem_can, List.mem_append, List.mem_flatMap]
    constructor
    · rintro (hx1 | ⟨z, hz, hxsz⟩)
      · obtain ⟨hH, hP⟩ := (hs1_iff x).1 hx1
        exact ⟨hH, fun a ha b hb => hP a (Submodule.mem_sup_left ha) b hb⟩
      · obtain ⟨hHz, hnotPz, hPz⟩ := (hst'_iff z).1 hz
        obtain ⟨huz, hinf_uz⟩ := hedgeH u z (fun h => hnotPz (h ▸ le_sup_left)) inf_le_left hHz
          (fun a ha b hb => hPz a (Submodule.mem_sup_left ha) b hb)
        obtain ⟨sz, _, hloc_uz, hsz_iff, -⟩ := starLocalOfEdge_complete_ctx ctx hj2 hd24 h3j6 eJ adj hadj huz
        rw [hloc_uz] at hxsz
        obtain ⟨hHx, hUZx⟩ := (hsz_iff x).1 hxsz
        exact ⟨hinf_uz ▸ hHx, fun a ha b hb => hUZx a (Submodule.mem_sup_left ha) b hb⟩
    · rintro ⟨hHx, hUx⟩
      by_cases hWx : ∀ a ∈ W.1, ∀ b ∈ (eJ x).1.1, ctx.perp a b
      · left; exact (hs1_iff x).2 ⟨hHx, fun p hp b hb => ts_perp_of_sup ctx (fun a ha => hUx a ha b hb) (fun a ha => hWx a ha b hb) p hp⟩
      · right
        obtain ⟨vx, -, -, hXeq⟩ := ts_exists_ext_vec hHx (by rw [(eJ x).1.2, hHdim]; omega)
        let A : Submodule K V := PiSub ⊔ K ∙ vx
        have hdimA : Module.finrank K A ≤ j + 2 := by
          by_cases hm : vx ∈ PiSub
          · rw [show A = PiSub from sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hm), hPdim]; omega
          · rw [show A = PiSub ⊔ K ∙ vx from rfl, ts_finrank_sup_span_singleton hm, hPdim]
        obtain ⟨vz, -, hvzs, -, -, hvzA, -, hAvz, -⟩ := ctx.exists_hyp_pair_in_perp A (by omega)
        have hvzP : vz ∉ PiSub := fun h => hvzA (Submodule.mem_sup_left h)
        have hPvz : ∀ p ∈ PiSub, ctx.perp p vz := fun p hp => hAvz p (Submodule.mem_sup_left hp)
        obtain ⟨z, hz⟩ := hmkH vz hvzs (fun h => hvzP (Submodule.mem_sup_left h.1)) (fun h hh => hPvz h (Submodule.mem_sup_left hh.1))
        have hPz_all : ∀ p ∈ PiSub, ∀ b ∈ (eJ z).1.1, ctx.perp p b := fun p hp b hb => by
          rw [hz] at hb; obtain ⟨h, hh, t, ht, rfl⟩ := Submodule.mem_sup.1 hb
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
          exact ctx.perp_add_right p h (c • vz) (hPiTS.2 p hp h (Submodule.mem_sup_left hh.1))
            (ctx.perp_smul_right p c vz (hPvz p hp))
        have hzst' : z ∈ st' := (hst'_iff z).2 ⟨hz ▸ le_sup_left,
          fun h => hvzP (h (hz ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self vz))), hPz_all⟩
        have huz_ne : u ≠ z := fun h => by
          subst h; exact hvzP (Submodule.mem_sup_left (hz ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self vz)))
        obtain ⟨huz, hinf_uz⟩ := hedgeH u z huz_ne inf_le_left (hz ▸ le_sup_left)
          (fun a ha b hb => hPz_all a (Submodule.mem_sup_left ha) b hb)
        obtain ⟨sz, _, hloc_uz, hsz_iff, -⟩ := starLocalOfEdge_complete_ctx ctx hj2 hd24 h3j6 eJ adj hadj huz
        refine ⟨z, hzst', ?_⟩; rw [hloc_uz]; apply (hsz_iff x).2
        refine ⟨hinf_uz.symm ▸ hHx, fun p hp b hb => ts_perp_of_sup ctx (fun a ha => hUx a ha b hb) (fun a ha => ?_) p hp⟩
        rw [hz] at ha; obtain ⟨h, hh, t, ht, rfl⟩ := Submodule.mem_sup.1 ha
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
        have hvb : ctx.perp vz b := by
          rw [hXeq] at hb; obtain ⟨h', hh', t', ht', rfl⟩ := Submodule.mem_sup.1 hb
          obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 ht'
          exact ctx.perp_add_right vz h' (c' • vx)
            ((ctx.perp_comm h' vz).1 (hPvz h' (Submodule.mem_sup_left hh'.1)))
            (ctx.perp_smul_right vz c' vx ((ctx.perp_comm vx vz).1 (hAvz vx (Submodule.mem_sup_right (Submodule.mem_span_singleton_self vx)))))
        rw [ctx.perp_comm]
        exact ctx.perp_add_right b h (c • vz) ((ctx.perp_comm h b).1 (hUx h hh.1 b hb))
          (ctx.perp_smul_right b c vz ((ctx.perp_comm vz b).1 hvb))
  -- Characterize `s3 = Star(H)`:
  intro y; simp only [s3, hmem_can, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (hy2 | ⟨x, hx2, hyx⟩)
    · exact ((hs2_iff y).1 hy2).1
    · by_cases hxu : x = u
      · simp [hxu] at hyx
      · simp only [beq_iff_eq, hxu, ↓reduceIte] at hyx
        obtain ⟨hHx, hUx⟩ := (hs2_iff x).1 hx2
        obtain ⟨hux, hinf_ux⟩ := hedgeH u x (Ne.symm hxu) inf_le_left hHx hUx
        obtain ⟨_, stUX, hloc_ux, -, hstUX_iff⟩ := starLocalOfEdge_complete_ctx ctx hj2 hd24 h3j6 eJ adj hadj hux
        rw [hloc_ux] at hyx; dsimp only at hyx
        obtain ⟨z, hzUX, hyz⟩ := List.mem_flatMap.1 hyx
        obtain ⟨hHz', hnotUX, hUXz⟩ := (hstUX_iff z).1 hzUX
        obtain ⟨hxz, hinf_xz⟩ := hedgeH x z (fun h => hnotUX (h ▸ le_sup_right)) hHx (hinf_ux ▸ hHz')
          (fun a ha b hb => hUXz a (Submodule.mem_sup_right ha) b hb)
        obtain ⟨sxz, _, hloc_xz, hsxz_iff, -⟩ := starLocalOfEdge_complete_ctx ctx hj2 hd24 h3j6 eJ adj hadj hxz
        rw [hloc_xz] at hyz; exact hinf_xz ▸ ((hsxz_iff y).1 hyz).1
  · intro hHy
    by_cases hUy : ∀ a ∈ U.1, ∀ b ∈ (eJ y).1.1, ctx.perp a b
    · exact Or.inl ((hs2_iff y).2 ⟨hHy, hUy⟩)
    · right
      obtain ⟨vy, -, -, hYeq⟩ := ts_exists_ext_vec hHy (by rw [(eJ y).1.2, hHdim]; omega)
      let A1 : Submodule K V := U.1 ⊔ K ∙ vy
      have hdimA1 : Module.finrank K A1 ≤ j + 1 := by
        by_cases hm : vy ∈ U.1
        · rw [show A1 = U.1 from sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hm), U.2]; omega
        · rw [show A1 = U.1 ⊔ K ∙ vy from rfl, ts_finrank_sup_span_singleton hm, U.2]
      obtain ⟨vx, -, hvxs, -, -, hvxA1, -, hA1vx, -⟩ := ctx.exists_hyp_pair_in_perp A1 (by omega)
      have hvxU : vx ∉ U.1 := fun h => hvxA1 (Submodule.mem_sup_left h)
      obtain ⟨x, hx⟩ := hmkH vx hvxs (fun h => hvxU h.1) (fun h hh => hA1vx h (Submodule.mem_sup_left hh.1))
      have hUx_all : ∀ a ∈ U.1, ∀ b ∈ (eJ x).1.1, ctx.perp a b := fun a ha b hb => by
        rw [hx] at hb; obtain ⟨h, hh, t, ht, rfl⟩ := Submodule.mem_sup.1 hb
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
        exact ctx.perp_add_right a h (c • vx) ((eJ u).2.2 a ha h hh.1)
          (ctx.perp_smul_right a c vx (hA1vx a (Submodule.mem_sup_left ha)))
      have hx2 : x ∈ s2 := (hs2_iff x).2 ⟨hx ▸ le_sup_left, hUx_all⟩
      have hxu : x ≠ u := fun h => by
        subst h; exact hvxU (hx ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self vx))
      obtain ⟨hux, hinf_ux⟩ := hedgeH u x (Ne.symm hxu) inf_le_left (hx ▸ le_sup_left) hUx_all
      obtain ⟨_, stUX, hloc_ux, -, hstUX_iff⟩ := starLocalOfEdge_complete_ctx ctx hj2 hd24 h3j6 eJ adj hadj hux
      let A2 : Submodule K V := A1 ⊔ K ∙ vx
      have hdimA2 : Module.finrank K A2 ≤ j + 2 := by
        rw [show A2 = A1 ⊔ K ∙ vx from rfl, ts_finrank_sup_span_singleton hvxA1]; omega
      obtain ⟨vz, -, hvzs, -, -, hvzA2, -, hA2vz, -⟩ := ctx.exists_hyp_pair_in_perp A2 (by omega)
      have hUX_le_A2 : U.1 ⊔ (eJ x).1.1 ≤ A2 :=
        sup_le (le_trans le_sup_left le_sup_left) (hx ▸ sup_le (le_trans inf_le_left (le_trans le_sup_left le_sup_left)) le_sup_right)
      have hvzUX : vz ∉ U.1 ⊔ (eJ x).1.1 := fun h => hvzA2 (hUX_le_A2 h)
      obtain ⟨z, hz⟩ := hmkH vz hvzs (fun h => hvzUX (Submodule.mem_sup_left h.1))
        (fun h hh => hA2vz h (hUX_le_A2 (Submodule.mem_sup_left hh.1)))
      have hUXTS := ts_sup_isTS ctx (eJ u).2.1 (eJ u).2.2 (eJ x).2.1 (eJ x).2.2 hUx_all
      have hUXz_all : ∀ p ∈ U.1 ⊔ (eJ x).1.1, ∀ b ∈ (eJ z).1.1, ctx.perp p b := fun p hp b hb => by
        rw [hz] at hb; obtain ⟨h, hh, t, ht, rfl⟩ := Submodule.mem_sup.1 hb
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
        exact ctx.perp_add_right p h (c • vz) (hUXTS.2 p hp h (Submodule.mem_sup_left hh.1))
          (ctx.perp_smul_right p c vz (hA2vz p (hUX_le_A2 hp)))
      have hzUX : z ∈ stUX := (hstUX_iff z).2 ⟨hinf_ux.symm ▸ (hz ▸ le_sup_left),
        fun h => hvzUX (h (hz ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self vz))), hUXz_all⟩
      have hxz_ne : x ≠ z := fun h => by
        subst h; exact hvzUX (Submodule.mem_sup_right (hz ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self vz)))
      obtain ⟨hxz, hinf_xz⟩ := hedgeH x z hxz_ne (hx ▸ le_sup_left) (hz ▸ le_sup_left)
        (fun a ha b hb => hUXz_all a (Submodule.mem_sup_right ha) b hb)
      obtain ⟨sxz, _, hloc_xz, hsxz_iff, -⟩ := starLocalOfEdge_complete_ctx ctx hj2 hd24 h3j6 eJ adj hadj hxz
      refine ⟨x, hx2, ?_⟩
      simp only [beq_iff_eq, hxu, ↓reduceIte, hloc_ux, List.mem_flatMap]
      refine ⟨z, hzUX, ?_⟩; rw [hloc_xz]; apply (hsxz_iff y).2
      refine ⟨hinf_xz.symm ▸ hHy, fun p hp b hb => ?_⟩
      have hperp_v : ∀ (v : V) (hv : ∀ q ∈ A1, ctx.perp q v), ctx.perp v b := fun v hv => by
        rw [hYeq] at hb; obtain ⟨h', hh', t', ht', rfl⟩ := Submodule.mem_sup.1 hb
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 ht'
        exact ctx.perp_add_right v h' (c' • vy)
          ((ctx.perp_comm h' v).1 (hv h' (Submodule.mem_sup_left hh'.1)))
          (ctx.perp_smul_right v c' vy ((ctx.perp_comm vy v).1 (hv vy (Submodule.mem_sup_right (Submodule.mem_span_singleton_self vy)))))
      have hXY : ∀ a ∈ (eJ x).1.1, ctx.perp a b := fun a ha => by
        rw [hx] at ha; obtain ⟨h, hh, t, ht, rfl⟩ := Submodule.mem_sup.1 ha
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
        rw [ctx.perp_comm]
        exact ctx.perp_add_right b h (c • vx) ((ctx.perp_comm h b).1 ((eJ y).2.2 h (hHy hh) b hb))
          (ctx.perp_smul_right b c vx ((ctx.perp_comm vx b).1 (hperp_v vx hA1vx)))
      have hZY : ∀ a ∈ (eJ z).1.1, ctx.perp a b := fun a ha => by
        rw [hz] at ha; obtain ⟨h, hh, t, ht, rfl⟩ := Submodule.mem_sup.1 ha
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
        rw [ctx.perp_comm]
        exact ctx.perp_add_right b h (c • vz) ((ctx.perp_comm h b).1 ((eJ y).2.2 h (hHy hh) b hb))
          (ctx.perp_smul_right b c vz ((ctx.perp_comm vz b).1 (hperp_v vz fun q hq => hA2vz q (Submodule.mem_sup_left hq))))
      exact ts_perp_of_sup ctx hXY hZY p hp

end BasicTS

end G4TSDescentCore

end GaloisGroups.E2E.Primitive
