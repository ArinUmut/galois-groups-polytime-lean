import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Action
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.ArtinSchreier
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.SpAction
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.OrbitGeom

/-!
# Family `G5` Master Orbit and Domain-Class Setup
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Setup`)

Proves `g5_orbit_setup`: given `spOmegaF ≤ G^e ≤ gammaSpOmegaF` (`2 ≤ f`, `3 ≤ m`,
`ε ∈ {1, -1}`) and `n^8 < |G|`, constructs seed tuples `(ω₂, ω₄)` whose `G`-orbits
yield `buildDomClasses = some ⟨M, B_dom, rep⟩` with `4 ≤ M ≤ n`, injective `inc`,
a bijection `φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2 * m) → _)` matching `buildPerpRel`
and `buildLineRel`, and carrying `PSp ≤ tr φ H_M`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

private noncomputable instance instFintypeGaloisField2Setup (e : ℕ) :
    Fintype (GaloisField 2 e) := Fintype.ofFinite _

private noncomputable instance instDecidableEqGaloisField2Setup (e : ℕ) :
    DecidableEq (GaloisField 2 e) := Classical.decEq _

private theorem char2_vec_add_self {K : Type*} [Field K] [CharP K 2] {k : ℕ} (v : Fin k → K) :
    v + v = 0 := by
  ext i; exact CharTwo.add_self_eq_zero _

private theorem card_galoisField2_setup {f : ℕ} (hf : 1 ≤ f) :
    Fintype.card (GaloisField 2 f) = 2 ^ f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 f (by omega))

/-! ## 1. Seed tuple construction and orbit characterization -/

private theorem g5_setup_orbits {n f m : ℕ} {ε : ℤ}
    (hPrimLit : PrimitiveLiterature)
    (hf : 2 ≤ f) (hm : 3 ≤ m) (hε : ε = 1 ∨ ε = -1)
    {G : Subgroup (Perm (Fin n))} (hbig : n ^ 8 < Nat.card G)
    (e : Fin n ≃ OmegaEpsF (GaloisField 2 f) m ε)
    (hSp_le : spOmegaF (GaloisField 2 f) m ε ≤ G.map (Equiv.permCongrHom e).toMonoidHom)
    (hG_le : G.map (Equiv.permCongrHom e).toMonoidHom ≤ gammaSpOmegaF (GaloisField 2 f) m ε) :
    5 ≤ m ∧
    ∃ (ω₂ : Fin 2 ↪ Fin n) (ω₄ : Fin 4 ↪ Fin n),
      ∀ (O₂ : List (Fin 2 ↪ Fin n)) (O₄ : List (Fin 4 ↪ Fin n)),
        (∀ ω, ω ∈ O₂ ↔ ∃ g ∈ G, ω₂.trans g.toEmbedding = ω) →
        (∀ ω, ω ∈ O₄ ↔ ∃ g ∈ G, ω₄.trans g.toEmbedding = ω) →
        let E₀ := (O₂.map fun ω => (ω 0, ω 1)).eraseDups
        (∃ a b, (a, b) ∈ E₀) ∧ O₄ ≠ [] ∧
        (∀ a b : Fin n, (a, b) ∈ E₀ ↔
          ∃ u : Fin (2 * m) → GaloisField 2 f,
            u ≠ 0 ∧ (e a).1.1 u = 0 ∧ (e b).1 = quadShift (e a).1 u) ∧
        (∀ ω : Fin 4 ↪ Fin n, ω ∈ O₄ ↔
          ∃ u v : Fin (2 * m) → GaloisField 2 f,
            (∀ a b : GaloisField 2 f, a • u + b • v = 0 → a = 0 ∧ b = 0) ∧
            (e (ω 0)).1.1 u = 0 ∧ (e (ω 0)).1.1 v = 0 ∧ stdSympEven (GaloisField 2 f) m u v = 0 ∧
            (e (ω 1)).1 = quadShift (e (ω 0)).1 u ∧
            (e (ω 2)).1 = quadShift (e (ω 0)).1 v ∧
            (e (ω 3)).1 = quadShift (e (ω 0)).1 (u + v)) := by
  classical
  have hm5 : 5 ≤ m := five_le_of_n_pow_eight_lt hf hm hε e hG_le hbig
  let K := GaloisField 2 f
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hcardK : Fintype.card K = 2 ^ f := card_galoisField2_setup (by omega)
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  have hswap : ∀ x w : V, B x w = B w x := fun x w => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg]
  obtain ⟨P₀⟩ := exists_mem_OmegaEpsF (by omega) (by omega) hcardK hε (K := K) (m := m)
  have htop_nd : (⊤ : Submodule K V) ⊓ B.orthogonal ⊤ = ⊥ := by
    rw [top_inf_eq, eq_bot_iff]; intro x hx
    exact hB_nd.1 x fun y => by
      have := (LinearMap.BilinForm.mem_orthogonal_iff.1 hx) y trivial
      rwa [hswap] at this
  obtain ⟨u₀, -, f₀, -, hPu₀, -, hBuf₀⟩ := exists_hyperbolic_in_nondeg P₀.1 htop_nd
    (by rw [finrank_top, Module.finrank_fin_fun K]; omega)
  have hBuf₀' : B u₀ f₀ = 1 := hBuf₀
  have hu₀0 : u₀ ≠ 0 := fun h0 => one_ne_zero (by rw [← hBuf₀', h0, LinearMap.BilinForm.zero_left])
  let H0 : Submodule K (Fin (2 * m) → K) := Submodule.span K {u₀, f₀}
  have hH0_nd : H0 ⊓ B.orthogonal H0 = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxH, hxO⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hxH
    have h1 : B u₀ (a • u₀ + b • f₀) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hxO) u₀ (Submodule.subset_span (by simp))
    have h2 : B f₀ (a • u₀ + b • f₀) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hxO) f₀ (Submodule.subset_span (by simp))
    simp only [map_add, LinearMap.BilinForm.smul_right, hB_alt u₀, hB_alt f₀, hBuf₀', hswap f₀ u₀,
      mul_zero, mul_one, add_zero, zero_add] at h1 h2
    rw [h2, h1, zero_smul, zero_smul, add_zero]; rfl
  let W0 : Submodule K (Fin (2 * m) → K) := B.orthogonal H0
  have hW0_nd : W0 ⊓ B.orthogonal W0 = ⊥ := by
    rw [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_alt.isRefl, inf_comm]; exact hH0_nd
  have hW0_dim : 4 ≤ Module.finrank K W0 := by
    have hW0_eq : Module.finrank K W0 = 2 * m - Module.finrank K H0 := by
      dsimp only [W0]; rw [LinearMap.BilinForm.finrank_orthogonal hB_nd, Module.finrank_fin_fun K]
    have hle : Module.finrank K H0 ≤ 2 :=
      (finrank_span_le_card (R := K) _).trans (by simp [Set.toFinset_insert]; exact Finset.card_insert_le _ _)
    rw [hW0_eq]; omega
  obtain ⟨v₀, hv₀W, f₁, hf₁W, hPv₀, -, hBvf₁⟩ := exists_hyperbolic_in_nondeg P₀.1 hW0_nd hW0_dim
  have hv₀0 : v₀ ≠ 0 := fun h0 => one_ne_zero (by rw [← hBvf₁, h0, LinearMap.BilinForm.zero_left])
  have hBu₀v₀ : B u₀ v₀ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hv₀W) u₀ (Submodule.subset_span (by simp))
  have hBf₀v₀ : B f₀ v₀ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hv₀W) f₀ (Submodule.subset_span (by simp))
  have hind₀ : ∀ a b : K, a • u₀ + b • v₀ = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have h1 := congrArg (B f₀) hab
    rw [map_zero, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
      hswap f₀ u₀, hBuf₀', hBf₀v₀, mul_one, mul_zero, add_zero] at h1
    subst h1; rw [zero_smul, zero_add] at hab
    exact ⟨rfl, (smul_eq_zero.1 hab).resolve_right hv₀0⟩
  have hPuv₀ : P₀.1.1 (u₀ + v₀) = 0 := by
    have hpol := congrArg (fun bb : LinearMap.BilinForm K V => bb u₀ v₀) P₀.1.2
    rw [QuadraticMap.polarBilin_apply_apply] at hpol
    rw [QuadraticMap.map_add P₀.1.1, hpol, hPu₀, hPv₀, hBu₀v₀]; ring
  let P₁ : OmegaEpsF K m ε := ⟨quadShift P₀.1 u₀, (quadShift_mem_OmegaEpsF_iff (by omega) (by omega) hcardK hε P₀ u₀).2 (by rw [hPu₀, trAS_zero])⟩
  let P₂ : OmegaEpsF K m ε := ⟨quadShift P₀.1 v₀, (quadShift_mem_OmegaEpsF_iff (by omega) (by omega) hcardK hε P₀ v₀).2 (by rw [hPv₀, trAS_zero])⟩
  let P₃ : OmegaEpsF K m ε := ⟨quadShift P₀.1 (u₀ + v₀), (quadShift_mem_OmegaEpsF_iff (by omega) (by omega) hcardK hε P₀ (u₀ + v₀)).2 (by rw [hPuv₀, trAS_zero])⟩
  have hP_ne01 : P₀ ≠ P₁ := fun h => hu₀0 (quadShift_inj P₀.1
    (show quadShift P₀.1 u₀ = quadShift P₀.1 0 by rw [quadShift_zero]; exact (congrArg Subtype.val h).symm))
  have hP_ne02 : P₀ ≠ P₂ := fun h => hv₀0 (quadShift_inj P₀.1
    (show quadShift P₀.1 v₀ = quadShift P₀.1 0 by rw [quadShift_zero]; exact (congrArg Subtype.val h).symm))
  have hP_ne03 : P₀ ≠ P₃ := fun h => by
    have h0 : u₀ + v₀ = 0 := quadShift_inj P₀.1
      (show quadShift P₀.1 (u₀ + v₀) = quadShift P₀.1 0 by rw [quadShift_zero]; exact (congrArg Subtype.val h).symm)
    exact one_ne_zero (hind₀ 1 1 (by simpa using h0)).1
  have hP_ne12 : P₁ ≠ P₂ := fun h => by
    have heq : u₀ = v₀ := quadShift_inj P₀.1 (congrArg Subtype.val h)
    have h0 : (1 : K) • u₀ + (1 : K) • v₀ = 0 := by rw [one_smul, one_smul, heq]; exact char2_vec_add_self v₀
    exact one_ne_zero (hind₀ 1 1 h0).1
  have hP_ne13 : P₁ ≠ P₃ := fun h => by
    have heq : u₀ = u₀ + v₀ := quadShift_inj P₀.1 (congrArg Subtype.val h)
    have h1 := congrArg (u₀ + ·) heq
    rw [char2_vec_add_self, ← add_assoc, char2_vec_add_self, zero_add] at h1
    exact hv₀0 h1.symm
  have hP_ne23 : P₂ ≠ P₃ := fun h => by
    have heq : v₀ = u₀ + v₀ := quadShift_inj P₀.1 (congrArg Subtype.val h)
    have h1 := congrArg (· + v₀) heq
    rw [char2_vec_add_self, add_assoc, char2_vec_add_self, add_zero] at h1
    exact hu₀0 h1.symm
  let ω₂ : Fin 2 ↪ Fin n :=
    ⟨![e.symm P₀, e.symm P₁], fun i j h => by
      fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
      · exact absurd (e.symm.injective h) hP_ne01
      · exact absurd (e.symm.injective h).symm hP_ne01⟩
  let ω₄ : Fin 4 ↪ Fin n :=
    ⟨![e.symm P₀, e.symm P₁, e.symm P₂, e.symm P₃], fun i j h => by
      fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] at h ⊢
      · exact absurd (e.symm.injective h) hP_ne01
      · exact absurd (e.symm.injective h) hP_ne02
      · exact absurd (e.symm.injective h) hP_ne03
      · exact absurd (e.symm.injective h).symm hP_ne01
      · exact absurd (e.symm.injective h) hP_ne12
      · exact absurd (e.symm.injective h) hP_ne13
      · exact absurd (e.symm.injective h).symm hP_ne02
      · exact absurd (e.symm.injective h).symm hP_ne12
      · exact absurd (e.symm.injective h) hP_ne23
      · exact absurd (e.symm.injective h).symm hP_ne03
      · exact absurd (e.symm.injective h).symm hP_ne13
      · exact absurd (e.symm.injective h).symm hP_ne23⟩
  refine ⟨hm5, ω₂, ω₄, fun O₂ O₄ hO₂ hO₄ => ?_⟩
  let E₀ := (O₂.map fun ω => (ω 0, ω 1)).eraseDups
  have hE₀_iff : ∀ a b : Fin n, (a, b) ∈ E₀ ↔
      ∃ u : V, u ≠ 0 ∧ (e a).1.1 u = 0 ∧ (e b).1 = quadShift (e a).1 u := by
    intro a b
    simp only [E₀, List.mem_eraseDups, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨ω, hω, rfl, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (hO₂ ω).1 hω
      let π : Perm (OmegaEpsF K m ε) := Equiv.permCongr e g
      obtain ⟨gv, σ, c, hc, ha, hs, hb, hact⟩ := hG_le ⟨g, hg, rfl⟩
      have hsh := gammaSp_shift_eq hc ha hs hb hact (π := π)
      let d := (frob2Equiv K).symm c⁻¹
      have he0 : e ((ω₂.trans g.toEmbedding) 0) = π P₀ := by
        change e (g (e.symm P₀)) = π P₀; simp [π, Equiv.permCongr_apply]
      have he1 : e ((ω₂.trans g.toEmbedding) 1) = π P₁ := by
        change e (g (e.symm P₁)) = π P₁; simp [π, Equiv.permCongr_apply]
      rw [he0, he1]
      refine ⟨d • gv u₀, fun h0 => hu₀0 (gv.injective (by
        have hgv0 : gv 0 = 0 := by have := hs 0 0; simpa using this
        rw [hgv0]; exact (smul_eq_zero.1 h0).resolve_left hsh.1)), ?_, ?_⟩
      · rw [hsh.2.2.2.1 P₀ u₀, hPu₀, map_zero]
      · exact hsh.2.2.1 P₀ P₁ u₀ rfl
    · rintro ⟨u, hu0, hau, hbu⟩
      obtain ⟨π, hπ_sp, hπ0, hπ1⟩ := spOmegaF_trans_isoEdge (by omega) hm hcardK hε hPrimLit.wittGeneral
        (P₂ := P₁) hu₀0 hu0 hPu₀ hau rfl hbu
      obtain ⟨g, hg, hg_eq⟩ := hSp_le hπ_sp
      refine ⟨ω₂.trans g.toEmbedding, (hO₂ _).2 ⟨g, hg, rfl⟩, ?_, ?_⟩
      · apply e.injective
        change e (g (e.symm P₀)) = e a
        have := Equiv.congr_fun hg_eq P₀; simpa [Equiv.permCongr_apply, hπ0] using this
      · apply e.injective
        change e (g (e.symm P₁)) = e b
        have := Equiv.congr_fun hg_eq P₁; simpa [Equiv.permCongr_apply, hπ1] using this
  have hO₄_iff : ∀ ω : Fin 4 ↪ Fin n, ω ∈ O₄ ↔
      ∃ u v : V, (∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0) ∧
        (e (ω 0)).1.1 u = 0 ∧ (e (ω 0)).1.1 v = 0 ∧ B u v = 0 ∧
        (e (ω 1)).1 = quadShift (e (ω 0)).1 u ∧
        (e (ω 2)).1 = quadShift (e (ω 0)).1 v ∧
        (e (ω 3)).1 = quadShift (e (ω 0)).1 (u + v) := by
    intro ω
    constructor
    · intro hω
      obtain ⟨g, hg, rfl⟩ := (hO₄ ω).1 hω
      let π : Perm (OmegaEpsF K m ε) := Equiv.permCongr e g
      obtain ⟨gv, σ, c, hc, ha, hs, hb, hact⟩ := hG_le ⟨g, hg, rfl⟩
      have hsh := gammaSp_shift_eq hc ha hs hb hact (π := π)
      let d := (frob2Equiv K).symm c⁻¹
      have he0 : e ((ω₄.trans g.toEmbedding) 0) = π P₀ := by
        change e (g (e.symm P₀)) = π P₀; simp [π, Equiv.permCongr_apply]
      have he1 : e ((ω₄.trans g.toEmbedding) 1) = π P₁ := by
        change e (g (e.symm P₁)) = π P₁; simp [π, Equiv.permCongr_apply]
      have he2 : e ((ω₄.trans g.toEmbedding) 2) = π P₂ := by
        change e (g (e.symm P₂)) = π P₂; simp [π, Equiv.permCongr_apply]
      have he3 : e ((ω₄.trans g.toEmbedding) 3) = π P₃ := by
        change e (g (e.symm P₃)) = π P₃; simp [π, Equiv.permCongr_apply]
      rw [he0, he1, he2, he3]
      refine ⟨d • gv u₀, d • gv v₀, hsh.2.2.2.2.2 u₀ v₀ hind₀,
        by rw [hsh.2.2.2.1 P₀ u₀, hPu₀, map_zero],
        by rw [hsh.2.2.2.1 P₀ v₀, hPv₀, map_zero],
        by rw [hsh.2.2.2.2.1 u₀ v₀, hBu₀v₀, map_zero],
        hsh.2.2.1 P₀ P₁ u₀ rfl, hsh.2.2.1 P₀ P₂ v₀ rfl, ?_⟩
      have h3 := hsh.2.2.1 P₀ P₃ (u₀ + v₀) rfl
      rwa [ha, smul_add] at h3
    · rintro ⟨u, v, hind, hu, hv, hBuv, h1, h2, h3⟩
      obtain ⟨π, hπ_sp, hπ0, hπ1, hπ2, hπ3⟩ := spOmegaF_trans_para4 (by omega) hm hcardK hε
        hPrimLit.wittGeneral (P₂ := P₁) (P₃ := P₂) (P₄ := P₃)
        hind₀ hind hPu₀ hPv₀ hBu₀v₀ hu hv hBuv rfl rfl rfl h1 h2 h3
      obtain ⟨g, hg, hg_eq⟩ := hSp_le hπ_sp
      refine (hO₄ ω).2 ⟨g, hg, ?_⟩
      apply Function.Embedding.ext; intro i; apply e.injective
      have hact : ∀ P, e (g (e.symm P)) = π P := fun P => by
        have := Equiv.congr_fun hg_eq P; simpa [Equiv.permCongr_apply] using this
      fin_cases i
      · change e (g (e.symm P₀)) = e (ω 0); rw [hact, hπ0]
      · change e (g (e.symm P₁)) = e (ω 1); rw [hact, hπ1]
      · change e (g (e.symm P₂)) = e (ω 2); rw [hact, hπ2]
      · change e (g (e.symm P₃)) = e (ω 3); rw [hact, hπ3]
  have hmem0 : (e.symm P₀, e.symm P₁) ∈ E₀ := (hE₀_iff _ _).2 ⟨u₀, hu₀0, by simpa using hPu₀,
    by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  have hmem4 : ω₄ ∈ O₄ := (hO₄ ω₄).2 ⟨1, G.one_mem, by ext i; rfl⟩
  have hO4_ne : O₄ ≠ [] := fun h => by rw [h] at hmem4; cases hmem4
  exact ⟨⟨e.symm P₀, e.symm P₁, hmem0⟩, hO4_ne, hE₀_iff, hO₄_iff⟩

/-! ## 2. Self-pairedness of `E₀` and `S₃`-barycentric parallelogram test on `O₄` -/

private theorem g5_setup_self_bary {n f m : ℕ} {ε : ℤ}
    (e : Fin n ≃ OmegaEpsF (GaloisField 2 f) m ε)
    {E₀ : List (Fin n × Fin n)} {O₄ : List (Fin 4 ↪ Fin n)}
    (hE₀_nd : E₀.Nodup) (hE₀_ne : ∃ a b, (a, b) ∈ E₀) (hO₄_ne : O₄ ≠ [])
    (hE₀_iff : ∀ a b : Fin n, (a, b) ∈ E₀ ↔
      ∃ u : Fin (2 * m) → GaloisField 2 f,
        u ≠ 0 ∧ (e a).1.1 u = 0 ∧ (e b).1 = quadShift (e a).1 u)
    (hO₄_iff : ∀ ω : Fin 4 ↪ Fin n, ω ∈ O₄ ↔
      ∃ u v : Fin (2 * m) → GaloisField 2 f,
        (∀ a b : GaloisField 2 f, a • u + b • v = 0 → a = 0 ∧ b = 0) ∧
        (e (ω 0)).1.1 u = 0 ∧ (e (ω 0)).1.1 v = 0 ∧ stdSympEven (GaloisField 2 f) m u v = 0 ∧
        (e (ω 1)).1 = quadShift (e (ω 0)).1 u ∧
        (e (ω 2)).1 = quadShift (e (ω 0)).1 v ∧
        (e (ω 3)).1 = quadShift (e (ω 0)).1 (u + v)) :
    isSelfPairedOrb2 E₀ = true ∧ isBaryParaOrb4 E₀ O₄ = true := by
  classical
  let K := GaloisField 2 f
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  have hswap : ∀ x w : V, B x w = B w x := fun x w => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg]
  have hSelf : isSelfPairedOrb2 E₀ = true := by
    obtain ⟨a₀, b₀, hmem0⟩ := hE₀_ne
    have hneE₀ : E₀.isEmpty = false := by
      cases hE : E₀ with
      | nil => rw [hE] at hmem0; cases hmem0
      | cons _ _ => rfl
    simp only [isSelfPairedOrb2, Bool.and_eq_true, Bool.not_eq_true', hneE₀,
      decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq, true_and]
    refine ⟨hE₀_nd, fun p hp => ?_⟩
    obtain ⟨u, hu0, hpu, hqu⟩ := (hE₀_iff p.1 p.2).1 hp
    refine ⟨fun h12 => hu0 (quadShift_inj (e p.1).1
        (show quadShift (e p.1).1 u = quadShift (e p.1).1 0 by rw [quadShift_zero, ← hqu, h12])),
      (hE₀_iff p.2 p.1).2 ⟨u, hu0, ?_, ?_⟩⟩
    · rw [hqu, quadShift_apply, hpu, hB_alt u]; simp
    · rw [hqu, quadShift_add, char2_vec_add_self, quadShift_zero]
  have hBary : isBaryParaOrb4 E₀ O₄ = true := by
    rcases hO4_eq : O₄ with _ | ⟨ωh, tl⟩
    · exact absurd hO4_eq hO₄_ne
    · have hωh_mem : ωh ∈ O₄ := by rw [hO4_eq]; exact List.mem_cons_self
      obtain ⟨uh, vh, hindh, hhu, hhv, hBh, hh1, hh2, hh3⟩ := (hO₄_iff ωh).1 hωh_mem
      have hpair_ok : ∀ ω ∈ O₄, (ω 0, ω 1) ∈ E₀ ∧ (ω 0, ω 2) ∈ E₀ ∧ (ω 1, ω 2) ∈ E₀ ∧
          (ω 0, ω 3) ∈ E₀ ∧ (ω 1, ω 3) ∈ E₀ ∧ (ω 2, ω 3) ∈ E₀ := by
        intro ω hω
        obtain ⟨u, v, hind, hu, hv, hBuv, h1, h2, h3⟩ := (hO₄_iff ω).1 hω
        have hu0 : u ≠ 0 := fun h0 => one_ne_zero (hind 1 0 (by simp [h0])).1
        have hv0 : v ≠ 0 := fun h0 => one_ne_zero (hind 0 1 (by simp [h0])).2
        have huv0 : u + v ≠ 0 := fun h0 => one_ne_zero (hind 1 1 (by simpa using h0)).1
        have huvQ : (e (ω 0)).1.1 (u + v) = 0 := by
          have hpol := congrArg (fun bb : LinearMap.BilinForm K V => bb u v) (e (ω 0)).1.2
          rw [QuadraticMap.polarBilin_apply_apply] at hpol
          rw [QuadraticMap.map_add (e (ω 0)).1.1, hpol, hu, hv, hBuv]; ring
        refine ⟨(hE₀_iff _ _).2 ⟨u, hu0, hu, h1⟩, (hE₀_iff _ _).2 ⟨v, hv0, hv, h2⟩,
          (hE₀_iff _ _).2 ⟨u + v, huv0, ?_, ?_⟩,
          (hE₀_iff _ _).2 ⟨u + v, huv0, huvQ, h3⟩,
          (hE₀_iff _ _).2 ⟨v, hv0, ?_, ?_⟩,
          (hE₀_iff _ _).2 ⟨u, hu0, ?_, ?_⟩⟩
        · rw [h1, quadShift_apply, huvQ, map_add, hB_alt u, hBuv]; simp
        · rw [h1, h2, quadShift_add]; congr 1
          rw [← add_assoc, char2_vec_add_self, zero_add]
        · rw [h1, quadShift_apply, hv, hBuv]; simp
        · rw [h1, h3, quadShift_add]
        · rw [h2, quadShift_apply, hu, hswap v u, hBuv]; simp
        · rw [h2, h3, quadShift_add, add_comm u v]
      have hmk4 : ∀ a b c : Fin n, ∀ ua va : V,
          (∀ s t : K, s • ua + t • va = 0 → s = 0 ∧ t = 0) →
          (e a).1.1 ua = 0 → (e a).1.1 va = 0 → B ua va = 0 →
          (e b).1 = quadShift (e a).1 ua → (e c).1 = quadShift (e a).1 va →
          (e (ωh 3)).1 = quadShift (e a).1 (ua + va) →
          ∃ ω ∈ O₄, ω 0 = a ∧ ω 1 = b ∧ ω 2 = c := by
        intro a b c ua va hind ha1 ha2 hBa hb hc hd
        have hua0 : ua ≠ 0 := fun h0 => one_ne_zero (hind 1 0 (by simp [h0])).1
        have hva0 : va ≠ 0 := fun h0 => one_ne_zero (hind 0 1 (by simp [h0])).2
        have huva0 : ua + va ≠ 0 := fun h0 => one_ne_zero (hind 1 1 (by simpa using h0)).1
        have hab : a ≠ b := fun h => hua0 (quadShift_inj (e a).1
          (show quadShift (e a).1 ua = quadShift (e a).1 0 by rw [quadShift_zero, ← hb, h]))
        have hac : a ≠ c := fun h => hva0 (quadShift_inj (e a).1
          (show quadShift (e a).1 va = quadShift (e a).1 0 by rw [quadShift_zero, ← hc, h]))
        have had : a ≠ ωh 3 := fun h => huva0 (quadShift_inj (e a).1
          (show quadShift (e a).1 (ua + va) = quadShift (e a).1 0 by rw [quadShift_zero, ← hd, h]))
        have hbc : b ≠ c := fun h => by
          have heq : ua = va := quadShift_inj (e a).1 (by rw [← hb, ← hc, h])
          exact one_ne_zero (hind 1 1 (by rw [one_smul, one_smul, heq]; exact char2_vec_add_self va)).1
        have hbd : b ≠ ωh 3 := fun h => hva0 (by
          have heq : ua = ua + va := quadShift_inj (e a).1 (by rw [← hb, ← hd, h])
          have h1 := congrArg (ua + ·) heq
          rw [char2_vec_add_self, ← add_assoc, char2_vec_add_self, zero_add] at h1; exact h1.symm)
        have hcd : c ≠ ωh 3 := fun h => hua0 (by
          have heq : va = ua + va := quadShift_inj (e a).1 (by rw [← hc, ← hd, h])
          have h1 := congrArg (· + va) heq
          rw [char2_vec_add_self, add_assoc, char2_vec_add_self, add_zero] at h1; exact h1.symm)
        let ω : Fin 4 ↪ Fin n :=
          ⟨![a, b, c, ωh 3], fun i j h => by
            fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three] at h ⊢ <;>
              first | exact absurd h hab | exact absurd h hac | exact absurd h had
                    | exact absurd h.symm hab | exact absurd h hbc | exact absurd h hbd
                    | exact absurd h.symm hac | exact absurd h.symm hbc | exact absurd h hcd
                    | exact absurd h.symm had | exact absurd h.symm hbd | exact absurd h.symm hcd⟩
        exact ⟨ω, (hO₄_iff ω).2 ⟨ua, va, hind, ha1, ha2, hBa, hb, hc, hd⟩, rfl, rfl, rfl⟩
      have h_uv_Q : (e (ωh 0)).1.1 (uh + vh) = 0 := by
        have hpol := congrArg (fun bb : LinearMap.BilinForm K V => bb uh vh) (e (ωh 0)).1.2
        rw [QuadraticMap.polarBilin_apply_apply] at hpol
        rw [QuadraticMap.map_add (e (ωh 0)).1.1, hpol, hhu, hhv, hBh]; ring
      have hind_swap : ∀ s t : K, s • vh + t • uh = 0 → s = 0 ∧ t = 0 := fun s t h =>
        (hindh t s (by rw [add_comm]; exact h)).symm
      have hind_u_uv : ∀ s t : K, s • uh + t • (uh + vh) = 0 → s = 0 ∧ t = 0 := fun s t h => by
        have h1 : (s + t) • uh + t • vh = 0 := by rw [add_smul, add_assoc, ← smul_add]; exact h
        obtain ⟨hst, ht⟩ := hindh (s + t) t h1
        exact ⟨by rw [ht, add_zero] at hst; exact hst, ht⟩
      have hind_v_uv : ∀ s t : K, s • vh + t • (uh + vh) = 0 → s = 0 ∧ t = 0 := fun s t h => by
        have h1 : t • uh + (s + t) • vh = 0 := by rw [smul_add] at h; rw [add_smul]; abel_nf at h ⊢; exact h
        obtain ⟨ht, hst⟩ := hindh t (s + t) h1
        exact ⟨by rw [ht, add_zero] at hst; exact hst, ht⟩
      have hs3_1 : ∃ ω ∈ O₄, ω 0 = ωh 0 ∧ ω 1 = ωh 1 ∧ ω 2 = ωh 2 := ⟨ωh, hωh_mem, rfl, rfl, rfl⟩
      have hs3_2 : ∃ ω ∈ O₄, ω 0 = ωh 0 ∧ ω 1 = ωh 2 ∧ ω 2 = ωh 1 :=
        hmk4 _ _ _ vh uh hind_swap hhv hhu (by rw [hswap, hBh]) hh2 hh1 (by rw [add_comm vh uh]; exact hh3)
      have hs3_3 : ∃ ω ∈ O₄, ω 0 = ωh 1 ∧ ω 1 = ωh 0 ∧ ω 2 = ωh 2 :=
        hmk4 _ _ _ uh (uh + vh) hind_u_uv
          (by rw [hh1, quadShift_apply, hhu, hB_alt uh]; simp)
          (by rw [hh1, quadShift_apply, h_uv_Q, map_add, hB_alt uh, hBh]; simp)
          (by rw [map_add, hB_alt uh, hBh]; simp)
          (by rw [hh1, quadShift_add, char2_vec_add_self, quadShift_zero])
          (by rw [hh1, hh2, quadShift_add]; congr 1; rw [← add_assoc, char2_vec_add_self, zero_add])
          (by rw [hh1, hh3, quadShift_add]; congr 1; rw [← add_assoc, char2_vec_add_self, zero_add])
      have hs3_4 : ∃ ω ∈ O₄, ω 0 = ωh 1 ∧ ω 1 = ωh 2 ∧ ω 2 = ωh 0 :=
        hmk4 _ _ _ (uh + vh) uh (fun s t h => (hind_u_uv t s (by rw [add_comm]; exact h)).symm)
          (by rw [hh1, quadShift_apply, h_uv_Q, map_add, hB_alt uh, hBh]; simp)
          (by rw [hh1, quadShift_apply, hhu, hB_alt uh]; simp)
          (by rw [hswap, map_add, hB_alt uh, hBh]; simp)
          (by rw [hh1, hh2, quadShift_add]; congr 1; rw [← add_assoc, char2_vec_add_self, zero_add])
          (by rw [hh1, quadShift_add, char2_vec_add_self, quadShift_zero])
          (by rw [hh1, hh3, quadShift_add]; congr 1
              rw [add_comm (uh + vh) uh, ← add_assoc, char2_vec_add_self, zero_add])
      have hs3_5 : ∃ ω ∈ O₄, ω 0 = ωh 2 ∧ ω 1 = ωh 0 ∧ ω 2 = ωh 1 :=
        hmk4 _ _ _ vh (uh + vh) hind_v_uv
          (by rw [hh2, quadShift_apply, hhv, hB_alt vh]; simp)
          (by rw [hh2, quadShift_apply, h_uv_Q, map_add, hswap vh uh, hBh, hB_alt vh]; simp)
          (by rw [map_add, hswap vh uh, hBh, hB_alt vh]; simp)
          (by rw [hh2, quadShift_add, char2_vec_add_self, quadShift_zero])
          (by rw [hh2, hh1, quadShift_add]; congr 1
              rw [add_comm uh vh, ← add_assoc, char2_vec_add_self, zero_add])
          (by rw [hh2, hh3, quadShift_add]; congr 1; rw [← add_assoc, char2_vec_add_self, zero_add])
      have hs3_6 : ∃ ω ∈ O₄, ω 0 = ωh 2 ∧ ω 1 = ωh 1 ∧ ω 2 = ωh 0 :=
        hmk4 _ _ _ (uh + vh) vh (fun s t h => (hind_v_uv t s (by rw [add_comm]; exact h)).symm)
          (by rw [hh2, quadShift_apply, h_uv_Q, map_add, hswap vh uh, hBh, hB_alt vh]; simp)
          (by rw [hh2, quadShift_apply, hhv, hB_alt vh]; simp)
          (by rw [hswap, map_add, hswap vh uh, hBh, hB_alt vh]; simp)
          (by rw [hh2, hh1, quadShift_add]; congr 1
              rw [add_comm uh vh, ← add_assoc, char2_vec_add_self, zero_add])
          (by rw [hh2, quadShift_add, char2_vec_add_self, quadShift_zero])
          (by rw [hh2, hh3, quadShift_add]; congr 1
              rw [add_assoc uh vh vh, char2_vec_add_self, add_zero, add_comm])
      let Q₀ : QFormsOverF (stdSympEven K m) := (e (ωh 0)).1
      let shift0 : QFormsOverF (stdSympEven K m) → V := fun Q => (exists_unique_quadShift Q₀ Q).choose
      have hshift0_eq : ∀ Q, Q = quadShift Q₀ (shift0 Q) := fun Q => (exists_unique_quadShift Q₀ Q).choose_spec.1
      have hshift0_add : ∀ Q v, shift0 (quadShift Q v) = shift0 Q + v := fun Q v => by
        apply quadShift_inj Q₀
        rw [← hshift0_eq (quadShift Q v), ← quadShift_add, ← hshift0_eq Q]
      have hshift0_inj : Function.Injective shift0 := fun Q₁ Q₂ h => by
        rw [hshift0_eq Q₁, hshift0_eq Q₂, h]
      have hbary_vec : ∀ ω ∈ O₄,
          shift0 (e (ω 3)).1 =
          shift0 (e (ω 0)).1 + shift0 (e (ω 1)).1 + shift0 (e (ω 2)).1 := by
        intro ω hω
        obtain ⟨u, v, -, -, -, -, h1, h2, h3⟩ := (hO₄_iff ω).1 hω
        rw [h1, h2, h3, hshift0_add, hshift0_add, hshift0_add]
        let x0 := shift0 (e (ω 0)).1
        ext i; change x0 i + (u i + v i) = x0 i + (x0 i + u i) + (x0 i + v i)
        have hz : x0 i + x0 i = 0 := CharTwo.add_self_eq_zero _
        linear_combination -hz
      have huniq : ∀ ω ∈ O₄,
          ({ωh 0, ωh 1, ωh 2} : Finset (Fin n)) = {ω 0, ω 1, ω 2} → ω 3 = ωh 3 := by
        intro ω hω hset
        have hsum_eq : shift0 (e (ω 0)).1 + shift0 (e (ω 1)).1 + shift0 (e (ω 2)).1 =
            shift0 (e (ωh 0)).1 + shift0 (e (ωh 1)).1 + shift0 (e (ωh 2)).1 := by
          have hsum3 : ∀ τ : Fin 4 ↪ Fin n,
              ∑ x ∈ ({τ 0, τ 1, τ 2} : Finset (Fin n)), shift0 (e x).1 =
              shift0 (e (τ 0)).1 + shift0 (e (τ 1)).1 + shift0 (e (τ 2)).1 := fun τ => by
            have h01 : τ 0 ≠ τ 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (τ.injective h)
            have h02 : τ 0 ≠ τ 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (τ.injective h)
            have h12 : τ 1 ≠ τ 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (τ.injective h)
            rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
              Finset.sum_singleton]; abel
          rw [← hsum3 ω, ← hsum3 ωh, hset]
        have hvec := (hbary_vec ω hω).trans (hsum_eq.trans (hbary_vec ωh hωh_mem).symm)
        exact e.injective (Subtype.ext (hshift0_inj hvec))
      unfold isBaryParaOrb4
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
        beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨fun ω hω => ?_, ?_⟩, fun ω hω => ?_⟩
      · have hmem : ω ∈ O₄ := by rw [hO4_eq]; exact List.mem_cons.2 hω
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpair_ok ω hmem
        exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      · rintro t (rfl | rfl | rfl | rfl | rfl | rfl)
        · obtain ⟨ω, hω, h0, h1, h2⟩ := hs3_1; exact ⟨ω, by rw [← List.mem_cons, ← hO4_eq]; exact hω, ⟨h0, h1⟩, h2⟩
        · obtain ⟨ω, hω, h0, h1, h2⟩ := hs3_2; exact ⟨ω, by rw [← List.mem_cons, ← hO4_eq]; exact hω, ⟨h0, h1⟩, h2⟩
        · obtain ⟨ω, hω, h0, h1, h2⟩ := hs3_3; exact ⟨ω, by rw [← List.mem_cons, ← hO4_eq]; exact hω, ⟨h0, h1⟩, h2⟩
        · obtain ⟨ω, hω, h0, h1, h2⟩ := hs3_4; exact ⟨ω, by rw [← List.mem_cons, ← hO4_eq]; exact hω, ⟨h0, h1⟩, h2⟩
        · obtain ⟨ω, hω, h0, h1, h2⟩ := hs3_5; exact ⟨ω, by rw [← List.mem_cons, ← hO4_eq]; exact hω, ⟨h0, h1⟩, h2⟩
        · obtain ⟨ω, hω, h0, h1, h2⟩ := hs3_6; exact ⟨ω, by rw [← List.mem_cons, ← hO4_eq]; exact hω, ⟨h0, h1⟩, h2⟩
      · by_cases hs : (([ωh 0, ωh 1, ωh 2].all fun a => a == ω 0 || a == ω 1 || a == ω 2) &&
            ([ω 0, ω 1, ω 2].all fun a => a == ωh 0 || a == ωh 1 || a == ωh 2)) = true
        · right
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
            List.mem_cons, List.not_mem_nil, or_false] at hs
          have hset : ({ωh 0, ωh 1, ωh 2} : Finset (Fin n)) = {ω 0, ω 1, ω 2} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl)
              · rcases hs.1 _ (Or.inl rfl) with (h | h) | h <;> simp [h]
              · rcases hs.1 _ (Or.inr (Or.inl rfl)) with (h | h) | h <;> simp [h]
              · rcases hs.1 _ (Or.inr (Or.inr rfl)) with (h | h) | h <;> simp [h]
            · rintro (rfl | rfl | rfl)
              · rcases hs.2 _ (Or.inl rfl) with (h | h) | h <;> simp [h]
              · rcases hs.2 _ (Or.inr (Or.inl rfl)) with (h | h) | h <;> simp [h]
              · rcases hs.2 _ (Or.inr (Or.inr rfl)) with (h | h) | h <;> simp [h]
          exact huniq ω (by rw [hO4_eq]; exact List.mem_cons.2 hω) hset
        · left; exact Bool.eq_false_iff.2 hs
  exact ⟨hSelf, hBary⟩

/-! ## 3. Parallelogram-graph components, `buildDomClasses`, and `ℙ(V)` bijection -/

private theorem g5_setup_dom_bijection {n f m : ℕ} {ε : ℤ}
    (hLit : Literature) (hf : 2 ≤ f) (hm5 : 5 ≤ m) (hε : ε = 1 ∨ ε = -1)
    (e : Fin n ≃ OmegaEpsF (GaloisField 2 f) m ε)
    {E₀ : List (Fin n × Fin n)} {O₄ : List (Fin 4 ↪ Fin n)}
    (hE₀_nd : E₀.Nodup)
    (hE₀_iff : ∀ a b : Fin n, (a, b) ∈ E₀ ↔
      ∃ u : Fin (2 * m) → GaloisField 2 f,
        u ≠ 0 ∧ (e a).1.1 u = 0 ∧ (e b).1 = quadShift (e a).1 u)
    (hO₄_iff : ∀ ω : Fin 4 ↪ Fin n, ω ∈ O₄ ↔
      ∃ u v : Fin (2 * m) → GaloisField 2 f,
        (∀ a b : GaloisField 2 f, a • u + b • v = 0 → a = 0 ∧ b = 0) ∧
        (e (ω 0)).1.1 u = 0 ∧ (e (ω 0)).1.1 v = 0 ∧ stdSympEven (GaloisField 2 f) m u v = 0 ∧
        (e (ω 1)).1 = quadShift (e (ω 0)).1 u ∧
        (e (ω 2)).1 = quadShift (e (ω 0)).1 v ∧
        (e (ω 3)).1 = quadShift (e (ω 0)).1 (u + v)) :
    ∃ (M : ℕ) (B_dom : Fin M → List (Fin n)) (rep : Fin M → List (Fin n × Fin n)),
      buildDomClasses E₀ (graphComponents (edgeParaGraph E₀ O₄)) = some ⟨M, B_dom, rep⟩ ∧
      4 ≤ M ∧ M ≤ n ∧
      ((List.finRange n).map fun r =>
        canonFinList ((List.finRange M).filter fun y => decide (r ∈ B_dom y))).Nodup ∧
      ∃ φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f),
        (∀ k (P : OmegaEpsF (GaloisField 2 f) m ε), e.symm P ∈ B_dom k ↔ P.1.1 (φ k).rep = 0) ∧
        (∀ (k : Fin M) (a b : Fin n), (a, b) ∈ rep k ↔
          ∃ c : GaloisField 2 f, c ≠ 0 ∧ (e a).1.1 (φ k).rep = 0 ∧
            (e b).1 = quadShift (e a).1 (c • (φ k).rep)) := by
  classical
  let K := GaloisField 2 f
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hcardK : Fintype.card K = 2 ^ f := card_galoisField2_setup (by omega)
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  have hswap : ∀ x w : V, B x w = B w x := fun x w => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg]
  let Γ := edgeParaGraph E₀ O₄
  let comps := graphComponents Γ
  have hdiff_ex : ∀ p : Fin n × Fin n, p ∈ E₀ →
      ∃! u : V, (e p.2).1 = quadShift (e p.1).1 u := fun p _ =>
    exists_unique_quadShift (e p.1).1 (e p.2).1
  let diffE : Fin E₀.length → V := fun i => (hdiff_ex (E₀.get i) (List.get_mem E₀ i)).choose
  have hdiff_spec : ∀ i : Fin E₀.length,
      diffE i ≠ 0 ∧ (e (E₀.get i).1).1.1 (diffE i) = 0 ∧
      (e (E₀.get i).2).1 = quadShift (e (E₀.get i).1).1 (diffE i) := fun i => by
    have h1 := (hdiff_ex (E₀.get i) (List.get_mem E₀ i)).choose_spec.1
    obtain ⟨u, hu0, hpu, hqu⟩ := (hE₀_iff _ _).1 (List.get_mem E₀ i)
    have hueq : diffE i = u := quadShift_inj _ (h1.symm.trans hqu)
    rw [hueq]; exact ⟨hu0, hpu, hqu⟩
  have hreach_iff : ∀ i j : Fin Γ.N, Γ.toGraph.Reachable i j ↔ diffE i = diffE j := by
    intro i j
    have hadj_aux : ∀ a b : Fin Γ.N, Γ.adj a b = true → diffE a = diffE b := by
      intro a b h1
      simp only [Γ, edgeParaGraph, Bool.and_eq_true, List.any_eq_true,
        Bool.or_eq_true, beq_iff_eq] at h1
      obtain ⟨-, ω, hω, hmatch⟩ := h1
      obtain ⟨u, v, -, -, -, -, hω1, hω2, hω3⟩ := (hO₄_iff ω).1 hω
      rcases hmatch with ⟨⟨⟨h0, h1'⟩, h2'⟩, h3'⟩ | ⟨⟨⟨h0, h1'⟩, h2'⟩, h3'⟩
      · have ha_u : diffE a = u := quadShift_inj _ ((hdiff_spec a).2.2.symm.trans (by rw [← h0, ← h1', hω1]))
        have hb_u : diffE b = u := quadShift_inj _ ((hdiff_spec b).2.2.symm.trans (by
          rw [← h2', ← h3', hω2, hω3, quadShift_add, add_comm u v]))
        exact ha_u.trans hb_u.symm
      · have hb_u : diffE b = u := quadShift_inj _ ((hdiff_spec b).2.2.symm.trans (by rw [← h0, ← h1', hω1]))
        have ha_u : diffE a = u := quadShift_inj _ ((hdiff_spec a).2.2.symm.trans (by
          rw [← h2', ← h3', hω2, hω3, quadShift_add, add_comm u v]))
        exact ha_u.trans hb_u.symm
    have hadj_same : ∀ a b : Fin Γ.N, Γ.toGraph.Adj a b → diffE a = diffE b := fun a b hab => by
      rcases hab with ⟨-, h | h⟩
      · exact hadj_aux a b h
      · exact (hadj_aux b a h).symm
    constructor
    · intro hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | cons hab _ ih => exact (hadj_same _ _ hab).trans ih
    · intro hsame
      by_cases hij : i = j
      · subst hij; exact SimpleGraph.Reachable.refl i
      let u : V := diffE i
      have hPi_u : (e (E₀.get i).1).1.1 u = 0 := (hdiff_spec i).2.1
      have hPj_u : (e (E₀.get j).1).1.1 u = 0 := by
        change (e (E₀.get j).1).1.1 (diffE i) = 0; rw [hsame]; exact (hdiff_spec j).2.1
      have hPne : e (E₀.get i).1 ≠ e (E₀.get j).1 := fun h1 => hij ((List.nodup_iff_injective_get.1 hE₀_nd)
        (Prod.ext (e.injective h1) (e.injective (Subtype.ext (by
          rw [(hdiff_spec i).2.2, (hdiff_spec j).2.2, h1, hsame])))))
      obtain ⟨P', w₁, w₂, hP', hPj', hQw₁, hBuw₁, hind1, hP'w₂, hBuw₂, hind2⟩ :=
        two_step_connectivity_G5 (by omega) hm5 hcardK hε (hdiff_spec i).1 hPi_u hPj_u hPne
      have hP'u : P'.1.1 u = 0 := by
        rw [hP', quadShift_apply, hPi_u, hswap w₁ u, hBuw₁]; simp
      let P'2 : OmegaEpsF K m ε :=
        ⟨quadShift P'.1 u, (quadShift_mem_OmegaEpsF_iff (by omega) (by omega) hcardK hε P' u).2 (by rw [hP'u, trAS_zero])⟩
      have hmem_mid : (e.symm P', e.symm P'2) ∈ E₀ :=
        (hE₀_iff _ _).2 ⟨u, (hdiff_spec i).1, by simpa using hP'u,
          by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
      obtain ⟨k_nat, hk_lt, hk_get⟩ := List.getElem_of_mem hmem_mid
      let k : Fin Γ.N := ⟨k_nat, hk_lt⟩
      have hk_eq : E₀.get k = (e.symm P', e.symm P'2) := hk_get
      have hstep : ∀ a b : Fin Γ.N, ∀ w : V,
          diffE a = u → diffE b = u →
          (e (E₀.get b).1).1 = quadShift (e (E₀.get a).1).1 w →
          (e (E₀.get a).1).1.1 w = 0 → B u w = 0 →
          (∀ s t : K, s • u + t • w = 0 → s = 0 ∧ t = 0) →
          Γ.toGraph.Adj a b := by
        intro a b w hda hdb hbw haw hBuw hind_uw
        have hw0 : w ≠ 0 := fun h0 => one_ne_zero (hind_uw 0 1 (by simp [h0])).2
        have hab_ne : a ≠ b := fun h => hw0 (quadShift_inj _
          (show quadShift (e (E₀.get a).1).1 w = quadShift (e (E₀.get a).1).1 0 by
            rw [quadShift_zero, ← hbw, h]))
        have h1_eq : (e (E₀.get a).2).1 = quadShift (e (E₀.get a).1).1 u := by rw [← hda]; exact (hdiff_spec a).2.2
        have h3_eq : (e (E₀.get b).2).1 = quadShift (e (E₀.get a).1).1 (u + w) := by
          rw [(hdiff_spec b).2.2, hdb, hbw, quadShift_add, add_comm w u]
        have hu0 : u ≠ 0 := (hdiff_spec i).1
        have huw0 : u + w ≠ 0 := fun h0 => one_ne_zero (hind_uw 1 1 (by simpa using h0)).1
        have hne01 : (E₀.get a).1 ≠ (E₀.get a).2 := fun h => hu0 (quadShift_inj _
          (show quadShift (e (E₀.get a).1).1 u = quadShift (e (E₀.get a).1).1 0 by rw [quadShift_zero, ← h1_eq, h]))
        have hne02 : (E₀.get a).1 ≠ (E₀.get b).1 := fun h => hw0 (quadShift_inj _
          (show quadShift (e (E₀.get a).1).1 w = quadShift (e (E₀.get a).1).1 0 by rw [quadShift_zero, ← hbw, h]))
        have hne03 : (E₀.get a).1 ≠ (E₀.get b).2 := fun h => huw0 (quadShift_inj _
          (show quadShift (e (E₀.get a).1).1 (u + w) = quadShift (e (E₀.get a).1).1 0 by rw [quadShift_zero, ← h3_eq, h]))
        have hne12 : (E₀.get a).2 ≠ (E₀.get b).1 := fun h => by
          have heq : u = w := quadShift_inj _ (by rw [← h1_eq, ← hbw, h])
          exact one_ne_zero (hind_uw 1 1 (by rw [one_smul, one_smul, heq]; exact char2_vec_add_self w)).1
        have hne13 : (E₀.get a).2 ≠ (E₀.get b).2 := fun h => hw0 (by
          have heq : u = u + w := quadShift_inj _ (by rw [← h1_eq, ← h3_eq, h])
          have h1 := congrArg (u + ·) heq
          rw [char2_vec_add_self, ← add_assoc, char2_vec_add_self, zero_add] at h1; exact h1.symm)
        have hne23 : (E₀.get b).1 ≠ (E₀.get b).2 := fun h => hu0 (by
          have heq : w = u + w := quadShift_inj _ (by rw [← hbw, ← h3_eq, h])
          have h1 := congrArg (· + w) heq
          rw [char2_vec_add_self, add_assoc, char2_vec_add_self, add_zero] at h1; exact h1.symm)
        let ω : Fin 4 ↪ Fin n :=
          ⟨![(E₀.get a).1, (E₀.get a).2, (E₀.get b).1, (E₀.get b).2], fun r s h => by
            fin_cases r <;> fin_cases s <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three] at h ⊢ <;>
              first | exact absurd h hne01 | exact absurd h hne02 | exact absurd h hne03
                    | exact absurd h.symm hne01 | exact absurd h hne12 | exact absurd h hne13
                    | exact absurd h.symm hne02 | exact absurd h.symm hne12 | exact absurd h hne23
                    | exact absurd h.symm hne03 | exact absurd h.symm hne13 | exact absurd h.symm hne23⟩
        have hω_mem : ω ∈ O₄ := (hO₄_iff ω).2 ⟨u, w, hind_uw, by rw [← hda]; exact (hdiff_spec a).2.1,
          haw, hBuw, h1_eq, hbw, h3_eq⟩
        refine ⟨hab_ne, Or.inl ?_⟩
        simp only [Γ, edgeParaGraph, Bool.and_eq_true, List.any_eq_true,
          Bool.or_eq_true, beq_iff_eq]
        exact ⟨bne_iff_ne.2 hab_ne, ω, hω_mem, Or.inl ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
      have hdk : diffE k = u := quadShift_inj _ ((hdiff_spec k).2.2.symm.trans (by
        rw [hk_eq]; simp only [Equiv.apply_symm_apply]; rfl))
      have hadj1 := hstep i k w₁ rfl hdk (by rw [hk_eq]; simp only [Equiv.apply_symm_apply]; exact hP') hQw₁ hBuw₁ hind1
      have hadj2 := hstep k j w₂ hdk hsame.symm (by rw [hk_eq]; simp only [Equiv.apply_symm_apply]; exact hPj')
        (by rw [hk_eq]; simp only [Equiv.apply_symm_apply]; exact hP'w₂) hBuw₂ hind2
      exact hadj1.reachable.trans hadj2.reachable
  let rawComps := comps.map fun blk => blk.map fun idx : Fin Γ.N => E₀.get idx
  have hcomp_char : ∀ blk ∈ comps, ∃ u : V, u ≠ 0 ∧
      ∀ idx : Fin Γ.N, idx ∈ blk ↔ diffE idx = u := by
    intro blk hblk
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil blk (graphComponents_nonempty Γ blk hblk)
    refine ⟨diffE i₀, (hdiff_spec i₀).1, fun idx => ?_⟩
    rw [← hreach_iff idx i₀]
    exact ⟨fun h => ((graphComponents_same_iff Γ idx i₀).1 ⟨blk, hblk, h, hi₀⟩),
      fun hr => by
        obtain ⟨blk', hblk', h1, h2⟩ := (graphComponents_same_iff Γ idx i₀).2 hr
        have hsame := graphComponents_disjoint Γ blk hblk blk' hblk' i₀ hi₀ h2
        rwa [hsame]⟩
  have hfuncOK : (rawComps.all fun C => !C.isEmpty && decide (C.map Prod.fst).Nodup) = true := by
    simp only [rawComps, List.all_eq_true, List.mem_map, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    rintro C ⟨blk, hblk, rfl⟩
    obtain ⟨u, hu0, hblk_iff⟩ := hcomp_char blk hblk
    have hne_blk : blk ≠ [] := graphComponents_nonempty Γ blk hblk
    have hneC : (blk.map fun idx : Fin Γ.N => E₀.get idx).isEmpty = false := by
      cases blk with
      | nil => exact absurd rfl hne_blk
      | cons _ _ => rfl
    refine ⟨hneC, ?_⟩
    rw [List.map_map]
    refine (List.nodup_map_iff_inj_on (graphComponents_nodup Γ blk hblk)).2 fun a ha b hb hab => ?_
    change (E₀.get a).1 = (E₀.get b).1 at hab
    have hda : diffE a = u := (hblk_iff a).1 ha
    have hdb : diffE b = u := (hblk_iff b).1 hb
    have h2 : (E₀.get a).2 = (E₀.get b).2 := e.injective (Subtype.ext (by
      rw [(hdiff_spec a).2.2, (hdiff_spec b).2.2, hda, hdb, hab]))
    exact (List.nodup_iff_injective_get.1 hE₀_nd) (Prod.ext hab h2)
  let withDom := rawComps.map fun C => (canonFinList (C.map Prod.fst), C)
  let uniqueDoms := (withDom.map Prod.fst).eraseDups
  let grouped := uniqueDoms.map fun d =>
    (d, (withDom.filter (fun p => p.1 == d)).flatMap Prod.snd)
  let M := grouped.length
  let B_dom : Fin M → List (Fin n) := fun i => (grouped.get i).1
  let rep : Fin M → List (Fin n × Fin n) := fun i => (grouped.get i).2
  have hbuild_eq : buildDomClasses E₀ comps = some ⟨M, B_dom, rep⟩ := by
    unfold buildDomClasses
    change (if !(rawComps.all fun C => !C.isEmpty && decide (C.map Prod.fst).Nodup) then none else _) = _
    rw [hfuncOK]; rfl
  have hdom_of_u : ∀ (blk : List (Fin Γ.N)) (u : V), u ≠ 0 →
      (∀ idx : Fin Γ.N, idx ∈ blk ↔ diffE idx = u) →
      ∀ r : Fin n, r ∈ ((blk.map fun idx : Fin Γ.N => E₀.get idx).map Prod.fst) ↔ (e r).1.1 u = 0 := by
    intro blk u hu0 hiff r
    simp only [List.mem_map]
    constructor
    · rintro ⟨p, ⟨idx, hidx, rfl⟩, rfl⟩
      rw [← (hiff idx).1 hidx]; exact (hdiff_spec idx).2.1
    · intro hru
      let Q' : OmegaEpsF K m ε :=
        ⟨quadShift (e r).1 u, (quadShift_mem_OmegaEpsF_iff (by omega) (by omega) hcardK hε (e r) u).2 (by rw [hru, trAS_zero])⟩
      have hmem : (r, e.symm Q') ∈ E₀ := (hE₀_iff _ _).2 ⟨u, hu0, hru, by rw [Equiv.apply_symm_apply]⟩
      obtain ⟨idx_n, hlt, hget⟩ := List.getElem_of_mem hmem
      let idx : Fin Γ.N := ⟨idx_n, hlt⟩
      have hdi : diffE idx = u := quadShift_inj _ ((hdiff_spec idx).2.2.symm.trans (by
        have hget' : E₀.get idx = (r, e.symm Q') := hget
        rw [hget']; simp only [Equiv.apply_symm_apply]; rfl))
      exact ⟨E₀.get idx, ⟨idx, (hiff idx).2 hdi, rfl⟩, by have hget' : E₀.get idx = (r, e.symm Q') := hget; rw [hget']⟩
  let domList : ℙ K V → List (Fin n) := fun p =>
    canonFinList ((List.finRange n).filter fun r => decide ((e r).1.1 p.rep = 0))
  have hdom_mem_unique : ∀ p : ℙ K V, domList p ∈ uniqueDoms := by
    intro p
    have hex_u' : ∃ w : V, B p.rep w ≠ 0 := by
      by_contra hall; push Not at hall; exact p.rep_ne_zero (hB_nd.1 p.rep hall)
    obtain ⟨w, hBw⟩ := hex_u'
    obtain ⟨P, hPu, -⟩ := exists_form_vanishing_pair (by omega) (by omega) hcardK hε hLit.wittSymplectic hBw
    let Q' : OmegaEpsF K m ε :=
      ⟨quadShift P.1 p.rep, (quadShift_mem_OmegaEpsF_iff (by omega) (by omega) hcardK hε P p.rep).2 (by rw [hPu, trAS_zero])⟩
    have hmemE : (e.symm P, e.symm Q') ∈ E₀ := (hE₀_iff _ _).2 ⟨p.rep, p.rep_ne_zero, by simpa using hPu,
      by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
    obtain ⟨i0_n, hi0_lt, hi0_get⟩ := List.getElem_of_mem hmemE
    let i0 : Fin Γ.N := ⟨i0_n, hi0_lt⟩
    obtain ⟨blk, hblk, hi0_blk⟩ := graphComponents_cover Γ i0
    obtain ⟨u, hu0, hblk_iff⟩ := hcomp_char blk hblk
    have hu_eq : u = p.rep := ((hblk_iff i0).1 hi0_blk).symm.trans
      (quadShift_inj _ ((hdiff_spec i0).2.2.symm.trans (by
        have hget' : E₀.get i0 = (e.symm P, e.symm Q') := hi0_get
        rw [hget']; simp only [Equiv.apply_symm_apply]; rfl)))
    subst hu_eq
    have hset_eq : ((blk.map fun idx : Fin Γ.N => E₀.get idx).map Prod.fst).toFinset =
        ((List.finRange n).filter fun r => decide ((e r).1.1 p.rep = 0)).toFinset := by
      ext r; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact hdom_of_u blk p.rep p.rep_ne_zero hblk_iff r
    have hcanon_eq : domList p = canonFinList ((blk.map fun idx : Fin Γ.N => E₀.get idx).map Prod.fst) :=
      (canonFinList_eq_iff _ _).2 hset_eq.symm
    rw [hcanon_eq]
    exact List.mem_eraseDups.2 (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨blk, hblk, rfl⟩, rfl⟩, rfl⟩)
  have hdom_inj : Function.Injective domList := by
    intro p₁ p₂ heq
    by_contra hne
    have hmk_ne : Projectivization.mk K p₁.rep p₁.rep_ne_zero ≠ Projectivization.mk K p₂.rep p₂.rep_ne_zero := by
      rwa [Projectivization.mk_rep, Projectivization.mk_rep]
    obtain ⟨P, hP1, hP2⟩ := exists_dom_witness_sep (by omega) hm5 hcardK hε hLit.wittSymplectic
      p₁.rep_ne_zero p₂.rep_ne_zero hmk_ne
    have hset := (canonFinList_eq_iff _ _).1 heq
    have hmem1 : e.symm P ∈ ((List.finRange n).filter fun r => decide ((e r).1.1 p₁.rep = 0)).toFinset := by
      simp [hP1]
    rw [hset] at hmem1
    simp [hP2] at hmem1
  have hdom_surj : ∀ d ∈ uniqueDoms, ∃ p : ℙ K V, domList p = d := by
    intro d hd
    rw [List.mem_eraseDups] at hd
    obtain ⟨⟨d', C⟩, hC, rfl⟩ := List.mem_map.1 hd
    obtain ⟨C₀, hC₀, hpair⟩ := List.mem_map.1 hC
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hC₀
    obtain ⟨u, hu0, hblk_iff⟩ := hcomp_char blk hblk
    let p : ℙ K V := Projectivization.mk K u hu0
    refine ⟨p, (canonFinList_eq_iff _ _).2 ?_⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K p.rep u p.rep_ne_zero hu0).1 (Projectivization.mk_rep p)
    ext r; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    rw [hdom_of_u blk u hu0 hblk_iff r, ← hc, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul,
      mul_eq_zero, or_iff_right (mul_ne_zero c.ne_zero c.ne_zero)]
  have hB_get : ∀ k : Fin M, B_dom k ∈ uniqueDoms := fun k => by
    simp only [B_dom, grouped, List.get_eq_getElem, List.getElem_map]; exact List.getElem_mem _
  let φfun : Fin M → ℙ K V := fun k => (hdom_surj (B_dom k) (hB_get k)).choose
  have hφ_dom : ∀ k : Fin M, domList (φfun k) = B_dom k := fun k =>
    (hdom_surj (B_dom k) (hB_get k)).choose_spec
  have hφ_bij : Function.Bijective φfun := by
    constructor
    · intro k₁ k₂ h
      have hB : B_dom k₁ = B_dom k₂ := by rw [← hφ_dom k₁, ← hφ_dom k₂, h]
      have hlen : uniqueDoms.length = M := by simp [M, grouped]
      have hget : ∀ k : Fin M, B_dom k = uniqueDoms.get (k.cast hlen.symm) := fun k => by simp [B_dom, grouped]
      rw [hget k₁, hget k₂] at hB
      have hcast := (List.nodup_iff_injective_get.1 (nodup_eraseDups_g5 _)) hB
      exact Fin.ext (by simpa using congrArg Fin.val hcast)
    · intro p
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (hdom_mem_unique p)
      let k : Fin M := ⟨idx, by simp [M, grouped, hidx]⟩
      refine ⟨k, hdom_inj ?_⟩
      rw [hφ_dom k]; simpa [B_dom, grouped, k] using hget
  let φ : Fin M ≃ ℙ K V := Equiv.ofBijective φfun hφ_bij
  have hB_mem : ∀ k (P : OmegaEpsF K m ε), e.symm P ∈ B_dom k ↔ P.1.1 (φ k).rep = 0 := fun k P => by
    change e.symm P ∈ B_dom k ↔ P.1.1 (φfun k).rep = 0
    rw [← hφ_dom k]
    simp only [domList, canonFinList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      Equiv.apply_symm_apply]
  let _ : Fintype (ℙ K V) := Fintype.ofFinite _
  have hM_card : M = Fintype.card (ℙ K V) := by simpa using Fintype.card_congr φ
  have hM_mul := card_projectivization_mul K (2 * m)
  rw [Nat.card_eq_fintype_card, ← hM_card, hcardK] at hM_mul
  have hq4 : 4 ≤ 2 ^ f := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have hM_ge4 : 4 ≤ M := by
    have hlt : 4 * (2 ^ f - 1) ≤ (2 ^ f) ^ (2 * m) - 1 := by
      have hp : (2 ^ f) ^ 2 ≤ (2 ^ f) ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2m1 : 1 ≤ (2 ^ f) ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
      have hq1 : 1 ≤ 2 ^ f := by omega
      zify [hq1, h2m1] at hp hq4 ⊢; nlinarith
    have hmul4 : 4 * (2 ^ f - 1) ≤ M * (2 ^ f - 1) := by rw [hM_mul]; exact hlt
    exact Nat.le_of_mul_le_mul_right hmul4 (by omega)
  have hM_le_n : M ≤ n := by
    have hn_card : n = Fintype.card (OmegaEpsF K m ε) := by simpa using Fintype.card_congr e
    have h2n := card_OmegaEpsF_mul_two (f := f) (m := m) (by omega) (by omega) hcardK hε
    rw [← hn_card, hcardK] at h2n
    have hq_m : 2 ^ f ≤ (2 ^ f) ^ m := Nat.le_self_pow (by omega) (2 ^ f)
    have h2n_ge : (2 ^ f) ^ m * ((2 ^ f) ^ m - 1) ≤ 2 * n := by
      rcases hε with rfl | rfl <;> zify [(by omega : 1 ≤ (2 ^ f) ^ m)] at h2n ⊢ <;> nlinarith
    have hmul : 2 * (M * (2 ^ f - 1)) ≤ 2 * (n * (2 ^ f - 1)) := by
      rw [hM_mul]
      have hq2m : (2 ^ f) ^ (2 * m) = (2 ^ f) ^ m * (2 ^ f) ^ m := by rw [two_mul, pow_add]
      have hbig1 : (2 ^ f - 1) * ((2 ^ f) ^ m - 1) ≥ 2 * (2 ^ f) ^ m := by
        have hq4m : 4 ≤ (2 ^ f) ^ m := hq4.trans hq_m
        have hq1 : 1 ≤ 2 ^ f := by omega
        zify [hq1, (by omega : 1 ≤ (2 ^ f) ^ m)] at hq4 hq4m ⊢
        nlinarith
      have h1 : 2 * ((2 ^ f) ^ (2 * m) - 1) ≤ (2 ^ f) ^ m * ((2 ^ f - 1) * ((2 ^ f) ^ m - 1)) := by
        calc 2 * ((2 ^ f) ^ (2 * m) - 1)
              ≤ 2 * (2 ^ f) ^ (2 * m) := Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)
          _ = (2 ^ f) ^ m * (2 * (2 ^ f) ^ m) := by rw [hq2m]; ring
          _ ≤ (2 ^ f) ^ m * ((2 ^ f - 1) * ((2 ^ f) ^ m - 1)) := Nat.mul_le_mul_left _ hbig1
      calc 2 * ((2 ^ f) ^ (2 * m) - 1)
            ≤ (2 ^ f) ^ m * ((2 ^ f - 1) * ((2 ^ f) ^ m - 1)) := h1
        _ = (2 ^ f - 1) * ((2 ^ f) ^ m * ((2 ^ f) ^ m - 1)) := by ring
        _ ≤ (2 ^ f - 1) * (2 * n) := Nat.mul_le_mul_left _ h2n_ge
        _ = 2 * (n * (2 ^ f - 1)) := by ring
    have hM1 : M * (2 ^ f - 1) ≤ n * (2 ^ f - 1) := Nat.le_of_mul_le_mul_left hmul (by norm_num)
    exact Nat.le_of_mul_le_mul_right hM1 (by omega)
  have hinc_nd : ((List.finRange n).map fun r =>
      canonFinList ((List.finRange M).filter fun y => decide (r ∈ B_dom y))).Nodup := by
    refine (List.nodup_map_iff_inj_on (List.nodup_finRange n)).2 fun r₁ _ r₂ _ heq => ?_
    by_contra hne
    obtain ⟨u, hu0, h1, h2⟩ := inc_injective_G5 (by omega) (fun h => hne (e.injective h))
    let k : Fin M := φ.symm (Projectivization.mk K u hu0)
    have hφk : φ k = Projectivization.mk K u hu0 := φ.apply_symm_apply _
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (φ k).rep u (φ k).rep_ne_zero hu0).1
      (by rw [Projectivization.mk_rep, hφk])
    have hk1 : r₁ ∈ B_dom k := by
      have := (hB_mem k (e r₁)).2 (by rw [← hc, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul, h1, mul_zero])
      simpa using this
    have hk2 : r₂ ∉ B_dom k := fun hm2 => h2 (by
      have := (hB_mem k (e r₂)).1 (by simpa using hm2)
      rw [← hc, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero c.ne_zero c.ne_zero))
    have hset := (canonFinList_eq_iff _ _).1 heq
    have hmem : k ∈ ((List.finRange M).filter fun y => decide (r₁ ∈ B_dom y)).toFinset := by simp [hk1]
    rw [hset] at hmem; simp [hk2] at hmem
  have hrep_iff : ∀ (k : Fin M) (a b : Fin n), (a, b) ∈ rep k ↔
      ∃ c : K, c ≠ 0 ∧ (e a).1.1 (φ k).rep = 0 ∧ (e b).1 = quadShift (e a).1 (c • (φ k).rep) := by
    intro k a b
    have hk_lt : k.1 < uniqueDoms.length := by simpa [M, grouped] using k.2
    simp only [rep, grouped, List.get_eq_getElem, List.getElem_map, List.mem_flatMap,
      List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨d, C⟩, ⟨hwd, hd_eq⟩, habC⟩
      obtain ⟨C₀, hC₀, hpair⟩ := List.mem_map.1 hwd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hC₀
      obtain ⟨u, hu0, hblk_iff⟩ := hcomp_char blk hblk
      obtain ⟨idx, hidx, hget⟩ := List.mem_map.1 habC
      have hdi : diffE idx = u := (hblk_iff idx).1 hidx
      have hdom_u : domList (Projectivization.mk K u hu0) = B_dom k := by
        have hd_k : uniqueDoms[k.1]'hk_lt = B_dom k := by simp [B_dom, grouped]
        rw [← hd_k, ← hd_eq]
        refine (canonFinList_eq_iff _ _).2 ?_
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ u _ hu0).1
          (Projectivization.mk_rep (Projectivization.mk K u hu0))
        ext r; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        rw [hdom_of_u blk u hu0 hblk_iff r, ← hc, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul,
          mul_eq_zero, or_iff_right (mul_ne_zero c.ne_zero c.ne_zero)]
      have hmk_eq : Projectivization.mk K u hu0 = φ k := hdom_inj (hdom_u.trans (hφ_dom k).symm)
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K u (φ k).rep hu0 (φ k).rep_ne_zero).1
        (by rw [Projectivization.mk_rep]; exact hmk_eq)
      refine ⟨(c : K), c.ne_zero, ?_, ?_⟩
      · have hpu := (hdiff_spec idx).2.1
        rw [hdi, hget, ← hc, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul] at hpu
        exact (mul_eq_zero.1 hpu).resolve_left (mul_ne_zero c.ne_zero c.ne_zero)
      · have hqu := (hdiff_spec idx).2.2
        rw [hdi, hget, ← hc, Units.smul_def] at hqu; exact hqu
    · rintro ⟨c, hc0, ha0, hbu⟩
      let u : V := c • (φ k).rep
      have hu0 : u ≠ 0 := smul_ne_zero hc0 (φ k).rep_ne_zero
      have hau : (e a).1.1 u = 0 := by rw [QuadraticMap.map_smul, smul_eq_mul, ha0, mul_zero]
      have hmemE : (a, b) ∈ E₀ := (hE₀_iff a b).2 ⟨u, hu0, hau, hbu⟩
      obtain ⟨idx_n, hlt, hget⟩ := List.getElem_of_mem hmemE
      let idx : Fin Γ.N := ⟨idx_n, hlt⟩
      obtain ⟨blk, hblk, hidx_blk⟩ := graphComponents_cover Γ idx
      obtain ⟨u', hu'0, hblk_iff⟩ := hcomp_char blk hblk
      have hu'_eq : u' = u := ((hblk_iff idx).1 hidx_blk).symm.trans
        (quadShift_inj _ ((hdiff_spec idx).2.2.symm.trans (by
          have hget' : E₀.get idx = (a, b) := hget
          rw [hget']; exact hbu)))
      subst hu'_eq
      let C := blk.map fun j : Fin Γ.N => E₀.get j
      have hdom_C : canonFinList (C.map Prod.fst) = uniqueDoms[k.1]'hk_lt := by
        have hd_k : uniqueDoms[k.1]'hk_lt = domList (φfun k) := by
          rw [hφ_dom k]; simp [B_dom, grouped]
        rw [hd_k]
        refine (canonFinList_eq_iff _ _).2 ?_
        ext r; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        rw [hdom_of_u blk u hu0 hblk_iff r]
        change (e r).1.1 (c • (φ k).rep) = 0 ↔ (e r).1.1 (φ k).rep = 0
        rw [QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (mul_ne_zero hc0 hc0)]
      exact ⟨(canonFinList (C.map Prod.fst), C),
        ⟨List.mem_map.2 ⟨C, List.mem_map.2 ⟨blk, hblk, rfl⟩, rfl⟩, hdom_C⟩,
        List.mem_map.2 ⟨idx, hidx_blk, hget⟩⟩
  exact ⟨M, B_dom, rep, hbuild_eq, hM_ge4, hM_le_n, hinc_nd, φ, hB_mem, hrep_iff⟩

/-! ## 4. Perp, line, and `PSp` action verification -/

private theorem g5_setup_perp_line_psp {n f m M : ℕ} {ε : ℤ}
    (hLit : Literature) (hf : 2 ≤ f) (hm5 : 5 ≤ m) (hε : ε = 1 ∨ ε = -1)
    {G : Subgroup (Perm (Fin n))}
    (e : Fin n ≃ OmegaEpsF (GaloisField 2 f) m ε)
    (hSp_le : spOmegaF (GaloisField 2 f) m ε ≤ G.map (Equiv.permCongrHom e).toMonoidHom)
    {E₀ : List (Fin n × Fin n)} {O₄ : List (Fin 4 ↪ Fin n)}
    (hE₀_nd : E₀.Nodup)
    (hE₀_inv : ∀ πg ∈ G, ∀ p ∈ E₀, (πg p.1, πg p.2) ∈ E₀)
    (hO₄_inv : ∀ πg ∈ G, ∀ ω ∈ O₄, ω.trans πg.toEmbedding ∈ O₄)
    {B_dom : Fin M → List (Fin n)} {rep : Fin M → List (Fin n × Fin n)}
    (hbuild_eq : buildDomClasses E₀ (graphComponents (edgeParaGraph E₀ O₄)) = some ⟨M, B_dom, rep⟩)
    (φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f))
    (hB_mem : ∀ k (P : OmegaEpsF (GaloisField 2 f) m ε), e.symm P ∈ B_dom k ↔ P.1.1 (φ k).rep = 0)
    (hrep_iff : ∀ (k : Fin M) (a b : Fin n), (a, b) ∈ rep k ↔
      ∃ c : GaloisField 2 f, c ≠ 0 ∧ (e a).1.1 (φ k).rep = 0 ∧
        (e b).1 = quadShift (e a).1 (c • (φ k).rep)) :
    (∀ x y : Fin M, buildPerpRel B_dom rep x y = true ↔
      stdSympEven (GaloisField 2 f) m (φ x).rep (φ y).rep = 0) ∧
    (∀ x y z : Fin M, buildLineRel (buildPerpRel B_dom rep) x y z = true ↔
      OnLine (φ x) (φ y) (φ z)) ∧
    (∀ s ∈ PSp (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f)
        (stdSympEven (GaloisField 2 f) m),
      ∃ g ∈ G, ∀ k : Fin M, φ (permOnSubsetFamily B_dom g k) = s (φ k)) := by
  classical
  let K := GaloisField 2 f
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hcardK : Fintype.card K = 2 ^ f := card_galoisField2_setup (by omega)
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hperp_iff : ∀ x y : Fin M,
      buildPerpRel B_dom rep x y = true ↔ B (φ x).rep (φ y).rep = 0 := by
    intro x y
    simp only [buildPerpRel, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · intro hall
      by_contra hBxy
      obtain ⟨P, hPx, hPy⟩ := exists_form_vanishing_pair (by omega) (by omega) hcardK hε hLit.wittSymplectic hBxy
      let Q : OmegaEpsF K m ε :=
        ⟨quadShift P.1 (φ x).rep, (quadShift_mem_OmegaEpsF_iff (by omega) (by omega) hcardK hε P (φ x).rep).2 (by rw [hPx, trAS_zero])⟩
      have hQx : Q.1.1 (φ x).rep = 0 := by
        change P.1.1 (φ x).rep + (B (φ x).rep (φ x).rep) ^ 2 = 0
        rw [hPx, hB_alt (φ x).rep]; simp
      have hPQ : (e.symm Q, e.symm P) ∈ rep x := (hrep_iff x _ _).2 ⟨1, one_ne_zero, by simpa using hQx, by
        simp only [Equiv.apply_symm_apply, one_smul]
        change P.1 = quadShift (quadShift P.1 (φ x).rep) (φ x).rep
        rw [quadShift_add, char2_vec_add_self, quadShift_zero]⟩
      rcases hall (e.symm Q, e.symm P) hPQ with hnotP | hinQ
      · exact hnotP ((hB_mem y P).2 hPy)
      · have hQy : Q.1.1 (φ y).rep = 0 := (hB_mem y Q).1 hinQ
        change P.1.1 (φ y).rep + (B (φ x).rep (φ y).rep) ^ 2 = 0 at hQy
        rw [hPy, zero_add] at hQy
        exact hBxy (sq_eq_zero_iff.1 hQy)
    · intro hBxy p hp
      obtain ⟨c, -, -, hpb⟩ := (hrep_iff x p.1 p.2).1 hp
      by_cases hp2 : p.2 ∈ B_dom y
      · right
        have h2 : (e p.2).1.1 (φ y).rep = 0 := (hB_mem y (e p.2)).1 (by simpa using hp2)
        rw [hpb, quadShift_apply, LinearMap.BilinForm.smul_left, hBxy, mul_zero, zero_pow (by norm_num),
          add_zero] at h2
        simpa using (hB_mem y (e p.1)).2 h2
      · exact Or.inl hp2
  have hline_iff : ∀ x y z : Fin M,
      buildLineRel (buildPerpRel B_dom rep) x y z = true ↔ OnLine (φ x) (φ y) (φ z) := by
    intro x y z
    simp only [buildLineRel, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true, not_and_or, hperp_iff]
    rw [onLine_iff_forall_perp (stdSympEven_nondeg K m) (φ x) (φ y) (φ z)]
    constructor
    · rintro ((rfl | rfl) | hall)
      · intro w hw _; exact hw
      · intro w _ hw; exact hw
      · intro w hxw hyw
        have hw := hall (φ.symm w)
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (φ (φ.symm w)).rep w.rep _ _).1
          (by rw [Projectivization.mk_rep, Projectivization.mk_rep, φ.apply_symm_apply])
        have h1 : B (φ x).rep (φ (φ.symm w)).rep = 0 := by
          rw [← hc, Units.smul_def, LinearMap.BilinForm.smul_right, hxw, mul_zero]
        have h2 : B (φ y).rep (φ (φ.symm w)).rep = 0 := by
          rw [← hc, Units.smul_def, LinearMap.BilinForm.smul_right, hyw, mul_zero]
        rcases hw with (h | h) | h3
        · exact absurd h1 h
        · exact absurd h2 h
        · rw [← hc, Units.smul_def, LinearMap.BilinForm.smul_right] at h3
          exact (mul_eq_zero.1 h3).resolve_left c.ne_zero
    · intro hall
      right; intro w
      by_cases h1 : B (φ x).rep (φ w).rep = 0
      · by_cases h2 : B (φ y).rep (φ w).rep = 0
        · exact Or.inr (hall (φ w) h1 h2)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
  have hPSp_act : ∀ s ∈ PSp K V B, ∃ g ∈ G, ∀ k : Fin M, φ (permOnSubsetFamily B_dom g k) = s (φ k) := by
    intro s hs
    obtain ⟨gV, hgV_sp, hs_gV⟩ := hs
    have hgV_sp' : gV ∈ Sp K V B := hgV_sp
    obtain ⟨L, hL_iso, hL_eq⟩ := hgV_sp
    have hL : ∀ x, L x = gV x := fun x => congrFun (congrArg DFunLike.coe hL_eq) x
    have hgV_B : ∀ x y, B (gV x) (gV y) = B x y := fun x y => by rw [← hL, ← hL]; exact hL_iso x y
    let actQ : QFormsOverF B → QFormsOverF B :=
      gammaSpActOnQ m (g := gV) (σ := RingEquiv.refl K) (c := 1) one_ne_zero
        (fun x y => by rw [← hL, ← hL, ← hL, map_add])
        (fun a x => by rw [← hL, ← hL, map_smul]; rfl)
        (fun x y => by simp only [RingEquiv.refl_apply, one_mul]; exact hgV_B x y)
    let actQinv : QFormsOverF B → QFormsOverF B :=
      gammaSpActOnQ m (g := gV⁻¹) (σ := RingEquiv.refl K) (c := 1) one_ne_zero
        (fun x y => gV.injective (by
          rw [perm_apply_inv_self, ← hL, map_add, hL, hL, perm_apply_inv_self, perm_apply_inv_self]))
        (fun a x => gV.injective (by
          rw [perm_apply_inv_self, ← hL, map_smul, hL, perm_apply_inv_self]; rfl))
        (fun x y => by
          simp only [RingEquiv.refl_apply, one_mul]
          have := hgV_B (gV⁻¹ x) (gV⁻¹ y); simp only [perm_apply_inv_self] at this; exact this.symm)
    have hact_app : ∀ Q x, (actQ Q).1 x = Q.1 (gV⁻¹ x) := fun Q x => by change 1 * Q.1 (gV⁻¹ x) = _; rw [one_mul]
    have hact_inv : ∀ Q x, (actQinv Q).1 x = Q.1 (gV x) := fun Q x => by change 1 * Q.1 (gV x) = _; rw [one_mul]
    have hzc : ∀ Q, zeroCountF (actQ Q).1 = zeroCountF Q.1 := fun Q => by
      have hfun : (actQ Q).1 = fun x => Q.1 (gV⁻¹ x) := funext fun x => hact_app Q x
      change zeroCountF (fun x => (actQ Q).1 x) = _; rw [hfun]; exact zeroCountF_comp Q.1 gV⁻¹
    have hzcinv : ∀ Q, zeroCountF (actQinv Q).1 = zeroCountF Q.1 := fun Q => by
      have hfun : (actQinv Q).1 = fun x => Q.1 (gV x) := funext fun x => hact_inv Q x
      change zeroCountF (fun x => (actQinv Q).1 x) = _; rw [hfun]; exact zeroCountF_comp Q.1 gV
    let π : Perm (OmegaEpsF K m ε) :=
      { toFun := fun Q => ⟨actQ Q.1, by rw [hzc]; exact Q.2⟩
        invFun := fun Q => ⟨actQinv Q.1, by rw [hzcinv]; exact Q.2⟩
        left_inv := fun Q => by apply Subtype.ext; apply Subtype.ext; ext x; rw [hact_inv, hact_app, perm_inv_apply_self]
        right_inv := fun Q => by apply Subtype.ext; apply Subtype.ext; ext x; rw [hact_app, hact_inv, perm_apply_inv_self] }
    have hπ_sp : π ∈ spOmegaF K m ε := ⟨gV, hgV_sp', fun Q x => hact_app Q.1 x⟩
    obtain ⟨g, hgG, hg_eq⟩ := hSp_le hπ_sp
    have hg_act : ∀ P, e (g (e.symm P)) = π P := fun P => by
      have := Equiv.congr_fun hg_eq P; simpa [Equiv.permCongr_apply] using this
    have hB_sub : IsSubsetFamily G B_dom :=
      (domClasses_invariant G hE₀_nd hE₀_inv hO₄_inv hbuild_eq).1
    refine ⟨g, hgG, fun k => ?_⟩
    by_contra hne
    let p₁ : ℙ K V := φ (permOnSubsetFamily B_dom g k)
    let p₂ : ℙ K V := s (φ k)
    have hmk_ne : Projectivization.mk K p₁.rep p₁.rep_ne_zero ≠ Projectivization.mk K p₂.rep p₂.rep_ne_zero := by
      rwa [Projectivization.mk_rep, Projectivization.mk_rep]
    obtain ⟨P, hP1, hP2⟩ := exists_dom_witness_sep (by omega) hm5 hcardK hε hLit.wittSymplectic
      p₁.rep_ne_zero p₂.rep_ne_zero hmk_ne
    have hperm := permOnSubsetFamily_apply hB_sub hgG k
    obtain ⟨hgV_nz, hs_eq⟩ := hs_gV (φ k).rep (φ k).rep_ne_zero
    rw [Projectivization.mk_rep] at hs_eq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K p₂.rep (gV (φ k).rep) p₂.rep_ne_zero hgV_nz).1
      (by rw [Projectivization.mk_rep]; exact hs_eq)
    have hmem1 : e.symm P ∈ (B_dom (permOnSubsetFamily B_dom g k)).toFinset :=
      List.mem_toFinset.2 ((hB_mem (permOnSubsetFamily B_dom g k) P).2 hP1)
    rw [← hperm, Finset.mem_map] at hmem1
    obtain ⟨a, ha, hga⟩ := hmem1
    have ha_eq : a = g⁻¹ (e.symm P) := g.injective (by simpa using hga)
    have hg_inv_act : e a = π⁻¹ P := by
      apply π.injective
      rw [perm_apply_inv_self, ← hg_act, Equiv.symm_apply_apply, ha_eq, perm_apply_inv_self, Equiv.apply_symm_apply]
    have ha_mem : e.symm (π⁻¹ P) ∈ B_dom k := by
      have : a = e.symm (π⁻¹ P) := e.injective (by rw [hg_inv_act, Equiv.apply_symm_apply])
      rw [← this]; exact List.mem_toFinset.1 ha
    have h0 : (π⁻¹ P).1.1 (φ k).rep = 0 := (hB_mem k (π⁻¹ P)).1 ha_mem
    change (actQinv P.1).1 (φ k).rep = 0 at h0
    rw [hact_inv] at h0
    exact hP2 (by rw [← hc, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul, h0, mul_zero])
  exact ⟨hperp_iff, hline_iff, hPSp_act⟩

/-! ## 5. Master `G5` completeness orbit & domain-class setup -/

/-- Master completeness setup for `G5`: given `spOmegaF ≤ G^e ≤ gammaSpOmegaF` (`2 ≤ f`, `3 ≤ m`,
`ε ∈ {1, -1}`) and `n^8 < |G|`, proves `5 ≤ m` and produces seed tuples `(ω₂, ω₄)` whose `G`-orbits
pass `isSelfPairedOrb2`, `isBaryParaOrb4`, yield `buildDomClasses = some ⟨M, B_dom, rep⟩` with
`4 ≤ M ≤ n`, injective `inc`, and a bijection `φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2*m) → _)`
matching `buildPerpRel`, `buildLineRel`, and carrying `PSp ≤ tr φ H_M`. -/
theorem g5_orbit_setup {n f m : ℕ} {ε : ℤ}
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    (hf : 2 ≤ f) (hm : 3 ≤ m) (hε : ε = 1 ∨ ε = -1)
    {G : Subgroup (Perm (Fin n))} (hbig : n ^ 8 < Nat.card G)
    (e : Fin n ≃ OmegaEpsF (GaloisField 2 f) m ε)
    (hSp_le : spOmegaF (GaloisField 2 f) m ε ≤ G.map (Equiv.permCongrHom e).toMonoidHom)
    (hG_le : G.map (Equiv.permCongrHom e).toMonoidHom ≤ gammaSpOmegaF (GaloisField 2 f) m ε) :
    5 ≤ m ∧
    ∃ (ω₂ : Fin 2 ↪ Fin n) (ω₄ : Fin 4 ↪ Fin n),
      ∀ (O₂ : List (Fin 2 ↪ Fin n)) (O₄ : List (Fin 4 ↪ Fin n)),
        (∀ ω, ω ∈ O₂ ↔ ∃ g ∈ G, ω₂.trans g.toEmbedding = ω) →
        (∀ ω, ω ∈ O₄ ↔ ∃ g ∈ G, ω₄.trans g.toEmbedding = ω) →
        let E₀ := (O₂.map fun ω => (ω 0, ω 1)).eraseDups
        isSelfPairedOrb2 E₀ = true ∧
        isBaryParaOrb4 E₀ O₄ = true ∧
        ∃ (M : ℕ) (B_dom : Fin M → List (Fin n)) (rep : Fin M → List (Fin n × Fin n)),
          buildDomClasses E₀ (graphComponents (edgeParaGraph E₀ O₄)) = some ⟨M, B_dom, rep⟩ ∧
          4 ≤ M ∧ M ≤ n ∧
          ((List.finRange n).map fun r =>
            canonFinList ((List.finRange M).filter fun y => decide (r ∈ B_dom y))).Nodup ∧
          ∃ φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f),
            (∀ k (P : OmegaEpsF (GaloisField 2 f) m ε), e.symm P ∈ B_dom k ↔ P.1.1 (φ k).rep = 0) ∧
            (∀ x y : Fin M, buildPerpRel B_dom rep x y = true ↔
              stdSympEven (GaloisField 2 f) m (φ x).rep (φ y).rep = 0) ∧
            (∀ x y z : Fin M, buildLineRel (buildPerpRel B_dom rep) x y z = true ↔
              OnLine (φ x) (φ y) (φ z)) ∧
            (∀ s ∈ PSp (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f)
                (stdSympEven (GaloisField 2 f) m),
              ∃ g ∈ G, ∀ k : Fin M, φ (permOnSubsetFamily B_dom g k) = s (φ k)) := by
  obtain ⟨hm5, ω₂, ω₄, horb⟩ := g5_setup_orbits hPrimLit hf hm hε hbig e hSp_le hG_le
  refine ⟨hm5, ω₂, ω₄, fun O₂ O₄ hO₂ hO₄ => ?_⟩
  let E₀ := (O₂.map fun ω => (ω 0, ω 1)).eraseDups
  obtain ⟨hE₀_ne, hO₄_ne, hE₀_iff, hO₄_iff⟩ := horb O₂ O₄ hO₂ hO₄
  have hE₀_nd : E₀.Nodup := nodup_eraseDups_g5 _
  obtain ⟨hSelf, hBary⟩ := g5_setup_self_bary e hE₀_nd hE₀_ne hO₄_ne hE₀_iff hO₄_iff
  obtain ⟨M, B_dom, rep, hbuild_eq, hM_ge4, hM_le_n, hinc_nd, φ, hB_mem, hrep_iff⟩ :=
    g5_setup_dom_bijection hLit hf hm5 hε e hE₀_nd hE₀_iff hO₄_iff
  have hE₀_inv : ∀ πg ∈ G, ∀ p ∈ E₀, (πg p.1, πg p.2) ∈ E₀ := fun πg hπg p hp => by
    obtain ⟨ω, hω, hpair⟩ := List.mem_map.1 (List.mem_eraseDups.1 hp)
    obtain ⟨h0, h1⟩ := Prod.mk.inj hpair
    have hmem : ω.trans πg.toEmbedding ∈ O₂ := by
      obtain ⟨g₀, hg₀, rfl⟩ := (hO₂ ω).1 hω
      exact (hO₂ _).2 ⟨πg * g₀, G.mul_mem hπg hg₀, by ext i; rfl⟩
    exact List.mem_eraseDups.2 (List.mem_map.2 ⟨_, hmem, by simp [h0, h1]⟩)
  have hO₄_inv : ∀ πg ∈ G, ∀ ω ∈ O₄, ω.trans πg.toEmbedding ∈ O₄ := fun πg hπg ω hω => by
    obtain ⟨g₀, hg₀, rfl⟩ := (hO₄ ω).1 hω
    exact (hO₄ _).2 ⟨πg * g₀, G.mul_mem hπg hg₀, by ext i; rfl⟩
  obtain ⟨hperp_iff, hline_iff, hPSp_act⟩ :=
    g5_setup_perp_line_psp hLit hf hm5 hε e hSp_le hE₀_nd hE₀_inv hO₄_inv hbuild_eq φ hB_mem hrep_iff
  exact ⟨hSelf, hBary, M, B_dom, rep, hbuild_eq, hM_ge4, hM_le_n, hinc_nd, φ,
    hB_mem, hperp_iff, hline_iff, hPSp_act⟩

end GaloisGroups.E2E.Primitive
