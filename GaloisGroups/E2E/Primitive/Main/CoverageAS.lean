import GaloisGroups.E2E.Primitive.Main.Common
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassGeom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomCount
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Preds
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Algebra

/-!
# Residual `AS` Coverage Prototype (`Main.CoverageAS`)

Reduces `ResidualAS` (`IsStandardAS` in `Main.Coverage`) to the five covered `AS` families
(`F1`, `G5`, `F2.L`, `G3`, `G4`) together with the explicit complex-label open residual
`OpenASComplexResidual`, using three atomic peer-reviewed group-theoretic hypotheses:

1. `AlternatingMaximalNonPrim` ([LPS87, Theorem; DM96, §4.1 & §8.2A]): non-primitive maximal
   subgroups of `A_m` and `S_m` (`m ≥ 5, m ≠ 6`).
2. `ClassicalAutOutBound` ([GLS98, Vol. 3, Theorem 2.5.12; KL90, §2]): `|Out(T)| ≤ 24 * e * d` for
   classical simple groups over `𝔽_{p^e}` in dimension `d`.
3. `ClassicalMaximalSubspaceAction` ([KL90, §2, §4.1 & Theorem 5.2.2]): primitive classical
   subspace/flag/quadratic-form actions land in `2`-transitive, `F2.L`, `G3`, `G4`, `G5`, or a
   small-dimensional classical regime where `|G| ≤ n^8` (`n ≥ 256`).

This file takes those three published facts as explicit parameters so it compiles before
`LiteratureExt.lean` is modified in the coordinated cleanup wave.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.Main

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive

/-! ### Auxiliary group-level predicates for `F2.L` and `G5` -/

/-- Pure group-level `F2.L` predicate (`PSL_d(q) ≤ G ≤ AutKSubspace_d,k(q)` on `KSubspace K d k`). -/
def IsF2LKSpaceGroup {n : ℕ} (G : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (p e d k : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 2 ≤ k ∧ 2 * k ≤ d ∧
    ∃ φ : Fin n ≃ KSubspace (GaloisField p e) d k,
      let G' := G.map (Equiv.permCongrHom φ).toMonoidHom
      PSLKSubspace (GaloisField p e) d k ≤ G' ∧
        G' ≤ AutKSubspace (GaloisField p e) d k

theorem isF2LKSpaceGroup_iff (f : ℤ[X]) (ℓ : Labelling f) :
    IsF2LKSpaceGroup (GalLab f ℓ) ↔ IsF2LKSpace f ℓ := Iff.rfl

/-- Pure group-level `G5` predicate (`Sp_{2m}(2^f) ≤ G ≤ ΓSp_{2m}(2^f)` on `O^±`, `f ≥ 2, m ≥ 3`). -/
def IsF2Q_G5Group {n : ℕ} (G : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (f m : ℕ) (ε : ℤ) (e : Fin n ≃ OmegaEpsF (GaloisField 2 f) m ε),
    2 ≤ f ∧ 3 ≤ m ∧ (ε = 1 ∨ ε = -1) ∧
    spOmegaF (GaloisField 2 f) m ε ≤ G.map (Equiv.permCongrHom e).toMonoidHom ∧
    G.map (Equiv.permCongrHom e).toMonoidHom ≤ gammaSpOmegaF (GaloisField 2 f) m ε

theorem isF2Q_G5_of_group {f : ℤ[X]} {ℓ : Labelling f} (h : IsF2Q_G5Group (GalLab f ℓ)) :
    IsF2Q_G5 (GalLab f ℓ) := h

/-! ### Peer-reviewed literature hypotheses for `ResidualAS` -/

/-- **[LPS87, Theorem; DM96, §4.1 & §8.2A]** (CFSG): let `G ≤ Perm Ω` be primitive on a finite set
`Ω` (`2 ≤ |Ω|`) with alternating socle `T ⊴ G`, `T ≅ A_m`, `5 ≤ m`, `m ≠ 6`, and `C_G(T) = ⊥`. If
`T_{x₀}` is not primitive on `Fin m`, then `G` is a giant (`A_Ω ≤ G`), a Cameron group
`IsCameron G m k 1`, or `A_m` / `S_m` acting on `(a^b)`-equipartitions of `[m]` (`2 ≤ a, b`). -/
def AlternatingMaximalNonPrim : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G T : Subgroup (Perm Ω))
    (m : ℕ) (φ : T ≃* alternatingGroup (Fin m)) (x₀ : Ω),
    2 ≤ Fintype.card Ω → IsPreprimitive G Ω →
    T ≤ G → (T.subgroupOf G).Normal →
    Subgroup.centralizer (T : Set (Perm Ω)) ⊓ G = ⊥ →
    5 ≤ m → m ≠ 6 →
    ¬ IsPreprimitive ((MulAction.stabilizer T x₀).map φ.toMonoidHom) (Fin m) →
    IsGiant G ∨ (∃ k : ℕ, IsCameron G m k 1) ∨
      ∃ (a b : ℕ) (e : Ω ≃ Equipartition a b (a * b)),
        m = a * b ∧ 2 ≤ a ∧ 2 ≤ b ∧
        let G' := G.map (Equiv.permCongrHom e).toMonoidHom
        (alternatingGroup (Fin (a * b))).map (partActHom a b (a * b)) ≤ G' ∧
          G' ≤ (partActHom a b (a * b)).range

/-- **[GLS98, Vol. 3, Theorem 2.5.12; KL90, §2]** (Schreier–van der Waerden, Dieudonné, Steinberg):
for a nonabelian finite simple quotient `T` of a classical matrix group over `𝔽_{p^e}` in dimension
`d`, the outer automorphism group has order `|Out(T)| ≤ 24 * e * d`. -/
def ClassicalAutOutBound : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (T : Subgroup (Perm Ω))
    (p : ℕ) [Fact p.Prime] (e d : ℕ) (T_mat : Subgroup (Perm (Fin d → GaloisField p e))),
    1 ≤ e → 2 ≤ d → IsSimpleGroup T → (∃ x y : T, x * y ≠ y * x) →
    IsClassicalMatrixGroup p e d T_mat → Nonempty (T_mat →* T) →
    ∀ hsurj : ∃ ψ : T_mat →* T, Function.Surjective ψ,
      let _ := hsurj
      Nat.card (MulAut T ⧸ innAut T) ≤ 24 * e * d

/-- Clean small-dimension and exceptional classical degree/order bounds from [KL90, §4.1 & Thm 5.2.2]
covering cases outside `2`-transitive, `F2.L`, `G3`, `G4`, and `G5` (`d ≤ 4`, `PΩ_8^+` triality,
and `PΩ_{2m}^-` on `N_m`). -/
def ClassicalSmallDimResidual {n : ℕ} (T : Subgroup (Perm (Fin n))) (p e d : ℕ) : Prop :=
  let q := p ^ e
  (d = 2 ∧ Nat.card T ≤ q ^ 3 ∧ q ^ 2 ≤ 4 * n) ∨
  (d = 3 ∧ Nat.card T ≤ q ^ 4 ∧ q ^ 2 ≤ 4 * n) ∨
  (d = 4 ∧ Nat.card T ≤ q ^ 10 ∧ q ^ 3 ≤ 2 * n) ∨
  (d = 8 ∧ Nat.card T ≤ q ^ 28 ∧ q ^ 6 ≤ n) ∨
  (6 ≤ d ∧ Even d ∧ Nat.card T ≤ q ^ (d * (d - 1) / 2) ∧ q ^ ((d / 2) ^ 2) ≤ 4 * n)

/-- **[KL90, §2, §4.1 & Theorem 5.2.2]**: let `G ≤ Perm (Fin n)` (`n ≥ 2`) be primitive with
nonabelian simple classical socle `T ⊴ G`, `C_G(T) = ⊥`, acting via `IsClassicalSubspaceAction T p e d`.
Then either `G` is `2`-transitive, or `G` lies in `F2.L`, `G3`, `G4`, `G5`, or a small-dimensional /
exceptional subspace case of `ClassicalSmallDimResidual`. -/
def ClassicalMaximalSubspaceAction : Prop :=
  ∀ (n : ℕ) (G T : Subgroup (Perm (Fin n))) (p : ℕ) [Fact p.Prime] (e d : ℕ),
    2 ≤ n → IsPreprimitive G (Fin n) →
    T ≤ G → (T.subgroupOf G).Normal → IsSimpleGroup T → (∃ x y : T, x * y ≠ y * x) →
    Subgroup.centralizer (T : Set (Perm (Fin n))) ⊓ G = ⊥ →
    1 ≤ e → 2 ≤ d → IsClassicalSubspaceAction T p e d →
    IsMultiplyPretransitive G (Fin n) 2 ∨
      IsF2LKSpaceGroup G ∨
      IsG3FlagGroup G ∨
      IsF2P_G4 n G ∨
      IsF2Q_G5Group G ∨
      ClassicalSmallDimResidual T p e d

/-! ### Explicit complex-label open residual (synced with `coverage_report.md` & `Primitive_P_closure.md`) -/

/-- Open complex-label `F2.L` residual: `d ≥ 9`, `2 ≤ k < d/2`, `k < m*(gcd(d, q-1))`, and
`G` not normal in `PΓL_d(q)`. -/
def OpenF2LComplexResidual (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (p e d k : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 9 ≤ d ∧ 2 ≤ k ∧ 2 * k < d ∧
    ∃ φ : Fin f.natDegree ≃ KSubspace (GaloisField p e) d k,
      let G' := (GalLab f ℓ).map (permCongrHom φ).toMonoidHom
      PSLKSubspace (GaloisField p e) d k ≤ G' ∧
        G' ≤ (kSubActHom (GaloisField p e) d k).range ∧
        ¬ (G'.subgroupOf (kSubActHom (GaloisField p e) d k).range).Normal ∧
        k < ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd d (p ^ e - 1))

/-- Open complex-label `G3` residual: `d ≥ 9`, `|G| > n^8`, `gcd(d, q-1) ≥ 3`, and `G` not normal
in `PΓL_d(q).⟨γ⟩`. -/
def OpenG3ComplexResidual (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (p e d k : ℕ) (_ : Fact p.Prime) (_ : NeZero d) (isAnti : Bool)
    (ψ : Fin f.natDegree ≃ FlagGeom (GaloisField p e) d k isAnti)
    (_ : 1 ≤ e) (_ : 9 ≤ d) (_ : 1 ≤ k) (_ : 2 * k < d),
    FlagPSL (GaloisField p e) d k isAnti ≤ Geometry.tr ψ (GalLab f ℓ) ∧
    Geometry.tr ψ (GalLab f ℓ) ≤ FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti ∧
    ¬ Geometry.tr ψ (GalLab f ℓ) ≤ FlagPGammaL (GaloisField p e) d k isAnti ∧
    f.natDegree ^ 8 < Nat.card (GalLab f ℓ) ∧
    3 ≤ Nat.gcd d (p ^ e - 1) ∧
    ¬ (∀ a ∈ FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti,
        ∀ g ∈ Geometry.tr ψ (GalLab f ℓ), a * g * a⁻¹ ∈ Geometry.tr ψ (GalLab f ℓ))

/-- Open complex-label `G4` unitary (`PSU_d(q₀)`) residual: `|G| > (6n)^16`, `(q₀^(2d-2))^m* > (2n)^2`,
and `G` outside the normal `PΓU_d(q₀)` regime. -/
def OpenG4PSUComplexResidual (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (act : G4ActionKind) (p : ℕ) (_ : Fact p.Prime) (f_exp d k : ℕ),
    1 ≤ f_exp ∧ 4 ≤ d ∧
    IsG4Instance .su act p (2 * f_exp) d k f.natDegree (GalLab f ℓ) ∧
    g4Cutoff f.natDegree < Nat.card (GalLab f ℓ) ∧
    (2 * f.natDegree) ^ 2 <
      ((p ^ f_exp) ^ (2 * d - 2)) ^ ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd d (p ^ f_exp + 1)) ∧
    ¬ IsF2P_G4_ComplexPoly f.natDegree (GalLab f ℓ)

/-- Full open complex-label almost-simple residual: exactly the non-normal / unbounded-`m*` regimes
of `F2.L`, `G3`, and `G4 (PSU)`. -/
def OpenASComplexResidual (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  OpenF2LComplexResidual f ℓ ∨ OpenG3ComplexResidual f ℓ ∨ OpenG4PSUComplexResidual f ℓ

/-! ### Internal group-order and embedding helpers -/

private noncomputable def conjToMulAutHom {Ω : Type*} (G T : Subgroup (Perm Ω))
    (hTG : T ≤ G) (hNT : (T.subgroupOf G).Normal) : G →* MulAut T where
  toFun g :=
    { toFun := fun t => ⟨g.1 * t.1 * g.1⁻¹,
        hNT.conj_mem ⟨t.1, hTG t.2⟩ (by change t.1 ∈ T; exact t.2) g⟩
      invFun := fun t => ⟨g.1⁻¹ * t.1 * g.1, by
        have hc := hNT.conj_mem ⟨t.1, hTG t.2⟩ (by change t.1 ∈ T; exact t.2) g⁻¹
        simpa [Subgroup.mem_subgroupOf] using hc⟩
      left_inv := fun t => Subtype.ext (by simp [mul_assoc])
      right_inv := fun t => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun s t => Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.ext fun t => Subtype.ext (by simp)
  map_mul' g₁ g₂ := MulEquiv.ext fun t => Subtype.ext (by simp [mul_assoc])

private theorem conjToMulAutHom_injective {Ω : Type*} (G T : Subgroup (Perm Ω))
    (hTG : T ≤ G) (hNT : (T.subgroupOf G).Normal)
    (hcent : Subgroup.centralizer (T : Set (Perm Ω)) ⊓ G = ⊥) :
    Function.Injective (conjToMulAutHom G T hTG hNT) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hg_cent : g.1 ∈ Subgroup.centralizer (T : Set (Perm Ω)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    have h1 := congrArg (fun (α : MulAut T) => (α ⟨t, ht⟩).1) hg
    change g.1 * t * g.1⁻¹ = t at h1
    calc t * g.1 = (g.1 * t * g.1⁻¹) * g.1 := by rw [h1]
      _ = g.1 * t := by group
  have hmem : g.1 ∈ Subgroup.centralizer (T : Set (Perm Ω)) ⊓ G := ⟨hg_cent, g.2⟩
  rw [hcent, Subgroup.mem_bot] at hmem
  exact Subtype.ext hmem

private theorem card_le_card_T_mul_out {Ω : Type*} [Finite Ω] (G T : Subgroup (Perm Ω))
    (hTG : T ≤ G) (hNT : (T.subgroupOf G).Normal)
    (hcent : Subgroup.centralizer (T : Set (Perm Ω)) ⊓ G = ⊥) :
    Nat.card G ≤ Nat.card T * Nat.card (MulAut T ⧸ innAut T) := by
  classical
  have : Finite (MulAut T) :=
    Finite.of_injective (fun α : MulAut T => (α : T → T)) DFunLike.coe_injective
  have hG_le : Nat.card G ≤ Nat.card (MulAut T) :=
    Nat.card_le_card_of_injective _ (conjToMulAutHom_injective G T hTG hNT hcent)
  have hinn_le : Nat.card (innAut T) ≤ Nat.card T :=
    Nat.card_le_card_of_surjective (innAutHom T).rangeRestrict
      (innAutHom T).rangeRestrict_surjective
  have hAut_eq : Nat.card (MulAut T) = Nat.card (MulAut T ⧸ innAut T) * Nat.card (innAut T) := by
    rw [← Subgroup.index_eq_card (innAut T)]
    exact (Subgroup.index_mul_card (innAut T)).symm
  calc Nat.card G ≤ Nat.card (MulAut T) := hG_le
    _ = Nat.card (MulAut T ⧸ innAut T) * Nat.card (innAut T) := hAut_eq
    _ ≤ Nat.card (MulAut T ⧸ innAut T) * Nat.card T := Nat.mul_le_mul_left _ hinn_le
    _ = Nat.card T * Nat.card (MulAut T ⧸ innAut T) := mul_comm _ _

private theorem card_mulAut_alternating_le (m : ℕ) (hm5 : 5 ≤ m) (hm6 : m ≠ 6)
    (hAut : AutAlternating) :
    Nat.card (MulAut (alternatingGroup (Fin m))) ≤ Nat.factorial m := by
  classical
  let conjAlt : Perm (Fin m) →* MulAut (alternatingGroup (Fin m)) :=
    { toFun := fun σ =>
        { toFun := fun x => ⟨σ * x.1 * σ⁻¹,
            (alternatingGroup.normal (α := Fin m)).conj_mem x.1 x.2 σ⟩
          invFun := fun x => ⟨σ⁻¹ * x.1 * σ, by
            have h := (alternatingGroup.normal (α := Fin m)).conj_mem x.1 x.2 σ⁻¹
            simpa using h⟩
          left_inv := fun x => Subtype.ext (by simp [mul_assoc])
          right_inv := fun x => Subtype.ext (by simp [mul_assoc])
          map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
      map_one' := MulEquiv.ext fun x => Subtype.ext (by simp)
      map_mul' := fun σ τ => MulEquiv.ext fun x => Subtype.ext (by simp [mul_assoc]) }
  have hsurj : Function.Surjective conjAlt := by
    intro ψ
    obtain ⟨σ, hσ⟩ := hAut m hm5 hm6 ψ
    refine ⟨σ, MulEquiv.ext fun x => Subtype.ext (hσ x).symm⟩
  calc Nat.card (MulAut (alternatingGroup (Fin m)))
      ≤ Nat.card (Perm (Fin m)) := Nat.card_le_card_of_surjective conjAlt hsurj
    _ = Nat.factorial m := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private theorem card_le_factorial_of_iso_alt {Ω : Type} [Finite Ω] (G T : Subgroup (Perm Ω))
    (hTG : T ≤ G) (hNT : (T.subgroupOf G).Normal)
    (hcent : Subgroup.centralizer (T : Set (Perm Ω)) ⊓ G = ⊥)
    {m : ℕ} (hm5 : 5 ≤ m) (hm6 : m ≠ 6)
    (φ : T ≃* alternatingGroup (Fin m)) (hAut : AutAlternating) :
    Nat.card G ≤ Nat.factorial m := by
  classical
  have : Finite (MulAut T) :=
    Finite.of_injective (fun α : MulAut T => (α : T → T)) DFunLike.coe_injective
  have : Finite (MulAut (alternatingGroup (Fin m))) :=
    Finite.of_injective (fun α : MulAut (alternatingGroup (Fin m)) => (α : _ → _))
      DFunLike.coe_injective
  let mapAut : MulAut T → MulAut (alternatingGroup (Fin m)) := fun α =>
    φ.symm.trans (α.trans φ)
  have hmap_inj : Function.Injective mapAut := fun α₁ α₂ h => by
    apply MulEquiv.ext; intro t
    have ht := congrArg (fun (β : MulAut (alternatingGroup (Fin m))) => φ.symm (β (φ t))) h
    simpa [mapAut] using ht
  calc Nat.card G ≤ Nat.card (MulAut T) :=
        Nat.card_le_card_of_injective _ (conjToMulAutHom_injective G T hTG hNT hcent)
    _ ≤ Nat.card (MulAut (alternatingGroup (Fin m))) :=
        Nat.card_le_card_of_injective mapAut hmap_inj
    _ ≤ Nat.factorial m := card_mulAut_alternating_le m hm5 hm6 hAut

private theorem card_le_pow8_of_smallDim {n : ℕ} {G T : Subgroup (Perm (Fin n))}
    {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hn256 : 256 ≤ n)
    (hG_le : Nat.card G ≤ Nat.card T * (24 * e * d))
    (hres : ClassicalSmallDimResidual T p e d) :
    Nat.card G ≤ n ^ 8 := by
  set q := p ^ e
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have he_le_q : e ≤ q := (Nat.lt_two_pow_self (n := e)).le.trans (Nat.pow_le_pow_left hp2 e)
  rcases hres with ⟨rfl, hT, hq4n⟩ | ⟨rfl, hT, hq4n⟩ | ⟨rfl, hT, hq2n⟩ | ⟨rfl, hT, hq6n⟩ |
      ⟨hd6, hdEv, hT, hqm⟩
  · have hG_q : Nat.card G ≤ 48 * q ^ 4 := by
      calc Nat.card G ≤ Nat.card T * (24 * e * 2) := hG_le
        _ ≤ q ^ 3 * (48 * q) := Nat.mul_le_mul hT (by nlinarith)
        _ = 48 * q ^ 4 := by ring
    have hq4_n : q ^ 4 ≤ 16 * n ^ 2 := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left hq4n 2
        _ = 16 * n ^ 2 := by ring
    calc Nat.card G ≤ 48 * q ^ 4 := hG_q
      _ ≤ 48 * (16 * n ^ 2) := Nat.mul_le_mul_left 48 hq4_n
      _ = 768 * n ^ 2 := by ring
      _ ≤ n * n ^ 2 * n ^ 5 := by
          have h1 : 768 ≤ n * n ^ 5 := by
            have hn3 : 256 ^ 6 ≤ n ^ 6 := Nat.pow_le_pow_left hn256 6
            have h6 : n * n ^ 5 = n ^ 6 := by ring
            omega
          nlinarith
      _ = n ^ 8 := by ring
  · have hG_q : Nat.card G ≤ 72 * q ^ 5 := by
      calc Nat.card G ≤ Nat.card T * (24 * e * 3) := hG_le
        _ ≤ q ^ 4 * (72 * q) := Nat.mul_le_mul hT (by nlinarith)
        _ = 72 * q ^ 5 := by ring
    have hsq : Nat.card G ^ 2 ≤ (n ^ 8) ^ 2 := by
      have hq10 : q ^ 10 ≤ (4 * n) ^ 5 := by
        calc q ^ 10 = (q ^ 2) ^ 5 := by ring
          _ ≤ (4 * n) ^ 5 := Nat.pow_le_pow_left hq4n 5
      have h72 : 72 ^ 2 * 4 ^ 5 ≤ n ^ 11 := by
        have hn11 : 256 ^ 11 ≤ n ^ 11 := Nat.pow_le_pow_left hn256 11
        omega
      calc Nat.card G ^ 2 ≤ (72 * q ^ 5) ^ 2 := Nat.pow_le_pow_left hG_q 2
        _ = 72 ^ 2 * q ^ 10 := by ring
        _ ≤ 72 ^ 2 * (4 * n) ^ 5 := Nat.mul_le_mul_left _ hq10
        _ = (72 ^ 2 * 4 ^ 5) * n ^ 5 := by ring
        _ ≤ n ^ 11 * n ^ 5 := Nat.mul_le_mul_right _ h72
        _ = (n ^ 8) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hsq
  · have hG_q : Nat.card G ≤ 96 * q ^ 11 := by
      calc Nat.card G ≤ Nat.card T * (24 * e * 4) := hG_le
        _ ≤ q ^ 10 * (96 * q) := Nat.mul_le_mul hT (by nlinarith)
        _ = 96 * q ^ 11 := by ring
    have hcube : Nat.card G ^ 3 ≤ (n ^ 8) ^ 3 := by
      have hq33 : q ^ 33 ≤ (2 * n) ^ 11 := by
        calc q ^ 33 = (q ^ 3) ^ 11 := by ring
          _ ≤ (2 * n) ^ 11 := Nat.pow_le_pow_left hq2n 11
      have h96 : 96 ^ 3 * 2 ^ 11 ≤ n ^ 13 := by
        have hn13 : 256 ^ 13 ≤ n ^ 13 := Nat.pow_le_pow_left hn256 13
        omega
      calc Nat.card G ^ 3 ≤ (96 * q ^ 11) ^ 3 := Nat.pow_le_pow_left hG_q 3
        _ = 96 ^ 3 * q ^ 33 := by ring
        _ ≤ 96 ^ 3 * (2 * n) ^ 11 := Nat.mul_le_mul_left _ hq33
        _ = (96 ^ 3 * 2 ^ 11) * n ^ 11 := by ring
        _ ≤ n ^ 13 * n ^ 11 := Nat.mul_le_mul_right _ h96
        _ = (n ^ 8) ^ 3 := by ring
    exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hcube
  · have hG_q : Nat.card G ≤ 192 * q ^ 30 := by
      calc Nat.card G ≤ Nat.card T * (24 * e * 8) := hG_le
        _ ≤ q ^ 28 * (192 * q) := Nat.mul_le_mul hT (by nlinarith)
        _ = 192 * q ^ 29 := by ring
        _ ≤ 192 * q ^ 30 := Nat.mul_le_mul_left 192 (Nat.pow_le_pow_right (by omega) (by omega))
    have hq30 : q ^ 30 ≤ n ^ 5 := by
      calc q ^ 30 = (q ^ 6) ^ 5 := by ring
        _ ≤ n ^ 5 := Nat.pow_le_pow_left hq6n 5
    exact hG_q.trans (by
      calc 192 * q ^ 30 ≤ 192 * n ^ 5 := Nat.mul_le_mul_left 192 hq30
        _ ≤ n * n ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = n ^ 6 := by ring
        _ ≤ n ^ 8 := Nat.pow_le_pow_right (by omega) (by omega))
  · obtain ⟨m, hm⟩ := hdEv
    have hd_eq : d = 2 * m := by omega
    have hm3 : 3 ≤ m := by omega
    have hm_half : d / 2 = m := by omega
    have hdd : d * (d - 1) / 2 = 2 * m * m - m := by
      rw [hd_eq]
      have hdiv : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
      rw [hdiv, Nat.mul_div_right _ (by omega)]
      zify [show 1 ≤ 2 * m by omega, show m ≤ 2 * m * m by nlinarith]
      ring
    rw [hm_half] at hqm
    rw [hdd] at hT
    have hexp_le : 2 * m * m - m + 1 ≤ 2 * m ^ 2 := by
      have : 1 ≤ m := by omega
      zify [show m ≤ 2 * m * m by nlinarith]
      nlinarith
    have hm_le_4n : m ≤ 4 * n := by
      have h1 : m ≤ 2 ^ (m ^ 2) := (Nat.lt_two_pow_self (n := m)).le.trans
        (Nat.pow_le_pow_right (by decide) (by nlinarith))
      exact h1.trans ((Nat.pow_le_pow_left hq2 (m ^ 2)).trans hqm)
    have hq2m : q ^ (2 * m ^ 2) ≤ (4 * n) ^ 2 := by
      calc q ^ (2 * m ^ 2) = (q ^ (m ^ 2)) ^ 2 := by ring
        _ ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left hqm 2
    calc Nat.card G ≤ Nat.card T * (24 * e * d) := hG_le
      _ ≤ q ^ (2 * m * m - m) * (48 * m * q) := by
          refine Nat.mul_le_mul hT ?_
          rw [hd_eq]; nlinarith
      _ = 48 * m * q ^ (2 * m * m - m + 1) := by ring
      _ ≤ 48 * m * q ^ (2 * m ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_le)
      _ ≤ 48 * (4 * n) * (4 * n) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 48 hm_le_4n) hq2m
      _ = 3072 * n ^ 3 := by ring
      _ ≤ n ^ 5 * n ^ 3 := by
          have hn5 : 256 ^ 5 ≤ n ^ 5 := Nat.pow_le_pow_left hn256 5
          nlinarith
      _ = n ^ 8 := by ring

/-! ### Main `ResidualAS` reduction theorem -/

/-- **Main `ResidualAS` theorem**: every primitive `IsStandardAS` group in `UncoveredPrimitive`
(i.e. `256 ≤ n`, `n^8 < |G|`, non-giant, non-Cameron, non-`2`-transitive) either lies in one of the
five covered `AS` families (`F1`, `G5`, `F2.L`, `G3`, `G4`) or lies in the explicit complex-label
open residual `OpenASComplexResidual`. -/
theorem residualAS_covered_or_open
    (hAut : AutAlternating)
    (hOutLe : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T →
      (∃ x y : T, x * y ≠ y * x) → Nat.card (MulAut T ⧸ innAut T) ≤ Nat.card T)
    (hAltMax : AlternatingMaximalNonPrim)
    (hClAut : ClassicalAutOutBound)
    (hClSub : ClassicalMaximalSubspaceAction)
    {f : ℤ[X]} {ℓ : Labelling f}
    (h256 : 256 ≤ f.natDegree)
    (hn8 : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (hprim : IsPreprimitive (GalLab f ℓ) (Fin f.natDegree))
    (hnotGiant : ¬ IsGiant (GalLab f ℓ))
    (hnotCam : ¬ IsCameronGroup (GalLab f ℓ))
    (hnot2 : ¬ IsKTransitiveGal f 2)
    (hstd : IsStandardAS (GalLab f ℓ)) :
    IsF1PartitionAS (GalLab f ℓ) ∨
    IsF2Q_G5 (GalLab f ℓ) ∨
    IsF2LKSpaceComplexPoly f ℓ ∨
    IsG3Flag f ℓ ∨
    IsF2P_G4_ComplexPoly f.natDegree (GalLab f ℓ) ∨
    OpenASComplexResidual f ℓ := by
  classical
  set n := f.natDegree
  set G := GalLab f ℓ
  have hn2 : 2 ≤ n := by omega
  obtain ⟨T, hTG, hTnorm, hTsimp, hTnonab, hcent, hcase⟩ := hstd
  rcases hcase with ⟨m, hm5, φ, x₀, hx₀⟩ | ⟨p, hp, e, d, he, hd2, hclass⟩
  · have hm8 : 8 ≤ m := by
      by_contra hm_lt
      have hm_le7 : m ≤ 7 := by omega
      have hT_le : Nat.card T ≤ Nat.factorial 7 := by
        have h1 : Nat.card T = Nat.card (alternatingGroup (Fin m)) := Nat.card_congr φ.toEquiv
        have h2 : Nat.card (alternatingGroup (Fin m)) ≤ Nat.factorial m := by
          calc Nat.card (alternatingGroup (Fin m))
              ≤ Nat.card (Perm (Fin m)) :=
                Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
            _ = Nat.factorial m := by
                rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        exact (h1.trans_le h2).trans (Nat.factorial_le hm_le7)
      have hG_le : Nat.card G ≤ Nat.factorial 7 ^ 2 := by
        have h1 := card_le_card_T_mul_out G T hTG hTnorm hcent
        have h2 := hOutLe T hTsimp hTnonab
        calc Nat.card G ≤ Nat.card T * Nat.card (MulAut T ⧸ innAut T) := h1
          _ ≤ Nat.card T * Nat.card T := Nat.mul_le_mul_left _ h2
          _ ≤ Nat.factorial 7 * Nat.factorial 7 := Nat.mul_le_mul hT_le hT_le
          _ = Nat.factorial 7 ^ 2 := by ring
      have hn8_ge : Nat.factorial 7 ^ 2 ≤ n ^ 8 := by
        have h256_8 : Nat.factorial 7 ^ 2 ≤ 256 ^ 8 := by decide
        exact h256_8.trans (Nat.pow_le_pow_left h256 8)
      exact absurd (hG_le.trans hn8_ge) (not_le.2 hn8)
    rcases hAltMax (Fin n) G T m φ x₀ (by simp; omega) hprim hTG hTnorm hcent hm5
        (by omega) hx₀ with hGiant | ⟨k, hCam⟩ | ⟨a, b, e_eq, hmeq, ha2, hb2, hA_le, hG_le⟩
    · exact absurd hGiant hnotGiant
    · exact absurd ⟨m, k, 1, hCam⟩ hnotCam
    · by_cases ha3 : 3 ≤ a
      · exact Or.inl ⟨a, b, e_eq, ha3, hb2, by omega, hA_le, hG_le⟩
      · have ha_eq2 : a = 2 := by omega
        subst ha_eq2
        have hb4 : 4 ≤ b := by omega
        have hn_eq : n = Nat.card (Equipartition 2 b (2 * b)) := by
          simpa [Nat.card_eq_fintype_card] using Nat.card_congr e_eq
        have hG_fac : Nat.card G ≤ Nat.factorial (2 * b) :=
          hmeq ▸ card_le_factorial_of_iso_alt G T hTG hTnorm hcent hm5 (by omega) φ hAut
        have hfac_n8 := (PhaseB_PA_Cameron_F1.f1_a_eq_two_card_le_pow_eight (b := b)
          (by omega)).2
        rw [← hn_eq] at hfac_n8
        exact absurd (hG_fac.trans hfac_n8) (not_le.2 hn8)
  · have : Fact p.Prime := hp
    rcases hClSub n G T p e d hn2 hprim hTG hTnorm hTsimp hTnonab hcent he hd2 hclass with
        h2tr | hF2L | hG3 | hG4 | hG5 | hSmall
    · exact absurd ((isKTransitiveGal_iff ℓ 2).2 h2tr) hnot2
    · by_cases hcp : IsF2LKSpaceComplexPoly f ℓ
      · exact Or.inr (Or.inr (Or.inl hcp))
      · right; right; right; right; right; left
        have hF2L' : IsF2LKSpace f ℓ := (isF2LKSpaceGroup_iff f ℓ).1 hF2L
        obtain ⟨p', e', d', k', hp', he', hd9, hk2, h2k, φ', hS', hA'⟩ :=
          f2l_params_ge9_of_card_gt_pow8 hF2L' hn8
        have : Fact p'.Prime := ⟨hp'⟩
        have hnotQ : ¬ IsF2LKSpaceQRHFree f ℓ := fun hq => hcp (Or.inl hq)
        have hnotN : ¬ IsF2LKSpaceNormal f ℓ := fun hn' => hcp (Or.inr hn')
        have hnotNorm' : ¬ (((G.map (permCongrHom φ').toMonoidHom).subgroupOf
            (kSubActHom (GaloisField p' e') d' k').range).Normal) := fun hN =>
          hnotN ⟨p', e', d', k', hp', he', hk2, h2k, φ', hS', hA', hN⟩
        have hmstar : k' < ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd d' (p' ^ e' - 1)) := by
          by_contra hle
          have hdk : 2 * k' ≤ d' := by omega
          have hA_aut : (G.map (permCongrHom φ').toMonoidHom) ≤
              AutKSubspace (GaloisField p' e') d' k' := by
            have hne : ¬ (2 * k' = d') := by omega
            simpa [AutKSubspace, hne] using hA'
          exact hnotQ ⟨p', e', d', k', hp', he', hk2, hdk, Or.inr (Or.inr (not_lt.1 hle)),
            φ', hS', hA_aut⟩
        exact ⟨p', e', d', k', hp', he', hd9, hk2, h2k, φ', hS', hA', hnotNorm', hmstar⟩
    · by_cases hg3 : IsG3Flag f ℓ
      · exact Or.inr (Or.inr (Or.inr (Or.inl hg3)))
      · right; right; right; right; right; right; left
        obtain ⟨p', e', d', k', hp', hd0, isAnti, ψ, he', hd3, hk1, h2k, hPSL, hPG, hnotPGL⟩ := hG3
        have : Fact p'.Prime := hp'
        have : NeZero d' := hd0
        have hd9 : 9 ≤ d' := by
          by_contra hlt8
          have hd8 : d' ≤ 8 := by omega
          have hn_eq : n = Nat.card (FlagGeom (GaloisField p' e') d' k' isAnti) := by
            simpa [Nat.card_eq_fintype_card] using Nat.card_congr ψ
          have hG_card : Nat.card G ≤
              Nat.card (FlagPGammaLGamma (GaloisField p' e') d' k' (by omega) isAnti) := by
            have hmap : Nat.card G = Nat.card (Geometry.tr ψ G) :=
              Nat.card_congr (Subgroup.equivMapOfInjective G
                (Equiv.permCongrHom ψ).toMonoidHom (Equiv.permCongrHom ψ).injective).toEquiv
            rw [hmap]
            exact Subgroup.card_le_of_le hPG
          have hbound := card_flagPGammaLGamma_le_pow_eight_of_le_eight p' he' hd3 hd8 hk1 h2k isAnti
          rw [← hn_eq] at hbound
          exact absurd (hG_card.trans hbound) (not_le.2 hn8)
        have hnotAll : ¬ (Nat.card G ≤ n ^ 8 ∨ Nat.gcd d' (p' ^ e' - 1) ≤ 2 ∨
            ∀ a ∈ FlagPGammaLGamma (GaloisField p' e') d' k' (by omega) isAnti,
              ∀ g ∈ Geometry.tr ψ G, a * g * a⁻¹ ∈ Geometry.tr ψ G) := fun h =>
          hg3 ⟨p', e', d', k', hp', hd0, isAnti, ψ, he', hd3, hk1, h2k, hPSL, hPG, hnotPGL, h⟩
        have hnot23 := (not_or.1 hnotAll).2
        have hgcd3 : 3 ≤ Nat.gcd d' (p' ^ e' - 1) := by
          have := (not_or.1 hnot23).1
          omega
        exact ⟨p', e', d', k', hp', hd0, isAnti, ψ, he', hd9, hk1, h2k, hPSL, hPG, hnotPGL,
          hn8, hgcd3, (not_or.1 hnot23).2⟩
    · by_cases hg4 : IsF2P_G4_ComplexPoly n G
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg4))))
      · right; right; right; right; right; right; right
        obtain ⟨kind, act, p', hp', e', d', k', hinst⟩ := hG4
        have : Fact p'.Prime := hp'
        have hnotQ : ¬ IsF2P_G4_QRHFree n G := fun hq => hg4 (Or.inl hq)
        have hkind_su : kind = .su := by
          by_contra hne
          exact hnotQ ⟨kind, act, p', hp', e', d', k', hinst, Or.inr (Or.inl hne)⟩
        subst hkind_su
        rcases hinst with ⟨hprim_g, he', hd4, f_exp, he_eq, hf1, σ, B, hσ, hσ_ne, hB,
          H, hPSU, hPGU, hact⟩
        subst he_eq
        have hbig : g4Cutoff n < Nat.card G := by
          by_contra hle
          exact hnotQ ⟨.su, act, p', hp', 2 * f_exp, d', k',
            ⟨hprim_g, he', hd4, f_exp, rfl, hf1, σ, B, hσ, hσ_ne, hB, H, hPSU, hPGU, hact⟩,
            Or.inl (not_lt.1 hle)⟩
        have hmstar : (2 * n) ^ 2 < ((p' ^ f_exp) ^ (2 * d' - 2)) ^
            ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd d' (p' ^ f_exp + 1)) := by
          by_contra hle
          have hdiv : (2 * f_exp) / 2 = f_exp := by omega
          exact hnotQ ⟨.su, act, p', hp', 2 * f_exp, d', k',
            ⟨hprim_g, he', hd4, f_exp, rfl, hf1, σ, B, hσ, hσ_ne, hB, H, hPSU, hPGU, hact⟩,
            Or.inr (Or.inr (by simpa [hdiv] using not_lt.1 hle))⟩
        refine ⟨act, p', hp', f_exp, d', k', hf1, hd4, ?_, hbig, hmstar, hg4⟩
        exact ⟨hprim_g, by omega, hd4, f_exp, rfl, hf1, σ, B, hσ, hσ_ne, hB, H, hPSU, hPGU, hact⟩
    · exact Or.inr (Or.inl (isF2Q_G5_of_group hG5))
    · obtain ⟨T_mat, hTmat, ψ, hψ, -⟩ := hclass
      have hOut : Nat.card (MulAut T ⧸ innAut T) ≤ 24 * e * d :=
        hClAut (Fin n) T p e d T_mat he hd2 hTsimp hTnonab hTmat ⟨ψ⟩ ⟨ψ, hψ⟩
      have hG_le : Nat.card G ≤ Nat.card T * (24 * e * d) :=
        (card_le_card_T_mul_out G T hTG hTnorm hcent).trans (Nat.mul_le_mul_left _ hOut)
      exact absurd (card_le_pow8_of_smallDim he h256 hG_le hSmall) (not_le.2 hn8)

end GaloisGroups.E2E.Primitive.Main
