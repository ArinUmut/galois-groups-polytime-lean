import Mathlib
import GaloisGroups.E2E.Core.LandauProg
import GaloisGroups.E2E.Core.Primitivity
import GaloisGroups.E2E.Core.TransTest
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.ClassicalCertPart4
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundTensor
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundSlice
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundPolar
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundBlocks
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundLift
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundHelpers

/-!
# Four-Type Classical Certification (`SL`, `Sp`, `SU`, `Ω`) for `f3ClBGe2RecogP`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial LinearAlgebra.Projectivization commutatorElement Pointwise
open IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

set_option maxHeartbeats 800000 in
lemma c2_certify_polar_type {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime] (hf0 : 1 ≤ f₀) (hdQ1 : 1 ≤ dQ) (hfdQ : f₀ ≤ dQ)
    (ha0_14 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀) (hnQ : f.natDegree = (p ^ dQ) ^ (a₀ * b))
    (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ) (he0 : eF (fun _ => 0) = 0)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {vecIdx : Fin f.natDegree → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin f.natDegree}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    {orb3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    (horb3 : orb3 = (tupleOrbBoundedP f a 3 (by decide)).run O)
    {src0 : Fin f.natDegree} (hsrc0_zero : vecIdx src0 = 0)
    {r0 a0 : List (Fin f.natDegree)} {saBig : List (List (Fin f.natDegree))}
    {partsBig : List (List (Fin 2 ↪ Fin f.natDegree))}
    (hpart_len_eq : partsBig.length = saBig.length)
    (hr0_sub : ∀ x ∈ r0, x ∈ a0 ∧ x ≠ src0)
    (hsaBig_ne_sub : ∀ C ∈ saBig, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0)
    (hsaBig_uniq : ∀ v ∈ r0, ∃! idx : Fin saBig.length, v ∈ saBig[idx.1]'idx.2)
    {coordsA : Fin f.natDegree → Fin a₀ → Fin dQ → ZMod p}
    {toTensor : Fin f.natDegree → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (hsaBig_same : ∀ (idx : Fin saBig.length) (v : Fin f.natDegree), v ∈ saBig[idx.1]'idx.2 →
      ∀ h ∈ (saBig[idx.1]'idx.2).head?, ∃ c : GaloisField p dQ, c ≠ 0 ∧
        ∀ i : Fin a₀, eF (coordsA v i) = c * eF (coordsA h i))
    (hsaBig_head_nz : ∀ i : Fin saBig.length, (fun j => eF (coordsA ((saBig[i.1]'i.2).headD src0) j)) ≠ 0)
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    (hι_mat : letI := alg; ∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
      (c2MatTensorEquiv a₀ b).symm (ι v) i m = eF (toTensor (idxVec v) i m))
    (ha0_coords : ∀ x ∈ a0, ∀ i : Fin a₀, eF (coordsA x i) = eF (toTensor x i ⟨0, by omega⟩))
    (ha0_full : ∀ x : Fin f.natDegree, x ∈ a0 ↔ ∀ (m : Fin b), m.1 ≠ 0 → ∀ i : Fin a₀, eF (toTensor x i m) = 0)
    (hW_sem : letI := alg; ∀ g : GalLab f ℓ,
      let L : Perm (TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)) :=
        ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
      L ∈ GammaL (GaloisField p f₀) (TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)) ∧
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ)
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, L (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    {G₀' : Subgroup (Perm (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)))}
    (hG₀'_iff : letI := alg; ∀ L, L ∈ G₀' ↔
      ∃ g : MulAction.stabilizer (GalLab f ℓ) src0, ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1) = L)
    (hG₀'_add : letI := alg; ∀ L ∈ G₀', ∀ t₁ t₂, (L : Perm _) (t₁ + t₂) = L t₁ + L t₂)
    (hG₀'_split : letI := alg; ∀ L ∈ G₀',
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ)
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, (L : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    (hG₀'_card : Nat.card G₀' = Nat.card (MulAction.stabilizer (GalLab f ℓ) src0))
    (hG₀'_big : (p ^ dQ) ^ (7 * a₀ * b) < Nat.card G₀')
    (ρA : G₀' →* Perm (ℙ (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)))
    (ρB : G₀' →* Perm (ℙ (GaloisField p f₀) (Fin b → GaloisField p f₀)))
    (hcompat : letI := alg
      letI : Nonempty (Fin a₀) := ⟨⟨0, by omega⟩⟩
      letI : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
      ∀ (g : G₀') (gA : Perm (Fin a₀ → GaloisField p dQ))
        (gB : Perm (Fin b → GaloisField p f₀))
        (hgA : gA ∈ GammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
        (hgB : gB ∈ GammaL (GaloisField p f₀) (Fin b → GaloisField p f₀)),
        (∀ u w, (g.1 : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) →
        ρA g = projHom (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) ⟨gA, hgA⟩ ∧
        ρB g = projHom (GaloisField p f₀) (Fin b → GaloisField p f₀) ⟨gB, hgB⟩)
    (hH0_big : Nat.card (ℙ (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) ^ 8 < Nat.card ρA.range)
    (hH0_le_PGL : ρA.range ≤ PGammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hptOfIdx_inj : Function.Injective (fun i : Fin saBig.length =>
      Projectivization.mk (GaloisField p dQ) (fun j => eF (coordsA ((saBig[i.1]'i.2).headD src0) j)) (hsaBig_head_nz i)))
    (act : MulAction.stabilizer (GalLab f ℓ) src0 →* Perm (Fin partsBig.length))
    (hact_pt : ∀ (g : MulAction.stabilizer (GalLab f ℓ) src0) (i : Fin partsBig.length),
      Projectivization.mk (GaloisField p dQ) (fun j => eF (coordsA ((saBig[(act g i).1]'(hpart_len_eq ▸ (act g i).2)).headD src0) j))
          (hsaBig_head_nz ⟨(act g i).1, hpart_len_eq ▸ (act g i).2⟩) =
        ρA ⟨ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1), (hG₀'_iff _).2 ⟨g, rfl⟩⟩
          (Projectivization.mk (GaloisField p dQ) (fun j => eF (coordsA ((saBig[i.1]'(hpart_len_eq ▸ i.2)).headD src0) j))
            (hsaBig_head_nz ⟨i.1, hpart_len_eq ▸ i.2⟩)))
    (hPrim_act : IsPreprimitive act.range (Fin partsBig.length))
    {polar : C2PolarData p dQ a₀}
    (hpol_res :
      letI := alg
      let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
      let A := Fin a₀ → K_Q; let B := Fin b → K_q
      let vecA : Fin f.natDegree → A := fun x i => eF (coordsA x i)
      match polar.xType with
      | .sl =>
        (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0) ∧
        (∀ ui ∈ r0, ¬ ∃ B_orb ∈ orb3,
          (B_orb.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)).length =
            (p ^ dQ) ^ (a₀ - 1) - p ^ dQ ∧ ∃ i : Fin a₀, vecA ui = Pi.single i 1)
      | .sp =>
        (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0) ∧
        ∃ Bmat, polar.spB = some Bmat ∧
          ∃ Bform : LinearMap.BilinForm K_Q A,
            Bform.IsAlt ∧ Bform.Nondegenerate ∧
            (∀ u v, Bform u v = ∑ i : Fin a₀, ∑ j : Fin a₀, u i * eF (Bmat i j) * v j) ∧
            ∀ g : GalLab f ℓ,
              let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
              ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaSp K_Q A Bform ∧
                ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w
      | .su =>
        ∃ Hmat, polar.suH = some Hmat ∧
          ∃ (f_u : ℕ) (σ₀ : K_Q ≃+* K_Q),
            dQ = 2 * f_u ∧ 1 ≤ f_u ∧ σ₀.symm = σ₀ ∧ σ₀ ≠ RingEquiv.refl _ ∧
            (∀ x, σ₀ x = x ^ (p ^ f_u)) ∧
            let H : A → A → K_Q := fun u v => ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * eF (Hmat i j) * v j
            IsHermitianForm σ₀ H ∧
            (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0 ∧ H (vecA x) (vecA x) = 0) ∧
            ∀ g : GalLab f ℓ,
              let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
              ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaUV K_Q A H ∧
                ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w
      | .orth =>
        ∃ Qmat, polar.omegaQ = some Qmat ∧
          ∃ Q : QuadraticForm K_Q A,
            (QuadraticMap.polarBilin Q).Nondegenerate ∧
            (∀ u, Q u = ∑ i : Fin a₀, ∑ j : Fin a₀, if i.1 ≤ j.1 then eF (Qmat i j) * u i * u j else 0) ∧
            (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0 ∧ Q (vecA x) = 0) ∧
            ∀ g : GalLab f ℓ,
              let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
              ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaOV K_Q A Q ∧
                ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let A := Fin a₀ → K_Q; let B := Fin b → K_q
    (Nat.card (c2LinPartHom hvi hiv hAGL).range < f.natDegree * Nat.card (MulAction.stabilizer (GalLab f ℓ) src0)) ∧
    ∃ X : Subgroup (Perm A),
      IsClassicalMatrixGroup p dQ a₀ X ∧
      (match polar.xType with
       | .sl => X = SLV K_Q A
       | .sp => ∃ Bmat, polar.spB = some Bmat ∧
           ∃ Bform : LinearMap.BilinForm K_Q A,
             Bform.IsAlt ∧ Bform.Nondegenerate ∧
             (∀ u v, Bform u v = ∑ i : Fin a₀, ∑ j : Fin a₀, u i * eF (Bmat i j) * v j) ∧
             X = Sp K_Q A Bform ∧
             (∀ g ∈ G₀', ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaSp K_Q A Bform ∧
               ∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w)
       | .su => ∃ Hmat, polar.suH = some Hmat ∧
           ∃ (f_u : ℕ) (σ₀ : K_Q ≃+* K_Q),
             dQ = 2 * f_u ∧ σ₀.symm = σ₀ ∧ σ₀ ≠ RingEquiv.refl _ ∧
             (∀ x, σ₀ x = x ^ (p ^ f_u)) ∧
             let H : A → A → K_Q := fun u v => ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * eF (Hmat i j) * v j
             IsHermitianForm σ₀ H ∧ X = SUV K_Q A H ∧
             (∀ g ∈ G₀', ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaUV K_Q A H ∧
               ∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w)
       | .orth => ∃ Qmat, polar.omegaQ = some Qmat ∧
           ∃ Q : QuadraticForm K_Q A,
             (QuadraticMap.polarBilin Q).Nondegenerate ∧
             (∀ u, Q u = ∑ i : Fin a₀, ∑ j : Fin a₀, if i.1 ≤ j.1 then eF (Qmat i j) * u i * u j else 0) ∧
             X = OmegaV K_Q A Q ∧
             (∀ g ∈ G₀', ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaOV K_Q A Q ∧
               ∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w)) ∧
      ∃ Xtilde : Subgroup (Perm (TensorProduct K_q A B)),
        Xtilde ≤ G₀' ∧ (Xtilde.subgroupOf G₀').Normal ∧
        ∃ ψ : X →* Xtilde, Function.Bijective ψ ∧
          ∀ (x : X) (u : A) (w : B), (ψ x : Perm _) (u ⊗ₜ[K_q] w) = (x : Perm A) u ⊗ₜ[K_q] w := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  haveI : Finite (TensorProduct K_q A B) := Finite.of_equiv (Fin e → ZMod p) ι.toEquiv
  haveI : Finite (Perm (TensorProduct K_q A B)) := inferInstance
  haveI : Finite G₀' := inferInstance
  haveI : Nontrivial A := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  haveI : Nontrivial B := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hp_prime : Nat.Prime p := hp.out
  let G := GalLab f ℓ
  let G₀ := MulAction.stabilizer G src0
  let vecA : Fin f.natDegree → A := fun x i => eF (coordsA x i)
  let ptOfIdx : Fin saBig.length → ℙ K_Q A := fun i =>
    Projectivization.mk K_Q (vecA ((saBig[i.1]'i.2).headD src0)) (hsaBig_head_nz i)
  let hG0_to_G0' : ∀ g : G₀, G₀' := fun g =>
    ⟨ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1), (hG₀'_iff _).2 ⟨g, rfl⟩⟩
  have hperm_inv : ∀ (g : Perm A) (v : A), g (g⁻¹ v) = v := fun g v => g.apply_symm_apply v
  -- Helper: transport `IsPreprimitive act.range` along any equivariant bijection `Fin partsBig.length ≃ S`
  have hPrim_transport : ∀ {S : Type} (eS : Fin partsBig.length ≃ S)
      (H_S : Subgroup (Perm S)),
      (∀ π ∈ act.range, eS.permCongr π ∈ H_S) →
      IsPreprimitive H_S S := fun {S} eS H_S hle => by
    have h1 : IsPreprimitive (act.range.map (permCongrHom eS).toMonoidHom) S := by
      haveI := hPrim_act
      haveI : IsPretransitive (act.range.map (permCongrHom eS).toMonoidHom) S := ⟨fun s₁ s₂ => by
        obtain ⟨⟨π, hπ⟩, hπeq⟩ := MulAction.exists_smul_eq act.range (eS.symm s₁) (eS.symm s₂)
        exact ⟨⟨eS.permCongr π, ⟨π, hπ, rfl⟩⟩, by
          change eS.permCongr π s₁ = s₂
          simpa [Equiv.permCongr_apply] using congrArg eS hπeq⟩⟩
      refine ⟨fun {Bl} hB => ?_⟩
      have hB' : MulAction.IsBlock act.range (eS ⁻¹' Bl) :=
        MulAction.isBlock_iff_smul_eq_or_disjoint.2 fun ⟨π, hπ⟩ => by
          have h := MulAction.isBlock_iff_smul_eq_or_disjoint.1 hB ⟨eS.permCongr π, ⟨π, hπ, rfl⟩⟩
          change (eS.permCongr π) • Bl = Bl ∨ Disjoint ((eS.permCongr π) • Bl) Bl at h
          rcases h with heq | hdisj
          · left; ext x
            simp only [Set.mem_smul_set, Set.mem_preimage] at heq ⊢
            constructor
            · rintro ⟨y, hy, rfl⟩
              have : eS (π y) ∈ eS.permCongr π • Bl := ⟨eS y, hy, by simp [Equiv.permCongr_apply]⟩
              exact heq ▸ this
            · intro hx
              have : eS x ∈ eS.permCongr π • Bl := heq.symm ▸ hx
              obtain ⟨z, hz, hz_eq⟩ := this
              exact ⟨eS.symm z, by simpa using hz, eS.injective (by simpa [Equiv.permCongr_apply] using hz_eq)⟩
          · right; rw [Set.disjoint_left]; intro x hx1 hx2
            obtain ⟨y, hy, rfl⟩ := hx1
            exact Set.disjoint_left.1 hdisj ⟨eS y, hy, by simp [Equiv.permCongr_apply]⟩ hx2
      rcases MulAction.IsPreprimitive.isTrivialBlock_of_isBlock hB' with hsub | huniv
      · left; intro s₁ hs₁ s₂ hs₂
        exact eS.symm.injective (hsub (by simpa using hs₁) (by simpa using hs₂))
      · right; ext s; simp only [Set.mem_univ, iff_true]
        have : eS.symm s ∈ eS ⁻¹' Bl := huniv ▸ Set.mem_univ _; simpa using this
    haveI := h1
    haveI : IsPretransitive H_S S := ⟨fun s₁ s₂ => by
      obtain ⟨⟨σ, hσ⟩, hσeq⟩ := MulAction.exists_smul_eq (act.range.map (permCongrHom eS).toMonoidHom) s₁ s₂
      obtain ⟨π, hπ, rfl⟩ := hσ
      exact ⟨⟨eS.permCongr π, hle π hπ⟩, hσeq⟩⟩
    exact ⟨fun {Bl} hB => MulAction.IsPreprimitive.isTrivialBlock_of_isBlock
      (G := act.range.map (permCongrHom eS).toMonoidHom)
      (MulAction.isBlock_iff_smul_eq_or_disjoint.2 fun g => by
        rcases g with ⟨σ, ⟨π, hπ, rfl⟩⟩
        exact MulAction.isBlock_iff_smul_eq_or_disjoint.1 hB ⟨eS.permCongr π, hle π hπ⟩)⟩
  -- Helper: `4 * dQ * (Q - 1)^2 < Q^6` for `c2_lift_X_to_G0`
  have h4dQ_lt_Q6 : 4 * dQ * (p ^ dQ - 1) * (p ^ dQ - 1) < (p ^ dQ) ^ 6 := by
    have hQ2 : 2 ≤ p ^ dQ := le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
    have hdQ_lt : dQ < p ^ dQ := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_left hp_prime.two_le dQ)
    have h1 : (p ^ dQ - 1) * (p ^ dQ - 1) ≤ (p ^ dQ) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have h2 : 4 * dQ ≤ (p ^ dQ) ^ 3 := by
      have h4 : 4 ≤ (p ^ dQ) ^ 2 := by nlinarith
      calc 4 * dQ ≤ (p ^ dQ) ^ 2 * p ^ dQ := Nat.mul_le_mul h4 hdQ_lt.le
        _ = (p ^ dQ) ^ 3 := by ring
    calc 4 * dQ * (p ^ dQ - 1) * (p ^ dQ - 1)
        = (4 * dQ) * ((p ^ dQ - 1) * (p ^ dQ - 1)) := by ring
      _ ≤ (p ^ dQ) ^ 3 * (p ^ dQ) ^ 2 := Nat.mul_le_mul h2 h1
      _ = (p ^ dQ) ^ 5 := by ring
      _ < (p ^ dQ) ^ 6 := Nat.pow_lt_pow_right (by omega) (by omega)
  -- Helper: `Nat.card X ≤ (p ^ dQ - 1) * Nat.card (projImage X)`
  have hX_le_mul_PX : ∀ X : Subgroup (Perm A), X ≤ GammaL K_Q A →
      Nat.card X ≤ (p ^ dQ - 1) * Nat.card ((X.subgroupOf (GammaL K_Q A)).map (projHom K_Q A)) := fun X hX => by
    let fP : X →* ((X.subgroupOf (GammaL K_Q A)).map (projHom K_Q A)) :=
      ((projHom K_Q A).comp (Subgroup.inclusion hX)).codRestrict _ fun x => ⟨⟨x.1, hX x.2⟩, x.2, rfl⟩
    have hsurj : Function.Surjective fP := by
      rintro ⟨_, ⟨⟨g, hg⟩, hgX, rfl⟩⟩; exact ⟨⟨g, hgX⟩, rfl⟩
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup fP.ker
    have hquot : Nat.card (X ⧸ fP.ker) = Nat.card ((X.subgroupOf (GammaL K_Q A)).map (projHom K_Q A)) :=
      Nat.card_congr ((QuotientGroup.quotientKerEquivRange fP).toEquiv.trans
        (Equiv.ofBijective (fun y => y.1) ⟨Subtype.val_injective, fun y =>
          let ⟨x, hx⟩ := hsurj y; ⟨⟨y, ⟨x, hx⟩⟩, rfl⟩⟩))
    have hker_le : Nat.card fP.ker ≤ p ^ dQ - 1 := by
      have hker_sc := gammaL_ker_projHom_eq_scalars (K := K_Q) (V := A) (by rw [Module.finrank_fin_fun]; omega)
      have hex : ∀ x : fP.ker, ∃ c : K_Qˣ, ∀ u : A, x.1.1 u = c.1 • u := fun x => by
        have hx_k : (⟨x.1.1, hX x.1.2⟩ : GammaL K_Q A) ∈ (projHom K_Q A).ker := congrArg Subtype.val x.2
        rw [hker_sc] at hx_k; obtain ⟨c, hc⟩ := hx_k
        exact ⟨c, fun u => congrFun (congrArg DFunLike.coe (congrArg Subtype.val hc.symm)) u⟩
      have hinj : Function.Injective (fun x : fP.ker => Classical.choose (hex x)) := fun x₁ x₂ h => by
        have h1 := Classical.choose_spec (hex x₁); have h2 := Classical.choose_spec (hex x₂)
        dsimp only at h; rw [h] at h1
        exact Subtype.ext (Subtype.ext (Equiv.ext fun u => (h1 u).trans (h2 u).symm))
      calc Nat.card fP.ker ≤ Nat.card K_Qˣ := Nat.card_le_card_of_injective _ hinj
        _ = p ^ dQ - 1 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
            GaloisField.card p dQ (by omega)]
    rw [hmul, hquot, mul_comm]; exact Nat.mul_le_mul_right _ hker_le
  -- Helper: lift projective containment `ρA.range ≤ projImage M` to `GammaL` when `M` contains scalars
  have hlift_le : ∀ {M : Subgroup (Perm A)} (_hM : M ≤ GammaL K_Q A),
      (∀ c : K_Qˣ, (scalarHom K_Q A c).1 ∈ M) →
      ρA.range ≤ (M.subgroupOf (GammaL K_Q A)).map (projHom K_Q A) →
      (ρA.range.comap (projHom K_Q A)).map (GammaL K_Q A).subtype ≤ M := by
    rintro M _ hsc hle _ ⟨g, hg, rfl⟩
    obtain ⟨m, hm, hmeq⟩ := hle hg
    have hker : g * m⁻¹ ∈ (projHom K_Q A).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hmeq, mul_inv_cancel]
    rw [gammaL_ker_projHom_eq_scalars (K := K_Q) (V := A) (by rw [Module.finrank_fin_fun]; omega)] at hker
    obtain ⟨c, hc⟩ := hker
    have hg_eq : g.1 = (scalarHom K_Q A c).1 * m.1 := by
      have := congrArg Subtype.val hc; simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
      exact eq_mul_of_mul_inv_eq this.symm
    change g.1 ∈ M; rw [hg_eq]; exact M.mul_mem (hsc c) hm
  -- Helper: `Sp K_Q A Bform ≤ SLV K_Q A`
  have hSp_le_SLV : ∀ (Bform : LinearMap.BilinForm K_Q A), Bform.IsAlt → Bform.Nondegenerate →
      Sp K_Q A Bform ≤ SLV K_Q A := fun Bform hAlt hNd => by
    rw [← commutator_Sp_eq_self (by rw [Module.finrank_fin_fun]; omega) Bform hAlt hNd, Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨La, hLa⟩ := Sp_le_GLV K_Q A Bform ha
    obtain ⟨Lb, hLb⟩ := Sp_le_GLV K_Q A Bform hb
    let Lc : A ≃ₗ[K_Q] A := Lb.symm.trans (La.symm.trans (Lb.trans La))
    refine ⟨Lc, ?_, ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      have hdet : LinearEquiv.det Lc =
          (LinearEquiv.det La * (LinearEquiv.det La)⁻¹) * (LinearEquiv.det Lb * (LinearEquiv.det Lb)⁻¹) := by
        simp only [Lc, LinearEquiv.det_trans, LinearEquiv.det_symm, map_inv]; ac_rfl
      rw [hdet, mul_inv_cancel, mul_inv_cancel, one_mul]
    · refine Equiv.ext fun x => ?_
      change La (Lb (La.symm (Lb.symm x))) = (a * b * a⁻¹ * b⁻¹) x
      simp only [Perm.mul_apply, ← hLa, ← hLb]; rfl
  -- Helper: `dQ * (Q - 1)^2 < Q^6`
  have hdQ_lt_Q6 : dQ * (p ^ dQ - 1) * (p ^ dQ - 1) < (p ^ dQ) ^ 6 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : dQ ≤ 4 * dQ))) h4dQ_lt_Q6
  -- Helper: construct `mkA` for surjectivity of `ptOfIdx` onto `S_pts`
  let mkA : A → Fin f.natDegree := fun u => idxVec (ι.symm (u ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1))
  have hmkA_in : ∀ u : A, mkA u ∈ a0 := fun u => by
    rw [ha0_full]; intro m hm i
    have h1 := hι_mat (ι.symm (u ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1)) i m
    rw [AddEquiv.apply_symm_apply, c2MatTensorEquiv_symm_tmul] at h1
    have hmz : (Pi.single ⟨0, by omega⟩ (1 : K_q) : B) m = 0 :=
      Pi.single_eq_of_ne (fun h => hm (congrArg Fin.val h)) _
    simpa [mkA, hmz] using h1.symm
  have hmkA_vec : ∀ u : A, vecA (mkA u) = u := fun u => funext fun i => by
    change eF (coordsA (mkA u) i) = u i
    rw [ha0_coords _ (hmkA_in u) i]
    have h1 := hι_mat (ι.symm (u ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1)) i ⟨0, by omega⟩
    rw [AddEquiv.apply_symm_apply, c2MatTensorEquiv_symm_tmul] at h1
    simpa [mkA] using h1.symm
  have hmkA_ne_src0 : ∀ u : A, u ≠ 0 → mkA u ≠ src0 := fun u hu heq => hu (by
    rw [← hmkA_vec u, heq]; ext i
    change eF (coordsA src0 i) = 0
    rw [ha0_coords src0 (by rw [← heq]; exact hmkA_in u) i]
    have h1 := hι_mat (0 : Fin e → ZMod p) i ⟨0, by omega⟩
    rw [map_zero, map_zero] at h1
    have h0 : idxVec (0 : Fin e → ZMod p) = src0 := by rw [← hsrc0_zero, hvi]
    simpa [h0] using h1.symm)
  -- Case split on `polar.xType`: certify `Xtilde ≤ G₀'`, `(Xtilde.subgroupOf G₀').Normal`, `|W| < n * |G₀|`, and polar clauses!
  cases hxt : polar.xType with
  | sl =>
      rw [hxt] at hpol_res
      rcases hpol_res with ⟨hr0_all, hsl_no_perp⟩
      have hsurj_P : Function.Surjective (fun i : Fin partsBig.length => ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩) := fun P => by
        induction P using Projectivization.ind with
        | h u hu =>
          have hm_r0 : mkA u ∈ r0 := (hr0_all (mkA u) (hmkA_in u)).2 (hmkA_ne_src0 u hu)
          obtain ⟨idx, hidx_mem, _⟩ := hsaBig_uniq (mkA u) hm_r0
          refine ⟨⟨idx.1, hpart_len_eq.symm ▸ idx.2⟩, ?_⟩
          have hhd : (saBig[idx.1]'idx.2).headD src0 ∈ (saBig[idx.1]'idx.2).head? := by
            cases hC : saBig[idx.1]'idx.2 with
            | nil => exact absurd hC (hsaBig_ne_sub _ (List.getElem_mem idx.2)).1
            | cons _ _ => simp
          obtain ⟨c, hc_nz, hceq⟩ := hsaBig_same idx (mkA u) hidx_mem _ hhd
          symm; rw [Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 c hc_nz, funext fun j => ?_⟩
          have hj := hceq j; rw [show eF (coordsA (mkA u) j) = u j from congrFun (hmkA_vec u) j] at hj
          change c * eF (coordsA _ j) = u j; exact hj.symm
      let eP : Fin partsBig.length ≃ ℙ K_Q A := Equiv.ofBijective
        (fun i => ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩)
        ⟨fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val (hptOfIdx_inj h)), hsurj_P⟩
      have hH0_prim : IsPreprimitive ρA.range (ℙ K_Q A) :=
        hPrim_transport eP ρA.range (by
          rintro _ ⟨g, rfl⟩
          refine ⟨hG0_to_G0' g, Equiv.ext fun P => ?_⟩
          obtain ⟨i, rfl⟩ := eP.surjective P
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
          exact (hact_pt g i).symm)
      have hcert := psl_cert_of_aschbacher hPrimLit p dQ a₀ hdQ1 (by omega) ρA.range hH0_le_PGL hH0_prim hH0_big
      rcases hcert with hPSL | hC3 | ⟨_, Bform, hAlt, hNd, hPSp_le, hH0_Sp⟩
      · -- `PSL ≤ ρA.range`: lift `SLV` to `G₀'` and bound `|W|`
        have hPSL_eq : ((SLV K_Q A).subgroupOf (GammaL K_Q A)).map (projHom K_Q A) = PSL K_Q A :=
          (projImage_eq_map (SLV K_Q A) ((SLV_le_GLV K_Q A).trans (GLV_le_GammaL K_Q A)) _).symm
        have hGA_idx : Nat.card ((ρA.range.comap (projHom K_Q A)).map (GammaL K_Q A).subtype) <
            (p ^ dQ) ^ 6 * Nat.card (((SLV K_Q A).subgroupOf (GammaL K_Q A)).map (projHom K_Q A)) := by
          have hsub_le : (ρA.range.comap (projHom K_Q A)).map (GammaL K_Q A).subtype ≤ GammaL K_Q A := by
            rintro _ ⟨g, _, rfl⟩; exact g.2
          have h1 := Nat.card_le_card_of_injective (Subgroup.inclusion hsub_le) (Subgroup.inclusion_injective hsub_le)
          have h2 := c2_card_GammaL_le_mul_SLV (p := p) (dQ := dQ) (a₀ := a₀) hdQ1 (by omega)
          have h3 := hX_le_mul_PX (SLV K_Q A) ((SLV_le_GLV K_Q A).trans (GLV_le_GammaL K_Q A))
          calc _ ≤ Nat.card (GammaL K_Q A) := h1
            _ ≤ dQ * (p ^ dQ - 1) * Nat.card (SLV K_Q A) := h2
            _ ≤ dQ * (p ^ dQ - 1) * ((p ^ dQ - 1) * Nat.card _) := Nat.mul_le_mul_left _ h3
            _ = dQ * (p ^ dQ - 1) * (p ^ dQ - 1) * Nat.card _ := by ring
            _ < (p ^ dQ) ^ 6 * Nat.card _ := Nat.mul_lt_mul_of_pos_right hdQ_lt_Q6 Nat.card_pos
        have hSL_norm : ∀ g ∈ G₀', ∀ (gA : Perm A) (gB : Perm B),
            (∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
            ∀ x ∈ SLV K_Q A, gA * x * gA⁻¹ ∈ SLV K_Q A := fun g hg' gA gB htm x hx => by
          obtain ⟨σ, σB, gA0, gB0, _, haA, hsA, haB, _, htm0⟩ := hG₀'_split g hg'
          obtain ⟨c, _, hcA, _⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA haB
            (fun u w => (htm0 u w).symm.trans (htm u w))
          have hgA_gam : gA ∈ GammaL K_Q A := ⟨σ,
            fun u₁ u₂ => by rw [hcA (u₁ + u₂), haA, smul_add, ← hcA u₁, ← hcA u₂],
            fun r u => by rw [hcA (r • u), hsA, smul_comm, ← hcA u]⟩
          exact (SLV_normal_GammaL (K := K_Q) (d := a₀) (by omega : 2 ≤ a₀)).conj_mem
            ⟨x, GLV_le_GammaL K_Q A (SLV_le_GLV K_Q A hx)⟩ hx ⟨gA, hgA_gam⟩
        obtain ⟨Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩ :=
          c2_lift_X_to_G0 hf0 hdQ1 hfdQ ha0_14 hb h6b alg hG₀'_big hG₀'_add hG₀'_split ρA ρB hcompat
            le_rfl (commutator_SLV_eq_self K_Q (by omega)) hSL_norm
            (hPSL_eq.symm ▸ hPSL) (hPSL_eq.symm ▸ PSL_isSimpleGroup (by omega)) hGA_idx
        have hW_lt : Nat.card (c2LinPartHom hvi hiv hAGL).range < f.natDegree * Nat.card G₀ := by
          let W := (c2LinPartHom hvi hiv hAGL).range.map (permCongrHom ι.toEquiv).toMonoidHom
          have hW_card : Nat.card (c2LinPartHom hvi hiv hAGL).range = Nat.card W :=
            Nat.card_congr (Equiv.ofBijective (fun x => ⟨ι.toEquiv.permCongr x.1, ⟨x.1, x.2, rfl⟩⟩)
              ⟨fun _ _ h => Subtype.ext (ι.toEquiv.permCongr.injective (congrArg Subtype.val h)),
               fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩)
          rw [hW_card]
          refine c2_card_W_lt_n_mul_G0 hf0 hdQ1 hfdQ hb h6b hnQ alg
            (fun g hg => by rintro t₁ t₂; obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hg; exact (hW_sem x).1.choose_spec.1 t₁ t₂)
            (M_A := GammaL K_Q A)
            (fun g hg => by
              obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hg
              obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := (hW_sem x).2
              exact ⟨gA, gB, ⟨σ, haA, hsA⟩, ⟨σB, haB, hsB⟩, htm⟩)
            (fun gA hgA _ _ => ⟨trivial, hgA⟩)
            (fun gA ⟨σ, haA, hsA⟩ c => ⟨σ, fun u₁ u₂ => by simp [haA, smul_add],
              fun r u => by change algebraMap K_q K_Q c.1 • gA (r • u) = σ r • (algebraMap K_q K_Q c.1 • gA u); rw [hsA, smul_comm]⟩)
            (X_card := Nat.card (SLV K_Q A)) (G₀_card := Nat.card G₀)
            (by have h1 := c2_card_GammaL_le_mul_SLV (p := p) (dQ := dQ) (a₀ := a₀) hdQ1 (by omega)
                have hle : dQ * (p ^ dQ - 1) ≤ 4 * dQ * (p ^ dQ) ^ 2 :=
                  calc dQ * (p ^ dQ - 1) ≤ dQ * p ^ dQ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
                    _ ≤ dQ * (p ^ dQ) ^ 2 := Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_self _)
                    _ ≤ 4 * dQ * (p ^ dQ) ^ 2 := Nat.mul_le_mul_right _ (by omega)
                exact h1.trans (Nat.mul_le_mul_right _ hle))
            (by rw [← hG₀'_card, Nat.card_congr (Equiv.ofBijective ψ hψ_bij)]
                exact Nat.card_le_card_of_injective (Subgroup.inclusion hXt_le) (Subgroup.inclusion_injective hXt_le))
        exact ⟨hW_lt, SLV K_Q A, Or.inl rfl, rfl, Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩
      · exact absurd hH0_prim (not_isPreprimitive_of_preservesC3FieldExt ρA.range hC3)
      · -- Eliminate `PSp` in `.sl` via `c2_lift_X_to_G0` + `c2_sl_elim_psp`!
        exfalso
        have hPSp_eq : ((Sp K_Q A Bform).subgroupOf (GammaL K_Q A)).map (projHom K_Q A) = PSp K_Q A Bform :=
          (projImage_eq_map (Sp K_Q A Bform) ((Sp_le_GLV K_Q A Bform).trans (GLV_le_GammaL K_Q A)) _).symm
        have hsc_Sp : ∀ c : K_Qˣ, (scalarHom K_Q A c).1 ∈ GammaSp K_Q A Bform := fun c =>
          ⟨RingEquiv.refl _, c.1 ^ 2, pow_ne_zero 2 c.ne_zero,
            fun x y => by change c.1 • (x + y) = c.1 • x + c.1 • y; exact smul_add c.1 x y,
            fun a x => by change c.1 • (a • x) = a • (c.1 • x); exact smul_comm c.1 a x,
            fun u v => by
              change Bform (c.1 • u) (c.1 • v) = _
              rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]; simp [pow_two]; ring⟩
        have hlift_sp : (ρA.range.comap (projHom K_Q A)).map (GammaL K_Q A).subtype ≤ GammaSp K_Q A Bform :=
          hlift_le (GammaSp_le_GammaL Bform) hsc_Sp
            (by rwa [PGammaSp, projImage_eq_map _ (GammaSp_le_GammaL Bform)] at hH0_Sp)
        have hG₀_in_GammaSp : ∀ g : G₀,
            ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaSp K_Q A Bform ∧
              ∀ u w, (ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1)) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := fun g => by
          obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG₀'_split _ (hG0_to_G0' g).2
          have hproj_in : projHom K_Q A ⟨gA, ⟨σ, haA, hsA⟩⟩ ∈ ρA.range := by
            rw [← (hcompat (hG0_to_G0' g) gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).1]
            exact ⟨hG0_to_G0' g, rfl⟩
          exact ⟨gA, gB, hlift_sp ⟨⟨gA, ⟨σ, haA, hsA⟩⟩, hproj_in, rfl⟩, htm⟩
        have hGA_idx : Nat.card ((ρA.range.comap (projHom K_Q A)).map (GammaL K_Q A).subtype) <
            (p ^ dQ) ^ 6 * Nat.card (((Sp K_Q A Bform).subgroupOf (GammaL K_Q A)).map (projHom K_Q A)) := by
          have h1 := Nat.card_le_card_of_injective (Subgroup.inclusion hlift_sp) (Subgroup.inclusion_injective hlift_sp)
          have h2 := c2_card_GammaSp_le_mul_Sp (p := p) (dQ := dQ) (a₀ := a₀) hdQ1 Bform
          have h3 := hX_le_mul_PX (Sp K_Q A Bform) ((Sp_le_GLV K_Q A Bform).trans (GLV_le_GammaL K_Q A))
          calc _ ≤ Nat.card (GammaSp K_Q A Bform) := h1
            _ ≤ dQ * (p ^ dQ - 1) * Nat.card (Sp K_Q A Bform) := h2
            _ ≤ dQ * (p ^ dQ - 1) * ((p ^ dQ - 1) * Nat.card _) := Nat.mul_le_mul_left _ h3
            _ = dQ * (p ^ dQ - 1) * (p ^ dQ - 1) * Nat.card _ := by ring
            _ < (p ^ dQ) ^ 6 * Nat.card _ := Nat.mul_lt_mul_of_pos_right hdQ_lt_Q6 Nat.card_pos
        have hSp_norm : ∀ g ∈ G₀', ∀ (gA : Perm A) (gB : Perm B),
            (∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
            ∀ x ∈ Sp K_Q A Bform, gA * x * gA⁻¹ ∈ Sp K_Q A Bform := fun g hg' gA gB htm x hx => by
          obtain ⟨g0, rfl⟩ := (hG₀'_iff g).1 hg'
          obtain ⟨gA0, gB0, hgA0, htm0⟩ := hG₀_in_GammaSp g0
          obtain ⟨σ, c_sp, hc_sp_nz, haA, hsA, hB_sp⟩ := hgA0
          obtain ⟨_, _, gA', gB', _, haA', _, haB', _, htm'⟩ := hG₀'_split _ hg'
          obtain ⟨c, hc_nz, hcA, _⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
            (fun u w => (htm' u w).symm.trans (htm u w))
          obtain ⟨c0, hc0_nz, hcA0, _⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
            (fun u w => (htm' u w).symm.trans (htm0 u w))
          have hsc : ∀ v, gA v = (algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹) • gA0 v := fun v => by
            rw [hcA v, hcA0 v, smul_smul, mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hc0_nz), mul_one]
          have hsc_nz : algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹ ≠ 0 :=
            mul_ne_zero ((map_ne_zero _).2 hc_nz) (inv_ne_zero ((map_ne_zero _).2 hc0_nz))
          have hconj_eq : gA * x * gA⁻¹ = gA0 * x * gA0⁻¹ := Equiv.ext fun u => by
            obtain ⟨L, _, hL⟩ := hx
            have hsc_inv : ∀ v, gA⁻¹ v = gA0⁻¹ ((algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹)⁻¹ • v) := fun v =>
              gA.injective (by rw [hperm_inv, hsc, hperm_inv, smul_smul, mul_inv_cancel₀ hsc_nz, one_smul])
            have hgA0_inv_smul : ∀ r v, gA0⁻¹ (r • v) = σ.symm r • gA0⁻¹ v := fun r v =>
              gA0.injective (by rw [hperm_inv, hsA, RingEquiv.apply_symm_apply, hperm_inv])
            change gA (x (gA⁻¹ u)) = gA0 (x (gA0⁻¹ u))
            rw [hsc, hsc_inv, hgA0_inv_smul, ← hL]
            change _ • gA0 (L _) = gA0 (L _)
            rw [L.map_smul, hsA, RingEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hsc_nz, one_smul]
          rw [hconj_eq]
          obtain ⟨Lx, hLx_B, hLx_eq⟩ := hx
          let Lconj : A ≃ₗ[K_Q] A :=
            { toFun := fun u => gA0 (Lx (gA0⁻¹ u))
              invFun := fun u => gA0 (Lx.symm (gA0⁻¹ u))
              left_inv := fun u => by simp
              right_inv := fun u => by simp
              map_add' := fun u₁ u₂ => by
                have hinv_add : ∀ x y, gA0⁻¹ (x + y) = gA0⁻¹ x + gA0⁻¹ y := fun x y =>
                  gA0.injective (by simp [haA])
                simp [hinv_add, haA]
              map_smul' := fun r u => by
                have hinv_smul : ∀ r v, gA0⁻¹ (r • v) = σ.symm r • gA0⁻¹ v := fun r v =>
                  gA0.injective (by simp [hsA])
                simp [hinv_smul, hsA] }
          refine ⟨Lconj, fun u v => ?_, Equiv.ext fun u => by
            change gA0 ((linearToPerm K_Q A Lx) (gA0⁻¹ u)) = gA0 (x (gA0⁻¹ u)); rw [hLx_eq]⟩
          change Bform (gA0 (Lx (gA0⁻¹ u))) (gA0 (Lx (gA0⁻¹ v))) = Bform u v
          rw [hB_sp, hLx_B, ← hB_sp, hperm_inv, hperm_inv]
        obtain ⟨Xtilde, hXt_le, _, ψ, _, hψ_tm⟩ :=
          c2_lift_X_to_G0 hf0 hdQ1 hfdQ ha0_14 hb h6b alg hG₀'_big hG₀'_add hG₀'_split ρA ρB hcompat
            (hSp_le_SLV Bform hAlt hNd) (commutator_Sp_eq_self (by rw [Module.finrank_fin_fun]; omega) Bform hAlt hNd)
            hSp_norm (hPSp_eq.symm ▸ hPSp_le) (hPSp_eq.symm ▸ PSp_isSimpleGroup (by omega) hAlt hNd) hGA_idx
        exact c2_sl_elim_psp hO hg hdQ1 ha0_14 hb eF he0 alg hvi hiv hAGL horb3 hsrc0_zero
          ι hι_mat ha0_coords ha0_full hr0_all hsl_no_perp Bform hAlt hNd hG₀_in_GammaSp
          (fun x hx => by
            obtain ⟨g, hg_eq⟩ := (hG₀'_iff _).1 (hXt_le (ψ ⟨x, hx⟩).2)
            exact ⟨g, fun u w => by rw [hg_eq]; exact hψ_tm ⟨x, hx⟩ u w⟩)
  | sp =>
      rw [hxt] at hpol_res
      rcases hpol_res with ⟨hr0_all, Bmat, hBmat, Bform, hAlt, hNd, hBform_eq, hW_Sp⟩
      have hsurj_P : Function.Surjective (fun i : Fin partsBig.length => ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩) := fun P => by
        induction P using Projectivization.ind with
        | h u hu =>
          have hm_r0 : mkA u ∈ r0 := (hr0_all (mkA u) (hmkA_in u)).2 (hmkA_ne_src0 u hu)
          obtain ⟨idx, hidx_mem, _⟩ := hsaBig_uniq (mkA u) hm_r0
          refine ⟨⟨idx.1, hpart_len_eq.symm ▸ idx.2⟩, ?_⟩
          have hhd : (saBig[idx.1]'idx.2).headD src0 ∈ (saBig[idx.1]'idx.2).head? := by
            cases hC : saBig[idx.1]'idx.2 with
            | nil => exact absurd hC (hsaBig_ne_sub _ (List.getElem_mem idx.2)).1
            | cons _ _ => simp
          obtain ⟨c, hc_nz, hceq⟩ := hsaBig_same idx (mkA u) hidx_mem _ hhd
          symm; rw [Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 c hc_nz, funext fun j => ?_⟩
          have hj := hceq j; rw [show eF (coordsA (mkA u) j) = u j from congrFun (hmkA_vec u) j] at hj
          change c * eF (coordsA _ j) = u j; exact hj.symm
      let eP : Fin partsBig.length ≃ ℙ K_Q A := Equiv.ofBijective
        (fun i => ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩)
        ⟨fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val (hptOfIdx_inj h)), hsurj_P⟩
      have hH0_prim : IsPreprimitive ρA.range (ℙ K_Q A) :=
        hPrim_transport eP ρA.range (by
          rintro _ ⟨g, rfl⟩; refine ⟨hG0_to_G0' g, Equiv.ext fun P => ?_⟩
          obtain ⟨i, rfl⟩ := eP.surjective P
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
          exact (hact_pt g i).symm)
      have hH0_Sp : ρA.range ≤ PGammaSp K_Q A Bform := by
        rintro _ ⟨g, rfl⟩; obtain ⟨g0, hg0⟩ := (hG₀'_iff g.1).1 g.2
        obtain ⟨gA, gB, hgA_Sp, htm⟩ := hW_Sp g0.1
        obtain ⟨_, σB', gA', gB', _, haA', _, haB', hsB', htm'⟩ := hG₀'_split g.1 g.2
        rw [hg0] at htm
        obtain ⟨c, hc_nz, _, hcB⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
          (fun u w => (htm' u w).symm.trans (htm u w))
        have hgB_gam : gB ∈ GammaL K_q B := ⟨σB',
          fun w₁ w₂ => by rw [hcB, hcB, hcB, haB', smul_add],
          fun r w => by rw [hcB, hcB, hsB', smul_comm]⟩
        rw [(hcompat g gA gB (GammaSp_le_GammaL Bform hgA_Sp) hgB_gam htm).1, PGammaSp, projImage_eq_map _ (GammaSp_le_GammaL Bform)]
        exact ⟨⟨gA, GammaSp_le_GammaL Bform hgA_Sp⟩, hgA_Sp, rfl⟩
      have hcert := psp_cert_of_aschbacher hPrimLit p dQ a₀ Bform hdQ1 (by omega) hAlt hNd ρA.range hH0_Sp hH0_prim hH0_big
      have hPSp_le : PSp K_Q A Bform ≤ ρA.range :=
        hcert.resolve_right fun hC3 => not_isPreprimitive_of_preservesC3FieldExt ρA.range hC3 hH0_prim
      have hPSp_eq : ((Sp K_Q A Bform).subgroupOf (GammaL K_Q A)).map (projHom K_Q A) = PSp K_Q A Bform :=
        (projImage_eq_map (Sp K_Q A Bform) ((Sp_le_GLV K_Q A Bform).trans (GLV_le_GammaL K_Q A)) _).symm
      have hGA_idx : Nat.card ((ρA.range.comap (projHom K_Q A)).map (GammaL K_Q A).subtype) <
          (p ^ dQ) ^ 6 * Nat.card (((Sp K_Q A Bform).subgroupOf (GammaL K_Q A)).map (projHom K_Q A)) := by
        have hsc_Sp : ∀ c : K_Qˣ, (scalarHom K_Q A c).1 ∈ GammaSp K_Q A Bform := fun c =>
          ⟨RingEquiv.refl _, c.1 ^ 2, pow_ne_zero 2 c.ne_zero,
            fun x y => by change c.1 • (x + y) = c.1 • x + c.1 • y; exact smul_add c.1 x y,
            fun a x => by change c.1 • (a • x) = a • (c.1 • x); exact smul_comm c.1 a x,
            fun u v => by
              change Bform (c.1 • u) (c.1 • v) = _
              rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]; simp [pow_two]; ring⟩
        have hsub_le := hlift_le (GammaSp_le_GammaL Bform) hsc_Sp
          (by rwa [PGammaSp, projImage_eq_map _ (GammaSp_le_GammaL Bform)] at hH0_Sp)
        have h1 := Nat.card_le_card_of_injective (Subgroup.inclusion hsub_le) (Subgroup.inclusion_injective hsub_le)
        have h2 := c2_card_GammaSp_le_mul_Sp (p := p) (dQ := dQ) (a₀ := a₀) hdQ1 Bform
        have h3 := hX_le_mul_PX (Sp K_Q A Bform) ((Sp_le_GLV K_Q A Bform).trans (GLV_le_GammaL K_Q A))
        calc _ ≤ Nat.card (GammaSp K_Q A Bform) := h1
          _ ≤ dQ * (p ^ dQ - 1) * Nat.card (Sp K_Q A Bform) := h2
          _ ≤ dQ * (p ^ dQ - 1) * ((p ^ dQ - 1) * Nat.card _) := Nat.mul_le_mul_left _ h3
          _ = dQ * (p ^ dQ - 1) * (p ^ dQ - 1) * Nat.card _ := by ring
          _ < (p ^ dQ) ^ 6 * Nat.card _ := Nat.mul_lt_mul_of_pos_right hdQ_lt_Q6 Nat.card_pos
      have hSp_norm : ∀ g ∈ G₀', ∀ (gA : Perm A) (gB : Perm B),
          (∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
          ∀ x ∈ Sp K_Q A Bform, gA * x * gA⁻¹ ∈ Sp K_Q A Bform := fun g hg' gA gB htm x hx => by
        obtain ⟨g0, rfl⟩ := (hG₀'_iff g).1 hg'
        obtain ⟨gA0, gB0, hgA0, htm0⟩ := hW_Sp g0.1
        obtain ⟨σ, c_sp, hc_sp_nz, haA, hsA, hB_sp⟩ := hgA0
        obtain ⟨_, _, gA', gB', _, haA', _, haB', _, htm'⟩ := hG₀'_split _ hg'
        obtain ⟨c, hc_nz, hcA, _⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
          (fun u w => (htm' u w).symm.trans (htm u w))
        obtain ⟨c0, hc0_nz, hcA0, _⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
          (fun u w => (htm' u w).symm.trans (htm0 u w))
        have hsc : ∀ v, gA v = (algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹) • gA0 v := fun v => by
          rw [hcA v, hcA0 v, smul_smul, mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hc0_nz), mul_one]
        have hsc_nz : algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹ ≠ 0 :=
          mul_ne_zero ((map_ne_zero _).2 hc_nz) (inv_ne_zero ((map_ne_zero _).2 hc0_nz))
        have hconj_eq : gA * x * gA⁻¹ = gA0 * x * gA0⁻¹ := Equiv.ext fun u => by
          obtain ⟨L, _, hL⟩ := hx
          have hsc_inv : ∀ v, gA⁻¹ v = gA0⁻¹ ((algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹)⁻¹ • v) := fun v =>
            gA.injective (by rw [hperm_inv, hsc, hperm_inv, smul_smul, mul_inv_cancel₀ hsc_nz, one_smul])
          have hgA0_inv_smul : ∀ r v, gA0⁻¹ (r • v) = σ.symm r • gA0⁻¹ v := fun r v =>
            gA0.injective (by rw [hperm_inv, hsA, RingEquiv.apply_symm_apply, hperm_inv])
          change gA (x (gA⁻¹ u)) = gA0 (x (gA0⁻¹ u))
          rw [hsc, hsc_inv, hgA0_inv_smul, ← hL]
          change _ • gA0 (L _) = gA0 (L _)
          rw [L.map_smul, hsA, RingEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hsc_nz, one_smul]
        rw [hconj_eq]
        obtain ⟨Lx, hLx_B, hLx_eq⟩ := hx
        let Lconj : A ≃ₗ[K_Q] A :=
          { toFun := fun u => gA0 (Lx (gA0⁻¹ u))
            invFun := fun u => gA0 (Lx.symm (gA0⁻¹ u))
            left_inv := fun u => by simp
            right_inv := fun u => by simp
            map_add' := fun u₁ u₂ => by
              have hinv_add : ∀ x y, gA0⁻¹ (x + y) = gA0⁻¹ x + gA0⁻¹ y := fun x y => gA0.injective (by simp [haA])
              simp [hinv_add, haA]
            map_smul' := fun r u => by
              have hinv_smul : ∀ r v, gA0⁻¹ (r • v) = σ.symm r • gA0⁻¹ v := fun r v => gA0.injective (by simp [hsA])
              simp [hinv_smul, hsA] }
        refine ⟨Lconj, fun u v => ?_, Equiv.ext fun u => by
          change gA0 ((linearToPerm K_Q A Lx) (gA0⁻¹ u)) = gA0 (x (gA0⁻¹ u)); rw [hLx_eq]⟩
        change Bform (gA0 (Lx (gA0⁻¹ u))) (gA0 (Lx (gA0⁻¹ v))) = Bform u v
        rw [hB_sp, hLx_B, ← hB_sp, hperm_inv, hperm_inv]
      obtain ⟨Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩ :=
        c2_lift_X_to_G0 hf0 hdQ1 hfdQ ha0_14 hb h6b alg hG₀'_big hG₀'_add hG₀'_split ρA ρB hcompat
          (hSp_le_SLV Bform hAlt hNd) (commutator_Sp_eq_self (by rw [Module.finrank_fin_fun]; omega) Bform hAlt hNd)
          hSp_norm (hPSp_eq.symm ▸ hPSp_le) (hPSp_eq.symm ▸ PSp_isSimpleGroup (by omega) hAlt hNd) hGA_idx
      have hW_lt : Nat.card (c2LinPartHom hvi hiv hAGL).range < f.natDegree * Nat.card G₀ := by
        let W := (c2LinPartHom hvi hiv hAGL).range.map (permCongrHom ι.toEquiv).toMonoidHom
        have hW_card : Nat.card (c2LinPartHom hvi hiv hAGL).range = Nat.card W :=
          Nat.card_congr (Equiv.ofBijective (fun x => ⟨ι.toEquiv.permCongr x.1, ⟨x.1, x.2, rfl⟩⟩)
            ⟨fun _ _ h => Subtype.ext (ι.toEquiv.permCongr.injective (congrArg Subtype.val h)),
             fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩)
        rw [hW_card]
        refine c2_card_W_lt_n_mul_G0 hf0 hdQ1 hfdQ hb h6b hnQ alg
          (fun g hg => by rintro t₁ t₂; obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hg; exact (hW_sem x).1.choose_spec.1 t₁ t₂)
          (M_A := GammaSp K_Q A Bform)
          (fun g hg => by
            obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hg
            obtain ⟨gA, gB, hgA, htm⟩ := hW_Sp x
            obtain ⟨_, σB', gA', gB', _, haA', _, haB', hsB', htm'⟩ := (hW_sem x).2
            obtain ⟨c, _, _, hcB⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
              (fun u w => (htm' u w).symm.trans (htm u w))
            refine ⟨gA, gB, hgA, ⟨σB',
              fun w₁ w₂ => by rw [hcB, hcB, hcB, haB', smul_add],
              fun r w => by rw [hcB, hcB, hsB', smul_comm]⟩, htm⟩)
          (fun gA hgA _ _ => ⟨trivial, GammaSp_le_GammaL Bform hgA⟩)
          (fun gA ⟨σ, c_sp, hc_sp_nz, haA, hsA, hB_sp⟩ c =>
            ⟨σ, (algebraMap K_q K_Q c.1) ^ 2 * c_sp,
              mul_ne_zero (pow_ne_zero 2 ((map_ne_zero _).2 c.ne_zero)) hc_sp_nz,
              fun u₁ u₂ => by simp [haA, smul_add],
              fun r u => by change algebraMap K_q K_Q c.1 • gA (r • u) = σ r • (algebraMap K_q K_Q c.1 • gA u); rw [hsA, smul_comm],
              fun u v => by
                change Bform (algebraMap K_q K_Q c.1 • gA u) (algebraMap K_q K_Q c.1 • gA v) = _
                rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hB_sp]; ring⟩)
          (X_card := Nat.card (Sp K_Q A Bform)) (G₀_card := Nat.card G₀)
          (by have h1 := c2_card_GammaSp_le_mul_Sp (p := p) (dQ := dQ) (a₀ := a₀) hdQ1 Bform
              have hle : dQ * (p ^ dQ - 1) ≤ 4 * dQ * (p ^ dQ) ^ 2 :=
                calc dQ * (p ^ dQ - 1) ≤ dQ * p ^ dQ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
                  _ ≤ dQ * (p ^ dQ) ^ 2 := Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_self _)
                  _ ≤ 4 * dQ * (p ^ dQ) ^ 2 := Nat.mul_le_mul_right _ (by omega)
              exact h1.trans (Nat.mul_le_mul_right _ hle))
          (by rw [← hG₀'_card, Nat.card_congr (Equiv.ofBijective ψ hψ_bij)]
              exact Nat.card_le_card_of_injective (Subgroup.inclusion hXt_le) (Subgroup.inclusion_injective hXt_le))
      exact ⟨hW_lt, Sp K_Q A Bform, Or.inr (Or.inl ⟨Bform, hAlt, hNd, rfl⟩),
        ⟨Bmat, hBmat, Bform, hAlt, hNd, hBform_eq, rfl, fun g hg' => by
          obtain ⟨g0, rfl⟩ := (hG₀'_iff g).1 hg'; exact hW_Sp g0.1⟩,
        Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩
  | su =>
      rw [hxt] at hpol_res
      rcases hpol_res with ⟨Hmat, hHmat, f_u, σ₀, hdQ_2fu, hfu1, hσ_inv, hσ_ne, hσ_frob, hH_herm, hr0_H, hW_SU⟩
      have hS_iff : ∀ u : A, u ≠ 0 → (mkA u ∈ r0 ↔ (∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * eF (Hmat i j) * u j) = 0) :=
        fun u hu => by
          have hmk : ∀ i : Fin a₀, eF (coordsA (mkA u) i) = u i := fun i => congrFun (hmkA_vec u) i
          rw [hr0_H (mkA u) (hmkA_in u)]; simp only [hmk]
          exact ⟨fun h => h.2, fun h => ⟨hmkA_ne_src0 u hu, h⟩⟩
      let H : A → A → K_Q := fun u v => ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * eF (Hmat i j) * v j
      let S_pts := {P : ℙ K_Q A // H P.rep P.rep = 0}
      have hH_rep_iff : ∀ (u : A) (hu : u ≠ 0), H (Projectivization.mk K_Q u hu).rep (Projectivization.mk K_Q u hu).rep = 0 ↔ H u u = 0 := fun u hu => by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K_Q u hu))
        rw [← hc]
        have h1 : H (c • u) (c • u) = σ₀ c.1 * c.1 * H u u := by
          have hsm : ∀ i, (c • u) i = c.1 * u i := fun _ => rfl
          simp only [H, hsm, map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h1]; exact mul_eq_zero.trans ⟨fun h => h.resolve_left (mul_ne_zero ((map_ne_zero σ₀).2 c.ne_zero) c.ne_zero), Or.inr⟩
      have hpt_in_S : ∀ i : Fin saBig.length, H (ptOfIdx i).rep (ptOfIdx i).rep = 0 := fun i => by
        rw [hH_rep_iff]
        have hhi : (saBig[i.1]'i.2).headD src0 ∈ r0 := by
          cases hC : saBig[i.1]'i.2 with
          | nil => exact absurd hC (hsaBig_ne_sub _ (List.getElem_mem i.2)).1
          | cons hd tl => exact (hsaBig_ne_sub _ (List.getElem_mem i.2)).2 hd (by simp [hC])
        exact ((hr0_H _ (hr0_sub _ hhi).1).1 hhi).2
      have hsurj_S : Function.Surjective (fun i : Fin partsBig.length => (⟨ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩, hpt_in_S _⟩ : S_pts)) := fun ⟨P, hP⟩ => by
        have hHu : H P.rep P.rep = 0 := hP
        have hm_r0 : mkA P.rep ∈ r0 := (hS_iff P.rep P.rep_nonzero).2 hHu
        obtain ⟨idx, hidx_mem, _⟩ := hsaBig_uniq (mkA P.rep) hm_r0
        refine ⟨⟨idx.1, hpart_len_eq.symm ▸ idx.2⟩, Subtype.ext ?_⟩
        dsimp only
        have hhd : (saBig[idx.1]'idx.2).headD src0 ∈ (saBig[idx.1]'idx.2).head? := by
          cases hC : saBig[idx.1]'idx.2 with
          | nil => exact absurd hC (hsaBig_ne_sub _ (List.getElem_mem idx.2)).1
          | cons _ _ => simp
        obtain ⟨c, hc_nz, hceq⟩ := hsaBig_same idx (mkA P.rep) hidx_mem _ hhd
        rw [← Projectivization.mk_rep P]
        symm; rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 c hc_nz, funext fun j => ?_⟩
        have hj := hceq j; rw [show eF (coordsA (mkA P.rep) j) = P.rep j from congrFun (hmkA_vec P.rep) j] at hj
        change c * eF (coordsA _ j) = P.rep j; exact hj.symm
      let eS : Fin partsBig.length ≃ S_pts := Equiv.ofBijective
        (fun i => ⟨ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩, hpt_in_S _⟩)
        ⟨fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val (hptOfIdx_inj (congrArg Subtype.val h))), hsurj_S⟩
      have hH0_U : ρA.range ≤ PGammaU K_Q A H := by
        rintro _ ⟨g, rfl⟩; obtain ⟨g0, hg0⟩ := (hG₀'_iff g.1).1 g.2
        obtain ⟨gA, gB, hgA_U, htm⟩ := hW_SU g0.1
        obtain ⟨_, σB', gA', gB', _, haA', _, haB', hsB', htm'⟩ := hG₀'_split g.1 g.2
        rw [hg0] at htm
        obtain ⟨c, _, _, hcB⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
          (fun u w => (htm' u w).symm.trans (htm u w))
        have hgB_gam : gB ∈ GammaL K_q B := ⟨σB',
          fun w₁ w₂ => by rw [hcB, hcB, hcB, haB', smul_add],
          fun r w => by rw [hcB, hcB, hsB', smul_comm]⟩
        rw [(hcompat g gA gB hgA_U.1 hgB_gam htm).1, PGammaU, projImage_eq_map (GammaUV K_Q A H) (fun _ h => h.1)]
        exact ⟨⟨gA, hgA_U.1⟩, hgA_U, rfl⟩
      have hinvS : ∀ π ∈ ρA.range, ∀ P : S_pts, H (π P.1).rep (π P.1).rep = 0 := fun π hπ P => by
        obtain ⟨g, rfl⟩ := hπ
        obtain ⟨g0, hg0⟩ := (hG₀'_iff g.1).1 g.2
        obtain ⟨i, hi⟩ := eS.surjective P
        have hG0eq : (⟨ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g0.1), (hG₀'_iff _).2 ⟨g0, rfl⟩⟩ : G₀') = g := Subtype.ext hg0
        have h1 := hact_pt g0 i
        rw [hG0eq] at h1
        have hP1 : P.1 = ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩ := (congrArg Subtype.val hi).symm
        rw [hP1]; change H (ρA g (Projectivization.mk K_Q (fun j => eF (coordsA _ j)) _)).rep _ = 0
        rw [← h1]; exact hpt_in_S ⟨(act g0 i).1, hpart_len_eq ▸ (act g0 i).2⟩
      let H_S : Subgroup (Perm S_pts) := act.range.map (permCongrHom eS).toMonoidHom
      have hprimS : ∃ H_S' : Subgroup (Perm S_pts),
          (∀ π ∈ ρA.range, ∃ πs ∈ H_S', ∀ P, (πs P).1 = π P.1) ∧
          (∀ πs ∈ H_S', ∃ π ∈ ρA.range, ∀ P, (πs P).1 = π P.1) ∧
          IsPreprimitive H_S' S_pts := by
        refine ⟨H_S, ?_, ?_, hPrim_transport eS H_S (fun π hπ => ⟨π, hπ, rfl⟩)⟩
        · rintro _ ⟨g, rfl⟩; obtain ⟨g0, hg0⟩ := (hG₀'_iff g.1).1 g.2
          refine ⟨eS.permCongr (act g0), ⟨act g0, ⟨g0, rfl⟩, rfl⟩, fun P => ?_⟩
          obtain ⟨i, rfl⟩ := eS.surjective P
          have hG0eq : hG0_to_G0' g0 = g := Subtype.ext hg0
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
          rw [← hG0eq]; exact hact_pt g0 i
        · rintro _ ⟨_, ⟨g0, rfl⟩, rfl⟩
          refine ⟨ρA (hG0_to_G0' g0), ⟨hG0_to_G0' g0, rfl⟩, fun P => ?_⟩
          obtain ⟨i, rfl⟩ := eS.surjective P
          change (eS ((act g0) (eS.symm (eS i)))).1 = _
          rw [eS.symm_apply_apply]; exact hact_pt g0 i
      have hcardS : Nat.card S_pts ^ 8 < Nat.card ρA.range :=
        lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) 8) hH0_big
      -- Transport along `hdQ_2fu : dQ = 2 * f_u` to call `psu_cert_of_aschbacher`, `commutator_SUV_eq_self`, `PSU` simplicity
      have hPSU_and_lift :
          PSU K_Q A H ≤ ρA.range ∧
          ⁅SUV K_Q A H, SUV K_Q A H⁆ = SUV K_Q A H ∧
          IsSimpleGroup (PSU K_Q A H) := by
        subst hdQ_2fu
        exact ⟨psu_cert_of_aschbacher hPrimLit p f_u a₀ σ₀ H hfu1 (by omega) hσ_inv hσ_ne hH_herm
            ρA.range hH0_U hinvS hprimS hcardS,
          commutator_SUV_eq_self hPrimLit.classicalPolarTrans hfu1 (by omega) hσ_inv hσ_ne H hH_herm,
          (hPrimLit.classicalPolarTrans.1 p f_u a₀ σ₀ H hfu1 (by omega) hσ_inv hσ_ne hH_herm).2.2.1⟩
      have hPSU_eq : ((SUV K_Q A H).subgroupOf (GammaL K_Q A)).map (projHom K_Q A) = PSU K_Q A H :=
        (projImage_eq_map (SUV K_Q A H) (fun _ h => (SLV_le_GLV K_Q A).trans (GLV_le_GammaL K_Q A) h.2) _).symm
      have hGA_idx : Nat.card ((ρA.range.comap (projHom K_Q A)).map (GammaL K_Q A).subtype) <
          (p ^ dQ) ^ 6 * Nat.card (((SUV K_Q A H).subgroupOf (GammaL K_Q A)).map (projHom K_Q A)) := by
        have hsub_le : (ρA.range.comap (projHom K_Q A)).map (GammaL K_Q A).subtype ≤ GammaUV K_Q A H :=
          hlift_le (fun _ h => h.1)
            (fun c => ⟨⟨RingEquiv.refl _,
                fun x y => by change c.1 • (x + y) = c.1 • x + c.1 • y; exact smul_add c.1 x y,
                fun a x => by change c.1 • (a • x) = a • (c.1 • x); exact smul_comm c.1 a x⟩,
              RingEquiv.refl _, σ₀ c.1 * c.1, mul_ne_zero ((map_ne_zero σ₀).2 c.ne_zero) c.ne_zero,
              fun a x => by change c.1 • (a • x) = a • (c.1 • x); exact smul_comm c.1 a x,
              fun u v => by
                change H (c.1 • u) (c.1 • v) = σ₀ c.1 * c.1 * H u v
                have hsm : ∀ (w : A) (i : Fin a₀), (c.1 • w) i = c.1 * w i := fun _ _ => rfl
                simp only [H, hsm, map_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring⟩)
            (by rwa [PGammaU, projImage_eq_map (GammaUV K_Q A H) (fun _ h => h.1)] at hH0_U)
        have h1 := Nat.card_le_card_of_injective (Subgroup.inclusion hsub_le) (Subgroup.inclusion_injective hsub_le)
        have h2 := c2_card_GammaUV_le_mul_SUV (p := p) (dQ := dQ) (a₀ := a₀) hdQ1 H
        have h3 := hX_le_mul_PX (SUV K_Q A H) (fun _ h => (SLV_le_GLV K_Q A).trans (GLV_le_GammaL K_Q A) h.2)
        have hQ2 : 2 ≤ p ^ dQ := le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
        have hdQ_lt : dQ < p ^ dQ := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_left hp_prime.two_le dQ)
        have hprod_lt : dQ * (p ^ dQ - 1) * (p ^ dQ - 1) * (p ^ dQ - 1) < (p ^ dQ) ^ 6 := by
          have hsub : p ^ dQ - 1 ≤ p ^ dQ := Nat.sub_le _ _
          have hp0 : 0 < p ^ dQ := by omega
          calc dQ * (p ^ dQ - 1) * (p ^ dQ - 1) * (p ^ dQ - 1)
              ≤ dQ * p ^ dQ * p ^ dQ * p ^ dQ := by gcongr
            _ < p ^ dQ * p ^ dQ * p ^ dQ * p ^ dQ :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hdQ_lt hp0) hp0) hp0
            _ = (p ^ dQ) ^ 4 := by ring
            _ ≤ (p ^ dQ) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        calc _ ≤ Nat.card (GammaUV K_Q A H) := h1
          _ ≤ dQ * (p ^ dQ - 1) ^ 2 * Nat.card (SUV K_Q A H) := h2
          _ ≤ dQ * (p ^ dQ - 1) ^ 2 * ((p ^ dQ - 1) * Nat.card _) := Nat.mul_le_mul_left _ h3
          _ = dQ * (p ^ dQ - 1) * (p ^ dQ - 1) * (p ^ dQ - 1) * Nat.card _ := by ring
          _ < (p ^ dQ) ^ 6 * Nat.card _ := Nat.mul_lt_mul_of_pos_right hprod_lt Nat.card_pos
      have hSU_norm : ∀ g ∈ G₀', ∀ (gA : Perm A) (gB : Perm B),
          (∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
          ∀ x ∈ SUV K_Q A H, gA * x * gA⁻¹ ∈ SUV K_Q A H := fun g hg' gA gB htm x hx => by
        obtain ⟨g0, rfl⟩ := (hG₀'_iff g).1 hg'
        obtain ⟨gA0, gB0, hgA0, htm0⟩ := hW_SU g0.1
        obtain ⟨⟨σ, haA, hsA⟩, τ, c_u, hc_u_nz, _, hH_u⟩ := hgA0
        obtain ⟨_, _, gA', gB', _, haA', _, haB', _, htm'⟩ := hG₀'_split _ hg'
        obtain ⟨c, hc_nz, hcA, _⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
          (fun u w => (htm' u w).symm.trans (htm u w))
        obtain ⟨c0, hc0_nz, hcA0, _⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
          (fun u w => (htm' u w).symm.trans (htm0 u w))
        have hsc : ∀ v, gA v = (algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹) • gA0 v := fun v => by
          rw [hcA v, hcA0 v, smul_smul, mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hc0_nz), mul_one]
        have hsc_nz : algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹ ≠ 0 :=
          mul_ne_zero ((map_ne_zero _).2 hc_nz) (inv_ne_zero ((map_ne_zero _).2 hc0_nz))
        have hconj_eq : gA * x * gA⁻¹ = gA0 * x * gA0⁻¹ := Equiv.ext fun u => by
          obtain ⟨L, hL, _⟩ := hx.1
          have hsc_inv : ∀ v, gA⁻¹ v = gA0⁻¹ ((algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹)⁻¹ • v) := fun v =>
            gA.injective (by rw [hperm_inv, hsc, hperm_inv, smul_smul, mul_inv_cancel₀ hsc_nz, one_smul])
          have hgA0_inv_smul : ∀ r v, gA0⁻¹ (r • v) = σ.symm r • gA0⁻¹ v := fun r v =>
            gA0.injective (by rw [hperm_inv, hsA, RingEquiv.apply_symm_apply, hperm_inv])
          change gA (x (gA⁻¹ u)) = gA0 (x (gA0⁻¹ u))
          rw [hsc, hsc_inv, hgA0_inv_smul, hL]; change _ • gA0 (L _) = gA0 (L _)
          rw [L.map_smul, hsA, RingEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hsc_nz, one_smul]
        rw [hconj_eq]
        obtain ⟨Lx, hLx_eq, hLx_H⟩ := hx.1
        let Lconj : A ≃ₗ[K_Q] A :=
          { toFun := fun u => gA0 (Lx (gA0⁻¹ u))
            invFun := fun u => gA0 (Lx.symm (gA0⁻¹ u))
            left_inv := fun u => by simp
            right_inv := fun u => by simp
            map_add' := fun u₁ u₂ => by
              have hinv_add : ∀ x y, gA0⁻¹ (x + y) = gA0⁻¹ x + gA0⁻¹ y := fun x y => gA0.injective (by simp [haA])
              simp [hinv_add, haA]
            map_smul' := fun r u => by
              have hinv_smul : ∀ r v, gA0⁻¹ (r • v) = σ.symm r • gA0⁻¹ v := fun r v => gA0.injective (by simp [hsA])
              simp [hinv_smul, hsA] }
        have hconj_eq' : gA0 * x * gA0⁻¹ = Lconj.toEquiv := Equiv.ext fun u => by
          change gA0 (x (gA0⁻¹ u)) = gA0 (Lx (gA0⁻¹ u)); rw [hLx_eq]; rfl
        have hconj_H : ∀ u v, H (Lconj u) (Lconj v) = H u v := fun u v => by
          have hH_u' : ∀ x y, H (gA0 x) (gA0 y) = c_u * τ (H x y) := hH_u
          change H (gA0 (Lx (gA0⁻¹ u))) (gA0 (Lx (gA0⁻¹ v))) = H u v
          rw [hH_u', hLx_H, ← hH_u', hperm_inv, hperm_inv]
        have hconj_SL : gA0 * x * gA0⁻¹ ∈ SLV K_Q A :=
          (SLV_normal_GammaL (K := K_Q) (d := a₀) (by omega : 2 ≤ a₀)).conj_mem
            ⟨x, GLV_le_GammaL K_Q A (SLV_le_GLV K_Q A hx.2)⟩ hx.2 ⟨gA0, ⟨σ, haA, hsA⟩⟩
        exact ⟨⟨Lconj, hconj_eq', hconj_H⟩, hconj_SL⟩
      have hSUV_le_SL : SUV K_Q A H ≤ SLV K_Q A := fun _ h => h.2
      obtain ⟨Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩ :=
        c2_lift_X_to_G0 hf0 hdQ1 hfdQ ha0_14 hb h6b alg hG₀'_big hG₀'_add hG₀'_split ρA ρB hcompat
          hSUV_le_SL hPSU_and_lift.2.1 hSU_norm (hPSU_eq.symm ▸ hPSU_and_lift.1)
          (hPSU_eq.symm ▸ hPSU_and_lift.2.2) hGA_idx
      have hW_lt : Nat.card (c2LinPartHom hvi hiv hAGL).range < f.natDegree * Nat.card G₀ := by
        let W := (c2LinPartHom hvi hiv hAGL).range.map (permCongrHom ι.toEquiv).toMonoidHom
        have hW_card : Nat.card (c2LinPartHom hvi hiv hAGL).range = Nat.card W :=
          Nat.card_congr (Equiv.ofBijective (fun x => ⟨ι.toEquiv.permCongr x.1, ⟨x.1, x.2, rfl⟩⟩)
            ⟨fun _ _ h => Subtype.ext (ι.toEquiv.permCongr.injective (congrArg Subtype.val h)),
             fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩)
        rw [hW_card]
        refine c2_card_W_lt_n_mul_G0 hf0 hdQ1 hfdQ hb h6b hnQ alg
          (fun g hg => by rintro t₁ t₂; obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hg; exact (hW_sem x).1.choose_spec.1 t₁ t₂)
          (M_A := GammaUV K_Q A H)
          (fun g hg => by
            obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hg
            obtain ⟨gA, gB, hgA, htm⟩ := hW_SU x
            obtain ⟨_, σB', gA', gB', _, haA', _, haB', hsB', htm'⟩ := (hW_sem x).2
            obtain ⟨c, _, _, hcB⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
              (fun u w => (htm' u w).symm.trans (htm u w))
            refine ⟨gA, gB, hgA, ⟨σB',
              fun w₁ w₂ => by rw [hcB, hcB, hcB, haB', smul_add],
              fun r w => by rw [hcB, hcB, hsB', smul_comm]⟩, htm⟩)
          (fun gA hgA _ _ => ⟨trivial, hgA.1⟩)
          (fun gA ⟨⟨σ, haA, hsA⟩, τ, c_u, hc_u_nz, hτ_smul, hH_u⟩ c =>
            ⟨⟨σ, fun u₁ u₂ => by simp [haA, smul_add],
                fun r u => by change algebraMap K_q K_Q c.1 • gA (r • u) = σ r • (algebraMap K_q K_Q c.1 • gA u); rw [hsA, smul_comm]⟩,
              τ, σ₀ (algebraMap K_q K_Q c.1) * algebraMap K_q K_Q c.1 * c_u,
              mul_ne_zero (mul_ne_zero ((map_ne_zero σ₀).2 ((map_ne_zero _).2 c.ne_zero)) ((map_ne_zero _).2 c.ne_zero)) hc_u_nz,
              fun r u => by change algebraMap K_q K_Q c.1 • gA (r • u) = τ r • (algebraMap K_q K_Q c.1 • gA u); rw [hτ_smul, smul_comm],
              fun u v => by
                change H (algebraMap K_q K_Q c.1 • gA u) (algebraMap K_q K_Q c.1 • gA v) = _
                have hsm : H (algebraMap K_q K_Q c.1 • gA u) (algebraMap K_q K_Q c.1 • gA v) =
                    σ₀ (algebraMap K_q K_Q c.1) * algebraMap K_q K_Q c.1 * H (gA u) (gA v) := by
                  have hsmA : ∀ (w : A) (i : Fin a₀), (algebraMap K_q K_Q c.1 • w) i = algebraMap K_q K_Q c.1 * w i := fun _ _ => rfl
                  simp only [H, hsmA, map_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
                rw [hsm, hH_u]; ring⟩)
          (X_card := Nat.card (SUV K_Q A H)) (G₀_card := Nat.card G₀)
          (by have h1 := c2_card_GammaUV_le_mul_SUV (p := p) (dQ := dQ) (a₀ := a₀) hdQ1 H
              have hle : dQ * (p ^ dQ - 1) ^ 2 ≤ 4 * dQ * (p ^ dQ) ^ 2 := by
                have hsub : p ^ dQ - 1 ≤ p ^ dQ := Nat.sub_le _ _
                have hsq : (p ^ dQ - 1) ^ 2 ≤ (p ^ dQ) ^ 2 := Nat.pow_le_pow_left hsub 2
                nlinarith
              exact h1.trans (Nat.mul_le_mul_right _ hle))
          (by rw [← hG₀'_card, Nat.card_congr (Equiv.ofBijective ψ hψ_bij)]
              exact Nat.card_le_card_of_injective (Subgroup.inclusion hXt_le) (Subgroup.inclusion_injective hXt_le))
      exact ⟨hW_lt, SUV K_Q A H, Or.inr (Or.inr (Or.inl ⟨f_u, σ₀, H, hdQ_2fu, hσ_inv, hσ_ne, hH_herm, rfl⟩)),
        ⟨Hmat, hHmat, f_u, σ₀, hdQ_2fu, hσ_inv, hσ_ne, hσ_frob, hH_herm, rfl, fun g hg' => by
          obtain ⟨g0, rfl⟩ := (hG₀'_iff g).1 hg'; exact hW_SU g0.1⟩,
        Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩
  | orth =>
      rw [hxt] at hpol_res
      rcases hpol_res with ⟨Qmat, hQmat, Q, hQnd, hQ_eq, hr0_Q, hW_O⟩
      have hS_iff : ∀ u : A, u ≠ 0 → (mkA u ∈ r0 ↔ Q u = 0) :=
        fun u hu => by
          rw [hr0_Q (mkA u) (hmkA_in u)]; dsimp only
          rw [show (fun i => eF (coordsA (mkA u) i)) = u from hmkA_vec u]
          exact ⟨fun h => h.2, fun h => ⟨hmkA_ne_src0 u hu, h⟩⟩
      let S_pts := {P : ℙ K_Q A // Q P.rep = 0}
      have hQ_rep_iff : ∀ (u : A) (hu : u ≠ 0), Q (Projectivization.mk K_Q u hu).rep = 0 ↔ Q u = 0 := fun u hu => by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K_Q u hu))
        rw [← hc, show c • u = c.1 • u from rfl, QuadraticMap.map_smul, smul_eq_mul]
        exact mul_eq_zero.trans ⟨fun h => h.resolve_left (mul_ne_zero c.ne_zero c.ne_zero), Or.inr⟩
      have hpt_in_S : ∀ i : Fin saBig.length, Q (ptOfIdx i).rep = 0 := fun i => by
        rw [hQ_rep_iff]
        have hhi : (saBig[i.1]'i.2).headD src0 ∈ r0 := by
          cases hC : saBig[i.1]'i.2 with
          | nil => exact absurd hC (hsaBig_ne_sub _ (List.getElem_mem i.2)).1
          | cons hd tl => exact (hsaBig_ne_sub _ (List.getElem_mem i.2)).2 hd (by simp [hC])
        exact ((hr0_Q _ (hr0_sub _ hhi).1).1 hhi).2
      have hsurj_S : Function.Surjective (fun i : Fin partsBig.length => (⟨ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩, hpt_in_S _⟩ : S_pts)) := fun ⟨P, hP⟩ => by
        have hm_r0 : mkA P.rep ∈ r0 := (hS_iff P.rep P.rep_nonzero).2 hP
        obtain ⟨idx, hidx_mem, _⟩ := hsaBig_uniq (mkA P.rep) hm_r0
        refine ⟨⟨idx.1, hpart_len_eq.symm ▸ idx.2⟩, Subtype.ext ?_⟩
        dsimp only
        have hhd : (saBig[idx.1]'idx.2).headD src0 ∈ (saBig[idx.1]'idx.2).head? := by
          cases hC : saBig[idx.1]'idx.2 with
          | nil => exact absurd hC (hsaBig_ne_sub _ (List.getElem_mem idx.2)).1
          | cons _ _ => simp
        obtain ⟨c, hc_nz, hceq⟩ := hsaBig_same idx (mkA P.rep) hidx_mem _ hhd
        rw [← Projectivization.mk_rep P]
        symm; rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 c hc_nz, funext fun j => ?_⟩
        have hj := hceq j; rw [show eF (coordsA (mkA P.rep) j) = P.rep j from congrFun (hmkA_vec P.rep) j] at hj
        change c * eF (coordsA _ j) = P.rep j; exact hj.symm
      let eS : Fin partsBig.length ≃ S_pts := Equiv.ofBijective
        (fun i => ⟨ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩, hpt_in_S _⟩)
        ⟨fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val (hptOfIdx_inj (congrArg Subtype.val h))), hsurj_S⟩
      have hH0_O : ρA.range ≤ PGammaO K_Q A Q := by
        rintro _ ⟨g, rfl⟩; obtain ⟨g0, hg0⟩ := (hG₀'_iff g.1).1 g.2
        obtain ⟨gA, gB, hgA_O, htm⟩ := hW_O g0.1
        obtain ⟨_, σB', gA', gB', _, haA', _, haB', hsB', htm'⟩ := hG₀'_split g.1 g.2
        rw [hg0] at htm
        obtain ⟨c, _, _, hcB⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
          (fun u w => (htm' u w).symm.trans (htm u w))
        have hgB_gam : gB ∈ GammaL K_q B := ⟨σB',
          fun w₁ w₂ => by rw [hcB, hcB, hcB, haB', smul_add],
          fun r w => by rw [hcB, hcB, hsB', smul_comm]⟩
        rw [(hcompat g gA gB hgA_O.1 hgB_gam htm).1, PGammaO, projImage_eq_map (GammaOV K_Q A Q) (fun _ h => h.1)]
        exact ⟨⟨gA, hgA_O.1⟩, hgA_O, rfl⟩
      have hinvS : ∀ π ∈ ρA.range, ∀ P : S_pts, Q (π P.1).rep = 0 := fun π hπ P => by
        obtain ⟨g, rfl⟩ := hπ; obtain ⟨g0, hg0⟩ := (hG₀'_iff g.1).1 g.2
        obtain ⟨i, hi⟩ := eS.surjective P
        have hG0eq : (⟨ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g0.1), (hG₀'_iff _).2 ⟨g0, rfl⟩⟩ : G₀') = g := Subtype.ext hg0
        have h1 := hact_pt g0 i
        rw [hG0eq] at h1
        have hP1 : P.1 = ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩ := (congrArg Subtype.val hi).symm
        rw [hP1]; change Q (ρA g (Projectivization.mk K_Q (fun j => eF (coordsA _ j)) _)).rep = 0
        rw [← h1]; exact hpt_in_S ⟨(act g0 i).1, hpart_len_eq ▸ (act g0 i).2⟩
      let H_S : Subgroup (Perm S_pts) := act.range.map (permCongrHom eS).toMonoidHom
      have hprimS : ∃ H_S' : Subgroup (Perm S_pts),
          (∀ π ∈ ρA.range, ∃ πs ∈ H_S', ∀ P, (πs P).1 = π P.1) ∧
          (∀ πs ∈ H_S', ∃ π ∈ ρA.range, ∀ P, (πs P).1 = π P.1) ∧
          IsPreprimitive H_S' S_pts := by
        refine ⟨H_S, ?_, ?_, hPrim_transport eS H_S (fun π hπ => ⟨π, hπ, rfl⟩)⟩
        · rintro _ ⟨g, rfl⟩; obtain ⟨g0, hg0⟩ := (hG₀'_iff g.1).1 g.2
          refine ⟨eS.permCongr (act g0), ⟨act g0, ⟨g0, rfl⟩, rfl⟩, fun P => ?_⟩
          obtain ⟨i, rfl⟩ := eS.surjective P
          have hG0eq : hG0_to_G0' g0 = g := Subtype.ext hg0
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
          rw [← hG0eq]; exact hact_pt g0 i
        · rintro _ ⟨_, ⟨g0, rfl⟩, rfl⟩
          refine ⟨ρA (hG0_to_G0' g0), ⟨hG0_to_G0' g0, rfl⟩, fun P => ?_⟩
          obtain ⟨i, rfl⟩ := eS.surjective P
          change (eS ((act g0) (eS.symm (eS i)))).1 = _
          rw [eS.symm_apply_apply]; exact hact_pt g0 i
      have hcardS : Nat.card S_pts ^ 8 < Nat.card ρA.range :=
        lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) 8) hH0_big
      have hPOmega_le : POmega K_Q A Q ≤ ρA.range :=
        pomega_cert_of_aschbacher hPrimLit p dQ a₀ Q hdQ1 (by omega) hQnd ρA.range hH0_O hinvS hprimS hcardS
      have hOm_le_SL : OmegaV K_Q A Q ≤ SLV K_Q A := by
        rw [OmegaV, Subgroup.commutator_le]; intro a ha b hb
        exact (SLV K_Q A).mul_mem ((SLV K_Q A).mul_mem ((SLV K_Q A).mul_mem ha.2 hb.2)
          ((SLV K_Q A).inv_mem ha.2)) ((SLV K_Q A).inv_mem hb.2)
      have hPOmega_eq : ((OmegaV K_Q A Q).subgroupOf (GammaL K_Q A)).map (projHom K_Q A) = POmega K_Q A Q :=
        (projImage_eq_map (OmegaV K_Q A Q) (hOm_le_SL.trans ((SLV_le_GLV K_Q A).trans (GLV_le_GammaL K_Q A))) _).symm
      have hGA_idx : Nat.card ((ρA.range.comap (projHom K_Q A)).map (GammaL K_Q A).subtype) <
          (p ^ dQ) ^ 6 * Nat.card (((OmegaV K_Q A Q).subgroupOf (GammaL K_Q A)).map (projHom K_Q A)) := by
        have hsub_le : (ρA.range.comap (projHom K_Q A)).map (GammaL K_Q A).subtype ≤ GammaOV K_Q A Q :=
          hlift_le (fun _ h => h.1)
            (fun c => ⟨⟨RingEquiv.refl _,
                fun x y => by change c.1 • (x + y) = c.1 • x + c.1 • y; exact smul_add c.1 x y,
                fun a x => by change c.1 • (a • x) = a • (c.1 • x); exact smul_comm c.1 a x⟩,
              RingEquiv.refl _, c.1 ^ 2, pow_ne_zero 2 c.ne_zero,
              fun a x => by change c.1 • (a • x) = a • (c.1 • x); exact smul_comm c.1 a x,
              fun u => by
                change Q (c.1 • u) = c.1 ^ 2 * Q u; rw [QuadraticMap.map_smul, smul_eq_mul, pow_two]⟩)
            (by rwa [PGammaO, projImage_eq_map (GammaOV K_Q A Q) (fun _ h => h.1)] at hH0_O)
        have h1 := Nat.card_le_card_of_injective (Subgroup.inclusion hsub_le) (Subgroup.inclusion_injective hsub_le)
        have h2 := c2_card_GammaOV_le_mul_OmegaV hPrimLit.classicalPolarTrans (p := p) (dQ := dQ) (a₀ := a₀) hdQ1 (by omega) Q hQnd
        have h3 := hX_le_mul_PX (OmegaV K_Q A Q) (hOm_le_SL.trans ((SLV_le_GLV K_Q A).trans (GLV_le_GammaL K_Q A)))
        calc _ ≤ Nat.card (GammaOV K_Q A Q) := h1
          _ ≤ 4 * dQ * (p ^ dQ - 1) * Nat.card (OmegaV K_Q A Q) := h2
          _ ≤ 4 * dQ * (p ^ dQ - 1) * ((p ^ dQ - 1) * Nat.card _) := Nat.mul_le_mul_left _ h3
          _ = 4 * dQ * (p ^ dQ - 1) * (p ^ dQ - 1) * Nat.card _ := by ring
          _ < (p ^ dQ) ^ 6 * Nat.card _ := Nat.mul_lt_mul_of_pos_right h4dQ_lt_Q6 Nat.card_pos
      have hOm_norm : ∀ g ∈ G₀', ∀ (gA : Perm A) (gB : Perm B),
          (∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
          ∀ x ∈ OmegaV K_Q A Q, gA * x * gA⁻¹ ∈ OmegaV K_Q A Q := fun g hg' gA gB htm x hx => by
        obtain ⟨g0, rfl⟩ := (hG₀'_iff g).1 hg'
        obtain ⟨gA0, gB0, hgA0, htm0⟩ := hW_O g0.1
        obtain ⟨⟨σ, haA, hsA⟩, τ, c_o, hc_o_nz, _, hQ_o⟩ := hgA0
        obtain ⟨_, _, gA', gB', _, haA', _, haB', _, htm'⟩ := hG₀'_split _ hg'
        obtain ⟨c, hc_nz, hcA, _⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
          (fun u w => (htm' u w).symm.trans (htm u w))
        obtain ⟨c0, hc0_nz, hcA0, _⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
          (fun u w => (htm' u w).symm.trans (htm0 u w))
        have hsc : ∀ v, gA v = (algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹) • gA0 v := fun v => by
          rw [hcA v, hcA0 v, smul_smul, mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hc0_nz), mul_one]
        have hsc_nz : algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹ ≠ 0 :=
          mul_ne_zero ((map_ne_zero _).2 hc_nz) (inv_ne_zero ((map_ne_zero _).2 hc0_nz))
        have hconj_eq : gA * x * gA⁻¹ = gA0 * x * gA0⁻¹ := Equiv.ext fun u => by
          obtain ⟨L, _, hL⟩ := hOm_le_SL hx
          have hsc_inv : ∀ v, gA⁻¹ v = gA0⁻¹ ((algebraMap K_q K_Q c * (algebraMap K_q K_Q c0)⁻¹)⁻¹ • v) := fun v =>
            gA.injective (by rw [hperm_inv, hsc, hperm_inv, smul_smul, mul_inv_cancel₀ hsc_nz, one_smul])
          have hgA0_inv_smul : ∀ r v, gA0⁻¹ (r • v) = σ.symm r • gA0⁻¹ v := fun r v =>
            gA0.injective (by rw [hperm_inv, hsA, RingEquiv.apply_symm_apply, hperm_inv])
          change gA (x (gA⁻¹ u)) = gA0 (x (gA0⁻¹ u))
          rw [hsc, hsc_inv, hgA0_inv_smul, ← hL]; change _ • gA0 (L _) = gA0 (L _)
          rw [L.map_smul, hsA, RingEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hsc_nz, one_smul]
        rw [hconj_eq]
        -- `gA0 ∈ GammaOV` normalizes `SOV = GOV ⊓ SLV`, hence normalizes `[SOV, SOV] = OmegaV`!
        have hconj_SO : ∀ y ∈ SOV K_Q A Q, gA0 * y * gA0⁻¹ ∈ SOV K_Q A Q := fun y hy => by
          obtain ⟨Ly, hLy_eq, hLy_Q⟩ := hy.1
          let Lconj : A ≃ₗ[K_Q] A :=
            { toFun := fun u => gA0 (Ly (gA0⁻¹ u))
              invFun := fun u => gA0 (Ly.symm (gA0⁻¹ u))
              left_inv := fun u => by simp
              right_inv := fun u => by simp
              map_add' := fun u₁ u₂ => by
                have hinv_add : ∀ a b, gA0⁻¹ (a + b) = gA0⁻¹ a + gA0⁻¹ b := fun a b => gA0.injective (by simp [haA])
                simp [hinv_add, haA]
              map_smul' := fun r u => by
                have hinv_smul : ∀ r v, gA0⁻¹ (r • v) = σ.symm r • gA0⁻¹ v := fun r v => gA0.injective (by simp [hsA])
                simp [hinv_smul, hsA] }
          have hy_SL : gA0 * y * gA0⁻¹ ∈ SLV K_Q A :=
            (SLV_normal_GammaL (K := K_Q) (d := a₀) (by omega : 2 ≤ a₀)).conj_mem
              ⟨y, GLV_le_GammaL K_Q A (SLV_le_GLV K_Q A hy.2)⟩ hy.2 ⟨gA0, ⟨σ, haA, hsA⟩⟩
          refine ⟨⟨Lconj, Equiv.ext fun u => by change gA0 (y (gA0⁻¹ u)) = gA0 (Ly (gA0⁻¹ u)); rw [hLy_eq]; rfl, fun u => ?_⟩, hy_SL⟩
          change Q (gA0 (Ly (gA0⁻¹ u))) = Q u
          rw [hQ_o, hLy_Q, ← hQ_o, hperm_inv]
        -- Since `OmegaV = ⁅SOV, SOV⁆`, conjugation by `gA0` maps generators `⁅a, b⁆ ↦ ⁅gA0 a gA0⁻¹, gA0 b gA0⁻¹⁆`!
        have hconj_le : OmegaV K_Q A Q ≤ (OmegaV K_Q A Q).comap (MulAut.conj gA0).toMonoidHom := by
          rw [OmegaV, Subgroup.commutator_le]
          intro a ha b hb
          change gA0 * ⁅a, b⁆ * gA0⁻¹ ∈ OmegaV K_Q A Q
          have hcomm : gA0 * ⁅a, b⁆ * gA0⁻¹ = ⁅gA0 * a * gA0⁻¹, gA0 * b * gA0⁻¹⁆ := by
            simp [commutatorElement_def, mul_assoc]
          rw [hcomm]; exact Subgroup.commutator_mem_commutator (hconj_SO a ha) (hconj_SO b hb)
        exact hconj_le hx
      obtain ⟨Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩ :=
        c2_lift_X_to_G0 hf0 hdQ1 hfdQ ha0_14 hb h6b alg hG₀'_big hG₀'_add hG₀'_split ρA ρB hcompat
          hOm_le_SL (commutator_OmegaV_eq_self hPrimLit.classicalPolarTrans hdQ1 (by omega) Q hQnd)
          hOm_norm (hPOmega_eq.symm ▸ hPOmega_le)
          (hPOmega_eq.symm ▸ (hPrimLit.classicalPolarTrans.2 p dQ a₀ Q hdQ1 (by omega) hQnd).2.2.1) hGA_idx
      have hW_lt : Nat.card (c2LinPartHom hvi hiv hAGL).range < f.natDegree * Nat.card G₀ := by
        let W := (c2LinPartHom hvi hiv hAGL).range.map (permCongrHom ι.toEquiv).toMonoidHom
        have hW_card : Nat.card (c2LinPartHom hvi hiv hAGL).range = Nat.card W :=
          Nat.card_congr (Equiv.ofBijective (fun x => ⟨ι.toEquiv.permCongr x.1, ⟨x.1, x.2, rfl⟩⟩)
            ⟨fun _ _ h => Subtype.ext (ι.toEquiv.permCongr.injective (congrArg Subtype.val h)),
             fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩)
        rw [hW_card]
        refine c2_card_W_lt_n_mul_G0 hf0 hdQ1 hfdQ hb h6b hnQ alg
          (fun g hg => by rintro t₁ t₂; obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hg; exact (hW_sem x).1.choose_spec.1 t₁ t₂)
          (M_A := GammaOV K_Q A Q)
          (fun g hg => by
            obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hg
            obtain ⟨gA, gB, hgA, htm⟩ := hW_O x
            obtain ⟨_, σB', gA', gB', _, haA', _, haB', hsB', htm'⟩ := (hW_sem x).2
            obtain ⟨c, _, _, hcB⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega) haA' haB'
              (fun u w => (htm' u w).symm.trans (htm u w))
            refine ⟨gA, gB, hgA, ⟨σB',
              fun w₁ w₂ => by rw [hcB, hcB, hcB, haB', smul_add],
              fun r w => by rw [hcB, hcB, hsB', smul_comm]⟩, htm⟩)
          (fun gA hgA _ _ => ⟨trivial, hgA.1⟩)
          (fun gA ⟨⟨σ, haA, hsA⟩, τ, c_o, hc_o_nz, hτ_smul, hQ_o⟩ c =>
            ⟨⟨σ, fun u₁ u₂ => by simp [haA, smul_add],
                fun r u => by change algebraMap K_q K_Q c.1 • gA (r • u) = σ r • (algebraMap K_q K_Q c.1 • gA u); rw [hsA, smul_comm]⟩,
              τ, (algebraMap K_q K_Q c.1) ^ 2 * c_o,
              mul_ne_zero (pow_ne_zero 2 ((map_ne_zero _).2 c.ne_zero)) hc_o_nz,
              fun r u => by change algebraMap K_q K_Q c.1 • gA (r • u) = τ r • (algebraMap K_q K_Q c.1 • gA u); rw [hτ_smul, smul_comm],
              fun u => by
                change Q (algebraMap K_q K_Q c.1 • gA u) = _
                rw [QuadraticMap.map_smul, smul_eq_mul, hQ_o]; ring⟩)
          (X_card := Nat.card (OmegaV K_Q A Q)) (G₀_card := Nat.card G₀)
          (by have h1 := c2_card_GammaOV_le_mul_OmegaV hPrimLit.classicalPolarTrans (p := p) (dQ := dQ) (a₀ := a₀) hdQ1 (by omega) Q hQnd
              have hle : 4 * dQ * (p ^ dQ - 1) ≤ 4 * dQ * (p ^ dQ) ^ 2 :=
                Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (by rw [pow_two]; exact Nat.le_mul_self _))
              exact h1.trans (Nat.mul_le_mul_right _ hle))
          (by rw [← hG₀'_card, Nat.card_congr (Equiv.ofBijective ψ hψ_bij)]
              exact Nat.card_le_card_of_injective (Subgroup.inclusion hXt_le) (Subgroup.inclusion_injective hXt_le))
      exact ⟨hW_lt, OmegaV K_Q A Q, Or.inr (Or.inr (Or.inr ⟨Q, hQnd, rfl⟩)),
        ⟨Qmat, hQmat, Q, hQnd, hQ_eq, rfl, fun g hg' => by
          obtain ⟨g0, rfl⟩ := (hG₀'_iff g).1 hg'; exact hW_O g0.1⟩,
        Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
