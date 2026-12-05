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
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarBase

/-!
# Soundness of `c2CheckC3SubfieldP` and `f3ClBGe2RecogP`

Assembles the full soundness theorem `f3ClBGe2RecogP_sound` from the modular soundness components
(`FieldSound`, `SoundAffine`, `SoundTensor`, `SoundSlice`, `SoundPolar`, `SoundBlocks`, `SoundLift`)
together with `ClassicalCertPart4.{psl,psp,psu,pomega}_cert_of_aschbacher`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial LinearAlgebra.Projectivization
open IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Soundness of `c2CheckC3SubfieldP` and small structural helpers -/

lemma c2CheckC3SubfieldP_sound {O : GOracle} (hO : Level0Spec O)
    {hA hBig : ℤ[X]} {k : ℕ} (hmonBig : hBig.Monic)
    (hok : (c2CheckC3SubfieldP hA hBig k).run O = true) :
    Irreducible hBig ∧ IsPrimitiveGal hBig := by
  simp only [c2CheckC3SubfieldP, Prog.run_bind, run_stepsLinP, Core.run_factorQP] at hok
  by_cases hbad : (!(Core.primTest hBig).run O || (ansFactorQ O hBig).length != 1 ||
      (ansFactorQ O hA).length != 1) = true
  · simp only [hbad, ↓reduceIte, Prog.run_pure'] at hok; cases hok
  · simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or, Bool.not_eq_false,
      not_ne_iff] at hbad
    rcases hbad with ⟨⟨hprim, hlenBig⟩, _⟩
    have hirr : Irreducible hBig := by
      have hlll := hO.lll hBig hmonBig
      cases hfac : ansFactorQ O hBig with
      | nil => simp [hfac] at hlenBig
      | cons g rest =>
        cases rest with
        | nil =>
          have hprod : g = hBig := by simpa [hfac] using hlll.2
          exact hprod ▸ (hlll.1 g (by simp [hfac])).2
        | cons _ _ => simp [hfac] at hlenBig
    have hirrQ : Irreducible (fQ hBig) := by
      have h1 := (hmonBig.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
      rwa [algebraMap_int_eq] at h1
    have hdeg : (fQ hBig).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hirrQ.ne_zero]; exact_mod_cast hirrQ.natDegree_pos.ne'
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (fQ hBig) hdeg
    have hαr : α ∈ (fQ hBig).rootSet ℂ := (Polynomial.mem_rootSet_of_ne hirrQ.ne_zero).2 hα
    obtain ⟨h1, h2, h3⟩ := hO.landauMiller hBig hmonBig hirr α hαr
    have hlen := Core.isPrimitiveGal_iff_chain_length hmonBig hirr hαr _ h1 h2 h3
    rw [List.length_map] at hlen
    have hshort : (ansChain O hBig).length ≤ 2 := by
      change Core.chainShort (ansChain O hBig) = true at hprim
      exact (Core.chainShort_iff _).1 hprim
    exact ⟨hirr, hlen.2 hshort⟩

lemma c2RecoverSliceFQ_checkField {n p e dQ : ℕ} {hp : 2 ≤ p} {hdQ : 1 ≤ dQ}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    {orb3 : List (List (Fin 3 ↪ Fin n))} {src0 s1 : Fin n} {r0 a0 : List (Fin n)}
    {thresh : ℕ} {F : C2FQFieldData p dQ} {bPts : List (Fin n)}
    (hrec : c2RecoverSliceFQ n p e dQ hp hdQ vecIdx idxVec orb3 src0 s1 r0 a0 thresh = some (F, bPts)) :
    c2FQCheckField p dQ hdQ F = true := by
  unfold c2RecoverSliceFQ at hrec
  dsimp only at hrec
  split_ifs at hrec with h1 h2
  cases hu2 : r0.find? _ with
  | none => rw [hu2] at hrec; cases hrec
  | some u2 =>
    rw [hu2] at hrec; dsimp only at hrec
    split_ifs at hrec with h3 h4
    cases hmul : (List.finRange dQ).mapM (m := Option) _ with
    | none => rw [hmul] at hrec; cases hrec
    | some tbl =>
      rw [hmul] at hrec; dsimp only at hrec
      split_ifs at hrec with hchk
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrec); exact hchk

lemma c2RootSlicesAt_subset_nbrs (Γ : GraphData) (x : Fin Γ.N)
    {rs : List (Fin Γ.N)} (hrs : rs ∈ c2RootSlicesAt Γ x) :
    ∀ u ∈ rs, u ∈ c2Nbrs Γ x := by
  unfold c2RootSlicesAt at hrs
  obtain ⟨hcomp, hlen⟩ := List.mem_filter.1 hrs
  have hgt1 : 1 < rs.length := of_decide_eq_true hlen
  intro u hu
  have hnd := graphComponents_nodup (c2SliceGraphAt Γ x (Nat.sqrt (c2Nbrs Γ x).length)) rs hcomp
  obtain ⟨v, hv, huv⟩ : ∃ v ∈ rs, v ≠ u := by
    cases hrs_eq : rs with
    | nil => simp [hrs_eq] at hgt1
    | cons a tl =>
      cases tl with
      | nil => simp [hrs_eq] at hgt1
      | cons b tl' =>
        have hnd' := (List.nodup_cons.1 (hrs_eq ▸ hnd)).1
        by_cases hau : a = u
        · exact ⟨b, by simp [hrs_eq], fun hbu => hnd' (by rw [hau, hbu]; exact List.mem_cons_self)⟩
        · exact ⟨a, by simp [hrs_eq], hau⟩
  have hreach := (graphComponents_same_iff (c2SliceGraphAt Γ x (Nat.sqrt (c2Nbrs Γ x).length)) u v).1
    ⟨rs, hcomp, hu, hv⟩
  obtain ⟨w⟩ := hreach
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ z _ hadj _ =>
    have hgetD_bool : ∀ (arr : Array Bool) (i : ℕ) (hi : i < arr.size), arr.getD i false = arr[i]'hi :=
      fun arr i hi => by simp [Array.getD, hi]
    rcases hadj.2 with h1 | h2
    · simp only [c2SliceGraphAt, Bool.and_eq_true] at h1
      have hu_in : c2Adj Γ x u = true := by
        have h := h1.1.1.2
        rw [hgetD_bool _ u.1 (by simp), Array.getElem_ofFn] at h
        exact h
      exact List.mem_filter.2 ⟨List.mem_finRange u, hu_in⟩
    · simp only [c2SliceGraphAt, Bool.and_eq_true] at h2
      have hu_in : c2Adj Γ x u = true := by
        have h := h2.1.2
        rw [hgetD_bool _ u.1 (by simp), Array.getElem_ofFn] at h
        exact h
      exact List.mem_filter.2 ⟨List.mem_finRange u, hu_in⟩

lemma c2BuildCartesianCoords_mem_aSpaces (Γ : GraphData) (rsArr : Array (List (List (Fin Γ.N))))
    (src0 : Fin Γ.N) (b m : ℕ) (aSpaces : List (List (Fin Γ.N)))
    {basisSpaces : List (List (Fin Γ.N))} {coordArr : Array (List (Fin Γ.N))}
    (hcc : c2BuildCartesianCoords Γ rsArr src0 b m aSpaces = some (basisSpaces, coordArr)) :
    basisSpaces.length = b ∧ ∀ S ∈ basisSpaces, S ∈ aSpaces ∧ S.length = m := by
  have hgreedy : ∀ (rem chosen : List (List (Fin Γ.N))) (fols : List (Array (List (Fin Γ.N))))
      (span : List (Fin Γ.N)) (vis : Array Bool) (parArr : Array (Option (Fin Γ.N × ℕ)))
      (coords : Array (List (Fin Γ.N))) (res : List (List (Fin Γ.N)) × Array (List (Fin Γ.N))),
      (∀ S ∈ chosen, S ∈ aSpaces ∧ S.length = m) →
      (∀ S ∈ rem, S ∈ aSpaces) →
      c2BuildCartesianCoords.greedy Γ rsArr src0 b m rem chosen fols span vis parArr coords = some res →
      res.1.length = b ∧ ∀ S ∈ res.1, S ∈ aSpaces ∧ S.length = m := by
    intro rem; induction rem with
    | nil =>
      intro chosen fols span vis parArr coords res hch _ hg
      unfold c2BuildCartesianCoords.greedy at hg
      split_ifs at hg with hcond
      obtain rfl := Option.some.inj hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨hcond.1.1, hch⟩
    | cons aCand rest ih =>
      intro chosen fols span vis parArr coords res hch hrem hg
      unfold c2BuildCartesianCoords.greedy at hg
      split_ifs at hg with hlen hok hskip
      · obtain rfl := Option.some.inj hg; exact ⟨beq_iff_eq.1 hlen, hch⟩
      · exact ih chosen fols span vis parArr coords res hch (fun S hS => hrem S (List.mem_cons_of_mem _ hS)) hg
      · cases hf : c2PropagateFoliation Γ rsArr src0 aCand with
        | none => rw [hf] at hg; cases hg
        | some folS =>
          rw [hf] at hg; dsimp only at hg
          cases hcs : span.foldlM (m := Option) _ _ with
          | none => rw [hcs] at hg; cases hg
          | some csArr =>
            rw [hcs] at hg; dsimp only at hg
            cases hup : span.foldlM (m := Option) _ _ with
            | none => rw [hup] at hg; cases hg
            | some upd =>
              rcases upd with ⟨span', vis', par', coords'⟩
              rw [hup] at hg; dsimp only at hg
              simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hskip
              refine ih (chosen ++ [aCand]) _ span' vis' par' coords' res ?_
                (fun S hS => hrem S (List.mem_cons_of_mem _ hS)) hg
              intro S hS
              rcases List.mem_append.1 hS with h1 | h2
              · exact hch S h1
              · rw [List.mem_singleton.1 h2]; exact ⟨hrem aCand List.mem_cons_self, hskip.1⟩
  unfold c2BuildCartesianCoords at hcc; dsimp only at hcc
  cases hg : c2BuildCartesianCoords.greedy Γ rsArr src0 b m aSpaces [] [] [src0] _ _ _ with
  | none => rw [hg] at hcc; cases hcc
  | some res =>
    rcases res with ⟨r1, r2⟩
    rw [hg] at hcc; dsimp only at hcc
    split_ifs at hcc with hok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcc)
    exact hgreedy aSpaces [] [] [src0] _ _ _ (r1, r2) (fun _ h => by cases h) (fun _ h => h) hg

/-! ### Section 2: Cardinality bounds (`|H_0| > |ℙ(A)|^8`, `|W| < n * |G₀|`) and `.sl` `PSp` elimination -/

lemma c2_card_H0_gt_pow8 {p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hdQ : 1 ≤ dQ) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {G₀' : Subgroup (Perm (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)))}
    (hG₀'_big : (p ^ dQ) ^ (7 * a₀ * b) < Nat.card G₀')
    (hG₀'_add : letI := alg; ∀ g ∈ G₀', ∀ t₁ t₂, (g : Perm _) (t₁ + t₂) = g t₁ + g t₂)
    (hsplit : letI := alg; ∀ g ∈ G₀',
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ)
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
        (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
        (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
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
        ρB g = projHom (GaloisField p f₀) (Fin b → GaloisField p f₀) ⟨gB, hgB⟩) :
    Nat.card (ℙ (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) ^ 8 < Nat.card ρA.range := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  haveI : Nontrivial A := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  haveI : Nontrivial B := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let H_A := ρA.range
  let G_A := (H_A.comap (projHom K_Q A)).map (GammaL K_Q A).subtype
  have hH_A_le : H_A ≤ PGammaL K_Q A := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hsplit g.1 g.2
    rw [(hcompat g gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).1, PGammaL_eq_range]
    exact ⟨⟨gA, ⟨σ, haA, hsA⟩⟩, rfl⟩
  have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; omega) hH_A_le
  -- Bound `|G₀'| ≤ |G_A| * |PGammaL K_q B|`
  have hρB_le : ρB.range ≤ PGammaL K_q B := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hsplit g.1 g.2
    rw [(hcompat g gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).2, PGammaL_eq_range]
    exact ⟨⟨gB, ⟨σB, haB, hsB⟩⟩, rfl⟩
  have hkerB_le_GA : Nat.card ρB.ker ≤ Nat.card G_A := by
    have hexA : ∀ k : ρB.ker, ∃ gA : G_A, ∀ u w, (k.1.1 : Perm _) (u ⊗ₜ[K_q] w) = gA.1 u ⊗ₜ[K_q] w := by
      intro k
      obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hsplit k.1.1 k.1.2
      have hcomp := hcompat k.1 gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm
      have hker_sc := gammaL_ker_projHom_eq_scalars (K := K_q) (V := B) (by rw [Module.finrank_fin_fun]; omega)
      have hgB_sc : (⟨gB, ⟨σB, haB, hsB⟩⟩ : GammaL K_q B) ∈ (projHom K_q B).ker := hcomp.2.symm.trans k.2
      rw [hker_sc] at hgB_sc
      obtain ⟨c, hc⟩ := hgB_sc
      have hgB_eq : ∀ w, gB w = c.1 • w := fun w => congrFun (congrArg DFunLike.coe (congrArg Subtype.val hc.symm)) w
      let scA : Perm A :=
        { toFun := fun u => algebraMap K_q K_Q c.1 • u
          invFun := fun u => (algebraMap K_q K_Q c.1)⁻¹ • u
          left_inv := fun u => by
            dsimp only
            rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero (algebraMap K_q K_Q)).2 c.ne_zero), one_smul]
          right_inv := fun u => by
            dsimp only
            rw [smul_smul, mul_inv_cancel₀ ((map_ne_zero (algebraMap K_q K_Q)).2 c.ne_zero), one_smul] }
      let gA_abs : Perm A := scA * gA
      have hgA_abs : gA_abs ∈ GammaL K_Q A :=
        ⟨σ, fun u₁ u₂ => by simp [gA_abs, scA, haA, smul_add],
          fun r u => by
            change algebraMap K_q K_Q c.1 • gA (r • u) = σ r • (algebraMap K_q K_Q c.1 • gA u)
            rw [hsA, smul_smul, smul_smul, mul_comm]⟩
      have hsmul_alg : ∀ (r : K_q) (v : A), algebraMap K_q K_Q r • v = r • v := fun r v =>
        funext fun i => by simp only [A, Pi.smul_apply, Algebra.smul_def]; rfl
      have htm' : ∀ u w, (k.1.1 : Perm _) (u ⊗ₜ[K_q] w) = gA_abs u ⊗ₜ[K_q] w := fun u w => by
        rw [htm, hgB_eq, ← TensorProduct.smul_tmul, ← hsmul_alg]; rfl
      have hgA_in : gA_abs ∈ G_A := ⟨⟨gA_abs, hgA_abs⟩,
        ⟨k.1, (hcompat k.1 gA_abs 1 hgA_abs (GammaL K_q B).one_mem htm').1⟩, rfl⟩
      exact ⟨⟨gA_abs, hgA_in⟩, htm'⟩
    refine Nat.card_le_card_of_injective (fun k => Classical.choose (hexA k)) fun k₁ k₂ h => ?_
    have h1 := Classical.choose_spec (hexA k₁); have h2 := Classical.choose_spec (hexA k₂)
    dsimp only at h; rw [h] at h1
    have hg0 : ∀ g ∈ G₀', (g : Perm _) 0 = 0 := fun g hg => by
      have := hG₀'_add g hg 0 0; rw [add_zero] at this
      exact add_left_cancel (a := (g : Perm _) 0) (by rw [add_zero]; exact this.symm)
    refine Subtype.ext (Subtype.ext (Equiv.ext fun t => ?_))
    induction t using TensorProduct.induction_on with
    | zero => rw [hg0 _ k₁.1.2, hg0 _ k₂.1.2]
    | tmul u w => rw [h1 u w, h2 u w]
    | add x y ihx ihy => rw [hG₀'_add _ k₁.1.2, hG₀'_add _ k₂.1.2, ihx, ihy]
  have hG₀'_le : Nat.card G₀' ≤ Nat.card G_A * Nat.card (PGammaL K_q B) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ρB.ker
    have hquot : Nat.card (G₀' ⧸ ρB.ker) = Nat.card ρB.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ρB).toEquiv
    have hrange_le : Nat.card ρB.range ≤ Nat.card (PGammaL K_q B) :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hρB_le) (Subgroup.inclusion_injective hρB_le)
    rw [hmul, hquot, mul_comm]; exact Nat.mul_le_mul hkerB_le_GA hrange_le
  -- `|ℙ K_Q A| ≤ Q^a₀` (since `ℙ K_Q A` is a quotient of `A \ {0}`)
  have hPG_A_le : Nat.card (ℙ K_Q A) ≤ (p ^ dQ) ^ a₀ := by
    have hsurj : Function.Surjective (fun x : {v : A // v ≠ 0} => Projectivization.mk K_Q x.1 x.2) := fun P =>
      ⟨⟨P.rep, P.rep_nonzero⟩, Projectivization.mk_rep P⟩
    have h1 := Nat.card_le_card_of_surjective _ hsurj
    have h2 : Nat.card {v : A // v ≠ 0} ≤ Nat.card A :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have h3 : Nat.card A = (p ^ dQ) ^ a₀ := by
      dsimp only [A, K_Q]
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        GaloisField.card p dQ (by omega)]
    exact (h1.trans h2).trans h3.le
  have hQ_eq : Nat.card K_Q = p ^ dQ := GaloisField.card p dQ (by omega)
  have hGA_eq : Nat.card G_A = (p ^ dQ - 1) * Nat.card H_A := by
    have h1 := hlift.1
    rw [← Nat.card_eq_fintype_card, GaloisField.card p dQ (by omega)] at h1
    simpa [G_A, mul_comm] using h1
  have hPG_B_lt : Nat.card (PGammaL K_q B) < (p ^ dQ) ^ (b * b) :=
    lt_of_lt_of_le (card_PGammaL_lt_pow hf0 hb) (Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.out.pos hfdQ) _)
  have hQ_ge2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hexp : 8 * a₀ + b * b + 1 ≤ 7 * a₀ * b := by
    have hbb : b * b ≤ a₀ * b := by nlinarith
    nlinarith
  have hchain : (p ^ dQ - 1) * Nat.card (PGammaL K_q B) * Nat.card (ℙ K_Q A) ^ 8 <
      (p ^ dQ - 1) * Nat.card (PGammaL K_q B) * Nat.card H_A := by
    calc (p ^ dQ - 1) * Nat.card (PGammaL K_q B) * Nat.card (ℙ K_Q A) ^ 8
        ≤ p ^ dQ * (p ^ dQ) ^ (b * b) * ((p ^ dQ) ^ a₀) ^ 8 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) hPG_B_lt.le) (Nat.pow_le_pow_left hPG_A_le 8)
      _ = (p ^ dQ) ^ (8 * a₀ + b * b + 1) := by
          calc p ^ dQ * (p ^ dQ) ^ (b * b) * ((p ^ dQ) ^ a₀) ^ 8
              = (p ^ dQ) ^ 1 * (p ^ dQ) ^ (b * b) * (p ^ dQ) ^ (a₀ * 8) := by
                rw [pow_one, ← pow_mul (p ^ dQ) a₀ 8]
            _ = (p ^ dQ) ^ (1 + b * b + a₀ * 8) := by rw [← pow_add, ← pow_add]
            _ = (p ^ dQ) ^ (8 * a₀ + b * b + 1) := by congr 1; ring
      _ ≤ (p ^ dQ) ^ (7 * a₀ * b) := Nat.pow_le_pow_right (by omega) hexp
      _ < Nat.card G₀' := hG₀'_big
      _ ≤ Nat.card G_A * Nat.card (PGammaL K_q B) := hG₀'_le
      _ = (p ^ dQ - 1) * Nat.card (PGammaL K_q B) * Nat.card H_A := by rw [hGA_eq]; ring
  exact Nat.lt_of_mul_lt_mul_left hchain

lemma c2_card_W_lt_n_mul_G0 {p f₀ dQ a₀ b n : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hdQ : 1 ≤ dQ) (hfdQ : f₀ ≤ dQ) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (hnQ : n = (p ^ dQ) ^ (a₀ * b))
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {W : Subgroup (Perm (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)))}
    (hW_add : letI := alg; ∀ g ∈ W, ∀ t₁ t₂, (g : Perm _) (t₁ + t₂) = g t₁ + g t₂)
    {M_A : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    (hW_split : letI := alg; ∀ g ∈ W,
      ∃ (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        gA ∈ M_A ∧ gB ∈ GammaL (GaloisField p f₀) (Fin b → GaloisField p f₀) ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    (hMA_smul : ∀ gA ∈ M_A, ∀ (c : GaloisField p dQ), c ≠ 0 →
      True ∧
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ),
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ ∀ r u, gA (r • u) = σ r • gA u)
    (hMA_absorb : ∀ gA ∈ M_A, ∀ (c : (GaloisField p f₀)ˣ),
      letI := alg
      let sc : Perm (Fin a₀ → GaloisField p dQ) :=
        { toFun := fun u => algebraMap (GaloisField p f₀) (GaloisField p dQ) c.1 • u
          invFun := fun u => (algebraMap (GaloisField p f₀) (GaloisField p dQ) c.1)⁻¹ • u
          left_inv := fun u => by
            dsimp only
            rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero (algebraMap (GaloisField p f₀) (GaloisField p dQ))).2 c.ne_zero), one_smul]
          right_inv := fun u => by
            dsimp only
            rw [smul_smul, mul_inv_cancel₀ ((map_ne_zero (algebraMap (GaloisField p f₀) (GaloisField p dQ))).2 c.ne_zero), one_smul] }
      sc * gA ∈ M_A)
    {X_card G₀_card : ℕ}
    (hMA_le : Nat.card M_A ≤ 4 * dQ * (p ^ dQ) ^ 2 * X_card)
    (hX_le_G0 : X_card ≤ G₀_card) :
    Nat.card W < n * G₀_card := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  haveI : Nontrivial A := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  haveI : Nontrivial B := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  -- Build `ρB : W →* PGammaL K_q B` directly from `hW_split` and `c2_tensor_factor_unique`
  have hρB_ex : ∀ g : W, ∃ pB : PGammaL K_q B, ∀ (gA : Perm A) (gB : Perm B)
      (hgB : gB ∈ GammaL K_q B), (∀ u w, (g.1 : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
      pB.1 = projHom K_q B ⟨gB, hgB⟩ := by
    intro g
    obtain ⟨gA0, gB0, hgA0, hgB0, htm0⟩ := hW_split g.1 g.2
    have ⟨_, _, hgA0_add, _⟩ := hMA_smul gA0 hgA0 (1 : K_Q) one_ne_zero
    have ⟨_, hgB0_add, _⟩ := hgB0
    refine ⟨⟨projHom K_q B ⟨gB0, hgB0⟩, show projHom K_q B ⟨gB0, hgB0⟩ ∈ PGammaL K_q B from by
      rw [PGammaL_eq_range]; exact ⟨⟨gB0, hgB0⟩, rfl⟩⟩, fun gA gB hgB htm => ?_⟩
    obtain ⟨c, hc_nz, _, hcB⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (by omega) (by omega)
      hgA0_add hgB0_add (fun u w => (htm0 u w).symm.trans (htm u w))
    ext P
    induction P using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk K_q (gB0 v) _ = Projectivization.mk K_q (gB v) _
      symm
      exact (Projectivization.mk_eq_mk_iff K_q (gB v) (gB0 v) _ _).2
        ⟨(Units.mk0 c hc_nz)⁻¹, by rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, hcB v]⟩
  let ρB_fun : W → PGammaL K_q B := fun g => Classical.choose (hρB_ex g)
  have hρB_spec : ∀ (g : W) (gA : Perm A) (gB : Perm B) (hgB : gB ∈ GammaL K_q B),
      (∀ u w, (g.1 : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
      (ρB_fun g).1 = projHom K_q B ⟨gB, hgB⟩ := fun g => Classical.choose_spec (hρB_ex g)
  let ρB : W →* PGammaL K_q B :=
    { toFun := ρB_fun
      map_one' := Subtype.ext (by
        rw [hρB_spec 1 1 1 (GammaL K_q B).one_mem (fun _ _ => rfl)]
        change projHom K_q B 1 = 1; exact map_one _)
      map_mul' := fun g₁ g₂ => Subtype.ext (by
        obtain ⟨gA₁, gB₁, _, hgB₁, htm₁⟩ := hW_split g₁.1 g₁.2
        obtain ⟨gA₂, gB₂, _, hgB₂, htm₂⟩ := hW_split g₂.1 g₂.2
        have htm12 : ∀ u w, ((g₁ * g₂).1 : Perm _) (u ⊗ₜ[K_q] w) = (gA₁ * gA₂) u ⊗ₜ[K_q] (gB₁ * gB₂) w :=
          fun u w => by change g₁.1 (g₂.1 (u ⊗ₜ[K_q] w)) = _; rw [htm₂, htm₁]; rfl
        have hgB12 : gB₁ * gB₂ ∈ GammaL K_q B := (GammaL K_q B).mul_mem hgB₁ hgB₂
        rw [hρB_spec (g₁ * g₂) (gA₁ * gA₂) (gB₁ * gB₂) hgB12 htm12]
        change projHom K_q B (⟨gB₁, hgB₁⟩ * ⟨gB₂, hgB₂⟩) = (ρB_fun g₁).1 * (ρB_fun g₂).1
        rw [map_mul, ← hρB_spec g₁ gA₁ gB₁ hgB₁ htm₁, ← hρB_spec g₂ gA₂ gB₂ hgB₂ htm₂]) }
  have hker_le : Nat.card ρB.ker ≤ Nat.card M_A := by
    have hex : ∀ k : ρB.ker, ∃ gA : M_A, ∀ u w, (k.1.1 : Perm _) (u ⊗ₜ[K_q] w) = gA.1 u ⊗ₜ[K_q] w := by
      intro k
      obtain ⟨gA, gB, hgA, hgB, htm⟩ := hW_split k.1.1 k.1.2
      have hB1 : projHom K_q B ⟨gB, hgB⟩ = 1 :=
        (hρB_spec k.1 gA gB hgB htm).symm.trans (congrArg Subtype.val k.2)
      have hker_sc := gammaL_ker_projHom_eq_scalars (K := K_q) (V := B) (by rw [Module.finrank_fin_fun]; omega)
      have hgB_sc : (⟨gB, hgB⟩ : GammaL K_q B) ∈ (projHom K_q B).ker := hB1
      rw [hker_sc] at hgB_sc
      obtain ⟨c, hc⟩ := hgB_sc
      have hgB_eq : ∀ w, gB w = c.1 • w := fun w => congrFun (congrArg DFunLike.coe (congrArg Subtype.val hc.symm)) w
      let sc : Perm A :=
        { toFun := fun u => algebraMap K_q K_Q c.1 • u
          invFun := fun u => (algebraMap K_q K_Q c.1)⁻¹ • u
          left_inv := fun u => by
            dsimp only
            rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero (algebraMap K_q K_Q)).2 c.ne_zero), one_smul]
          right_inv := fun u => by
            dsimp only
            rw [smul_smul, mul_inv_cancel₀ ((map_ne_zero (algebraMap K_q K_Q)).2 c.ne_zero), one_smul] }
      refine ⟨⟨sc * gA, hMA_absorb gA hgA c⟩, fun u w => ?_⟩
      have hsmul_alg : ∀ (r : K_q) (v : A), algebraMap K_q K_Q r • v = r • v := fun r v =>
        funext fun i => by simp only [A, Pi.smul_apply, Algebra.smul_def]; rfl
      rw [htm, hgB_eq, ← TensorProduct.smul_tmul, ← hsmul_alg]; rfl
    have hg0 : ∀ g ∈ W, (g : Perm _) 0 = 0 := fun g hg => by
      have := hW_add g hg 0 0; rw [add_zero] at this
      exact add_left_cancel (a := (g : Perm _) 0) (by rw [add_zero]; exact this.symm)
    refine Nat.card_le_card_of_injective (fun k => Classical.choose (hex k)) fun k₁ k₂ h => ?_
    have h1 := Classical.choose_spec (hex k₁); have h2 := Classical.choose_spec (hex k₂)
    dsimp only at h; rw [h] at h1
    refine Subtype.ext (Subtype.ext (Equiv.ext fun t => ?_))
    induction t using TensorProduct.induction_on with
    | zero => rw [hg0 _ k₁.1.2, hg0 _ k₂.1.2]
    | tmul u w => rw [h1 u w, h2 u w]
    | add x y ihx ihy => rw [hW_add _ k₁.1.2, hW_add _ k₂.1.2, ihx, ihy]
  have hW_le : Nat.card W ≤ Nat.card M_A * Nat.card (PGammaL K_q B) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ρB.ker
    have hquot : Nat.card (W ⧸ ρB.ker) = Nat.card ρB.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ρB).toEquiv
    have hrange_le : Nat.card ρB.range ≤ Nat.card (PGammaL K_q B) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [hmul, hquot, mul_comm]; exact Nat.mul_le_mul hker_le hrange_le
  have hPG_lt : Nat.card (PGammaL K_q B) < (p ^ f₀) ^ (b ^ 2) := by
    simpa [pow_two] using card_PGammaL_lt_pow hf0 hb
  have hidx_lt : 4 * dQ * (p ^ dQ) ^ 2 * (p ^ f₀) ^ (b ^ 2) < n := by
    have h1 := c2_n1_index_lt_n hp.out.two_le hdQ rfl (Nat.pow_le_pow_right hp.out.pos hfdQ) hb h6b
    have hpos_fac : 1 ≤ (p ^ dQ) ^ (b - 1) * (p ^ f₀) ^ b * Nat.factorial b :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos hp.out.pos)) (Nat.pow_pos (Nat.pow_pos hp.out.pos)))
        (Nat.factorial_pos b)
    rw [hnQ]
    calc 4 * dQ * (p ^ dQ) ^ 2 * (p ^ f₀) ^ (b ^ 2)
        = 4 * dQ * (p ^ dQ) ^ 2 * (p ^ f₀) ^ (b ^ 2) * 1 := (mul_one _).symm
      _ ≤ 4 * dQ * (p ^ dQ) ^ 2 * (p ^ f₀) ^ (b ^ 2) * ((p ^ dQ) ^ (b - 1) * (p ^ f₀) ^ b * Nat.factorial b) :=
          Nat.mul_le_mul_left _ hpos_fac
      _ < (p ^ dQ) ^ (a₀ * b) := h1
  have hX_pos : 0 < X_card := by
    by_contra h0; push Not at h0; have hx0 : X_card = 0 := by omega
    rw [hx0, mul_zero] at hMA_le
    exact absurd hMA_le (not_le_of_gt Nat.card_pos)
  calc Nat.card W ≤ Nat.card M_A * Nat.card (PGammaL K_q B) := hW_le
    _ ≤ (4 * dQ * (p ^ dQ) ^ 2 * X_card) * (p ^ f₀) ^ (b ^ 2) := Nat.mul_le_mul hMA_le hPG_lt.le
    _ = (4 * dQ * (p ^ dQ) ^ 2 * (p ^ f₀) ^ (b ^ 2)) * X_card := by ring
    _ < n * X_card := Nat.mul_lt_mul_of_pos_right hidx_lt hX_pos
    _ ≤ n * G₀_card := Nat.mul_le_mul_left n hX_le_G0

set_option maxHeartbeats 400000 in
/-- Eliminate the `PSp` disjunct of `psl_cert_of_aschbacher` when `polar.xType = .sl`, using
`c2_lift_X_to_G0` + `c2_sp_stab_transitive_perp` + `c2RecoverPolar_and_check_sound`'s `.sl` clause. -/
lemma c2_sl_elim_psp {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime] (hdQ : 1 ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b)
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
    {r0 a0 : List (Fin f.natDegree)}
    {coordsA : Fin f.natDegree → Fin a₀ → Fin dQ → ZMod p}
    {toTensor : Fin f.natDegree → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    (hι_mat : letI := alg; ∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
      (c2MatTensorEquiv a₀ b).symm (ι v) i m = eF (toTensor (idxVec v) i m))
    (ha0_coords : ∀ x ∈ a0, ∀ i : Fin a₀, eF (coordsA x i) = eF (toTensor x i ⟨0, by omega⟩))
    (ha0_full : ∀ x : Fin f.natDegree, x ∈ a0 ↔ ∀ (m : Fin b), m.1 ≠ 0 → ∀ i : Fin a₀, eF (toTensor x i m) = 0)
    (hr0_all : ∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0)
    (hsl_no_perp : ∀ ui ∈ r0, ¬ ∃ B_orb ∈ orb3,
      (B_orb.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)).length =
        (p ^ dQ) ^ (a₀ - 1) - p ^ dQ ∧
      ∃ i : Fin a₀, (fun j => eF (coordsA ui j)) = Pi.single i 1)
    (Bform : LinearMap.BilinForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hAlt : Bform.IsAlt) (hNd : Bform.Nondegenerate)
    (hG₀_in_GammaSp : letI := alg
      ∀ g : MulAction.stabilizer (GalLab f ℓ) src0,
        let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1)
        ∃ (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
          gA ∈ GammaSp (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Bform ∧
          ∀ u w, L (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    (hSp_lift : letI := alg
      ∀ x ∈ Sp (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Bform,
        ∃ g : MulAction.stabilizer (GalLab f ℓ) src0,
          let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1)
          ∀ u w, L (u ⊗ₜ[GaloisField p f₀] w) = x u ⊗ₜ[GaloisField p f₀] w) :
    False := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  let vecA : Fin f.natDegree → A := fun x i => eF (coordsA x i)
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
  have hmkA_eq_src0 : ∀ u : A, mkA u = src0 ↔ u = 0 := fun u => by
    constructor
    · intro h; rw [← hmkA_vec u, h]; ext i
      change eF (coordsA src0 i) = 0
      rw [ha0_coords src0 (by rw [← h]; exact hmkA_in u) i]
      have h1 := hι_mat (0 : Fin e → ZMod p) i ⟨0, by omega⟩
      rw [map_zero, map_zero] at h1
      have h0 : idxVec (0 : Fin e → ZMod p) = src0 := by rw [← hsrc0_zero, hvi]
      simpa [h0] using h1.symm
    · rintro rfl; simp only [mkA, TensorProduct.zero_tmul, map_zero]; rw [← hsrc0_zero, hvi]
  have ha0_eq_mkA : ∀ x ∈ a0, x = mkA (vecA x) := fun x hx => by
    have h1 : ι (vecIdx x) = vecA x ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1 := by
      apply (c2MatTensorEquiv a₀ b).symm.injective
      ext i m
      rw [hι_mat (vecIdx x) i m, hvi x, c2MatTensorEquiv_symm_tmul]
      by_cases hm : m.1 = 0
      · have hmeq : m = ⟨0, by omega⟩ := Fin.ext hm
        rw [hmeq]; simpa [vecA] using (ha0_coords x hx i).symm
      · have hmz : (Pi.single ⟨0, by omega⟩ (1 : K_q) : B) m = 0 :=
          Pi.single_eq_of_ne (fun h => hm (congrArg Fin.val h)) _
        simp [hmz, (ha0_full x).1 hx m hm i]
    have h2 := congrArg (fun t => idxVec (ι.symm t)) h1
    simpa [mkA, hvi] using h2
  -- Pick `e0 = Pi.single 0 1` and `u0 ∈ e0^⊥ \ ⟨e0⟩`
  let e0 : A := Pi.single ⟨0, by omega⟩ 1
  have he0_nz : e0 ≠ 0 := fun h => (one_ne_zero (α := K_Q)) (by
    have h0 : e0 ⟨0, by omega⟩ = (0 : K_Q) := congrFun h ⟨0, by omega⟩
    simpa [e0] using h0)
  let ui : Fin f.natDegree := mkA e0
  have hui_r0 : ui ∈ r0 := (hr0_all ui (hmkA_in e0)).2 (mt (hmkA_eq_src0 e0).1 he0_nz)
  -- Pick `w0 ∈ e0^⊥ \ ⟨e0⟩`
  let P0 : Submodule K_Q A := LinearMap.ker (Bform e0)
  have hP0_dim : Module.finrank K_Q P0 = a₀ - 1 := by
    have hsurj : Function.Surjective (Bform e0) := by
      obtain ⟨f0, hf0⟩ : ∃ f0 : A, Bform e0 f0 ≠ 0 := by
        by_contra hall; push Not at hall; exact he0_nz (hNd.1 e0 hall)
      intro r; exact ⟨(r * (Bform e0 f0)⁻¹) • f0, by rw [map_smul, smul_eq_mul]; field_simp [hf0]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker (Bform e0)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrk
    change 1 + Module.finrank K_Q P0 = a₀ at hrk; omega
  let L0 : Submodule K_Q A := Submodule.span K_Q {e0}
  have hL0_le : L0 ≤ P0 := Submodule.span_le.2 (by
    rintro _ rfl; change Bform e0 e0 = 0; exact hAlt e0)
  obtain ⟨w0, hw0_P0, hw0_not⟩ : ∃ w0 : A, Bform e0 w0 = 0 ∧ ∀ c : K_Q, w0 ≠ c • e0 := by
    have hlt : L0 < P0 := by
      refine lt_of_le_of_ne hL0_le fun heq => ?_
      have h1 : Module.finrank K_Q L0 = 1 := finrank_span_singleton (K := K_Q) he0_nz
      rw [heq, hP0_dim] at h1; omega
    obtain ⟨w0, hw0P, hw0L⟩ := SetLike.exists_of_lt hlt
    exact ⟨w0, hw0P, fun c hc => hw0L (hc ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl))⟩
  have hw0_nz : w0 ≠ 0 := fun h0 => hw0_not 0 (by simp [h0])
  have hw0_ne_e0 : w0 ≠ e0 := fun h => hw0_not 1 (by simp [h])
  let t0 : Fin 3 ↪ Fin f.natDegree :=
    ⟨![src0, ui, mkA w0], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      · exact absurd hij.symm (mt (hmkA_eq_src0 e0).1 he0_nz)
      · exact absurd hij.symm (mt (hmkA_eq_src0 w0).1 hw0_nz)
      · exact absurd hij (mt (hmkA_eq_src0 e0).1 he0_nz)
      · exact absurd (by simpa [ui, hmkA_vec] using congrArg vecA hij) hw0_ne_e0.symm
      · exact absurd hij (mt (hmkA_eq_src0 w0).1 hw0_nz)
      · exact absurd (by simpa [ui, hmkA_vec] using congrArg vecA hij) hw0_ne_e0⟩
  obtain ⟨hcov3, horb3_spec⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
  obtain ⟨horb3_nd, horb3_blk⟩ := c2_tupleOrbBoundedP_block_spec hO hg 3 (by decide)
  rw [← horb3] at hcov3 horb3_spec horb3_nd horb3_blk
  obtain ⟨B_orb, hB_mem, ht0_mem⟩ := hcov3 t0
  -- Filter `B_orb` to triples `(src0, ui, z)` with `z ∈ a0`: bijects with `e0^⊥ \ ⟨e0⟩`!
  let filt := B_orb.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)
  have hfilt_nd : filt.Nodup := (horb3_nd B_orb hB_mem).filter _
  -- Show `t ∈ filt → Bform e0 (vecA (t 2)) = 0 ∧ ∀ c, vecA (t 2) ≠ c • e0`
  have hfilt_sub : ∀ t ∈ filt, t 0 = src0 ∧ t 1 = ui ∧ t 2 ∈ a0 ∧
      Bform e0 (vecA (t 2)) = 0 ∧ ∀ c : K_Q, vecA (t 2) ≠ c • e0 := by
    intro t ht
    obtain ⟨htB, hcond⟩ := List.mem_filter.1 ht
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hcond
    rcases hcond with ⟨⟨ht0, ht1⟩, ⟨_, ha2, h2eq⟩⟩
    have ht2a0 : t 2 ∈ a0 := h2eq ▸ ha2
    obtain ⟨g, hgG, hgt⟩ := (horb3_spec t0 t).1 ⟨B_orb, hB_mem, ht0_mem, htB⟩
    have hg0 : g src0 = src0 := (congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 0) hgt).trans ht0
    have hg1 : g ui = ui := (congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 1) hgt).trans ht1
    have hg2 : g (mkA w0) = t 2 := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 2) hgt
    obtain ⟨gA, gB, hgA_Sp, htm⟩ := hG₀_in_GammaSp ⟨⟨g, hgG⟩, hg0⟩
    have hg_lin : ∀ z : Fin f.natDegree, ι (vecIdx (g z)) =
        (ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL ⟨g, hgG⟩)) (ι (vecIdx z)) := fun z => by
      have h1 := c2LinPartHom_diff hvi hiv hAGL ⟨g, hgG⟩ src0 z
      rw [hsrc0_zero, hg0, hsrc0_zero, sub_zero, sub_zero] at h1
      change ι (vecIdx (g z)) = ι (c2LinPartHom hvi hiv hAGL ⟨g, hgG⟩ (ι.symm (ι (vecIdx z))))
      rw [AddEquiv.symm_apply_apply, h1]
    have htm_ui : e0 ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1 : B) = gA e0 ⊗ₜ[K_q] gB (Pi.single ⟨0, by omega⟩ 1) := by
      have hiu : ι (vecIdx ui) = e0 ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1 : B) := by
        simp only [ui, mkA, hiv, AddEquiv.apply_symm_apply]
      have h1 := hg_lin ui
      rw [hg1, hiu] at h1
      exact h1.trans (htm e0 (Pi.single ⟨0, by omega⟩ 1))
    -- `gA e0 ⊗ gB (e_0) = e0 ⊗ e_0`, so `gB e_0 = cB • e_0` and `gA e0 = (algebraMap cB)⁻¹ • e0`!
    have hmt : ∀ (u : A) (w : B) (i : Fin a₀) (m : Fin b),
        (c2MatTensorEquiv a₀ b).symm (u ⊗ₜ[K_q] w) i m = algebraMap K_q K_Q (w m) * u i :=
      fun u w i m => c2MatTensorEquiv_symm_tmul u w i m
    obtain ⟨cB, hcB_nz, hgB0⟩ : ∃ cB : K_q, cB ≠ 0 ∧
        gB (Pi.single ⟨0, by omega⟩ 1 : B) = cB • (Pi.single ⟨0, by omega⟩ 1 : B) := by
      have hmat := congrArg (c2MatTensorEquiv a₀ b).symm htm_ui
      have h0i : ∃ i0 : Fin a₀, gA e0 i0 ≠ 0 := by
        by_contra hall; push Not at hall
        have hgA0 : gA e0 = 0 := funext hall
        have : e0 ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1 : B) = 0 := by rw [htm_ui, hgA0, TensorProduct.zero_tmul]
        have hm0 := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm this) ⟨0, by omega⟩) ⟨0, by omega⟩
        rw [hmt, map_zero] at hm0
        simp [e0] at hm0
      obtain ⟨i0, hi0⟩ := h0i
      refine ⟨gB (Pi.single ⟨0, by omega⟩ 1 : B) ⟨0, by omega⟩, fun h0 => ?_, funext fun m => ?_⟩
      · have hzero := congrFun (congrFun hmat ⟨0, by omega⟩) ⟨0, by omega⟩
        rw [hmt, hmt] at hzero
        simp only [e0, Pi.single_eq_same, map_one, mul_one, h0, map_zero, zero_mul] at hzero
        exact one_ne_zero hzero
      · by_cases hm : m = ⟨0, by omega⟩
        · subst hm; simp [Pi.smul_apply, smul_eq_mul]
        · have hm0 := congrFun (congrFun hmat i0) m
          rw [hmt, hmt] at hm0
          simp only [Pi.single_eq_of_ne hm, map_zero, zero_mul] at hm0
          have hm0' : algebraMap K_q K_Q (gB (Pi.single ⟨0, by omega⟩ 1 : B) m) = 0 :=
            (mul_eq_zero.1 hm0.symm).resolve_right hi0
          have : gB (Pi.single ⟨0, by omega⟩ 1 : B) m = 0 := (map_eq_zero (algebraMap K_q K_Q)).1 hm0'
          simp [this, Pi.single_eq_of_ne hm]
    have hgA_e0 : gA e0 = (algebraMap K_q K_Q cB)⁻¹ • e0 := by
      have hmat := congrArg (c2MatTensorEquiv a₀ b).symm htm_ui
      ext i
      have hi := congrFun (congrFun hmat i) ⟨0, by omega⟩
      rw [hmt, hmt, hgB0] at hi
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, map_one, one_mul] at hi
      have hcb_nz : algebraMap K_q K_Q cB ≠ 0 := (map_ne_zero _).2 hcB_nz
      calc gA e0 i = (algebraMap K_q K_Q cB)⁻¹ * (algebraMap K_q K_Q cB * gA e0 i) := by field_simp [hcb_nz]
        _ = (algebraMap K_q K_Q cB)⁻¹ * e0 i := by rw [← hi]
    have htm_w0 : ι (vecIdx (t 2)) = gA w0 ⊗ₜ[K_q] gB (Pi.single ⟨0, by omega⟩ 1) := by
      have hiw : ι (vecIdx (mkA w0)) = w0 ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1 : B) := by
        simp only [mkA, hiv, AddEquiv.apply_symm_apply]
      have h1 := hg_lin (mkA w0)
      rw [hg2, hiw] at h1
      exact h1.trans (htm w0 (Pi.single ⟨0, by omega⟩ 1))
    have hvec2 : vecA (t 2) = algebraMap K_q K_Q cB • gA w0 := by
      have h2 := ha0_eq_mkA (t 2) ht2a0
      have hi2 : ι (vecIdx (t 2)) = vecA (t 2) ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1 := by
        conv_lhs => rw [h2]; simp only [mkA, hiv, AddEquiv.apply_symm_apply]
      rw [hi2, hgB0] at htm_w0
      have hmat := congrArg (c2MatTensorEquiv a₀ b).symm htm_w0
      ext i
      have hi := congrFun (congrFun hmat i) ⟨0, by omega⟩
      rw [hmt, hmt] at hi
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, map_one, one_mul] at hi
      exact hi
    obtain ⟨σ, c_sp, hc_sp_nz, haA, hsA, hB_sp⟩ := hgA_Sp
    refine ⟨ht0, ht1, ht2a0, ?_, ?_⟩
    · rw [hvec2, LinearMap.BilinForm.smul_right]
      have h1 : Bform (gA e0) (gA w0) = 0 := by rw [hB_sp, hw0_P0, map_zero, mul_zero]
      rw [hgA_e0, LinearMap.BilinForm.smul_left] at h1
      have h2 : Bform e0 (gA w0) = 0 := (mul_eq_zero.1 h1).resolve_left (inv_ne_zero ((map_ne_zero _).2 hcB_nz))
      rw [h2, mul_zero]
    · intro c hc
      rw [hvec2] at hc
      have hc' : gA w0 = ((algebraMap K_q K_Q cB)⁻¹ * c * algebraMap K_q K_Q cB) • gA e0 := by
        rw [hgA_e0, smul_smul]
        have hcb_nz : algebraMap K_q K_Q cB ≠ 0 := (map_ne_zero _).2 hcB_nz
        have h1 : gA w0 = (algebraMap K_q K_Q cB)⁻¹ • (algebraMap K_q K_Q cB • gA w0) := by
          rw [smul_smul, inv_mul_cancel₀ hcb_nz, one_smul]
        rw [h1, hc, smul_smul]; congr 1; field_simp [hcb_nz]
      have hc'' : gA w0 = gA (σ.symm ((algebraMap K_q K_Q cB)⁻¹ * c * algebraMap K_q K_Q cB) • e0) := by
        rw [hsA, RingEquiv.apply_symm_apply]; exact hc'
      exact hw0_not _ (gA.injective hc'')
  -- Conversely, every `w ∈ e0^⊥ \ ⟨e0⟩` appears as `vecA (t 2)` for a unique `t ∈ filt`!
  let target : Finset A := Finset.univ.filter fun w => Bform e0 w = 0 ∧ ∀ c : K_Q, w ≠ c • e0
  have hcard_target : target.card = (p ^ dQ) ^ (a₀ - 1) - p ^ dQ := by
    haveI : Fintype P0 := Fintype.ofFinite P0
    haveI : Fintype L0 := Fintype.ofFinite L0
    let S_P0 : Finset A := Finset.univ.filter fun w => w ∈ P0
    let S_L0 : Finset A := Finset.univ.filter fun w => w ∈ L0
    have hsub : S_L0 ⊆ S_P0 := fun w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, hL0_le (Finset.mem_filter.1 hw).2⟩
    have htarget_eq : target = S_P0 \ S_L0 := by
      ext w; simp only [target, S_P0, S_L0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr Iff.rfl ?_
      change (∀ c : K_Q, w ≠ c • e0) ↔ w ∉ Submodule.span K_Q {e0}
      rw [Submodule.mem_span_singleton]; push Not; exact ⟨fun h c hc => h c hc.symm, fun h c hc => h c hc.symm⟩
    have hcP0 : S_P0.card = (p ^ dQ) ^ (a₀ - 1) := by
      have h1 : S_P0.card = Fintype.card P0 := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x => ⟨x.1, (Finset.mem_filter.1 x.2).2⟩,
           fun v => ⟨v.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, v.2⟩⟩,
           fun _ => rfl, fun _ => rfl⟩
      rw [h1, Module.card_eq_pow_finrank (K := K_Q), hP0_dim, ← Nat.card_eq_fintype_card, GaloisField.card p dQ (by omega)]
    have hcL0 : S_L0.card = p ^ dQ := by
      have h1 : S_L0.card = Fintype.card L0 := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x => ⟨x.1, (Finset.mem_filter.1 x.2).2⟩,
           fun v => ⟨v.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, v.2⟩⟩,
           fun _ => rfl, fun _ => rfl⟩
      rw [h1, Module.card_eq_pow_finrank (K := K_Q), finrank_span_singleton (K := K_Q) he0_nz, pow_one, ← Nat.card_eq_fintype_card,
        GaloisField.card p dQ (by omega)]
    rw [htarget_eq, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, hcP0, hcL0]
  -- Bijection `filt.toFinset ≃ target` via `t ↦ vecA (t 2)`
  have hfilt_len : filt.length = target.card := by
    rw [← List.toFinset_card_of_nodup hfilt_nd]
    refine Finset.card_bij (fun t _ => vecA (t 2)) (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ heq => ?_) (fun w hw => ?_)
    · obtain ⟨_, _, _, h1, h2⟩ := hfilt_sub t (List.mem_toFinset.1 ht)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    · obtain ⟨h01, h11, ha1, _, _⟩ := hfilt_sub t₁ (List.mem_toFinset.1 ht₁)
      obtain ⟨h02, h12, ha2, _, _⟩ := hfilt_sub t₂ (List.mem_toFinset.1 ht₂)
      refine Function.Embedding.ext fun k => ?_; fin_cases k
      · exact h01.trans h02.symm
      · exact h11.trans h12.symm
      · change t₁ 2 = t₂ 2; rw [ha0_eq_mkA (t₁ 2) ha1, ha0_eq_mkA (t₂ 2) ha2, heq]
    · obtain ⟨hwP, hwNot⟩ := (Finset.mem_filter.1 hw).2
      obtain ⟨x, hxSp, hxe0, hxw⟩ := c2_sp_stab_transitive_perp (by omega) Bform hAlt hNd he0_nz hw0_P0 hw0_not hwP hwNot
      obtain ⟨g, hg_tm⟩ := hSp_lift x hxSp
      let t : Fin 3 ↪ Fin f.natDegree := t0.trans g.1.1.toEmbedding
      have hg0 : g.1.1 src0 = src0 := g.2
      have hg_lin : ∀ z : Fin f.natDegree, ι (vecIdx (g.1.1 z)) =
          (ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1)) (ι (vecIdx z)) := fun z => by
        have h1 := c2LinPartHom_diff hvi hiv hAGL g.1 src0 z
        rw [hsrc0_zero, hg0, hsrc0_zero, sub_zero, sub_zero] at h1
        change ι (vecIdx (g.1.1 z)) = ι (c2LinPartHom hvi hiv hAGL g.1 (ι.symm (ι (vecIdx z))))
        rw [AddEquiv.symm_apply_apply, h1]
      have hg_mkA : ∀ u : A, g.1.1 (mkA u) = mkA (x u) := fun u => by
        have h1 : ι (vecIdx (g.1.1 (mkA u))) = x u ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1 := by
          rw [hg_lin (mkA u)]
          have hiu : ι (vecIdx (mkA u)) = u ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1 := by
            simp only [mkA, hiv, AddEquiv.apply_symm_apply]
          rw [hiu]; exact hg_tm u (Pi.single ⟨0, by omega⟩ 1)
        have h2 := congrArg (fun v => idxVec (ι.symm v)) h1
        simpa only [AddEquiv.symm_apply_apply, hvi] using h2
      have ht_in_B : t ∈ B_orb := (horb3_blk B_orb hB_mem t0 ht0_mem t).2 ⟨g.1.1, g.1.2, rfl⟩
      have ht0_eq : t 0 = src0 := g.2
      have ht1_eq : t 1 = ui := by change g.1.1 (mkA e0) = mkA e0; rw [hg_mkA, hxe0]
      have ht2_eq : t 2 = mkA w := by change g.1.1 (mkA w0) = mkA w; rw [hg_mkA, hxw]
      refine ⟨t, List.mem_toFinset.2 (List.mem_filter.2 ⟨ht_in_B, by
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
        exact ⟨⟨ht0_eq, ht1_eq⟩, ⟨mkA w, hmkA_in w, by simp [ht2_eq]⟩⟩⟩), ?_⟩
      rw [ht2_eq, hmkA_vec]
  exact hsl_no_perp ui hui_r0 ⟨B_orb, hB_mem, hfilt_len.trans hcard_target, ⟨0, by omega⟩, hmkA_vec e0⟩


end

end GaloisGroups.E2E.Primitive.PhaseC_HA
