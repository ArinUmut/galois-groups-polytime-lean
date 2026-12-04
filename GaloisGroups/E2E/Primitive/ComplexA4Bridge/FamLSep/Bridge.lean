import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.SolveL
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamYSep
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.Spec

/-!
# QRH-free complex-label affine bridge (`complexA4BridgeAffQRHFreeP`)

Combines the non-`(P)` `TheoremA4` recognition branches `(Q)`, `(Y2)`, `(Y)` (`famYSepP`), and
`(L)` (`famLSepP`) with unconditional `Prop45Hyp` guards (`transP`, `landauLabP`):
* `recogMainTripleP_classify`: exact five-way classification of `recogMainTripleP` under `Prop45Hyp`;
* `complexA4BridgeAffQRHFreeP_sound`: unconditional soundness on any `GoodInput`;
* `complexA4BridgeAffQRHFreeP_complete`: QRH-free completeness across `(Q)`, `(Y2)`, `(Y)`, `(L)`
  and small / poly-order `2`-transitive non-`3`-transitive inputs;
* `complexA4BridgeAffQRHFreeP_cost`: polynomial oracle cost;
* `complexA4BridgeAffQRHFreeP_isHABranchQRHFreeAlg`: `Spec.IsHABranchQRHFreeAlg` packaging.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.OuterSubs
open scoped LinearAlgebra.Projectivization

/-! ### Computable QRH-free affine bridge dispatcher -/

/-- QRH-free bridge covering the non-`(P)` `2`-transitive families `(Q)`, `(Y2)`, `(Y)`, and `(L)`,
with unconditional soundness guards (`transP` and `landauLabP`).

Uncharged local steps: single-pass `Geometry.recogLocal` and `dispatchBranch` over `rec.out3`; all
branch solvers (`landauLabP`, `transP`, `recogMainTripleP`, `famYSepP`, `famLSepP`) charge queries. -/
def complexA4BridgeAffQRHFreeP (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (List (Perm (Fin f.natDegree)))) :=
  if _hn : f.natDegree = 0 then pure none
  else if f.natDegree ≤ 3481 then
    Core.landauLabP f a f.natDegree.factorial
  else do
    let t2 ← Core.transP f a 2
    if !t2 then pure none
    else do
      let t3 ← Core.transP f a 3
      if t3 then pure none
      else do
        let small ← Core.landauLabP f a (f.natDegree ^ 4)
        match small with
        | some gens => pure (some gens)
        | none => do
          let rec ← recogMainTripleP f a
          match rec.recOpt with
          | none => pure none
          | some (gS, _) =>
            match dispatchBranch f.natDegree rec.out3 with
            | .famQ => pure (some gS)
            | .famY2 => pure (some gS)
            | .famY => famYSepP f a rec.out3
            | .famL => famLSepP f a rec.out3
            | .famP => pure none

#assert_computable complexA4BridgeAffQRHFreeP

/-! ### Five-way classification of `recogMainTripleP` under `Prop45Hyp` -/

private lemma symplecticTransvectionsGenerate_proved : SymplecticTransvectionsGenerate :=
  fun _ _ _ _ B hBa hBn => Sp_eq_closure_symplecticTransvections_proved B hBa hBn

set_option maxHeartbeats 600000 in
theorem recogMainTripleP_classify {O : GOracle}
    (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ) :
    let res := (recogMainTripleP f a).run O
    letI : NeZero f.natDegree := ⟨by have := h45.2.2.1; omega⟩
    (dispatchBranch f.natDegree res.out3 = .famP ∧
      ∃ (p e d : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
        1 ≤ e ∧ 3 ≤ d ∧ ∃ ψ : Fin f.natDegree ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
          PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ (GalLab f ℓ) ∧
          tr ψ (GalLab f ℓ) ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e) ∧
          ∃ k : ℕ, d = k + 3 ∧ Geometry.projK res.out3 = k ∧
            res.recOpt = some (Geometry.transvList (Geometry.lineB res.out3) (Geometry.gFrame (Geometry.lineB res.out3) k),
              Geometry.gensA (Geometry.lineB res.out3) (Geometry.gFrame (Geometry.lineB res.out3) k)) ∧
            genGroup (Geometry.transvList (Geometry.lineB res.out3) (Geometry.gFrame (Geometry.lineB res.out3) k)) =
              tr ψ.symm (PSL (GaloisField p e) (Fin d → GaloisField p e)) ∧
            genGroup (Geometry.gensA (Geometry.lineB res.out3) (Geometry.gFrame (Geometry.lineB res.out3) k)) =
              tr ψ.symm (PGammaL (GaloisField p e) (Fin d → GaloisField p e))) ∨
    (dispatchBranch f.natDegree res.out3 = .famL ∧
      res.recOpt.isSome = true ∧
      ∃ (p e k : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
        1 ≤ e ∧ 1 ≤ k ∧ 3 ≤ Nat.card (GaloisField p e) ∧ Geometry.affK res.out3 = k ∧
        ∃ ι : Fin f.natDegree ≃ (Fin (k + 2) → GaloisField p e),
          ASL (GaloisField p e) (Fin (k + 2) → GaloisField p e) ≤ tr ι (GalLab f ℓ) ∧
          tr ι (GalLab f ℓ) ≤ AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) ∨
    (dispatchBranch f.natDegree res.out3 = .famY ∧
      res.recOpt.isSome = true ∧
      ∃ (p e k m : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
        1 ≤ e ∧ 4 ≤ m ∧ m = k + 2 ∧ 3 ≤ Nat.card (GaloisField p e) ∧ Geometry.affK res.out3 = k ∧
        ∃ (B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)),
          B.IsAlt ∧ B.Nondegenerate ∧ ∃ ι : Fin f.natDegree ≃ (Fin m → GaloisField p e),
            ASp (GaloisField p e) B ≤ tr ι (GalLab f ℓ) ∧
            tr ι (GalLab f ℓ) ≤ AGammaSp (GaloisField p e) B) ∨
    (dispatchBranch f.natDegree res.out3 = .famY2 ∧
      ∃ gS gA, res.recOpt = some (gS, gA) ∧ genGroup gS = GalLab f ℓ) ∨
    (dispatchBranch f.natDegree res.out3 = .famQ ∧
      ∃ gS gA, res.recOpt = some (gS, gA) ∧ genGroup gS = GalLab f ℓ) := by
  classical
  have hpos : 0 < f.natDegree := by have := h45.2.2.1; omega
  have : NeZero f.natDegree := ⟨Nat.ne_of_gt hpos⟩
  set res := (recogMainTripleP f a).run O
  have hout3_eq : (Core.setOrbP f a 3).run O = res.out3 := by
    simp [res, recogMainTripleP, Prog.run_bind]
  have houtT3_eq : (Core.tupleOrbP f a 3).run O = res.outT3 := by
    simp [res, recogMainTripleP, Prog.run_bind]
  have houtT4_eq : (Core.tupleOrbP f a 4).run O = res.outT4 := by
    simp [res, recogMainTripleP, Prog.run_bind]
  have hrec_eq : res.recOpt = Geometry.recogLocal f.natDegree res.out3 res.outT3 res.outT4 := by
    simp [res, recogMainTripleP, Prog.run_bind]
  have hout3 : OrbitOK (GalLab f ℓ) res.out3 := by
    have h := Core.setOrb_spec hO hg 3
    rw [← hout3_eq]; exact ⟨h.1, h.2.2⟩
  have houtT3 : TupOK (GalLab f ℓ) 3 res.outT3 := by
    rw [← houtT3_eq]; exact Core.tupleOrb_spec hO hg 3
  have houtT4 : TupOK (GalLab f ℓ) 4 res.outT4 := by
    rw [← houtT4_eq]; exact Core.tupleOrb_spec hO hg 4
  have h2tr : IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 2 :=
    (isKTransitiveGal_iff ℓ 2).1 h45.1
  have h3tr : ¬ IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 3 := fun h =>
    h45.2.1 ((isKTransitiveGal_iff ℓ 3).2 h)
  have hn3481 : 3481 < f.natDegree := by simpa using h45.2.2.1
  have hGcard : f.natDegree ^ 4 < Nat.card (GalLab f ℓ) := by simpa using h45.2.2.2
  have hfam := prop45 hLit.burnside hLit.twoTransitiveList hLit.hering gammaLOrderBound
    pGammaL2OrderBound hyperplanePointIso slTransIndepPairs (GalLab f ℓ) h2tr h3tr
    (by simpa using hn3481) (by simpa using hGcard)
  rcases hfam with ⟨p, hp, e, d, he, hd, ψ, hS, hA⟩ |
      ⟨p, hp, e, a₀, he, ha, hK, ι, hS, hA⟩ |
      ⟨p, hp, e, m, he, hm, hmEven, B, hBa, hBn, ι, hS, hA⟩ |
      ⟨d, ε, hd, hε, ι, hGι⟩
  · have : Fact p.Prime := hp
    obtain ⟨k, hk, hrunP, hgenS, hgenA⟩ :=
      recogLocal_P_exact pslTransNoncollinear outerQuotientSpec
        (outT3 := res.outT3) (outT4 := res.outT4) hout3 p he hd ψ hS hA
    subst hk
    have hψ : IsLineIso (LR (Geometry.lineB res.out3)) OnLine ψ := by
      rw [Geometry.LR_lineB hout3]; exact isLineIso_P pslTransNoncollinear (by omega) ψ hS hA
    have hcard' := Projectivization.card' (GaloisField p e) (Fin (k + 3) → GaloisField p e)
    have hVcard : Nat.card (Fin (k + 3) → GaloisField p e) = Nat.card (GaloisField p e) ^ (k + 3) := by
      simp [Nat.card_fun]
    have hn : f.natDegree = Nat.card (ℙ (GaloisField p e) (Fin (k + 3) → GaloisField p e)) := by
      rw [← Nat.card_congr ψ]; simp
    have h2n : 2 ≤ f.natDegree := by omega
    have h01 : (⟨0, by omega⟩ : Fin f.natDegree) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hline : Nat.card {c : ℙ (GaloisField p e) (Fin (k + 3) → GaloisField p e) //
        OnLine (ψ ⟨0, by omega⟩) (ψ ⟨1, by omega⟩) c} = Nat.card (GaloisField p e) + 1 :=
      card_line (ψ.injective.ne h01)
    have hNE : Geometry.cstarNEB res.out3 = true :=
      Geometry.three_le_of_collinear h2n ψ hψ (by rw [hline]; have := Finite.one_lt_card (α := GaloisField p e); omega)
    have hvy : Geometry.vyB (Geometry.lineB res.out3) = true :=
      (Geometry.vyB_iff _).2 ((hψ.vy_iff).2 Geometry.vy_proj)
    have hsize : Geometry.lineSizeB res.out3 = Nat.card (GaloisField p e) + 1 := by
      rw [Geometry.lineSizeB_eq h2n ψ hψ, hline]
    have hqk : Geometry.projK res.out3 = k := by
      unfold Geometry.projK; rw [hsize]
      have e1 : Nat.card (GaloisField p e) + 1 - 1 = Nat.card (GaloisField p e) := by omega
      have e2 : Nat.card (GaloisField p e) + 1 - 2 = Nat.card (GaloisField p e) - 1 := by omega
      rw [e1, e2, show f.natDegree * (Nat.card (GaloisField p e) - 1) + 1 =
          Nat.card (GaloisField p e) ^ (k + 3) by rw [hVcard, ← hn] at hcard'; exact hcard'.symm]
      have hq2 : 1 < Nat.card (GaloisField p e) := Finite.one_lt_card
      rw [Nat.log_pow hq2]; omega
    refine Or.inl ⟨dispatchBranch_famP (Nat.ne_of_gt hpos) hNE hvy,
      p, e, k + 3, hp.out, he, hd, ψ, hS, hA, k, rfl, hqk, hrec_eq.trans hrunP, hgenS, hgenA⟩
  · have : Fact p.Prime := hp
    obtain ⟨k, hk, hrunL, _, _⟩ :=
      recogLocal_L_exact slTransIndepPairs outerQuotientSpec
        (outT3 := res.outT3) (outT4 := res.outT4) hout3 p he ha hK ι hS hA
    subst hk
    have hι : IsLineIso (LR (Geometry.lineB res.out3)) (AffOnLine (K := GaloisField p e)) ι := by
      rw [Geometry.LR_lineB hout3]
      exact isLineIso_aff ι fun x y z hxy hxz hyz => cstar_iff_L slTransIndepPairs (by omega) ι hS hA hxy hxz hyz
    have hn := Geometry.card_fin_arrow (GaloisField p e) (k + 2) ι
    have h01 : (⟨0, by omega⟩ : Fin f.natDegree) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hline : Nat.card {c : Fin (k + 2) → GaloisField p e //
        AffOnLine (K := GaloisField p e) (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) c} =
        Nat.card (GaloisField p e) := Geometry.card_affLine (ι.injective.ne h01)
    have hNE : Geometry.cstarNEB res.out3 = true :=
      Geometry.three_le_of_collinear (by omega) ι hι (by rw [hline]; exact hK)
    have hvy : Geometry.vyB (Geometry.lineB res.out3) = false := by
      by_contra hne
      have hv := (Geometry.vyB_iff _).1 (by simpa using hne)
      exact Geometry.not_vy_aff (exists_three_of_card hK) (by omega) ((hι.vy_iff).1 hv)
    have hsize : Geometry.lineSizeB res.out3 = Nat.card (GaloisField p e) := by
      rw [Geometry.lineSizeB_eq (by omega) ι hι, hline]
    have hqk : Geometry.affK res.out3 = k := by
      unfold Geometry.affK; rw [hsize, hn, Nat.log_pow (by omega)]; omega
    have hnone : Geometry.foundT res.out3 k (Geometry.dflt : Fin f.natDegree) = none := by
      unfold Geometry.foundT; rw [List.find?_eq_none]
      intro T hT
      have hrej := Geometry.compL_reject slTransIndepPairs hout3 (by omega : 1 ≤ k)
        (exists_three_of_card hK) ι hS hA
        (bs := Geometry.sseq (Geometry.zrB res.out3 T (Geometry.dflt : Fin f.natDegree))
          (Geometry.dflt : Fin f.natDegree)) (Geometry.heads_card hout3 hT)
      unfold Geometry.passY
      cases hi : Geometry.indepB (Geometry.lineB res.out3)
          (Geometry.sseq (Geometry.zrB res.out3 T (Geometry.dflt : Fin f.natDegree))
            (Geometry.dflt : Fin f.natDegree)) (k + 2) <;> simp [hrej, hi]
    refine Or.inr (Or.inl ⟨dispatchBranch_famL (Nat.ne_of_gt hpos) hNE hvy (by rw [hqk]; exact hnone),
      by rw [hrec_eq, hrunL]; rfl, p, e, k, hp.out, he, by omega, hK, hqk, ι, hS, hA⟩)
  · have : Fact p.Prime := hp
    by_cases hq2 : Nat.card (GaloisField p e) = 2
    · obtain ⟨hrunY2, L, hY2, hgen⟩ :=
        recogLocal_Y2_exact (spTransPairs_of_witt hLit.wittSymplectic)
          symplecticTransvectionsGenerate_proved hout3 houtT3 houtT4
          p hm hq2 hBa hBn ι hS hA
      have hNE : Geometry.cstarNEB res.out3 = false :=
        Geometry.cstar_empty_to_false hout3 fun s =>
          Geometry.cstar_empty_Y2 (spTransPairs_of_witt hLit.wittSymplectic) hm hq2 hBa hBn ι hS hA s
      have hn := Geometry.card_fin_arrow (GaloisField p e) m ι
      rw [hq2] at hn
      have hpow : Geometry.isPow2 f.natDegree = true := by
        unfold Geometry.isPow2; rw [hn, Nat.log_pow (by norm_num)]; simp
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨dispatchBranch_famY2 (Nat.ne_of_gt hpos) hNE hpow,
        L, L, by rw [hrec_eq, hrunY2, hY2], hgen⟩)))
    · have hK3 : 3 ≤ Nat.card (GaloisField p e) := by
        have := Finite.one_lt_card (α := GaloisField p e); omega
      obtain ⟨k, hk, hrunY3, _, _⟩ :=
        recogLocal_Y3_exact (spTransPairs_of_witt hLit.wittSymplectic)
          symplecticTransvectionsGenerate_proved
          (outT3 := res.outT3) (outT4 := res.outT4) hout3
          p hm hK3 hBa hBn ι hS hA
      subst hk
      have hι : IsLineIso (LR (Geometry.lineB res.out3)) (AffOnLine (K := GaloisField p e)) ι := by
        rw [Geometry.LR_lineB hout3]
        exact isLineIso_aff ι fun x y z hxy hxz hyz =>
          cstar_iff_Y (spTransPairs_of_witt hLit.wittSymplectic) (by omega) hBa hBn ι hS hA hxy hxz hyz
      have hn := Geometry.card_fin_arrow (GaloisField p e) (k + 2) ι
      have h01 : (⟨0, by omega⟩ : Fin f.natDegree) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hline : Nat.card {c : Fin (k + 2) → GaloisField p e //
          AffOnLine (K := GaloisField p e) (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) c} =
          Nat.card (GaloisField p e) := Geometry.card_affLine (ι.injective.ne h01)
      have hNE : Geometry.cstarNEB res.out3 = true :=
        Geometry.three_le_of_collinear (by omega) ι hι (by rw [hline]; exact hK3)
      have hvy : Geometry.vyB (Geometry.lineB res.out3) = false := by
        by_contra hne
        have hv := (Geometry.vyB_iff _).1 (by simpa using hne)
        exact Geometry.not_vy_aff (exists_three_of_card hK3) (by omega) ((hι.vy_iff).1 hv)
      have hsize : Geometry.lineSizeB res.out3 = Nat.card (GaloisField p e) := by
        rw [Geometry.lineSizeB_eq (by omega) ι hι, hline]
      have hqk : Geometry.affK res.out3 = k := by
        unfold Geometry.affK; rw [hsize, hn, Nat.log_pow (by omega)]; omega
      obtain ⟨T₀, hT₀, _, hi1, hck1⟩ := Geometry.compY_complete
        (spTransPairs_of_witt hLit.wittSymplectic) hout3 (by omega : 2 ≤ k)
        (exists_three_of_card hK3) hBa hBn ι hS hA (Geometry.dflt : Fin f.natDegree)
      have hfound : (Geometry.foundT res.out3 k (Geometry.dflt : Fin f.natDegree)).isSome = true := by
        unfold Geometry.foundT
        rw [List.find?_isSome]
        exact ⟨T₀, hT₀, by unfold Geometry.passY; simp [hi1, hck1]⟩
      refine Or.inr (Or.inr (Or.inl ⟨dispatchBranch_famY (Nat.ne_of_gt hpos) hNE hvy
          (by rw [hqk]; exact hfound),
        by rw [hrec_eq, hrunY3]; rfl, p, e, k, k + 2, hp.out, he, hm, rfl, hK3, hqk, B, hBa, hBn, ι, hS, hA⟩))
  · obtain ⟨hrunQ, hgen⟩ :=
      recogLocal_Q_exact hLit.wittQuadratic quadFormFacts
        symplecticTransvectionsGenerate_proved hn3481 hout3 houtT3 houtT4
        (by omega) hε ι hGι
    have hNE : Geometry.cstarNEB res.out3 = false :=
      Geometry.cstar_empty_to_false hout3 fun s =>
        Geometry.cstar_empty_Q hLit.wittQuadratic hd hε ι hGι s
    have hcardn : f.natDegree = Nat.card (OmegaEps (stdSympF2 d) d ε) := by
      rw [← Nat.card_congr ι]; simp
    have hpow : Geometry.isPow2 f.natDegree = false := by
      unfold Geometry.isPow2
      simp only [decide_eq_false_iff_not]
      intro hp
      obtain ⟨hp1, hp2, -⟩ := quadFormFacts d (by omega)
      have h2d : 8 ≤ 2 ^ d := calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      have hev : 2 ^ d % 2 = 0 := by
        have : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
        omega
      rcases hε with rfl | rfl
      · rw [hp1] at hcardn
        exact Geometry.not_pow2_of_odd_factor (a := 2 ^ (d - 1)) (b := 2 ^ d + 1)
          (j := Nat.log 2 f.natDegree) (by positivity) (by omega) (by omega) (by rw [hp, hcardn])
      · rw [hp2] at hcardn
        exact Geometry.not_pow2_of_odd_factor (a := 2 ^ (d - 1)) (b := 2 ^ d - 1)
          (j := Nat.log 2 f.natDegree) (by positivity) (by omega) (by omega) (by rw [hp, hcardn])
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨dispatchBranch_famQ (Nat.ne_of_gt hpos) hNE hpow,
      _, _, hrec_eq.trans hrunQ, hgen⟩)))

/-! ### Soundness, completeness, polynomial cost, and `IsHABranchQRHFreeAlg` -/

private lemma card_galLab_le_factorial {f : ℤ[X]} (ℓ : Labelling f) :
    Nat.card (GalLab f ℓ) ≤ f.natDegree.factorial := by
  calc Nat.card (GalLab f ℓ)
      ≤ Nat.card (Perm (Fin f.natDegree)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = f.natDegree.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

theorem complexA4BridgeAffQRHFreeP_sound {O : GOracle}
    (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (complexA4BridgeAffQRHFreeP f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  unfold complexA4BridgeAffQRHFreeP at hrun
  split_ifs at hrun with hn h3481
  · simp [Prog.run_pure'] at hrun
  · obtain ⟨els, hels_run, hels_gen⟩ :=
      ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ f.natDegree.factorial hg
        (Nat.factorial_pos _)).1 (card_galLab_le_factorial ℓ)
    rw [hels_run, Option.some.injEq] at hrun
    rw [← hrun, hels_gen]
  · have h3481' : 3481 < f.natDegree := by omega
    rw [Prog.run_bind] at hrun
    cases ht2 : (Core.transP f a 2).run O with
    | false => rw [ht2] at hrun; simp [Prog.run_pure'] at hrun
    | true =>
      rw [ht2] at hrun
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
      cases ht3 : (Core.transP f a 3).run O with
      | true => rw [ht3] at hrun; simp [Prog.run_pure'] at hrun
      | false =>
        rw [ht3] at hrun
        simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
        have hpos_b : 1 ≤ f.natDegree ^ 4 := Nat.one_le_pow 4 _ (by omega)
        cases hsm : (Core.landauLabP f a (f.natDegree ^ 4)).run O with
        | some gens' =>
          rw [hsm] at hrun
          dsimp only at hrun
          rw [Prog.run_pure', Option.some.injEq] at hrun
          subst hrun
          by_cases hle : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 4
          · obtain ⟨els, hels_run, hels_gen⟩ :=
              ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 4) hg hpos_b).1 hle
            rw [hels_run, Option.some.injEq] at hsm
            rw [← hsm, hels_gen]
          · have hnone := ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ
              (f.natDegree ^ 4) hg hpos_b).2 (not_le.1 hle)
            rw [hnone] at hsm
            cases hsm
        | none =>
          rw [hsm] at hrun
          dsimp only at hrun
          have hGcard : f.natDegree ^ 4 < Nat.card (GalLab f ℓ) := by
            by_contra hle
            obtain ⟨els, hels_run, _⟩ :=
              ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 4) hg hpos_b).1
                (not_lt.1 hle)
            rw [hels_run] at hsm
            cases hsm
          have h2tr : IsKTransitiveGal f 2 :=
            (isKTransitiveGal_iff ℓ 2).2 ((Core.transP_spec hO hg (by omega)).1 ht2)
          have h3tr : ¬ IsKTransitiveGal f 3 := fun h => by
            have := (Core.transP_spec hO hg (by omega)).2 ((isKTransitiveGal_iff ℓ 3).1 h)
            rw [ht3] at this
            exact Bool.false_ne_true this
          have h45 : Prop45Hyp f ℓ := ⟨h2tr, h3tr, h3481', hGcard⟩
          rw [Prog.run_bind] at hrun
          set res := (recogMainTripleP f a).run O
          have hout3_eq : (Core.setOrbP f a 3).run O = res.out3 := by
            simp [res, recogMainTripleP, Prog.run_bind]
          have hout3 : OrbitOK (GalLab f ℓ) res.out3 := by
            have h := Core.setOrb_spec hO hg 3
            rw [← hout3_eq]; exact ⟨h.1, h.2.2⟩
          rcases recogMainTripleP_classify hO hLit hg h45 with
            ⟨hbr, _⟩ | ⟨hbr, hsome, p, e, k, hp, he, hk, hK, hqk, ι, hS, hA⟩ |
            ⟨hbr, hsome, p, e, k, m, hp, he, hm, _, hK, _, B, hBa, hBn, ι, hS, hA⟩ |
            ⟨hbr, gS, gA, hrec, hgen⟩ | ⟨hbr, gS, gA, hrec, hgen⟩
          · cases hro : res.recOpt with
            | none => rw [hro] at hrun; simp [Prog.run_pure'] at hrun
            | some _ => rw [hro] at hrun; simp only at hrun; rw [hbr] at hrun; simp [Prog.run_pure'] at hrun
          · have : Fact p.Prime := ⟨hp⟩
            obtain ⟨⟨gS, gA⟩, hrec⟩ := Option.isSome_iff_exists.1 hsome
            rw [hrec] at hrun; dsimp only at hrun; rw [hbr] at hrun
            obtain ⟨gens', hrun', hgen'⟩ :=
              famLSepP_spec hO hg hout3 he hk hK hqk (by omega) ι hS hA
            rw [hrun', Option.some.injEq] at hrun
            rw [← hrun, hgen']
          · have : Fact p.Prime := ⟨hp⟩
            obtain ⟨⟨gS, gA⟩, hrec⟩ := Option.isSome_iff_exists.1 hsome
            rw [hrec] at hrun; dsimp only at hrun; rw [hbr] at hrun
            obtain ⟨gens', hrun', hgen'⟩ :=
              famYSepP_spec hO (spTransPairs_of_witt hLit.wittSymplectic)
                symplecticTransvectionsGenerate_proved hg (by omega)
                hout3_eq p e m he hm hK B hBa hBn ι hS hA
            rw [hrun', Option.some.injEq] at hrun
            rw [← hrun, hgen']
          · rw [hrec] at hrun; dsimp only at hrun; rw [hbr, Prog.run_pure', Option.some.injEq] at hrun
            rw [← hrun, hgen]
          · rw [hrec] at hrun; dsimp only at hrun; rw [hbr, Prog.run_pure', Option.some.injEq] at hrun
            rw [← hrun, hgen]

theorem complexA4BridgeAffQRHFreeP_complete {O : GOracle}
    (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hpos : 0 < f.natDegree)
    (h2tr : IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 2)
    (h3tr : ¬ IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 3)
    (hnotP : f.natDegree ≤ 3481 ∨ Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 4 ∨
      ¬ ∃ (p e d : ℕ) (_ : Fact p.Prime), 1 ≤ e ∧ 3 ≤ d ∧
        ∃ ψ : Fin f.natDegree ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
          PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ (GalLab f ℓ) ∧
          tr ψ (GalLab f ℓ) ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e)) :
    ∃ gens, (complexA4BridgeAffQRHFreeP f a).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  unfold complexA4BridgeAffQRHFreeP
  simp only [Nat.ne_of_gt hpos, ↓reduceDIte]
  by_cases h3481 : f.natDegree ≤ 3481
  · simp only [h3481, ↓reduceIte]
    exact ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ f.natDegree.factorial hg
      (Nat.factorial_pos _)).1 (card_galLab_le_factorial ℓ)
  · simp only [h3481, ↓reduceIte]
    have h3481' : 3481 < f.natDegree := by omega
    have ht2 : (Core.transP f a 2).run O = true := (Core.transP_spec hO hg (by omega)).2 h2tr
    have ht3 : (Core.transP f a 3).run O = false :=
      Bool.eq_false_iff.2 fun h => h3tr ((Core.transP_spec hO hg (by omega)).1 h)
    rw [Prog.run_bind, ht2]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind, ht3]
    have hpos_b : 1 ≤ f.natDegree ^ 4 := Nat.one_le_pow 4 _ (by omega)
    by_cases hle : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 4
    · obtain ⟨gens, hels_run, hels_gen⟩ :=
        ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 4) hg hpos_b).1 hle
      exact ⟨gens, by rw [hels_run]; simp [Prog.run_pure'], hels_gen⟩
    · have hGcard : f.natDegree ^ 4 < Nat.card (GalLab f ℓ) := not_le.1 hle
      have hsm : (Core.landauLabP f a (f.natDegree ^ 4)).run O = none :=
        ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 4) hg hpos_b).2 hGcard
      rw [hsm]
      dsimp only
      have hnotP' : ¬ ∃ (p e d : ℕ) (_ : Fact p.Prime), 1 ≤ e ∧ 3 ≤ d ∧
          ∃ ψ : Fin f.natDegree ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
            PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ (GalLab f ℓ) ∧
            tr ψ (GalLab f ℓ) ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e) := by
        rcases hnotP with h | h | h
        · exact absurd h h3481
        · exact absurd h hle
        · exact h
      have h45 : Prop45Hyp f ℓ :=
        ⟨(isKTransitiveGal_iff ℓ 2).2 h2tr, fun h => h3tr ((isKTransitiveGal_iff ℓ 3).1 h),
         h3481', hGcard⟩
      rw [Prog.run_bind]
      set res := (recogMainTripleP f a).run O
      have hout3_eq : (Core.setOrbP f a 3).run O = res.out3 := by
        simp [res, recogMainTripleP, Prog.run_bind]
      have hout3 : OrbitOK (GalLab f ℓ) res.out3 := by
        have h := Core.setOrb_spec hO hg 3
        rw [← hout3_eq]; exact ⟨h.1, h.2.2⟩
      rcases recogMainTripleP_classify hO hLit hg h45 with
        ⟨_, p, e, d, hp, he, hd, ψ, hS, hA, _⟩ |
        ⟨hbr, hsome, p, e, k, hp, he, hk, hK, hqk, ι, hS, hA⟩ |
        ⟨hbr, hsome, p, e, k, m, hp, he, hm, _, hK, _, B, hBa, hBn, ι, hS, hA⟩ |
        ⟨hbr, gS, gA, hrec, hgen⟩ | ⟨hbr, gS, gA, hrec, hgen⟩
      · exact absurd ⟨p, e, d, ⟨hp⟩, he, hd, ψ, hS, hA⟩ hnotP'
      · have : Fact p.Prime := ⟨hp⟩
        obtain ⟨⟨gS, gA⟩, hrec⟩ := Option.isSome_iff_exists.1 hsome
        obtain ⟨gens, hrun', hgen'⟩ :=
          famLSepP_spec hO hg hout3 he hk hK hqk hpos ι hS hA
        exact ⟨gens, by rw [hrec]; dsimp only; rw [hbr]; exact hrun', hgen'⟩
      · have : Fact p.Prime := ⟨hp⟩
        obtain ⟨⟨gS, gA⟩, hrec⟩ := Option.isSome_iff_exists.1 hsome
        obtain ⟨gens, hrun', hgen'⟩ :=
          famYSepP_spec hO (spTransPairs_of_witt hLit.wittSymplectic)
            symplecticTransvectionsGenerate_proved hg hpos
            hout3_eq p e m he hm hK B hBa hBn ι hS hA
        exact ⟨gens, by rw [hrec]; dsimp only; rw [hbr]; exact hrun', hgen'⟩
      · exact ⟨gS, by rw [hrec]; dsimp only; rw [hbr, Prog.run_pure'], hgen⟩
      · exact ⟨gS, by rw [hrec]; dsimp only; rw [hbr, Prog.run_pure'], hgen⟩

theorem complexA4BridgeAffQRHFreeP_cost {O : GOracle}
    (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (complexA4BridgeAffQRHFreeP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kt2, hKt2⟩ := Core.transP_cost hO hA 2
  obtain ⟨Kt3, hKt3⟩ := Core.transP_cost hO hA 3
  obtain ⟨Kl, hKl⟩ := (Core.landauLabP_isLandauLabAlg O hO).2 hA
  obtain ⟨Kr, hKr⟩ := recogMainTripleP_cost_bound symplecticTransvectionsGenerate_proved hO hA
  obtain ⟨Ky, hKy⟩ := famYSepP_cost hO hA
  obtain ⟨Kf, hKf⟩ := famLSepP_cost hO hA
  let Bfn : ℕ → ℕ := fun X =>
    Kl * (Nat.factorial 3481 + X + 2) ^ Kl +
    Kt2 * (X ^ 2 + X + 2) ^ Kt2 +
    Kt3 * (X ^ 3 + X + 2) ^ Kt3 +
    Kl * (X ^ 4 + X + 2) ^ Kl +
    Kr * (X + 2) ^ Kr +
    Ky * (X + 2) ^ Ky +
    Kf * (X + 2) ^ Kf
  have hB : PolyB Bfn := by
    have hX : PolyB (fun X => X) := polyB_id
    have hC : ∀ c : ℕ, PolyB (fun _ => c) := fun c => polyB_const c
    exact polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul (hC Kl) (polyB_pow (polyB_add (polyB_add (hC _) hX) (hC 2)) Kl))
      (polyB_mul (hC Kt2) (polyB_pow (polyB_add (polyB_add (polyB_pow hX 2) hX) (hC 2)) Kt2)))
      (polyB_mul (hC Kt3) (polyB_pow (polyB_add (polyB_add (polyB_pow hX 3) hX) (hC 2)) Kt3)))
      (polyB_mul (hC Kl) (polyB_pow (polyB_add (polyB_add (polyB_pow hX 4) hX) (hC 2)) Kl)))
      (polyB_mul (hC Kr) (polyB_pow (polyB_add hX (hC 2)) Kr)))
      (polyB_mul (hC Ky) (polyB_pow (polyB_add hX (hC 2)) Ky)))
      (polyB_mul (hC Kf) (polyB_pow (polyB_add hX (hC 2)) Kf))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a => le_trans ?_ (hK (inSize f a))⟩
  set X := inSize f a
  have hn_X : f.natDegree ≤ X := Geometry.natDegree_le_inSize f a
  unfold complexA4BridgeAffQRHFreeP
  split_ifs with hn h3481
  · simp
  · have hfac_le : f.natDegree.factorial + X + 2 ≤ Nat.factorial 3481 + X + 2 := by
      have := Nat.factorial_le h3481; omega
    have hc_fac : (Core.landauLabP f a f.natDegree.factorial).cost O ≤
        Kl * (Nat.factorial 3481 + X + 2) ^ Kl :=
      (hKl f a f.natDegree.factorial).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfac_le _))
    exact hc_fac.trans (by dsimp only [Bfn]; omega)
  · have hc_t2 : (Core.transP f a 2).cost O ≤ Kt2 * (X ^ 2 + X + 2) ^ Kt2 :=
      (hKt2 f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by have := Nat.pow_le_pow_left hn_X 2; omega) _))
    have hc_t3 : (Core.transP f a 3).cost O ≤ Kt3 * (X ^ 3 + X + 2) ^ Kt3 :=
      (hKt3 f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by have := Nat.pow_le_pow_left hn_X 3; omega) _))
    have hc_sm : (Core.landauLabP f a (f.natDegree ^ 4)).cost O ≤ Kl * (X ^ 4 + X + 2) ^ Kl :=
      (hKl f a (f.natDegree ^ 4)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by have := Nat.pow_le_pow_left hn_X 4; omega) _))
    have hc_rec : (recogMainTripleP f a).cost O ≤ Kr * (X + 2) ^ Kr := hKr f a
    rw [Prog.cost_bind]
    cases ht2 : (Core.transP f a 2).run O
    · simp only [Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]
      exact hc_t2.trans (by dsimp only [Bfn]; omega)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
      cases ht3 : (Core.transP f a 3).run O
      · simp only [Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
        cases hsm : (Core.landauLabP f a (f.natDegree ^ 4)).run O
        · dsimp only
          rw [Prog.cost_bind]
          cases hopt : ((recogMainTripleP f a).run O).recOpt
          · simp only [Prog.cost_pure', add_zero]
            have : Kt2 * (X ^ 2 + X + 2) ^ Kt2 + (Kt3 * (X ^ 3 + X + 2) ^ Kt3 +
                (Kl * (X ^ 4 + X + 2) ^ Kl + Kr * (X + 2) ^ Kr)) ≤ Bfn X := by
              dsimp only [Bfn]; omega
            exact (add_le_add hc_t2 (add_le_add hc_t3 (add_le_add hc_sm hc_rec))).trans this
          · rename_i p_
            dsimp only
            have hc_br : (match dispatchBranch f.natDegree ((recogMainTripleP f a).run O).out3 with
                | .famQ => pure (some p_.1)
                | .famY2 => pure (some p_.1)
                | .famY => famYSepP f a ((recogMainTripleP f a).run O).out3
                | .famL => famLSepP f a ((recogMainTripleP f a).run O).out3
                | .famP => pure none :
                  GProg (Option (List (Perm (Fin f.natDegree))))).cost O ≤
                Ky * (X + 2) ^ Ky + Kf * (X + 2) ^ Kf := by
              cases dispatchBranch f.natDegree ((recogMainTripleP f a).run O).out3 <;>
                simp only [Prog.cost_pure', Nat.zero_le]
              · exact (hKy f a _).trans (Nat.le_add_right _ _)
              · exact (hKf f a _).trans (Nat.le_add_left _ _)
            have : Kt2 * (X ^ 2 + X + 2) ^ Kt2 + (Kt3 * (X ^ 3 + X + 2) ^ Kt3 +
                (Kl * (X ^ 4 + X + 2) ^ Kl + (Kr * (X + 2) ^ Kr +
                (Ky * (X + 2) ^ Ky + Kf * (X + 2) ^ Kf)))) ≤ Bfn X := by
              dsimp only [Bfn]; omega
            exact (add_le_add hc_t2 (add_le_add hc_t3 (add_le_add hc_sm
              (add_le_add hc_rec hc_br)))).trans this
        · simp only [Prog.cost_pure', add_zero]
          have : Kt2 * (X ^ 2 + X + 2) ^ Kt2 + (Kt3 * (X ^ 3 + X + 2) ^ Kt3 +
              Kl * (X ^ 4 + X + 2) ^ Kl) ≤ Bfn X := by
            dsimp only [Bfn]; omega
          exact (add_le_add hc_t2 (add_le_add hc_t3 hc_sm)).trans this
      · simp only [↓reduceIte, Prog.cost_pure', add_zero]
        have : Kt2 * (X ^ 2 + X + 2) ^ Kt2 + Kt3 * (X ^ 3 + X + 2) ^ Kt3 ≤ Bfn X := by
          dsimp only [Bfn]; omega
        exact (add_le_add hc_t2 hc_t3).trans this

/-- `Spec.IsHABranchQRHFreeAlg` packaging of `complexA4BridgeAffQRHFreeP` for non-`(P)`
`2`-transitive non-`3`-transitive affine inputs. -/
theorem complexA4BridgeAffQRHFreeP_isHABranchQRHFreeAlg :
    IsHABranchQRHFreeAlg
      (fun f ℓ =>
        IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 2 ∧
        ¬ IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 3 ∧
        (f.natDegree ≤ 3481 ∨ Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 4 ∨
          ¬ ∃ (p e d : ℕ) (_ : Fact p.Prime), 1 ≤ e ∧ 3 ≤ d ∧
            ∃ ψ : Fin f.natDegree ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
              PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ (GalLab f ℓ) ∧
              tr ψ (GalLab f ℓ) ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e)))
      complexA4BridgeAffQRHFreeP := by
  intro O hO
  refine ⟨fun hLit _ f a ℓ hg _ => ⟨fun gens hrun =>
      complexA4BridgeAffQRHFreeP_sound hO hLit hg hrun, fun _ hP => ?_⟩,
    fun hA => complexA4BridgeAffQRHFreeP_cost hO hA⟩
  have hpos : 0 < f.natDegree := by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg.1 hd0
    exact hg.2.1.not_isUnit (hf1 ▸ isUnit_one)
  obtain ⟨gens, hrun, _⟩ := complexA4BridgeAffQRHFreeP_complete hO hLit hg hpos hP.1 hP.2.1 hP.2.2
  exact ⟨gens, hrun⟩

end GaloisGroups.E2E.Primitive.ComplexA4Bridge
