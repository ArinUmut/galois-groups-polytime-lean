import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.InvSLP
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.BoxScan
import GaloisGroups.E2E.Geometry.CompAff8

/-!
# Family `(L)` QRH-free solver (`famLSepP`)

Assembles `famLSepP` for primitive affine groups `ASL_a(q) ≤ G ≤ AΓL_a(q)` (`a ≥ 3, q ≥ 3`) by:
1. Enumerating right cosets of `S₀ = SL_a(q)` in `A₀ = ΓL_a(q)` via `cosetsP`;
2. Separating Frobenius automorphisms via `multilinearSepFamilyP` on `famLFam` to build `J_L`;
3. Running the `5`-parameter Vandermonde box scan `famLBoxScanP` on `famLThetaAt = famLFZ + Λ · J_L`;
4. Recovering `GalLab f ℓ` over `K₀ = ℚ(α₀)` via `solveViaAlpha0P`.

Proves `famLSepP_spec` (soundness & completeness) and `famLSepP_cost` (polynomial oracle cost).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.OuterSubs
open scoped LinearAlgebra.Projectivization

/-! ### Computable Family `(L)` solver -/

/-- QRH-free solver for family `(L)` (`ASL_a(q) ≤ G ≤ AΓL_a(q)`, `a ≥ 3`, `q ≥ 3`).

Uncharged local steps: `Geometry.gensSA`, `Geometry.gensAA`, `Geometry.transA`, `Geometry.diagA`,
`Geometry.frobA`, `famLFam`, `allDistinctPairs`, `lineReps`, `linePt`, `comboMultilinearSLP`, and
`famLThetaAt` SLP builds (`poly(inSize f a)`). `cosetsP`, `multilinearSepFamilyP`, `famLBoxScanP`,
`solveViaAlpha0P`, and `stepsP` charge all queries and iteration counts. -/
def famLSepP (f : ℤ[X]) (a : List (ℚ × ℚ)) (out3 : List (List (Finset (Fin f.natDegree)))) :
    GProg (Option (List (Perm (Fin f.natDegree)))) :=
  if hn : f.natDegree = 0 then pure none
  else
    haveI : NeZero f.natDegree := ⟨hn⟩
    let n := f.natDegree
    let Lb := Geometry.lineB out3
    let k := Geometry.affK out3
    let bs := Geometry.gseq Lb
    let sGens := Geometry.gensSA Lb bs (k := k)
    let aGens := Geometry.gensAA Lb bs (k := k)
    let s0Gens := Geometry.transA Lb bs (k := k)
    let a0Gens := Geometry.transA Lb bs (k := k) ++ Geometry.diagA Lb bs (k := k) ++
      Geometry.frobA Lb bs (k := k)
    let qm1 := (famYNz Lb bs k).length
    let prim := primFeN Lb bs k
    let fam := famLFam Lb bs k
    let pairs := allDistinctPairs fam
    let reps := lineReps Lb (Geometry.affO bs)
    do
      stepsP (n ^ 6 + 1)
      let cosetsOpt ← cosetsP n s0Gens a0Gens n
      match cosetsOpt with
      | none => pure none
      | some cosets =>
        let wsOpt ← multilinearSepFamilyP f a 4 (2 * n) pairs
        match wsOpt with
        | none => pure none
        | some ws =>
          if decide (ws.length ≤ pairs.length) &&
              ws.all (fun q => decide (q.1.natAbs ≤ pairs.length)) then
            let J_L := comboMultilinearSLP n 4 ws (famLSet Lb bs k prim)
            let D := cosets.length ^ 2 * n ^ 2
            let thetaOpt ← famLBoxScanP f a aGens cosets
              (famLThetaAt Lb bs k prim qm1 reps J_L) D
            match thetaOpt with
            | none => pure none
            | some theta => solveViaAlpha0P f a sGens aGens cosets theta
          else pure none

#assert_computable famLSepP

/-! ### Correctness of `famLSepP` -/

private lemma slv_index_gammaL_le {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {a : ℕ} {primU : Kˣ} (hprim_gen : Subgroup.zpowers primU = ⊤) :
    ((SLV K (Fin a → K)).subgroupOf (GammaL K (Fin a → K))).index ≤ (Fintype.card Kˣ) ^ 2 := by
  classical
  let E := Fin a → K
  let extractSigma : GammaL K E → (K ≃+* K) := fun g => Classical.choose g.2
  have hEx : ∀ g : GammaL K E,
      (∀ x y, g.1 (x + y) = g.1 x + g.1 y) ∧
      (∀ r x, g.1 (r • x) = extractSigma g r • g.1 x) := fun g =>
    Classical.choose_spec g.2
  let extractLin : GammaL K E → (E ≃ₗ[K] E) := fun g =>
    { toFun := fun v => (coordAut a (extractSigma g).symm) (g.1 v)
      invFun := fun v => g.1.symm ((coordAut a (extractSigma g)) v)
      left_inv := fun v => by
        change g.1.symm ((coordAut a (extractSigma g)) ((coordAut a (extractSigma g).symm) (g.1 v))) = v
        have hcc : ∀ w : E, (coordAut a (extractSigma g)) ((coordAut a (extractSigma g).symm) w) = w :=
          fun w => funext fun j => RingEquiv.apply_symm_apply _ _
        rw [hcc, Equiv.symm_apply_apply]
      right_inv := fun v => by
        change (coordAut a (extractSigma g).symm) (g.1 (g.1.symm ((coordAut a (extractSigma g)) v))) = v
        rw [Equiv.apply_symm_apply]
        funext j; exact RingEquiv.symm_apply_apply _ _
      map_add' := fun x y => by
        rw [(hEx g).1]
        funext j; exact map_add (extractSigma g).symm _ _
      map_smul' := fun r x => by
        rw [(hEx g).2]
        funext j
        change (extractSigma g).symm (extractSigma g r * g.1 x j) = r * (extractSigma g).symm (g.1 x j)
        rw [map_mul, RingEquiv.symm_apply_apply] }
  have hLin_perm : ∀ g : GammaL K E,
      g.1 = coordAut a (extractSigma g) * linearToPerm K E (extractLin g) := fun g => by
    ext v j
    change g.1 v j = extractSigma g ((extractSigma g).symm (g.1 v j))
    exact (RingEquiv.apply_symm_apply _ _).symm
  let toPair : GammaL K E → Kˣ × Kˣ := fun g =>
    (LinearEquiv.det (extractLin g),
      Units.mk0 (extractSigma g (primU : K)) (by simp [primU.ne_zero]))
  have hker : ∀ g₁ g₂ : GammaL K E, toPair g₁ = toPair g₂ →
      g₂⁻¹ * g₁ ∈ (SLV K E).subgroupOf (GammaL K E) := by
    intro g₁ g₂ hEq
    have hs_eq : extractSigma g₁ (primU : K) = extractSigma g₂ (primU : K) :=
      congrArg Units.val (Prod.mk.inj hEq).2
    have hσ_eq : extractSigma g₁ = extractSigma g₂ := by
      ext z
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hzu : Units.mk0 z hz0 ∈ Subgroup.zpowers primU := hprim_gen ▸ Subgroup.mem_top _
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hzu
        have hzm : z = (primU : K) ^ m := by
          have := congrArg Units.val hm; simpa using this.symm
        rw [hzm, map_zpow₀, map_zpow₀]
        congr 1
    have hdet_eq : LinearEquiv.det (extractLin g₁) = LinearEquiv.det (extractLin g₂) :=
      (Prod.mk.inj hEq).1
    have h21_eq : (g₂⁻¹ * g₁).1 = linearToPerm K E ((extractLin g₂)⁻¹ * extractLin g₁) := by
      change g₂.1⁻¹ * g₁.1 = _
      rw [hLin_perm g₁, hLin_perm g₂, hσ_eq]
      simp [map_mul, map_inv, mul_assoc]
    refine ⟨(extractLin g₂)⁻¹ * extractLin g₁, ?_, h21_eq.symm⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hdet_eq, inv_mul_cancel]
  let φ : GammaL K E ⧸ (SLV K E).subgroupOf (GammaL K E) → Kˣ × Kˣ :=
    fun q => toPair q.out
  have hinj : Function.Injective φ := fun q₁ q₂ hq => by
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
    have hinv := Subgroup.inv_mem _ (hker q₁.out q₂.out hq)
    rwa [mul_inv_rev, inv_inv] at hinv
  have hnc := Nat.card_le_card_of_injective φ hinj
  rw [Subgroup.index_eq_card]
  refine hnc.trans_eq ?_
  rw [Nat.card_prod, Nat.card_eq_fintype_card, sq]

set_option maxHeartbeats 1200000 in
/-- Soundness and completeness of `famLSepP` on family `(L)` inputs (`ASL_a(q) ≤ G ≤ AΓL_a(q)`). -/
theorem famLSepP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {out3 : List (List (Finset (Fin f.natDegree)))}
    (hout : OrbitOK (GalLab f ℓ) out3)
    {p e k : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hk : 1 ≤ k)
    (hK : 3 ≤ Nat.card (GaloisField p e)) (hk_eq : Geometry.affK out3 = k)
    (hpos : 0 < f.natDegree)
    (ι : Fin f.natDegree ≃ (Fin (k + 2) → GaloisField p e))
    (hS : ASL (GaloisField p e) (Fin (k + 2) → GaloisField p e) ≤ tr ι (GalLab f ℓ))
    (hA : tr ι (GalLab f ℓ) ≤ AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) :
    ∃ gens, (famLSepP f a out3).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  classical
  have : NeZero f.natDegree := ⟨Nat.ne_of_gt hpos⟩
  have : Fintype (GaloisField p e) := Fintype.ofFinite _
  let n := f.natDegree
  let Lb : Fin n → Fin n → Fin n → Bool := Geometry.lineB out3
  let bs : ℕ → Fin n := Geometry.gseq Lb
  have h3 := exists_three_of_card hK
  have hι : IsLineIso (LR Lb) (AffOnLine (K := GaloisField p e)) ι := by
    rw [LR_lineB hout]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_L slTransIndepPairs (by omega) ι hS hA hxy hxz hyz
  obtain ⟨σ₀, ιp, D, ρ, α, hα, hco, hα0, _⟩ :=
    exists_adata Lb bs (K := GaloisField p e) (k := k) (ι := ι) h3 hι
      (gseq_aff_indep Lb h3 hι (k + 2) le_rfl)
  let κ : Fin n ≃ (Fin (k + 2) → GaloisField p e) := (ι.trans α).trans (vmap ρ (k + 2))
  have hκ : ∀ x, κ x = sva σ₀ (acoord (k := k) Lb bs x) := fun x => (hco x).symm
  have hι_κ : IsLineIso (LR Lb) (AffOnLine (K := GaloisField p e)) κ := by
    rw [LR_lineB hout]
    exact isLineIso_aff κ fun x y z hxy hxz hyz => by
      have ht := tr_kappa ι ρ α hα
      have hSκ : ASL (GaloisField p e) (Fin (k + 2) → GaloisField p e) ≤ tr κ (GalLab f ℓ) := by
        rw [le_tr_iff] at hS ⊢
        rw [ht.1]
        exact hS
      have hAκ : tr κ (GalLab f ℓ) ≤ AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e) := by
        rw [tr_le_iff] at hA ⊢
        rw [ht.2]
        exact hA
      exact cstar_iff_L slTransIndepPairs (by omega) κ hSκ hAκ hxy hxz hyz
  have ho : κ (affO bs) = 0 := by
    change vmap ρ (k + 2) (α (ι (affO bs))) = 0
    rw [hα0]
    ext j; simp [vmap]
  have hbs0 : affO bs = (⟨0, hpos⟩ : Fin n) := gseq_zero_eq_dflt Lb
  let S := tr ι.symm (ASL (GaloisField p e) (Fin (k + 2) → GaloisField p e))
  let A := tr ι.symm (AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e))
  let S₀ := tr κ.symm (SLV (GaloisField p e) (Fin (k + 2) → GaloisField p e))
  let A₀ := tr κ.symm (GammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e))
  let sGens := Geometry.gensSA Lb bs (k := k)
  let aGens := Geometry.gensAA Lb bs (k := k)
  let s0Gens := Geometry.transA Lb bs (k := k)
  let a0Gens := Geometry.transA Lb bs (k := k) ++ Geometry.diagA Lb bs (k := k) ++
    Geometry.frobA Lb bs (k := k)
  have hsGens : genGroup sGens = S := by
    have h1 := genGroup_gensSA D κ hκ
    rw [(tr_kappa ι ρ α hα).1] at h1
    exact h1
  have haGens : genGroup aGens = A := by
    have h2 := genGroup_gensAA D κ hκ p
    rw [(tr_kappa ι ρ α hα).2] at h2
    exact h2
  have hSG' : S ≤ GalLab f ℓ := tr_le_iff.2 (by rw [Equiv.symm_symm]; exact hS)
  have hGA' : GalLab f ℓ ≤ A := le_tr_iff.2 (by rw [Equiv.symm_symm]; exact hA)
  have hS_trans : ∀ y : Fin n, ∃ s ∈ S, s ⟨0, hpos⟩ = y := fun y => by
    have hSκ : S = tr κ.symm (ASL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) :=
      (tr_kappa ι ρ α hα).1.symm
    rw [hSκ]
    refine ⟨(permCongrHom κ.symm) (Equiv.addRight (κ y)),
      ⟨Equiv.addRight (κ y), ⟨1, (SLV _ _).one_mem, κ y, fun v => by simp⟩, rfl⟩, ?_⟩
    apply κ.injective
    simp [permCongrHom, ← hbs0, ho]
  have hs0_eq : genGroup s0Gens = S₀ := by
    have hset : {g | g ∈ s0Gens} =
        (permCongrHom κ.symm).toMonoidHom '' elemTransvections (GaloisField p e) (k + 2) := by
      ext g
      simp only [s0Gens, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hg
        obtain ⟨i, j, hij, a, ha, rfl⟩ := mem_transA.1 hg
        have haB := (mem_baseList _ _).1 ha
        refine ⟨_, ⟨i, j, hij, σ₀ a, rfl⟩, ?_⟩
        rw [permA_elem D κ hκ hij haB]; rfl
      · rintro ⟨π, ⟨i, j, hij, t, rfl⟩, rfl⟩
        obtain ⟨a, haB, hat⟩ := D.surj t
        rw [mem_transA]
        refine ⟨i, j, hij, a, (mem_baseList _ _).2 haB, ?_⟩
        rw [permA_elem D κ hκ hij haB, hat]; rfl
    unfold genGroup S₀
    rw [hset, ← MonoidHom.map_closure, ← SLV_eq_closure_elemTransvections (by omega)]
    rfl
  have ha0_eq : genGroup a0Gens = A₀ := by
    have hset : {g | g ∈ a0Gens} =
        (permCongrHom κ.symm).toMonoidHom ''
          gensGammaL (K := GaloisField p e) (0 : Fin (k + 2)) p := by
      ext g
      simp only [a0Gens, List.mem_append, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ((hg | hg) | hg)
        · obtain ⟨i, j, hij, a, ha, rfl⟩ := mem_transA.1 hg
          have haB := (mem_baseList _ _).1 ha
          refine ⟨_, Or.inl (Or.inl ⟨i, j, hij, σ₀ a, rfl⟩), ?_⟩
          rw [permA_elem D κ hκ hij haB]; rfl
        · obtain ⟨a, ha, ha0, rfl⟩ := mem_diagA.1 hg
          have haB := (mem_baseList _ _).1 ha
          have hσ0 : σ₀ a ≠ 0 := fun h => ha0 (D.inj _ _ haB D.zeroB (h.trans D.zero.symm))
          refine ⟨_, Or.inl (Or.inr ⟨Units.mk0 (σ₀ a) hσ0, rfl⟩), ?_⟩
          rw [permA_diag D κ hκ _ haB hσ0]; rfl
        · simp only [frobA, List.mem_singleton] at hg
          subst hg
          refine ⟨_, Or.inr rfl, ?_⟩
          rw [permA_frob D κ hκ p]; rfl
      · rintro ⟨π, hgS, rfl⟩
        rcases hgS with (⟨i, j, hij, t, rfl⟩ | ⟨c, rfl⟩) | rfl
        · obtain ⟨a, haB, hat⟩ := D.surj t
          refine Or.inl (Or.inl (mem_transA.2 ⟨i, j, hij, a, (mem_baseList _ _).2 haB, ?_⟩))
          rw [permA_elem D κ hκ hij haB, hat]; rfl
        · obtain ⟨a, haB, hac⟩ := D.surj (c : GaloisField p e)
          have hσ0 : σ₀ a ≠ 0 := by rw [hac]; exact c.ne_zero
          have haz : a ≠ zeroP (affFrame Lb bs k) := fun h => hσ0 (by rw [h]; exact D.zero)
          refine Or.inl (Or.inr (mem_diagA.2 ⟨a, (mem_baseList _ _).2 haB, haz, ?_⟩))
          rw [permA_diag D κ hκ _ haB hσ0]
          have : Units.mk0 (σ₀ a) hσ0 = c := Units.ext hac
          simp only [this]; rfl
        · refine Or.inr ?_
          simp only [frobA, List.mem_singleton]
          rw [permA_frob D κ hκ p]; rfl
    unfold genGroup A₀
    rw [hset, ← MonoidHom.map_closure, ← GammaL_eq_closure (by omega) (0 : Fin (k + 2)) p]
    rfl
  have hSLV_le_GammaL : SLV (GaloisField p e) (Fin (k + 2) → GaloisField p e) ≤
      GammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e) :=
    (SLV_le_GLV _ _).trans (GLV_le_GammaL _ _)
  have hS0_le : S₀ ≤ S := by
    have hSκ : S = tr κ.symm (ASL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) :=
      (tr_kappa ι ρ α hα).1.symm
    rw [hSκ]
    exact tr_mono fun g hg => ⟨g, hg, 0, fun x => (add_zero _).symm⟩
  have hS0_stab : ∀ s ∈ S₀, s ⟨0, hpos⟩ = ⟨0, hpos⟩ := fun s hs => by
    obtain ⟨h, ⟨L, _, rfl⟩, rfl⟩ := hs
    apply κ.injective
    rw [← hbs0]
    change κ (κ.symm (L (κ (affO bs)))) = κ (affO bs)
    rw [Equiv.apply_symm_apply, ho, map_zero]
  have hA0_mem : ∀ g ∈ A, g ⟨0, hpos⟩ = ⟨0, hpos⟩ → g ∈ A₀ := fun g hgA hfix => by
    have hAκ : A = tr κ.symm (AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) :=
      (tr_kappa ι ρ α hα).2.symm
    rw [hAκ] at hgA
    obtain ⟨h, ⟨L, hL, b, hb⟩, rfl⟩ := hgA
    have hb0 : b = 0 := by
      have hk0 := congrArg κ hfix
      rw [← hbs0] at hk0
      change κ (κ.symm (h (κ (affO bs)))) = κ (affO bs) at hk0
      rw [Equiv.apply_symm_apply, ho, hb, GammaL_map_zero _ _ hL, zero_add] at hk0
      exact hk0
    subst hb0
    have hhL : h = L := Equiv.ext fun x => by rw [hb, add_zero]
    rw [hhL]
    exact ⟨L, hL, rfl⟩
  have hA0_le : A₀ ≤ A := by
    have hAκ : A = tr κ.symm (AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) :=
      (tr_kappa ι ρ α hα).2.symm
    rw [hAκ]
    exact tr_mono fun g hg => ⟨g, hg, 0, fun x => (add_zero _).symm⟩
  have hA0_stab : ∀ g ∈ A₀, g ⟨0, hpos⟩ = ⟨0, hpos⟩ := fun g hgA => by
    obtain ⟨h, hh, rfl⟩ := hgA
    apply κ.injective
    rw [← hbs0]
    change κ (κ.symm (h (κ (affO bs)))) = κ (affO bs)
    rw [Equiv.apply_symm_apply, ho, GammaL_map_zero _ _ hh]
  have hS0Norm : ∀ x ∈ A₀, ∀ s ∈ S₀, x * s * x⁻¹ ∈ S₀ := fun x hx s hs => by
    obtain ⟨ha', hha', rfl⟩ := hx
    obtain ⟨hs', hhs', rfl⟩ := hs
    refine ⟨ha' * hs' * ha'⁻¹, ?_, by simp [map_mul, map_inv]⟩
    have hN := SLV_normal_GammaL (K := GaloisField p e) (d := k + 2) (by omega)
    have hmem : (⟨ha', hha'⟩ : GammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) *
        ⟨hs', hSLV_le_GammaL hhs'⟩ *
        (⟨ha', hha'⟩ : GammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e))⁻¹ ∈
        (SLV (GaloisField p e) (Fin (k + 2) → GaloisField p e)).subgroupOf
          (GammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) :=
      hN.conj_mem _ hhs' ⟨ha', hha'⟩
    exact hmem
  obtain ⟨hprim_ne, hprimB, hprim_gen⟩ := primFeN_spec D
  let prim := primFeN Lb bs k
  let primU := Units.mk0 (σ₀ prim) hprim_ne
  let qm1 := (famYNz Lb bs k).length
  have hqm1_eq : qm1 = Fintype.card (GaloisField p e)ˣ := famYNz_length_eq D
  have hK_card : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p e (by omega)
  have hK3_fin : 3 ≤ Fintype.card (GaloisField p e) := by
    rw [← Nat.card_eq_fintype_card]; exact hK
  have hqm2 : 2 ≤ qm1 := by rw [hqm1_eq, Fintype.card_units]; omega
  have hidx_le : (S₀.subgroupOf A₀).index ≤ n := by
    have hcardK : n = Fintype.card (GaloisField p e) ^ (k + 2) := by
      have := Nat.card_congr κ
      simpa [Nat.card_fun] using this
    have htr_eq : (S₀.subgroupOf A₀).index =
        ((SLV (GaloisField p e) (Fin (k + 2) → GaloisField p e)).subgroupOf
          (GammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e))).index := by
      let K := GaloisField p e
      let E := Fin (k + 2) → K
      let eQ : GammaL K E ≃* A₀ :=
        { toFun := fun g => ⟨(permCongrHom κ.symm) g.1, ⟨g.1, g.2, rfl⟩⟩
          invFun := fun g => ⟨(permCongrHom κ) g.1, by
            obtain ⟨h, hh, hgh⟩ := g.2
            have : (permCongrHom κ) g.1 = h := by rw [← hgh]; ext v; simp
            rwa [this]⟩
          left_inv := fun g => Subtype.ext (by ext v; simp)
          right_inv := fun g => Subtype.ext (by ext v; simp)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
      have hmap : ((SLV K E).subgroupOf (GammaL K E)).map eQ.toMonoidHom = S₀.subgroupOf A₀ := by
        ext x
        simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.1, hy, rfl⟩
        · rintro ⟨h, hh, hx⟩
          exact ⟨⟨h, hSLV_le_GammaL hh⟩, hh, Subtype.ext hx⟩
      rw [← hmap]
      exact Subgroup.index_map_equiv _ eQ
    rw [htr_eq]
    refine (slv_index_gammaL_le hprim_gen).trans ?_
    rw [hcardK, Fintype.card_units]
    have hsq : (Fintype.card (GaloisField p e) - 1) ^ 2 ≤ Fintype.card (GaloisField p e) ^ 3 := by
      calc (Fintype.card (GaloisField p e) - 1) ^ 2
          ≤ Fintype.card (GaloisField p e) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ 1) 2
        _ ≤ Fintype.card (GaloisField p e) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    exact hsq.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨cosets, hcos_run⟩ := cosetsP_complete O (sGens := s0Gens) (aGens := a0Gens) hpos
    (by rw [hs0_eq, ha0_eq]; exact hidx_le)
  have hcos_s := cosetsP_sound O hcos_run
  have hc1_mem : (1 : Perm (Fin n)) ∈ cosets := hcos_s.2.1
  have hc_pos : 0 < cosets.length := List.length_pos_of_mem hc1_mem
  have hcosA0' : ∀ c ∈ cosets, c ∈ A₀ := fun c hc => ha0_eq ▸ hcos_s.2.2.1 c hc
  have hcos' : ∀ x ∈ A₀, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S₀, x * cosets.get j = cosets.get j' * s := by
    intro x hx j
    obtain ⟨j', s, hs, heq⟩ := hcos_s.2.2.2.1 x (ha0_eq.symm ▸ hx) j
    exact ⟨j', s, hs0_eq ▸ hs, heq⟩
  have hcos_uniq' : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S₀,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂ := fun j₁ j₂ s hs =>
    hcos_s.2.2.2.2 j₁ j₂ s (hs0_eq.symm ▸ hs)
  let fam := famLFam Lb bs k
  let pairs := allDistinctPairs fam
  have hfam_len : fam.length ≤ 2 * n := famLFam_length_le Lb bs k
  have hfam_nd : ∀ T ∈ fam, T.Nodup := fun T hT => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hT
    exact famLSet_nodup Lb bs k c
  have hfam_nd_list : fam.Nodup := by
    unfold fam famLFam
    refine (famYNz_nodup Lb bs k).map_on fun c₁ hc₁ c₂ hc₂ h => ?_
    exact famLSet_inj_on_params D κ hκ hι_κ
      ((famYNz_mem_iff D c₁).1 hc₁).1 ((famYNz_mem_iff D c₂).1 hc₂).1
      (congrArg List.toFinset h)
  have hfam_le : ∀ T ∈ fam, T.length ≤ maxPairLen pairs := by
    intro T hT
    have h2 : 2 ≤ fam.length := by simpa [fam, famLFam] using hqm2
    have hex : ∃ T' ∈ fam, T' ≠ T := by
      cases hfl : fam with
      | nil => simp [hfl] at h2
      | cons a rest =>
        cases rest with
        | nil => simp [hfl] at h2
        | cons b rest' =>
          have hab : a ≠ b := by
            rw [hfl, List.nodup_cons] at hfam_nd_list
            exact fun h => hfam_nd_list.1 (h ▸ List.mem_cons_self)
          by_cases hTa : T = a
          · exact ⟨b, by simp, fun h => hab (hTa.symm.trans h.symm)⟩
          · exact ⟨a, by simp, Ne.symm hTa⟩
    obtain ⟨T', hT', hne⟩ := hex
    rcases allDistinctPairs_complete hT hT' (Ne.symm hne) with hp | hp
    · exact (maxPairLen_spec pairs (T, T') hp).1
    · exact (maxPairLen_spec pairs (T', T) hp).2
  have hpairs_mem : ∀ pr ∈ pairs, pr.1 ∈ fam ∧ pr.2 ∈ fam := fun pr hpr =>
    mem_allDistinctPairs_mem hpr
  have hpairs_ne : ∀ pr ∈ pairs, pr.1.toFinset ≠ pr.2.toFinset := fun pr hpr heq => by
    have hp_ne : pr.1 ≠ pr.2 := allDistinctPairs_ne hfam_nd_list hpr
    obtain ⟨c₁, hc₁m, hc1eq⟩ := List.mem_map.1 (mem_allDistinctPairs_mem hpr).1
    obtain ⟨c₂, hc₂m, hc2eq⟩ := List.mem_map.1 (mem_allDistinctPairs_mem hpr).2
    rw [← hc1eq, ← hc2eq] at heq
    have hceq := famLSet_inj_on_params D κ hκ hι_κ
      ((famYNz_mem_iff D c₁).1 hc₁m).1 ((famYNz_mem_iff D c₂).1 hc₂m).1 heq
    exact hp_ne (by rw [← hc1eq, ← hc2eq, hceq])
  have hgal_stable : ∀ π ∈ GalLab f ℓ, TupleFamilyStable fam π := fun π hπ T hT => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT
    have hπA : π ∈ tr κ.symm (AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) := by
      have hAκ : A = tr κ.symm (AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) :=
        (tr_kappa ι ρ α hα).2.symm
      rw [← hAκ]; exact hGA' hπ
    obtain ⟨_, _, _, _, _, _, hmap⟩ := famLSet_agammaL_map D κ hκ hι_κ hπA
    obtain ⟨c', hc'm, _, _, hmem⟩ := hmap ((famYNz_mem_iff D c).1 hc).1 hc
    exact ⟨famLSet Lb bs k c', List.mem_map.2 ⟨c', hc'm, rfl⟩, hmem⟩
  obtain ⟨ws, hws_run, hws_len, hws_W, hws_sep⟩ :=
    multilinearSepFamilyP_complete hO hg 4 (2 * n) fam pairs hfam_len hfam_nd hfam_le
      hpairs_mem hpairs_ne hgal_stable
  let J_L := comboMultilinearSLP n 4 ws (famLSet Lb bs k prim)
  let reps := lineReps Lb (affO bs)
  let D_box := cosets.length ^ 2 * n ^ 2
  have hJ_sep : ∀ j₁ j₂ : Fin cosets.length, j₁ ≠ j₂ →
      ∀ (h₁ h₂ : Perm (Fin (k + 2) → GaloisField p e)),
        cosets.get j₁ = (permCongrHom κ.symm) h₁ →
        cosets.get j₂ = (permCongrHom κ.symm) h₂ →
        (∃ σ₁ σ₂ : GaloisField p e ≃+* GaloisField p e,
          (∀ r x, h₁ (r • x) = σ₁ r • h₁ x) ∧ (∀ r x, h₂ (r • x) = σ₂ r • h₂ x) ∧ σ₁ ≠ σ₂) →
        J_L.eval (fun i => (ℓ (cosets.get j₁ i) : ℂ)) ≠
          J_L.eval (fun i => (ℓ (cosets.get j₂ i) : ℂ)) := by
    intro j₁ j₂ _ h₁ h₂ h1eq h2eq ⟨σ₁, σ₂, hs1, hs2, hσne⟩
    have hg1 : cosets.get j₁ ∈ A₀ := hcosA0' _ (List.get_mem cosets j₁)
    have hg2 : cosets.get j₂ ∈ A₀ := hcosA0' _ (List.get_mem cosets j₂)
    have hg1_ag : cosets.get j₁ ∈ tr κ.symm (AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) :=
      (tr_kappa ι ρ α hα).2 ▸ hA0_le hg1
    have hg2_ag : cosets.get j₂ ∈ tr κ.symm (AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) :=
      (tr_kappa ι ρ α hα).2 ▸ hA0_le hg2
    obtain ⟨σ₁', L₁', b₁', hadd1', hsm1', hκ1, hmap1⟩ := famLSet_agammaL_map D κ hκ hι_κ hg1_ag
    obtain ⟨σ₂', L₂', b₂', hadd2', hsm2', hκ2, hmap2⟩ := famLSet_agammaL_map D κ hκ hι_κ hg2_ag
    have hprim_mem : prim ∈ famYNz Lb bs k := (famYNz_mem_iff D prim).2 ⟨hprimB, hprim_ne⟩
    obtain ⟨c₁', hc1'm, hc1'B, hc1'σ, hm1⟩ := hmap1 hprimB hprim_mem
    obtain ⟨c₂', hc2'm, hc2'B, hc2'σ, hm2⟩ := hmap2 hprimB hprim_mem
    have hsig_eq : ∀ (g : Perm (Fin n)), g ∈ A₀ →
        ∀ (σg : GaloisField p e ≃+* GaloisField p e) (Lg : Perm (Fin (k + 2) → GaloisField p e))
          (bg : Fin (k + 2) → GaloisField p e),
          (∀ x y, Lg (x + y) = Lg x + Lg y) →
          (∀ r x, Lg (r • x) = σg r • Lg x) →
          (∀ x, κ (g x) = Lg (κ x) + bg) →
          ∀ (h : Perm (Fin (k + 2) → GaloisField p e)),
            g = (permCongrHom κ.symm) h →
            ∀ (σh : GaloisField p e ≃+* GaloisField p e),
              (∀ r x, h (r • x) = σh r • h x) → σg = σh := by
      intro g hgA0 σg Lg bg hadd hsm hκg h heq σh hh
      have h0Lg : Lg 0 = 0 := by
        have := hadd 0 0; rw [add_zero] at this; exact left_eq_add.1 this
      have h0g : κ (g (κ.symm 0)) = 0 := by
        have := hA0_stab g hgA0
        rw [← hbs0] at this
        have hk0 := congrArg κ this
        rw [ho] at hk0
        conv_lhs => rw [← ho, Equiv.symm_apply_apply]
        exact hk0
      have hb0 : bg = 0 := by
        have := hκg (κ.symm 0)
        rw [Equiv.apply_symm_apply, h0Lg, zero_add, h0g] at this
        exact this.symm
      have he0 : h (Pi.single ⟨0, by omega⟩ 1) ≠ 0 := by
        intro h0
        have h00 : h 0 = 0 := by
          have := hh 0 (Pi.single ⟨0, by omega⟩ 1)
          simpa using this
        have hinj := h.injective (h0.trans h00.symm)
        have := congrFun hinj ⟨0, by omega⟩
        simp at this
      ext r
      have h1 : κ (g (κ.symm (r • Pi.single ⟨0, by omega⟩ 1))) = h (r • Pi.single ⟨0, by omega⟩ 1) := by
        rw [heq]; simp [permCongrHom]
      have h2 : κ (g (κ.symm (Pi.single ⟨0, by omega⟩ 1))) = h (Pi.single ⟨0, by omega⟩ 1) := by
        rw [heq]; simp [permCongrHom]
      rw [hκg, Equiv.apply_symm_apply, hb0, add_zero, hsm, hh] at h1
      rw [hκg, Equiv.apply_symm_apply, hb0, add_zero] at h2
      rw [h2] at h1
      have hsub0 : (σg r - σh r) • h (Pi.single ⟨0, by omega⟩ 1) = 0 := by
        rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 hsub0).resolve_right he0)
    have hσ1_eq := hsig_eq _ hg1 σ₁' L₁' b₁' hadd1' hsm1' hκ1 h₁ h1eq σ₁ hs1
    have hσ2_eq := hsig_eq _ hg2 σ₂' L₂' b₂' hadd2' hsm2' hκ2 h₂ h2eq σ₂ hs2
    have hc12 : c₁' ≠ c₂' := fun heqc => hσne (by
      ext z
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hzu : Units.mk0 z hz0 ∈ Subgroup.zpowers primU := hprim_gen ▸ Subgroup.mem_top _
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hzu
        have hzm : z = (primU : GaloisField p e) ^ m := by
          have := congrArg Units.val hm; simpa using this.symm
        rw [hzm, map_zpow₀, map_zpow₀]
        congr 1
        rw [← hσ1_eq, ← hσ2_eq]
        change σ₁' (σ₀ (primFeN Lb bs k)) = σ₂' (σ₀ (primFeN Lb bs k))
        rw [← hc1'σ, ← hc2'σ, heqc])
    have hp12 : famLSet Lb bs k c₁' ≠ famLSet Lb bs k c₂' := fun heqS =>
      hc12 (famLSet_inj_on_params D κ hκ hι_κ hc1'B hc2'B (congrArg List.toFinset heqS))
    have hv1 := slpVal_relabel_comboMultilinear_map (ℓ := ℓ) ws
      (famLSet_nodup Lb bs k prim) (famLSet_nodup Lb bs k c₁') (cosets.get j₁) hm1
    have hv2 := slpVal_relabel_comboMultilinear_map (ℓ := ℓ) ws
      (famLSet_nodup Lb bs k prim) (famLSet_nodup Lb bs k c₂') (cosets.get j₂) hm2
    simp only [slpVal, SLP.eval_relabel] at hv1 hv2
    intro hJeq
    have hce : slpVal ℓ (comboMultilinearSLP n 4 ws (famLSet Lb bs k c₁')) =
        slpVal ℓ (comboMultilinearSLP n 4 ws (famLSet Lb bs k c₂')) := by
      unfold slpVal
      rw [← hv1, ← hv2]
      exact hJeq
    have hm1' : famLSet Lb bs k c₁' ∈ fam := List.mem_map.2 ⟨c₁', hc1'm, rfl⟩
    have hm2' : famLSet Lb bs k c₂' ∈ fam := List.mem_map.2 ⟨c₂', hc2'm, rfl⟩
    rcases allDistinctPairs_complete hm1' hm2' hp12 with hp | hp
    · exact hws_sep _ hp hce
    · exact hws_sep _ hp hce.symm
  obtain ⟨u, w, t, t₀, Λ, huB, hwB, htB, ht0B, hLamB, hbox_inj⟩ :=
    famL_box5_exists D κ hκ hι_κ ho p e hK_card he (by omega) hK3_fin hprimB hprim_ne hprim_gen
      qm1 hqm1_eq (fun i => (ℓ i : ℂ)) (fun i j h => ℓ.injective (Subtype.ext h))
      J_L cosets hcosA0' hcos_uniq' hJ_sep
  have hJ_sl_inv : ∀ s ∈ S₀, ∀ x : Fin n → ℂ, (J_L.relabel s).eval x = J_L.eval x := by
    intro s hs x
    obtain ⟨h, ⟨L, hLdet, rfl⟩, rfl⟩ := hs
    have hsmap : ∀ u : Fin 4 → Fin n,
        u ∈ famLSet Lb bs k prim ↔ (fun r => (permCongrHom κ.symm (linearToPerm _ _ L)) (u r)) ∈
          famLSet Lb bs k prim := fun u => by
      have hκπ : ∀ z : Fin n, κ ((permCongrHom κ.symm (linearToPerm _ _ L)) z) = L (κ z) := fun z => by
        simp [permCongrHom, linearToPerm]; rfl
      rw [mem_famLSet_iff D κ hκ hprimB, mem_famLSet_iff D κ hκ hprimB]
      have hL_aff : ∀ a b d : Fin n, a ≠ b →
          Lb ((permCongrHom κ.symm (linearToPerm _ _ L)) a)
            ((permCongrHom κ.symm (linearToPerm _ _ L)) b)
            ((permCongrHom κ.symm (linearToPerm _ _ L)) d) = Lb a b d := fun a b d hab => by
        apply Bool.eq_iff_iff.2
        show LR Lb _ _ _ ↔ LR Lb a b d
        have hgab := (permCongrHom κ.symm (linearToPerm _ _ L)).injective.ne hab
        rw [hι_κ _ _ _ hgab, hι_κ a b d hab, hκπ, hκπ, hκπ]
        have hh_ag : linearToPerm (GaloisField p e) (Fin (k + 2) → GaloisField p e) L ∈
            AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e) :=
          ⟨linearToPerm _ _ L, hSLV_le_GammaL ⟨L, hLdet, rfl⟩, 0, fun v => (add_zero _).symm⟩
        constructor
        · intro ha'
          have hLinv : ∀ v, (linearToPerm (GaloisField p e) (Fin (k + 2) → GaloisField p e) L)⁻¹ (L v) = v :=
            fun v => L.symm_apply_apply v
          have := affOnLine_of_mem_AGammaL ((AGammaL _ _).inv_mem hh_ag) ha'
          simpa [hLinv] using this
        · exact affOnLine_of_mem_AGammaL hh_ag
      rw [(permCongrHom κ.symm (linearToPerm _ _ L)).injective.ne_iff]
      simp only [hκπ, ← map_sub, ← map_smul, ← map_add]
      constructor
      · rintro ⟨⟨hne, hnb⟩, heq⟩
        exact ⟨⟨hne, by rw [hL_aff _ _ _ hne]; exact hnb⟩, congrArg L heq⟩
      · rintro ⟨⟨hne, hnb⟩, heq⟩
        exact ⟨⟨hne, by rw [← hL_aff _ _ _ hne]; exact hnb⟩, L.injective heq⟩
    exact eval_comboMultilinearSLP_relabel ws (famLSet_nodup Lb bs k prim) _ hsmap x
  have htheta_inv : ∀ q : ℤ × ℤ × ℤ × ℤ × ℤ, ∀ s ∈ S₀, ∀ x : Fin n → ℂ,
      ((famLThetaAt Lb bs k prim qm1 reps J_L q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).relabel s).eval x =
        (famLThetaAt Lb bs k prim qm1 reps J_L q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).eval x := by
    intro q s hs x
    rw [SLP.eval_relabel, eval_famLThetaAt, eval_famLThetaAt]
    have h1 := famLFZ_sl_inv D κ hκ hι_κ ho p e hK_card he (by omega) hprimB hprim_ne hprim_gen qm1
      hqm1_eq hqm2 hs q.1 q.2.1 q.2.2.1 q.2.2.2.1 x
    have h2 := hJ_sl_inv s hs x
    rw [SLP.eval_relabel] at h1 h2
    rw [h1, h2]
  have hq_mem : ((u : ℤ), (w : ℤ), (t : ℤ), (t₀ : ℤ), (Λ : ℤ)) ∈ box5Quints D_box :=
    mem_box5Quints.2
      ⟨⟨by positivity, by dsimp only [D_box]; exact_mod_cast huB⟩,
       ⟨by positivity, by dsimp only [D_box]; exact_mod_cast hwB⟩,
       ⟨by positivity, by dsimp only [D_box]; exact_mod_cast htB⟩,
       ⟨by positivity, by dsimp only [D_box]; exact_mod_cast ht0B⟩,
       ⟨by positivity, by dsimp only [D_box]; exact_mod_cast hLamB⟩⟩
  have hq_inj : Function.Injective (fun j : Fin cosets.length =>
      slpVal ℓ ((famLThetaAt Lb bs k prim qm1 reps J_L u w t t₀ Λ).relabel (cosets.get j))) :=
    hbox_inj
  obtain ⟨theta, htheta_run⟩ := scan5Aux_complete hO hg hpos S A S₀ A₀ aGens cosets haGens
    hSG' hGA' hS_trans hA0_mem hc_pos hcos' hcos_uniq'
    (famLThetaAt Lb bs k prim qm1 reps J_L) htheta_inv (box5Quints D_box)
    ⟨_, hq_mem, hq_inj⟩
  obtain ⟨qth, _, hth_eq, hth_inj⟩ := scan5Aux_sound hO hg hpos S A S₀ A₀ aGens cosets haGens
    hSG' hGA' hS_trans hA0_mem hc_pos hcos' hcos_uniq'
    (famLThetaAt Lb bs k prim qm1 reps J_L) htheta_inv (box5Quints D_box)
    theta htheta_run
  have hth_inv : ∀ s ∈ S₀, ∀ x : Fin n → ℂ, (theta.relabel s).eval x = theta.eval x := by
    rw [hth_eq]
    exact htheta_inv qth
  obtain ⟨gens, hsolve_run, hgen_eq, _⟩ := solveViaAlpha0P_spec hO hg hpos S A S₀ A₀ sGens aGens
    hsGens haGens hSG' hGA' hS_trans hS0_le hS0_stab hA0_mem hA0_le hA0_stab hS0Norm
    cosets (fun j => hcosA0' _ (List.get_mem cosets j)) hc1_mem hcos' hcos_uniq'
    theta hth_inv hth_inj
  refine ⟨gens, ?_, hgen_eq⟩
  unfold famLSepP
  simp only [Nat.ne_of_gt hpos, ↓reduceDIte, hk_eq]
  rw [Prog.run_bind, Prog.run_bind, hcos_run]
  dsimp only
  rw [Prog.run_bind, hws_run]
  dsimp only
  have hguard : (decide (ws.length ≤ pairs.length) &&
      ws.all (fun q => decide (q.1.natAbs ≤ pairs.length))) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨le_of_eq hws_len, fun q hq => decide_eq_true (hws_W q hq)⟩
  dsimp only [pairs, fam, Lb, bs, n] at hguard
  simp only [hguard, ↓reduceIte, Prog.run_bind]
  have hbox_run : (famLBoxScanP f a aGens cosets (famLThetaAt Lb bs k prim qm1 reps J_L) D_box).run O =
      some theta := by
    simp only [famLBoxScanP, Prog.run_bind]
    exact htheta_run
  dsimp only [aGens, Lb, bs, prim, qm1, reps, J_L, D_box, n] at hbox_run
  rw [hbox_run]
  exact hsolve_run

/-! ### Polynomial cost bound for `famLSepP` -/

private lemma transA_length_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)
    (bs : ℕ → Fin n) (k : ℕ) :
    (Geometry.transA Lb bs (k := k)).length ≤ (k + 2) ^ 2 * (2 * n) := by
  have hbl := baseL_length_le Lb bs k
  unfold Geometry.transA
  rw [List.length_flatMap]
  have hrow : ∀ i : Fin (k + 2),
      ((List.finRange (k + 2)).flatMap fun j =>
        if i = j then [] else
          (Geometry.baseList (Geometry.LHatB Lb (Geometry.affO bs)) (Geometry.affFrame Lb bs k)).map
            fun a => Geometry.permA Lb bs (Geometry.opElemA Lb bs i j a)).length ≤
        (k + 2) * (2 * n) := fun i => by
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (2 * n) fun l hl => ?_).trans (by
      simp [List.length_finRange])
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
    split_ifs
    · simp
    · rw [List.length_map]; exact hbl
  refine (List.sum_le_length_nsmul _ ((k + 2) * (2 * n)) fun l hl => ?_).trans (by
    simp only [List.length_map, List.length_finRange, smul_eq_mul]
    ring_nf; rfl)
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
  exact hrow i

private lemma tlistA_length_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)
    (bs : ℕ → Fin n) (k : ℕ) :
    (Geometry.tlistA Lb bs (k := k)).length ≤ (k + 2) * (2 * n) := by
  have hbl := baseL_length_le Lb bs k
  unfold Geometry.tlistA
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 * n) fun l hl => ?_).trans (by
    simp [List.length_finRange])
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
  rw [List.length_map]
  exact hbl

private lemma diagA_length_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)
    (bs : ℕ → Fin n) (k : ℕ) :
    (Geometry.diagA Lb bs (k := k)).length ≤ 2 * n := by
  have hbl := baseL_length_le Lb bs k
  unfold Geometry.diagA
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans hbl

private lemma bitLen_nat_le' (m : ℕ) : bitLen (m : ℤ) ≤ m + 2 := by
  unfold bitLen
  simp only [Int.natAbs_natCast]
  have h1 : Nat.size m ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
  omega

theorem famLSepP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ))
      (out3 : List (List (Finset (Fin f.natDegree)))),
      (famLSepP f a out3).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  obtain ⟨Kc, hKc⟩ := cosetsP_cost hO
  obtain ⟨Km, hKm⟩ := cost_multilinearSepFamilyP hO hA
  obtain ⟨Kb, hKb⟩ := famLBoxScanP_cost hO hA
  obtain ⟨Ks, hKs⟩ := solveViaAlpha0P_cost hO hA
  let G_LEN : ℕ → ℕ := fun X => (X + 2) ^ 2 * (2 * X) + (X + 2) * (2 * X) + 2 * X + 1
  let PR : ℕ → ℕ := fun X => 4 * X ^ 2
  let MP : ℕ → ℕ := fun X => X ^ 2 * X ^ 2 + 2
  let JL_SZ : ℕ → ℕ := fun X =>
    PR X * (X ^ 4 * (4 * (2 * X + 4) + 5) + PR X + 7) + 2
  let JL_DG : ℕ → ℕ := fun X => 4 * (X + 1) + X ^ 4 + PR X + 4
  let TH_SZ : ℕ → ℕ := fun X =>
    let q := 2 * X
    let SZ1 := X * (X + 3) + X * (8 + X * (2 * MP X) + MP X) + 6
    let SZ2 := X * (q * (SZ1 + 4) + q * (2 * q + 3)) + 12
    let SZFZ := MP X + q * SZ2 + 2 * q + q ^ 2 * (2 + q * (5 + q * (q + (q + 1) * (q + 2)))) +
      8 * (q + 1) ^ 4 + 2 * q + 16
    (SZFZ + JL_SZ X) + 2 * (8 + 2 * (2 * MP X) + MP X) + 6
  let TH_DG : ℕ → ℕ := fun X =>
    let q := 2 * X
    let DG1 := X + X + 4
    let DG2 := X * (DG1 + q + 3) + 3
    let DGFZ := (2 * q ^ 2 + 4) * (DG2 + q + q + 5)
    DGFZ + JL_DG X + 6
  let TH_M : ℕ → ℕ := fun X => TH_SZ X + TH_DG X
  let Bfn : ℕ → ℕ := fun X =>
    K0 * 3 ^ K0 * (X ^ 6 + 1) +
    Kc * (X + G_LEN X + G_LEN X + X + 2) ^ Kc +
    Km * (X + X ^ 4 + PR X + X ^ 4 + 4 + 2 * X + 2) ^ Km +
    Kb * ((X ^ 2 * X ^ 2 + 1) ^ 5 + X + X + G_LEN X + X + TH_M X + 2) ^ Kb +
    Ks * (X + X + G_LEN X + G_LEN X + X + TH_M X + 2) ^ Ks
  have hB : PolyB Bfn := by
    have hX : PolyB (fun X => X) := polyB_id
    have hC : ∀ c : ℕ, PolyB (fun _ => c) := fun c => polyB_const c
    have hX2 : PolyB (fun X => X ^ 2) := polyB_pow hX 2
    have hX4 : PolyB (fun X => X ^ 4) := polyB_pow hX 4
    have hX6 : PolyB (fun X => X ^ 6) := polyB_pow hX 6
    have hGL : PolyB G_LEN := polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_pow (polyB_add hX (hC 2)) 2) (polyB_mul (hC 2) hX))
      (polyB_mul (polyB_add hX (hC 2)) (polyB_mul (hC 2) hX)))
      (polyB_mul (hC 2) hX)) (hC 1)
    have hPR : PolyB PR := polyB_mul (hC 4) hX2
    have hMP : PolyB MP := polyB_add (polyB_mul hX2 hX2) (hC 2)
    have hJLSZ : PolyB JL_SZ := polyB_add (polyB_mul hPR (polyB_add (polyB_add
      (polyB_mul hX4 (polyB_add (polyB_mul (hC 4) (polyB_add (polyB_mul (hC 2) hX) (hC 4))) (hC 5)))
      hPR) (hC 7))) (hC 2)
    have hJLDG : PolyB JL_DG := polyB_add (polyB_add (polyB_add
      (polyB_mul (hC 4) (polyB_add hX (hC 1))) hX4) hPR) (hC 4)
    have hq : PolyB (fun X => 2 * X) := polyB_mul (hC 2) hX
    have hSZ1 : PolyB (fun X => X * (X + 3) + X * (8 + X * (2 * MP X) + MP X) + 6) :=
      polyB_add (polyB_add (polyB_mul hX (polyB_add hX (hC 3)))
        (polyB_mul hX (polyB_add (polyB_add (hC 8) (polyB_mul hX (polyB_mul (hC 2) hMP))) hMP))) (hC 6)
    have hSZ2 : PolyB (fun X => X * (2 * X * (X * (X + 3) + X * (8 + X * (2 * MP X) + MP X) + 6 + 4) +
        2 * X * (2 * (2 * X) + 3)) + 12) :=
      polyB_add (polyB_mul hX (polyB_add
        (polyB_mul hq (polyB_add hSZ1 (hC 4)))
        (polyB_mul hq (polyB_add (polyB_mul (hC 2) hq) (hC 3))))) (hC 12)
    have hSZFZ : PolyB (fun X => MP X + 2 * X * (X * (2 * X * (X * (X + 3) +
          X * (8 + X * (2 * MP X) + MP X) + 6 + 4) + 2 * X * (2 * (2 * X) + 3)) + 12) +
        2 * (2 * X) + (2 * X) ^ 2 * (2 + 2 * X * (5 + 2 * X * (2 * X + (2 * X + 1) * (2 * X + 2)))) +
        8 * (2 * X + 1) ^ 4 + 2 * (2 * X) + 16) :=
      polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add hMP (polyB_mul hq hSZ2))
        (polyB_mul (hC 2) hq))
        (polyB_mul (polyB_pow hq 2) (polyB_add (hC 2) (polyB_mul hq (polyB_add (hC 5)
          (polyB_mul hq (polyB_add hq (polyB_mul (polyB_add hq (hC 1)) (polyB_add hq (hC 2))))))))))
        (polyB_mul (hC 8) (polyB_pow (polyB_add hq (hC 1)) 4))) (polyB_mul (hC 2) hq)) (hC 16)
    have hTHSZ : PolyB TH_SZ := polyB_add (polyB_add (polyB_add hSZFZ hJLSZ)
      (polyB_mul (hC 2) (polyB_add (polyB_add (hC 8) (polyB_mul (hC 2) (polyB_mul (hC 2) hMP))) hMP))) (hC 6)
    have hDG1 : PolyB (fun X => X + X + 4) := polyB_add (polyB_add hX hX) (hC 4)
    have hDG2 : PolyB (fun X => X * ((X + X + 4) + 2 * X + 3) + 3) :=
      polyB_add (polyB_mul hX (polyB_add (polyB_add hDG1 hq) (hC 3))) (hC 3)
    have hDGFZ : PolyB (fun X => (2 * (2 * X) ^ 2 + 4) * ((X * ((X + X + 4) + 2 * X + 3) + 3) + 2 * X + 2 * X + 5)) :=
      polyB_mul (polyB_add (polyB_mul (hC 2) (polyB_pow hq 2)) (hC 4))
        (polyB_add (polyB_add (polyB_add hDG2 hq) hq) (hC 5))
    have hTHDG : PolyB TH_DG := polyB_add (polyB_add hDGFZ hJLDG) (hC 6)
    have hTHM : PolyB TH_M := polyB_add hTHSZ hTHDG
    have h_s0 : PolyB (fun X => K0 * 3 ^ K0 * (X ^ 6 + 1)) := polyB_mul (hC _) (polyB_add hX6 (hC 1))
    have h_c0 : PolyB (fun X => Kc * (X + G_LEN X + G_LEN X + X + 2) ^ Kc) :=
      polyB_mul (hC Kc) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add hX hGL) hGL) hX) (hC 2)) Kc)
    have h_m0 : PolyB (fun X => Km * (X + X ^ 4 + PR X + X ^ 4 + 4 + 2 * X + 2) ^ Km) :=
      polyB_mul (hC Km) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
        (polyB_add hX hX4) hPR) hX4) (hC 4)) hq) (hC 2)) Km)
    have h_b0 : PolyB (fun X => Kb * ((X ^ 2 * X ^ 2 + 1) ^ 5 + X + X + G_LEN X + X + TH_M X + 2) ^ Kb) :=
      polyB_mul (hC Kb) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
        (polyB_pow (polyB_add (polyB_mul hX2 hX2) (hC 1)) 5) hX) hX) hGL) hX) hTHM) (hC 2)) Kb)
    have h_s1 : PolyB (fun X => Ks * (X + X + G_LEN X + G_LEN X + X + TH_M X + 2) ^ Ks) :=
      polyB_mul (hC Ks) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
        hX hX) hGL) hGL) hX) hTHM) (hC 2)) Ks)
    exact polyB_add (polyB_add (polyB_add (polyB_add h_s0 h_c0) h_m0) h_b0) h_s1
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a out3 => le_trans ?_ (hK (inSize f a))⟩
  unfold famLSepP
  split_ifs with hn
  · simp
  · have : NeZero f.natDegree := ⟨hn⟩
    dsimp only
    let n := f.natDegree
    have hn_X : n ≤ inSize f a := Geometry.natDegree_le_inSize f a
    set X := inSize f a
    set Lb := Geometry.lineB out3
    set k := Geometry.affK out3
    have hk_le : k ≤ n := by
      dsimp only [k, Geometry.affK]
      exact (Nat.sub_le _ _).trans (Nat.log_le_self _ _)
    set bs := Geometry.gseq Lb
    set sGens := Geometry.gensSA Lb bs (k := k)
    set aGens := Geometry.gensAA Lb bs (k := k)
    set s0Gens := Geometry.transA Lb bs (k := k)
    set a0Gens := Geometry.transA Lb bs (k := k) ++ Geometry.diagA Lb bs (k := k) ++
      Geometry.frobA Lb bs (k := k)
    set qm1 := (famYNz Lb bs k).length
    set prim := primFeN Lb bs k
    set fam := famLFam Lb bs k
    set pairs := allDistinctPairs fam
    set reps := lineReps Lb (Geometry.affO bs)
    have hs0_len : s0Gens.length ≤ G_LEN X := by
      have h1 : (Geometry.transA Lb bs (k := k)).length ≤ (X + 2) ^ 2 * (2 * X) :=
        (transA_length_le Lb bs k).trans
          (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega))
      dsimp only [s0Gens, G_LEN]; omega
    have ha0_len : a0Gens.length ≤ G_LEN X := by
      have h1 : (Geometry.transA Lb bs (k := k)).length ≤ (X + 2) ^ 2 * (2 * X) :=
        (transA_length_le Lb bs k).trans
          (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega))
      have h2 : (Geometry.diagA Lb bs (k := k)).length ≤ 2 * X :=
        (diagA_length_le Lb bs k).trans (by omega)
      have h3 : (Geometry.frobA Lb bs (k := k)).length = 1 := by simp [Geometry.frobA]
      dsimp only [a0Gens, G_LEN]
      simp only [List.length_append, h3]
      omega
    have hs_len : sGens.length ≤ G_LEN X := by
      have h1 : (Geometry.transA Lb bs (k := k)).length ≤ (X + 2) ^ 2 * (2 * X) :=
        (transA_length_le Lb bs k).trans
          (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega))
      have h2 : (Geometry.tlistA Lb bs (k := k)).length ≤ (X + 2) * (2 * X) :=
        (tlistA_length_le Lb bs k).trans (Nat.mul_le_mul (by omega) (by omega))
      dsimp only [sGens, Geometry.gensSA, G_LEN]
      rw [List.length_append]
      omega
    have ha_len : aGens.length ≤ G_LEN X := by
      have h1 : (Geometry.transA Lb bs (k := k)).length ≤ (X + 2) ^ 2 * (2 * X) :=
        (transA_length_le Lb bs k).trans
          (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega))
      have h4 : (Geometry.tlistA Lb bs (k := k)).length ≤ (X + 2) * (2 * X) :=
        (tlistA_length_le Lb bs k).trans (Nat.mul_le_mul (by omega) (by omega))
      have h2 : (Geometry.diagA Lb bs (k := k)).length ≤ 2 * X :=
        (diagA_length_le Lb bs k).trans (by omega)
      have h3 : (Geometry.frobA Lb bs (k := k)).length = 1 := by simp [Geometry.frobA]
      dsimp only [aGens, Geometry.gensAA, Geometry.gensSA, G_LEN]
      simp only [List.length_append, h3]
      omega
    have hqm1_le : qm1 ≤ 2 * X := (famYNz_length_le Lb bs k).trans (by omega)
    have hrep_le : reps.length ≤ X := (lineReps_length_le Lb (Geometry.affO bs)).trans hn_X
    have hfam_le_len : fam.length ≤ 2 * n := famLFam_length_le Lb bs k
    have hpairs_len : pairs.length ≤ PR X := by
      refine (length_allDistinctPairs_le fam).trans ?_
      have h1 := Nat.mul_le_mul hfam_le_len hfam_le_len
      have h2 : 2 * n * (2 * n) ≤ 4 * X ^ 2 := by nlinarith
      exact h1.trans h2
    have hfam_max : ∀ S ∈ fam, S.length ≤ n ^ 4 := fun S hS => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hS
      exact famLSet_length_le Lb bs k c
    have hm_pairs : maxPairLen pairs ≤ X ^ 4 := by
      have hm1 : ∀ pr ∈ pairs, pr.1.length ≤ n ^ 4 ∧ pr.2.length ≤ n ^ 4 := fun pr hpr =>
        ⟨hfam_max _ (mem_allDistinctPairs_mem hpr).1, hfam_max _ (mem_allDistinctPairs_mem hpr).2⟩
      have hn4 : n ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hn_X 4
      have hgo : ∀ (ps : List (List (Fin 4 → Fin n) × List (Fin 4 → Fin n))) (m0 : ℕ), m0 ≤ n ^ 4 →
          (∀ pr ∈ ps, pr.1.length ≤ n ^ 4 ∧ pr.2.length ≤ n ^ 4) →
          ps.foldl (fun m pr => max m (max pr.1.length pr.2.length)) m0 ≤ n ^ 4 := by
        intro ps
        induction ps with
        | nil => intro m0 hm0 _; exact hm0
        | cons pr rest ih =>
          intro m0 hm0 hps
          simp only [List.foldl_cons]
          have hp := hps pr List.mem_cons_self
          exact ih _ (by omega) fun q hq => hps q (List.mem_cons_of_mem _ hq)
      exact (hgo pairs 0 (Nat.zero_le _) hm1).trans hn4
    have hc_st : (stepsP (n ^ 6 + 1) : GProg Unit).cost O ≤ K0 * 3 ^ K0 * (X ^ 6 + 1) := by
      refine (cost_stepsP hK0 _).trans ?_
      have h6 : n ^ 6 + 1 ≤ X ^ 6 + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left hn_X 6) 1
      calc (n ^ 6 + 1) * (K0 * 3 ^ K0) ≤ (X ^ 6 + 1) * (K0 * 3 ^ K0) := Nat.mul_le_mul_right _ h6
        _ = K0 * 3 ^ K0 * (X ^ 6 + 1) := by ring
    have hc_cos : (cosetsP n s0Gens a0Gens n).cost O ≤ Kc * (X + G_LEN X + G_LEN X + X + 2) ^ Kc :=
      (hKc n s0Gens a0Gens n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    rw [Prog.cost_bind, Prog.cost_bind]
    cases hcos_run : (cosetsP n s0Gens a0Gens n).run O with
    | none =>
      simp only [Prog.cost_pure', add_zero]
      have : K0 * 3 ^ K0 * (X ^ 6 + 1) + Kc * (X + G_LEN X + G_LEN X + X + 2) ^ Kc ≤ Bfn X := by
        dsimp only [Bfn]; omega
      exact (add_le_add hc_st hc_cos).trans this
    | some cosets =>
      have hcos_len : cosets.length ≤ n := (cosetsP_sound O hcos_run).1
      have hc_ml : (multilinearSepFamilyP f a 4 (2 * n) pairs).cost O ≤
          Km * (X + X ^ 4 + PR X + X ^ 4 + 4 + 2 * X + 2) ^ Km := by
        have hn4 : f.natDegree ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hn_X 4
        refine (hKm f a 4 (2 * n) pairs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
        omega
      dsimp only
      rw [Prog.cost_bind]
      cases hws_run : (multilinearSepFamilyP f a 4 (2 * n) pairs).run O with
      | none =>
        simp only [Prog.cost_pure', add_zero]
        have : K0 * 3 ^ K0 * (X ^ 6 + 1) + (Kc * (X + G_LEN X + G_LEN X + X + 2) ^ Kc +
            Km * (X + X ^ 4 + PR X + X ^ 4 + 4 + 2 * X + 2) ^ Km) ≤ Bfn X := by
          dsimp only [Bfn]; omega
        exact (add_le_add hc_st (add_le_add hc_cos hc_ml)).trans this
      | some ws =>
        dsimp only
        by_cases hguard : (decide (ws.length ≤ pairs.length) &&
            ws.all (fun q => decide (q.1.natAbs ≤ pairs.length))) = true
        · simp only [hguard, ↓reduceIte, Prog.cost_bind]
          rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hguard
          have hws_len : ws.length ≤ pairs.length := hguard.1
          have hws_W : ∀ q ∈ ws, q.1.natAbs ≤ pairs.length := fun q hq =>
            of_decide_eq_true (hguard.2 q hq)
          set J_L := comboMultilinearSLP f.natDegree 4 ws (famLSet Lb bs k prim)
          set D := cosets.length ^ 2 * f.natDegree ^ 2
          have hJ_len : (famLSet Lb bs k prim).length ≤ X ^ 4 :=
            (famLSet_length_le Lb bs k prim).trans (Nat.pow_le_pow_left hn_X 4)
          have hJ_sz : J_L.size ≤ JL_SZ X := by
            refine (size_comboMultilinearSLP_le ws (famLSet Lb bs k prim) pairs.length hws_W).trans ?_
            have hwl : ws.length ≤ PR X := hws_len.trans hpairs_len
            refine Nat.add_le_add_right (Nat.mul_le_mul hwl ?_) 2
            refine Nat.add_le_add_right (Nat.add_le_add ?_ hpairs_len) 7
            exact Nat.mul_le_mul hJ_len (by omega)
          have hJ_dg : J_L.deg ≤ JL_DG X := by
            refine (deg_comboMultilinearSLP_le ws (famLSet Lb bs k prim)).trans ?_
            dsimp only [JL_DG]
            have hwl : ws.length ≤ PR X := hws_len.trans hpairs_len
            omega
          have hD_le : D ≤ X ^ 2 * X ^ 2 := by
            dsimp only [D]
            exact Nat.mul_le_mul (Nat.pow_le_pow_left (hcos_len.trans hn_X) 2)
              (Nat.pow_le_pow_left hn_X 2)
          have hM1 : 1 ≤ MP X := by dsimp only [MP]; omega
          have hbuild_meas : ∀ q ∈ box5Quints D,
              slpMeasure (famLThetaAt Lb bs k prim qm1 reps J_L q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤
                TH_M X := fun q hq => by
            have hqb := mem_box5Quints.1 hq
            have hbit : ∀ z ∈ ([q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2] : List ℤ), bitLen z ≤ MP X := by
              intro z hz
              have hz_bd : 0 ≤ z ∧ z ≤ D := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl | rfl | rfl
                · exact hqb.1
                · exact hqb.2.1
                · exact hqb.2.2.1
                · exact hqb.2.2.2.1
                · exact hqb.2.2.2.2
              lift z to ℕ using hz_bd.1 with m
              have hm_le : m ≤ D := by exact_mod_cast hz_bd.2
              exact (bitLen_nat_le' m).trans (by dsimp only [MP]; omega)
            refine (slpMeasure_famLThetaAt_le Lb bs k prim qm1 reps J_L
              q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 hbit hM1).trans ?_
            dsimp only [TH_M, TH_SZ, TH_DG]
            refine Nat.add_le_add ?_ ?_
            · have hsz1 : n * (n + 3) + n * (8 + n * (2 * MP X) + MP X) + 6 ≤
                  X * (X + 3) + X * (8 + X * (2 * MP X) + MP X) + 6 :=
                Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hn_X (by omega))
                  (Nat.mul_le_mul hn_X (by
                    have := Nat.mul_le_mul_right (2 * MP X) hn_X; omega))) 6
              have hsz2 : reps.length * (qm1 * ((n * (n + 3) + n * (8 + n * (2 * MP X) + MP X) + 6) + 4) +
                    qm1 * (2 * qm1 + 3)) + 12 ≤
                  X * (2 * X * (X * (X + 3) + X * (8 + X * (2 * MP X) + MP X) + 6 + 4) +
                    2 * X * (2 * (2 * X) + 3)) + 12 :=
                Nat.add_le_add_right (Nat.mul_le_mul hrep_le (Nat.add_le_add
                  (Nat.mul_le_mul hqm1_le (by omega))
                  (Nat.mul_le_mul hqm1_le (by omega)))) 12
              have hfz1 : qm1 * (reps.length * (qm1 * ((n * (n + 3) + n * (8 + n * (2 * MP X) + MP X) + 6) + 4) +
                    qm1 * (2 * qm1 + 3)) + 12) ≤
                  2 * X * (X * (2 * X * (X * (X + 3) + X * (8 + X * (2 * MP X) + MP X) + 6 + 4) +
                    2 * X * (2 * (2 * X) + 3)) + 12) := Nat.mul_le_mul hqm1_le hsz2
              have hfz2 : qm1 ^ 2 * (2 + qm1 * (5 + qm1 * (qm1 + (qm1 + 1) * (qm1 + 2)))) ≤
                  (2 * X) ^ 2 * (2 + 2 * X * (5 + 2 * X * (2 * X + (2 * X + 1) * (2 * X + 2)))) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hqm1_le 2) (Nat.add_le_add_left
                  (Nat.mul_le_mul hqm1_le (Nat.add_le_add_left (Nat.mul_le_mul hqm1_le
                    (Nat.add_le_add hqm1_le (Nat.mul_le_mul (by omega) (by omega)))) 5)) 2)
              have hfz3 : 8 * (qm1 + 1) ^ 4 ≤ 8 * (2 * X + 1) ^ 4 :=
                Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 4)
              dsimp only [n] at hfz1
              omega
            · have hdg1 : n + n + 4 ≤ X + X + 4 := by omega
              have hdg2 : reps.length * ((n + n + 4) + qm1 + 3) + 3 ≤
                  X * ((X + X + 4) + 2 * X + 3) + 3 :=
                Nat.add_le_add_right (Nat.mul_le_mul hrep_le (by omega)) 3
              have hdgfz : (2 * qm1 ^ 2 + 4) * ((reps.length * ((n + n + 4) + qm1 + 3) + 3) + qm1 + qm1 + 5) ≤
                  (2 * (2 * X) ^ 2 + 4) * ((X * ((X + X + 4) + 2 * X + 3) + 3) + 2 * X + 2 * X + 5) :=
                Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hqm1_le 2)) 4)
                  (by omega)
              have hmax : max ((2 * qm1 ^ 2 + 4) * ((reps.length * ((n + n + 4) + qm1 + 3) + 3) + qm1 + qm1 + 5)) J_L.deg ≤
                  (2 * (2 * X) ^ 2 + 4) * ((X * ((X + X + 4) + 2 * X + 3) + 3) + 2 * X + 2 * X + 5) + JL_DG X :=
                max_le (hdgfz.trans (Nat.le_add_right _ _)) (hJ_dg.trans (Nat.le_add_left _ _))
              dsimp only [n] at hmax
              omega
          have hc_box : (famLBoxScanP f a aGens cosets (famLThetaAt Lb bs k prim qm1 reps J_L) D).cost O ≤
              Kb * ((X ^ 2 * X ^ 2 + 1) ^ 5 + X + X + G_LEN X + X + TH_M X + 2) ^ Kb := by
            refine (hKb f a aGens cosets _ D (TH_M X) hbuild_meas).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
            have hD5 : (D + 1) ^ 5 ≤ (X ^ 2 * X ^ 2 + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
            omega
          cases hbox_run : (famLBoxScanP f a aGens cosets
              (famLThetaAt Lb bs k prim qm1 reps J_L) D).run O with
          | none =>
            simp only [Prog.cost_pure', add_zero]
            have : K0 * 3 ^ K0 * (X ^ 6 + 1) + (Kc * (X + G_LEN X + G_LEN X + X + 2) ^ Kc +
                (Km * (X + X ^ 4 + PR X + X ^ 4 + 4 + 2 * X + 2) ^ Km +
                Kb * ((X ^ 2 * X ^ 2 + 1) ^ 5 + X + X + G_LEN X + X + TH_M X + 2) ^ Kb)) ≤ Bfn X := by
              dsimp only [Bfn]; omega
            exact (add_le_add hc_st (add_le_add hc_cos (add_le_add hc_ml hc_box))).trans this
          | some theta =>
            simp only [famLBoxScanP, Prog.run_bind] at hbox_run
            obtain ⟨qth, hqth, htheq⟩ := scan5Aux_mem hbox_run
            have hth_meas : slpMeasure theta ≤ TH_M X := by
              rw [htheq]; exact hbuild_meas qth hqth
            have hc_sol : (solveViaAlpha0P f a sGens aGens cosets theta).cost O ≤
                Ks * (X + X + G_LEN X + G_LEN X + X + TH_M X + 2) ^ Ks :=
              (hKs f a sGens aGens cosets theta).trans
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
            have : K0 * 3 ^ K0 * (X ^ 6 + 1) + (Kc * (X + G_LEN X + G_LEN X + X + 2) ^ Kc +
                (Km * (X + X ^ 4 + PR X + X ^ 4 + 4 + 2 * X + 2) ^ Km +
                (Kb * ((X ^ 2 * X ^ 2 + 1) ^ 5 + X + X + G_LEN X + X + TH_M X + 2) ^ Kb +
                Ks * (X + X + G_LEN X + G_LEN X + X + TH_M X + 2) ^ Ks))) ≤ Bfn X := by
              dsimp only [Bfn]; omega
            exact (add_le_add hc_st (add_le_add hc_cos (add_le_add hc_ml
              (add_le_add hc_box hc_sol)))).trans this
        · simp only [hguard]
          have : K0 * 3 ^ K0 * (X ^ 6 + 1) + (Kc * (X + G_LEN X + G_LEN X + X + 2) ^ Kc +
              Km * (X + X ^ 4 + PR X + X ^ 4 + 4 + 2 * X + 2) ^ Km) ≤ Bfn X := by
            dsimp only [Bfn]; omega
          exact (add_le_add hc_st (add_le_add hc_cos hc_ml)).trans this

end GaloisGroups.E2E.Primitive.ComplexA4Bridge
