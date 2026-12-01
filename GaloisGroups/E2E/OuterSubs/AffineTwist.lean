import GaloisGroups.E2E.OuterSubs.TableIsoMatch2
import GaloisGroups.E2E.OuterSubs.AffineA
import GaloisGroups.E2E.OuterSubs.CoordCompAff

/-!
# The twist between the two affine table isomorphisms

The residue and complex affine coordinatizations carry their own table maps `σr`, `σc` to the same
field `K`. If `φ` is a table isomorphism between the two base lines, the ratio
`σc ∘ φ ∘ σr⁻¹` is a ring automorphism `φ̄` of `K`. The composed coordinatization then satisfies
`κc (coordCompAff φ x) = vmap φ̄ (κr x)`, and since `vmap φ̄` and the affine change of coordinates
are in `AΓL`, the A-clause follows.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

variable {nr nc k : ℕ} [NeZero nr] [NeZero nc]
  {Lc : Fin nc → Fin nc → Fin nc → Bool} {Lr : Fin nr → Fin nr → Fin nr → Bool}
  {Fc : FrameC nc k} {Fr : FrameC nr k} {K : Type} [Field K] [Fintype K]
  {σc : Fin nc → K} {ιc : Fin nc ≃ ℙ K (Fin (k + 3) → K)}
  {σr : Fin nr → K} {ιr : Fin nr ≃ ℙ K (Fin (k + 3) → K)}

/-- The ratio `σc ∘ φ ∘ σr⁻¹` of the two table isomorphisms. -/
noncomputable def twistFun (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    (φ : Fin nr → Fin nc) (y : K) : K :=
  σc (φ (Dr.surj y).choose)

/-- On the residue base line the twist is `σc ∘ φ`. -/
theorem twistFun_apply_base (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin nr → Fin nc} (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ)
    {y : Fin nr} (hy : y ∈ baseList Lr Fr) :
    twistFun Dc Dr φ (σr y) = σc (φ y) := by
  classical
  have hch := (Dr.surj (σr y)).choose_spec
  have heq : (Dr.surj (σr y)).choose = y :=
    Dr.inj _ _ hch.1 ((mem_baseList Lr Fr).1 hy) hch.2
  simp only [twistFun, heq]

/-- The twist sends zero to zero. -/
theorem twistFun_zero (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin nr → Fin nc} (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) :
    twistFun Dc Dr φ 0 = 0 := by
  classical
  have hch := (Dr.surj 0).choose_spec
  have h0 : (Dr.surj 0).choose = zeroP Fr :=
    Dr.inj _ _ hch.1 Dr.zeroB (by rw [hch.2, Dr.zero])
  have hb0 : (Dr.surj 0).choose ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hch.1
  have htw := twistFun_apply_base Dc Dr hφ hb0
  rw [hch.2] at htw
  rw [h0] at htw
  rw [htw, hφ.1, Dc.zero]

/-- The twist sends one to one. -/
theorem twistFun_one (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin nr → Fin nc} (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) :
    twistFun Dc Dr φ 1 = 1 := by
  classical
  have hch := (Dr.surj 1).choose_spec
  have h1 : (Dr.surj 1).choose = oneP Fr :=
    Dr.inj _ _ hch.1 Dr.oneB (by rw [hch.2, Dr.one])
  have hb1 : (Dr.surj 1).choose ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hch.1
  have htw := twistFun_apply_base Dc Dr hφ hb1
  rw [hch.2] at htw
  rw [h1] at htw
  rw [htw, hφ.2.1, Dc.one]

/-- The twist is additive. -/
theorem twistFun_add (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin nr → Fin nc} (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ)
    (a b : K) : twistFun Dc Dr φ (a + b) = twistFun Dc Dr φ a + twistFun Dc Dr φ b := by
  classical
  set xa := (Dr.surj a).choose with hxa
  set xb := (Dr.surj b).choose with hxb
  set xab := (Dr.surj (a + b)).choose with hxab
  have hsa := (Dr.surj a).choose_spec
  have hsb := (Dr.surj b).choose_spec
  have hsab := (Dr.surj (a + b)).choose_spec
  have hmemA : xa ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hsa.1
  have hmemB : xb ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hsb.1
  have hmemAB : xab ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hsab.1
  have hmem : addP Lr Fr xa xb ∈ baseList Lr Fr :=
    (mem_baseList Lr Fr).2 (Dr.closed _ _ hsa.1 hsb.1).1
  have hsr : σr (addP Lr Fr xa xb) = a + b := by
    rw [Dr.add _ _ hsa.1 hsb.1, hsa.2, hsb.2]
  have heq : addP Lr Fr xa xb = xab :=
    Dr.inj _ _ ((mem_baseList Lr Fr).1 hmem) hsab.1 (by rw [hsr, hsab.2])
  have hmemC : φ xa ∈ baseList Lc Fc := (hφ.2.2 xa hmemA xa hmemA).1.1.1
  have hmemC' : φ xb ∈ baseList Lc Fc := (hφ.2.2 xb hmemB xb hmemB).1.1.1
  have hφadd := (hφ.2.2 xa hmemA xb hmemB).1.2
  have hta : twistFun Dc Dr φ a = σc (φ xa) := by
    rw [← hsa.2]; exact twistFun_apply_base Dc Dr hφ hmemA
  have htb : twistFun Dc Dr φ b = σc (φ xb) := by
    rw [← hsb.2]; exact twistFun_apply_base Dc Dr hφ hmemB
  have htab : twistFun Dc Dr φ (a + b) = σc (φ xab) := by
    rw [← hsab.2]; exact twistFun_apply_base Dc Dr hφ hmemAB
  rw [htab, ← heq, hφadd, Dc.add _ _ ((mem_baseList Lc Fc).1 hmemC)
    ((mem_baseList Lc Fc).1 hmemC'), ← hta, ← htb]

/-- The twist is multiplicative. -/
theorem twistFun_mul (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin nr → Fin nc} (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ)
    (a b : K) : twistFun Dc Dr φ (a * b) = twistFun Dc Dr φ a * twistFun Dc Dr φ b := by
  classical
  set xa := (Dr.surj a).choose with hxa
  set xb := (Dr.surj b).choose with hxb
  set xab := (Dr.surj (a * b)).choose with hxab
  have hsa := (Dr.surj a).choose_spec
  have hsb := (Dr.surj b).choose_spec
  have hsab := (Dr.surj (a * b)).choose_spec
  have hmemA : xa ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hsa.1
  have hmemB : xb ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hsb.1
  have hmemAB : xab ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hsab.1
  have hmem : mulP Lr Fr xa xb ∈ baseList Lr Fr :=
    (mem_baseList Lr Fr).2 (Dr.closed _ _ hsa.1 hsb.1).2
  have hsr : σr (mulP Lr Fr xa xb) = a * b := by
    rw [Dr.mul _ _ hsa.1 hsb.1, hsa.2, hsb.2]
  have heq : mulP Lr Fr xa xb = xab :=
    Dr.inj _ _ ((mem_baseList Lr Fr).1 hmem) hsab.1 (by rw [hsr, hsab.2])
  have hmemC : φ xa ∈ baseList Lc Fc := (hφ.2.2 xa hmemA xa hmemA).1.1.1
  have hmemC' : φ xb ∈ baseList Lc Fc := (hφ.2.2 xb hmemB xb hmemB).1.1.1
  have hφmul := (hφ.2.2 xa hmemA xb hmemB).2
  have hta : twistFun Dc Dr φ a = σc (φ xa) := by
    rw [← hsa.2]; exact twistFun_apply_base Dc Dr hφ hmemA
  have htb : twistFun Dc Dr φ b = σc (φ xb) := by
    rw [← hsb.2]; exact twistFun_apply_base Dc Dr hφ hmemB
  have htab : twistFun Dc Dr φ (a * b) = σc (φ xab) := by
    rw [← hsab.2]; exact twistFun_apply_base Dc Dr hφ hmemAB
  rw [htab, ← heq, hφmul, Dc.mul _ _ ((mem_baseList Lc Fc).1 hmemC)
    ((mem_baseList Lc Fc).1 hmemC'), ← hta, ← htb]

/-- **The twist is injective.** -/
theorem twistFun_injective (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin nr → Fin nc} (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) :
    Function.Injective (twistFun Dc Dr φ) := by
  classical
  intro a b hab
  have hsa := (Dr.surj a).choose_spec
  have hsb := (Dr.surj b).choose_spec
  have hmemA : (Dr.surj a).choose ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hsa.1
  have hmemB : (Dr.surj b).choose ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hsb.1
  have heq : σc (φ (Dr.surj a).choose) = σc (φ (Dr.surj b).choose) := hab
  have hφeq : φ (Dr.surj a).choose = φ (Dr.surj b).choose :=
    Dc.inj _ _
      ((mem_baseList Lc Fc).1 ((hφ.2.2 _ hmemA _ hmemA).1.1.1))
      ((mem_baseList Lc Fc).1 ((hφ.2.2 _ hmemB _ hmemB).1.1.1)) heq
  have hxeq : (Dr.surj a).choose = (Dr.surj b).choose :=
    (hφ.2.2 _ hmemA _ hmemB).1.1.2 hφeq
  rw [← hsa.2, ← hsb.2, hxeq]

/-- **The twist is surjective.** -/
theorem twistFun_surjective (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin nr → Fin nc} (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) :
    Function.Surjective (twistFun Dc Dr φ) := by
  classical
  intro y
  obtain ⟨b, hb, hby⟩ := Dc.surj y
  have hbB : b ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 hb
  obtain ⟨x, hx, hxb⟩ := exists_preimage_of_tableIso2 Dc Dr hφ hbB
  refine ⟨σr x, ?_⟩
  rw [twistFun_apply_base Dc Dr hφ hx, hxb, hby]

/-- **The twist is a ring automorphism of `K`.** -/
noncomputable def twistEquiv (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin nr → Fin nc} (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) : K ≃+* K :=
  RingEquiv.ofBijective
    ({ toFun := twistFun Dc Dr φ
       map_one' := twistFun_one Dc Dr hφ
       map_mul' := twistFun_mul Dc Dr hφ
       map_zero' := twistFun_zero Dc Dr hφ
       map_add' := twistFun_add Dc Dr hφ } : K →+* K)
    ⟨twistFun_injective Dc Dr hφ, twistFun_surjective Dc Dr hφ⟩

/-- **The twisted affine coordinatization is `κc⁻¹ ∘ vmap φ̄ ∘ κr`.** -/
theorem coordCompAff_eq_twist {n k : ℕ} [NeZero n]
    {Lc Lr : Fin n → Fin n → Fin n → Bool} {bsc bsr : ℕ → Fin n}
    {K : Type} [Field K] [Finite K] [Fintype K]
    {σc : Fin (hatN Lc (affO bsc)) → K}
    {ιc : Fin (hatN Lc (affO bsc)) ≃ ℙ K (Fin (k + 3) → K)}
    {σr : Fin (hatN Lr (affO bsr)) → K}
    {ιr : Fin (hatN Lr (affO bsr)) ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData (LHatB Lc (affO bsc)) (affFrame Lc bsc k) σc ιc)
    (Dr : PData (LHatB Lr (affO bsr)) (affFrame Lr bsr k) σr ιr)
    {φ : Fin (hatN Lr (affO bsr)) → Fin (hatN Lc (affO bsc))}
    (hφ : IsTableIso2 (baseList (LHatB Lr (affO bsr)) (affFrame Lr bsr k))
      (baseList (LHatB Lc (affO bsc)) (affFrame Lc bsc k))
      (addP (LHatB Lr (affO bsr)) (affFrame Lr bsr k))
      (mulP (LHatB Lr (affO bsr)) (affFrame Lr bsr k))
      (zeroP (affFrame Lr bsr k)) (oneP (affFrame Lr bsr k))
      (addP (LHatB Lc (affO bsc)) (affFrame Lc bsc k))
      (mulP (LHatB Lc (affO bsc)) (affFrame Lc bsc k))
      (zeroP (affFrame Lc bsc k)) (oneP (affFrame Lc bsc k)) φ)
    {κc κr : Fin n ≃ (Fin (k + 2) → K)}
    (hκc : ∀ x, κc x = sva σc (acoord (k := k) Lc bsc x))
    (hκr : ∀ x, κr x = sva σr (acoord (k := k) Lr bsr x))
    (x : Fin n) :
    κc (coordCompAff (k := k) Lc Lr bsc bsr φ x) =
      vmap (twistEquiv Dc Dr hφ) (k + 2) (κr x) := by
  classical
  have hbaseC : ∀ x j,
      OnBase (LR (LHatB Lc (affO bsc))) (affFrame Lc bsc k).e (acoord (k := k) Lc bsc x j) :=
    fun x j => Dc.base _ _
  have hbaseR : ∀ x j,
      OnBase (LR (LHatB Lr (affO bsr))) (affFrame Lr bsr k).e (acoord (k := k) Lr bsr x j) :=
    fun x j => Dr.base _ _
  have hmemR : ∀ x j, acoord (k := k) Lr bsr x j ∈
      baseList (LHatB Lr (affO bsr)) (affFrame Lr bsr k) :=
    fun x j => (mem_baseList (LHatB Lr (affO bsr)) (affFrame Lr bsr k)).2 (hbaseR x j)
  have hacinjC : ∀ x y, acoord (k := k) Lc bsc x = acoord (k := k) Lc bsc y → x = y := by
    intro x y h
    apply κc.injective
    rw [hκc, hκc, h]
  have htw : ∀ y, y ∈ baseList (LHatB Lr (affO bsr)) (affFrame Lr bsr k) →
      twistFun Dc Dr φ (σr y) = σc (φ y) :=
    fun y hy => twistFun_apply_base Dc Dr hφ hy
  have hf : ∀ x, labelOfA Lc bsc (fun j => φ (acoord (k := k) Lr bsr x j)) =
      κc.symm (vmap (twistEquiv Dc Dr hφ) (k + 2) (κr x)) := by
    intro x
    set y₀ := κc.symm (vmap (twistEquiv Dc Dr hφ) (k + 2) (κr x)) with hy₀
    have hy : acoord (k := k) Lc bsc y₀ = fun j => φ (acoord (k := k) Lr bsr x j) := by
      funext j
      apply Dc.inj _ _ (hbaseC y₀ j)
        ((mem_baseList (LHatB Lc (affO bsc)) (affFrame Lc bsc k)).1
          ((hφ.2.2 _ (hmemR x j) _ (hmemR x j)).1.1.1))
      have h1 : σc (acoord (k := k) Lc bsc y₀ j) =
          twistFun Dc Dr φ (σr (acoord (k := k) Lr bsr x j)) := by
        change sva σc (acoord (k := k) Lc bsc y₀) j = _
        rw [← congrFun (hκc y₀) j, hy₀, Equiv.apply_symm_apply]
        change twistFun Dc Dr φ (κr x j) =
          twistFun Dc Dr φ (σr (acoord (k := k) Lr bsr x j))
        rw [congrFun (hκr x) j]
        simp only [sva]
      rw [h1]
      exact htw _ (hmemR x j)
    unfold labelOfA
    rcases hfind : (List.finRange n).find?
        (fun y => decide (acoord (k := k) Lc bsc y = fun j => φ (acoord (k := k) Lr bsr x j)))
      with _ | y
    · exfalso
      have := List.find?_eq_none.1 hfind y₀ (List.mem_finRange y₀)
      simp [hy] at this
    · have hyy : acoord (k := k) Lc bsc y = fun j => φ (acoord (k := k) Lr bsr x j) := by
        have := List.find?_some hfind
        simpa using this
      have hyy₀ : y = y₀ := hacinjC _ _ (hyy.trans hy.symm)
      rw [Option.getD_some, hyy₀]
  have hinj : Function.Injective
      fun x => labelOfA Lc bsc (fun j => φ (acoord (k := k) Lr bsr x j)) := by
    intro x y hxy
    simp only [hf] at hxy
    have h2 : vmap (twistEquiv Dc Dr hφ) (k + 2) (κr x) =
        vmap (twistEquiv Dc Dr hφ) (k + 2) (κr y) := κc.symm.injective hxy
    apply κr.injective
    funext i
    exact (twistEquiv Dc Dr hφ).injective (congrFun h2 i)
  unfold coordCompAff
  rw [permOfFun_apply hinj]
  simp only [hf, Equiv.apply_symm_apply]


/-- A field automorphism applied coordinatewise preserves affine lines. -/
theorem vmap_affOnLine {K : Type} [Field K] {m : ℕ} (ρ : K ≃+* K) (a b c : Fin m → K) :
    AffOnLine (K := K) a b c ↔
      AffOnLine (K := K) (vmap ρ m a) (vmap ρ m b) (vmap ρ m c) := by
  have hfwd : ∀ (χ : K ≃+* K) (x y z : Fin m → K), AffOnLine (K := K) x y z →
      AffOnLine (K := K) (vmap χ m x) (vmap χ m y) (vmap χ m z) := by
    rintro χ x y z ⟨t, rfl⟩
    refine ⟨χ t, ?_⟩
    funext i
    simp only [vmap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_sub, map_mul]
  constructor
  · exact hfwd ρ a b c
  · intro h
    have hcomp : ∀ v : Fin m → K, (vmap ρ.symm m) ((vmap ρ m) v) = v := by
      intro v
      funext i
      simp [vmap_apply]
    have := hfwd ρ.symm (vmap ρ m a) (vmap ρ m b) (vmap ρ m c) h
    simpa only [hcomp] using this

/-- A field automorphism applied coordinatewise is a line automorphism of the affine model. -/
theorem isLineIso_vmap {K : Type} [Field K] {m : ℕ} (ρ : K ≃+* K) :
    IsLineIso (AffOnLine (K := K)) (AffOnLine (K := K)) (vmap ρ m) := by
  intro a b c _
  exact vmap_affOnLine ρ a b c

/-- **The twisted affine A-clause.** If `ιp = κc⁻¹ ∘ vmap φ̄ ∘ κr`, then `ιp * ρ⁻¹` lies in the
family group. -/
theorem coordCompAff_mem_of_lineIso_twist {f : ℤ[X]} {ℓ : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))} {k : ℕ} {K : Type} [Field K] [Fintype K]
    {Lc Lr : Fin f.natDegree → Fin f.natDegree → Fin f.natDegree → Bool}
    {ι κc κr : Fin f.natDegree ≃ (Fin (k + 2) → K)} {ιp ρ : Perm (Fin f.natDegree)}
    (hm : 2 ≤ k + 2) (h3 : 3 ≤ Nat.card K) (lit : Literature)
    (hLc : LR Lc = lineRel (GalLab f ℓ))
    (hι : IsLineIso (lineRel (GalLab f ℓ)) (AffOnLine (K := K)) ι)
    (hgenA : genGroup gA = tr ι.symm (AGammaL K (Fin (k + 2) → K)))
    (hκc : IsLineIso (LR Lc) (AffOnLine (K := K)) κc)
    (hκr : IsLineIso (LR Lr) (AffOnLine (K := K)) κr)
    (hρ : IsLineIso (LR Lr) (LR Lc) ρ)
    (φbar : K ≃+* K)
    (hιp : ∀ x, ιp x = κc.symm (vmap φbar (k + 2) (κr x))) :
    ιp * ρ.symm ∈ genGroup gA := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have h3f : 3 ≤ Fintype.card K := by rwa [Fintype.card_eq_nat_card]
  -- the conjugate of `ιp * ρ⁻¹` is the product of the twist and the affine change of coordinates
  have hκc' : IsLineIso (lineRel (GalLab f ℓ)) (AffOnLine (K := K)) κc := hLc ▸ hκc
  let g : (Fin (k + 2) → K) ≃ (Fin (k + 2) → K) :=
    (κc.symm.trans ρ.symm).trans κr
  have hg : IsLineIso (AffOnLine (K := K)) (AffOnLine (K := K)) g :=
    (hκc.symm.trans hρ.symm).trans hκr
  have hcomp : IsLineIso (AffOnLine (K := K)) (AffOnLine (K := K))
      (g.trans (vmap φbar (k + 2))) :=
    hg.trans (isLineIso_vmap φbar)
  have hconj : κc.permCongr (ιp * ρ.symm) = g.trans (vmap φbar (k + 2)) := by
    ext y
    simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.trans_apply]
    have h1 : ιp (ρ.symm (κc.symm y)) = κc.symm (vmap φbar (k + 2) (κr (ρ.symm (κc.symm y)))) :=
      hιp _
    rw [h1, Equiv.apply_symm_apply]
    rfl
  have hmem : κc.permCongr (ιp * ρ.symm) ∈ AGammaL K (Fin (k + 2) → K) := by
    rw [hconj]
    exact lineAut_mem_agammaL hm h3f lit _ (fun x y z hxy => hcomp x y z hxy)
  have htr : tr κc.symm (AGammaL K (Fin (k + 2) → K)) =
      tr ι.symm (AGammaL K (Fin (k + 2) → K)) :=
    tr_symm_eq_of_lineIso hm h3f lit hι hκc'
  rw [hgenA, ← htr, mem_tr]
  simpa using hmem

/-- **Affine maps preserve affine lines.** -/
theorem AGL_isLineIso {K : Type} [Field K] {m : ℕ} {α : Perm (Fin m → K)}
    (hα : α ∈ AGL K (Fin m → K)) :
    IsLineIso (AffOnLine (K := K)) (AffOnLine (K := K)) α := by
  have hfwd : ∀ β ∈ AGL K (Fin m → K), ∀ x y z : Fin m → K,
      AffOnLine (K := K) x y z →
      AffOnLine (K := K) (β x) (β y) (β z) := by
    intro β hβ x y z hxyz
    obtain ⟨g, hg, b, hb⟩ := hβ
    obtain ⟨L, rfl⟩ := hg
    rw [AffOnLine] at hxyz ⊢
    obtain ⟨t, rfl⟩ := hxyz
    refine ⟨t, ?_⟩
    have h1 : L (x + t • (y - x)) = L x + t • (L y - L x) := by
      simp only [map_add, map_sub, map_smul]
    rw [hb, hb, hb]
    change L (x + t • (y - x)) + b = L x + b + t • (L y + b - (L x + b))
    rw [h1]
    abel
  intro x y z hxy
  constructor
  · exact hfwd α hα x y z
  · intro h
    have := hfwd α.symm ((AGL K (Fin m → K)).inv_mem hα) (α x) (α y) (α z) h
    simpa using this

end GaloisGroups.E2E.OuterSubs
