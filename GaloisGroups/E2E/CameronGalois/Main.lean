import Mathlib
import GaloisGroups.E2E.CameronGalois.BranchCost

/-!
# Theorem 3.8 against the revised contracts (inventory C.18)

`cameronProg progT progR progL` is Algorithm 3.7 over the subroutines `progT` (orbits on tuples),
`progR` (labelled resolvents of straight-line expressions) and `progL` (Landau on labelled roots of a
separable polynomial, returning the elements).

`isCameronBranchAlg_cameronProg`: if `progT`, `progR`, `progL` satisfy `IsResolventTupleOrbitsAlg`,
`IsLabelledResolventAlg` and `IsLandauLabSepAlg`, then `cameronProg progT progR progL` satisfies
`IsCameronBranchAlg`: every output generates `G` for primitive `G`; on Cameron groups of type
`(m, k, r)` with `m ≥ 5` there is an output; under `AnsSizeBound O` the cost is
`≤ K (inSize f a + 2^r r! + 2)^K` on Cameron groups and `≤ K (inSize f a + 2)^{K (log₂ log₂ n + 1)}`
on every input.

The cost proof: `cost_structProg_le` bounds one call of `structProg` by `PhiS (T)`,
`T = inSize f a + 2^r r! + 2`, a polynomial in `T` (`isPolyB_PhiS`); there are at most `n²`
structures (`length_sortByR_le`) and `n²` factorization queries (`cost_structList_le`). Every
structure has `2^r ≤ n`, so `2^r r! ≤ n^{log₂ log₂ n + 2}` (`two_pow_mul_factorial_le`); this gives
the bound on every input. On a Cameron group of type `(m, k, r)` the sorted list contains a structure
with parameter `r` on which `structProg` succeeds (`cameronProg_complete_struct`), and the search
stops there after trying structures with parameter `≤ r` only (`cost_firstSomeM_le_of_pairwise`).
-/

namespace GaloisGroups

open Polynomial Equiv E2E

variable {progT : TupleOrbitsProg} {progR : LabelledResolventProg} {progL : LandauLabProg}

/-- The correctness clauses of `IsCameronBranchAlg` for `cameronProg`. -/
theorem cameronProg_correct (hT : IsResolventTupleOrbitsAlg progT)
    (hR : IsLabelledResolventAlg progR) (hL : IsLandauLabSepAlg progL) {O : GOracle}
    (hO : Level0Spec O) : Literature → E2E.AutAlternating → ∀ f a ℓ, GoodInput f a ℓ →
      IsPrimitiveGal f →
      (∀ gens, (cameronProg progT progR progL f a).run O = some gens →
        genGroup gens = GalLab f ℓ) ∧
      ∀ m k r, E2E.IsCameron (GalLab f ℓ) m k r → 5 ≤ m →
        ∃ gens, (cameronProg progT progR progL f a).run O = some gens := by
  intro hLit hAut f a ℓ hgood hprim
  have hTO : TupSpecO O progT := fun f a ℓ t hg => ((hT O hO).1 f a ℓ t hg).2
  have hRO : ResSpecO O progR := (hR O hO).1
  have hLO : LanSepSpecO O progL := (hL O hO).1
  have hIM := imrichMiller_of_E2E hLit.imrichMiller
  have hSab := sabidussi_of_E2E hLit.sabidussi
  have hAut' := autAlternating_of_E2E hAut
  exact ⟨fun gens h => cameronProg_sound hTO hRO hLO hO.lll hLit.sixTransitive hAut' hIM
      hgood hprim h,
    fun m k r hCam h5 => cameronProg_complete hTO hRO hLO hO.lll hO.fhs hLit.sixTransitive hIM
      hSab hgood hprim hCam h5⟩

theorem pow_le_pow_of_le_exp {X a b : ℕ} (hX : 1 ≤ X) (h : a ≤ b) : X ^ a ≤ X ^ b :=
  Nat.pow_le_pow_right hX h

/-- The cost clauses of `IsCameronBranchAlg` for `cameronProg`. -/
theorem cameronProg_cost (hT : IsResolventTupleOrbitsAlg progT)
    (hR : IsLabelledResolventAlg progR) (hL : IsLandauLabSepAlg progL) {O : GOracle}
    (hO : Level0Spec O) (hS : AnsSizeBound O) : ∃ K : ℕ,
      (Literature → E2E.AutAlternating → ∀ f a ℓ m k r, GoodInput f a ℓ → IsPrimitiveGal f →
        E2E.IsCameron (GalLab f ℓ) m k r → 5 ≤ m →
        (cameronProg progT progR progL f a).cost O ≤
          K * (inSize f a + 2 ^ r * r.factorial + 2) ^ K) ∧
      ∀ f a, (cameronProg progT progR progL f a).cost O ≤
        K * (inSize f a + 2) ^ (K * (Nat.log 2 (Nat.log 2 f.natDegree) + 1)) := by
  obtain ⟨KR, hRK, hRc⟩ := (hR O hO).2 hS
  obtain ⟨KL, -, hLc⟩ := (hL O hO).2 hS
  choose KTf hKTf using (hT O hO).2 hS
  set KT := ∑ t ∈ Finset.range 7, KTf t with hKT
  have hTc : ∀ t ≤ 6, ∀ g b, (progT g b t).cost O ≤
      KT * (g.natDegree ^ t + inSize g b + 2) ^ KT := fun t ht g b =>
    (hKTf t g b).trans (cbd_le_cbd (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))))
  obtain ⟨K0, h0⟩ := hO.cost
  obtain ⟨Kφ, hφ⟩ := isPolyB_PhiS KR KL KT K0
  have hst : ∀ (f : ℤ[X]) {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ) a,
      1 ≤ S.k → 2 * S.k < S.m → 5 ≤ S.m → 0 < S.r →
      (structProg S progT progR progL a).cost O ≤
        Kφ * (inSize f a + 2 ^ S.r * S.r.factorial + 2) ^ Kφ :=
    fun f Γ S a hk hm h5 hr =>
      (cost_structProg_le hRK hRc hLc hTc h0 S a hk hm h5 hr).trans (hφ _ (by omega))
  -- the orbit call and the factorization queries
  obtain ⟨P, hP⟩ : IsPolyB fun X => cbd KT (X ^ 2 + X) + X * X * cbd K0 (X * X + 1) :=
    ((IsPolyB.id.pow 2).add IsPolyB.id |>.cbd KT).add
      ((IsPolyB.id.mul IsPolyB.id).mul (((IsPolyB.id.mul IsPolyB.id).add (IsPolyB.const 1)).cbd K0))
  have hfix : ∀ f a, (progT f a 2).cost O + (structList ((progT f a 2).run O)).cost O ≤
      P * (inSize f a + 2) ^ P := by
    intro f a
    have hn := inSize_ge f a
    have h1 : (progT f a 2).cost O ≤ cbd KT (f.natDegree ^ 2 + inSize f a) :=
      hTc 2 (by norm_num) f a
    have h2 := cost_structList_le h0 ((progT f a 2).run O)
    have hnX : f.natDegree ≤ inSize f a + 2 := by omega
    have hnn := Nat.mul_le_mul hnX hnX
    have e1 : cbd KT (f.natDegree ^ 2 + inSize f a) ≤
        cbd KT ((inSize f a + 2) ^ 2 + (inSize f a + 2)) :=
      cbd_mono KT (by have := Nat.pow_le_pow_left hnX 2; omega)
    have e2 : f.natDegree * f.natDegree * cbd K0 (f.natDegree * f.natDegree + 1) ≤
        (inSize f a + 2) * (inSize f a + 2) * cbd K0 ((inSize f a + 2) * (inSize f a + 2) + 1) :=
      Nat.mul_le_mul hnn (cbd_mono K0 (by omega))
    have := hP (inSize f a + 2) (by omega)
    dsimp only at this
    omega
  -- the bound on every input
  set Ku := P + Kφ * 2 ^ Kφ + 2 * Kφ + 2 with hKu
  have hunc : ∀ f a, (cameronProg progT progR progL f a).cost O ≤
      Ku * (inSize f a + 2) ^ (Ku * (Nat.log 2 (Nat.log 2 f.natDegree) + 1)) := by
    intro f a
    set ll := Nat.log 2 (Nat.log 2 f.natDegree)
    set X := inSize f a + 2 with hX
    have hn := inSize_ge f a
    have hX1 : 1 ≤ X := by omega
    have hnX : f.natDegree ≤ X := by omega
    have hXp : X ≤ X ^ (ll + 2) := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (ll + 2) := Nat.pow_le_pow_right hX1 (by omega)
    rw [cost_cameronProg]
    have hfs : (firstSomeM (fun p => structProg (f := f) p.2 progT progR progL a)
        (sortByR ((structList ((progT f a 2).run O)).run O))).cost O ≤
        (X * X) * (Kφ * (2 * X ^ (ll + 2)) ^ Kφ) := by
      refine (cost_firstSomeM_le O _ _ (c := Kφ * (2 * X ^ (ll + 2)) ^ Kφ) fun p hp => ?_).trans
        (Nat.mul_le_mul_right _ ((length_sortByR_le O _).trans (Nat.mul_le_mul hnX hnX)))
      obtain ⟨hm, hk, h5, -, hr⟩ := mem_sortByR hp
      refine (hst f p.2 a hk hm h5 hr).trans (IsPolyB.mono (by omega) ?_)
      have h2 : 2 ^ p.2.r * p.2.r.factorial ≤ f.natDegree ^ (ll + 2) :=
        two_pow_mul_factorial_le (two_pow_le_card hk hm h5 hr)
      have h3 : f.natDegree ^ (ll + 2) ≤ X ^ (ll + 2) := Nat.pow_le_pow_left hnX _
      omega
    have hf := hfix f a
    have e1 : (2 * X ^ (ll + 2)) ^ Kφ = 2 ^ Kφ * X ^ ((ll + 2) * Kφ) := by
      rw [mul_pow, ← pow_mul]
    have e2 : (X * X) * (Kφ * (2 ^ Kφ * X ^ ((ll + 2) * Kφ))) =
        Kφ * 2 ^ Kφ * X ^ ((ll + 2) * Kφ + 2) := by ring
    rw [e1, e2] at hfs
    have hKl : Ku ≤ Ku * (ll + 1) := Nat.le_mul_of_pos_right Ku (by omega)
    have hE1 : X ^ P ≤ X ^ (Ku * (ll + 1)) :=
      Nat.pow_le_pow_right hX1 (by omega)
    have hE2 : X ^ ((ll + 2) * Kφ + 2) ≤ X ^ (Ku * (ll + 1)) := by
      refine Nat.pow_le_pow_right hX1 ?_
      have h4 := Nat.mul_le_mul_right (ll + 1) (show 2 * Kφ + 2 ≤ Ku by omega)
      nlinarith
    rw [← hX] at hf
    have h1 := Nat.mul_le_mul_left P hE1
    have h2 := Nat.mul_le_mul_left (Kφ * 2 ^ Kφ) hE2
    have h3 : Ku * X ^ (Ku * (ll + 1)) =
        P * X ^ (Ku * (ll + 1)) + Kφ * 2 ^ Kφ * X ^ (Ku * (ll + 1)) +
          (2 * Kφ + 2) * X ^ (Ku * (ll + 1)) := by rw [hKu]; ring
    omega
  -- the bound on Cameron groups
  set Kc := P + Kφ + 2 with hKc
  have hcam : Literature → E2E.AutAlternating → ∀ f a ℓ m k r, GoodInput f a ℓ → IsPrimitiveGal f →
      E2E.IsCameron (GalLab f ℓ) m k r → 5 ≤ m →
      (cameronProg progT progR progL f a).cost O ≤
        Kc * (inSize f a + 2 ^ r * r.factorial + 2) ^ Kc := by
    intro hLit _ f a ℓ m k r hgood hprim hCam h5
    have hTO : TupSpecO O progT := fun f a ℓ t hg => ((hT O hO).1 f a ℓ t hg).2
    obtain ⟨p, hp, hpr, gens, hgens⟩ := cameronProg_complete_struct hTO (hR O hO).1 (hL O hO).1
      hO.lll hO.fhs hLit.sixTransitive (imrichMiller_of_E2E hLit.imrichMiller)
      (sabidussi_of_E2E hLit.sabidussi) hgood hprim hCam h5
    set Y := inSize f a + 2 ^ r * r.factorial + 2 with hY
    have hn := inSize_ge f a
    have hY1 : 1 ≤ Y := by omega
    have hXY : inSize f a + 2 ≤ Y := by omega
    have hnY : f.natDegree ≤ Y := by omega
    rw [cost_cameronProg]
    have hfs : (firstSomeM (fun p => structProg (f := f) p.2 progT progR progL a)
        (sortByR ((structList ((progT f a 2).run O)).run O))).cost O ≤
        (Y * Y) * (Kφ * Y ^ Kφ) := by
      refine (cost_firstSomeM_le_of_pairwise O _ (sortByR_pairwise _) hp hgens
        (c := Kφ * Y ^ Kφ) fun q hq hqp => ?_).trans
        (Nat.mul_le_mul_right _ ((length_sortByR_le O _).trans (Nat.mul_le_mul hnY hnY)))
      obtain ⟨hm, hk, h5', -, hr⟩ := mem_sortByR hq
      have hqr : q.2.r ≤ r := by
        rcases hqp with rfl | h
        · exact hpr.le
        · exact hpr ▸ h
      refine (hst f q.2 a hk hm h5' hr).trans (IsPolyB.mono (by omega) ?_)
      have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hqr)
        (Nat.factorial_le hqr)
      omega
    have hf := (hfix f a).trans (IsPolyB.mono (by omega) hXY)
    have e2 : (Y * Y) * (Kφ * Y ^ Kφ) = Kφ * Y ^ (Kφ + 2) := by ring
    rw [e2] at hfs
    have hE1 : Y ^ P ≤ Y ^ Kc := Nat.pow_le_pow_right hY1 (by omega)
    have hE2 : Y ^ (Kφ + 2) ≤ Y ^ Kc := Nat.pow_le_pow_right hY1 (by omega)
    have h1 := Nat.mul_le_mul_left P hE1
    have h2 := Nat.mul_le_mul_left Kφ hE2
    have h3 : Kc * Y ^ Kc = P * Y ^ Kc + Kφ * Y ^ Kc + 2 * Y ^ Kc := by rw [hKc]; ring
    omega
  -- one constant for both clauses
  refine ⟨Ku + Kc, fun hLit hAut f a ℓ m k r hgood hprim hCam h5 => ?_, fun f a => ?_⟩
  · have hn := inSize_ge f a
    refine (hcam hLit hAut f a ℓ m k r hgood hprim hCam h5).trans ?_
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  · have hn := inSize_ge f a
    refine (hunc f a).trans ?_
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (by omega)))

/-- **Theorem 3.8 against the revised contracts**: Algorithm 3.7 over subroutines meeting the WP-1
contracts meets the contract of the Cameron branch. -/
theorem isCameronBranchAlg_cameronProg (hT : IsResolventTupleOrbitsAlg progT)
    (hR : IsLabelledResolventAlg progR) (hL : IsLandauLabSepAlg progL) :
    IsCameronBranchAlg (cameronProg progT progR progL) := fun O hO =>
  ⟨cameronProg_correct hT hR hL hO, fun hS => cameronProg_cost hT hR hL hO hS⟩

end GaloisGroups
