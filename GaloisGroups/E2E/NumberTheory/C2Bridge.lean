import GaloisGroups.E2E.NumberTheory.ChebConseq
import GaloisGroups.E2E.Towers.PrimeCert
import GaloisGroups.E2E.NumberTheory.FrobLab

/-!
# Theorem C2 (3): the analytic inputs of `certC2_exists` from WP-0's literature Props

The towers package proves Theorem C2 (3) in the repository as `certC2_exists`
(`GaloisGroups/E2E/Towers/PrimeCert.lean`) from a `KPointCount` and the hypotheses
`FSWComponents` (Theorem 2.10 (a) for each component) and `DiscComponents` (the discriminant bound).
This file derives both from WP-0's `FSWChebotarev δ` and `SerreDiscBound` when the components are
realized by number fields (`KPointFields`).

* `chebPrimes_self`: in the trivial extension `M/M` with `C = {1}`, the Chebotarev primes are all
  nonzero primes of norm `≤ x`.
-/

open NumberField

namespace GaloisGroups.E2E.NumberTheory

open GaloisGroups.E2E

section Trivial

variable (M : Type) [Field M] [NumberField M]

theorem card_gal_self : Nat.card (M ≃ₐ[M] M) = 1 := by
  rw [IsGalois.card_aut_eq_finrank, Module.finrank_self]

theorem classDensity_self (C : ConjClasses (M ≃ₐ[M] M)) : classDensity M M C = 1 := by
  unfold classDensity
  haveI : Subsingleton (M ≃ₐ[M] M) := (Nat.card_eq_one_iff_unique.1 (card_gal_self M)).1
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  have : (ConjClasses.mk g).carrier = Set.univ :=
    Set.eq_univ_of_forall fun h => by rw [Subsingleton.elim h g]; exact ConjClasses.mem_carrier_mk
  rw [this, Set.ncard_univ, card_gal_self]; norm_num

/-- Every prime of `𝓞 M` is unramified over `𝓞 M` for the algebra structure induced by `M → M`. -/
theorem isUnramifiedAt_self (𝔓 : Ideal (𝓞 M)) [𝔓.IsPrime] : Algebra.IsUnramifiedAt (𝓞 M) 𝔓 := by
  haveI : Algebra.FormallyUnramified (𝓞 M) (𝓞 M) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId (𝓞 M) (𝓞 M)) fun y => ⟨y, rfl⟩
  exact Algebra.FormallyUnramified.comp (𝓞 M) (𝓞 M) (Localization.AtPrime 𝔓)

/-- In `M/M` the Chebotarev primes of class `{1}` are the nonzero primes of norm `≤ x`. -/
theorem chebPrimes_self (x : ℝ) :
    chebPrimes M M (ConjClasses.mk 1) 0 x =
      {𝔭 : Ideal (𝓞 M) | 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x} := by
  ext 𝔭
  simp only [chebPrimes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hm, hne, -, -, hx, -⟩
    exact ⟨hm, hne, hx⟩
  · rintro ⟨hm, hne, hx⟩
    haveI := hm
    refine ⟨hm, hne, fun 𝔓 h𝔓 _ => by haveI := h𝔓; exact isUnramifiedAt_self M 𝔓, ?_, hx, 1, ConjClasses.mem_carrier_mk, ?_⟩
    · have : Ideal.absNorm 𝔭 ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      exact_mod_cast Nat.pos_of_ne_zero this
    · refine ⟨𝔭, hm.isPrime, ⟨?_⟩, fun y => ?_⟩
      · show 𝔭 = 𝔭.comap (algebraMap (𝓞 M) (𝓞 M))
        rw [Algebra.algebraMap_self, Ideal.comap_id]
      · letI := Ideal.Quotient.field 𝔭
        haveI : Finite (𝓞 M ⧸ 𝔭) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭 hne
        haveI : Fintype (𝓞 M ⧸ 𝔭) := Fintype.ofFinite _
        rw [one_smul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Nat.card_eq_fintype_card,
          FiniteField.pow_card, sub_self]

theorem one_le_absDisc : 1 ≤ absDisc M := by
  unfold absDisc
  have h := NumberField.discr_ne_zero M
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

/-- The two definitions of `Li` (WP-0 and the towers package) agree. -/
theorem li_eq (x : ℝ) : GaloisGroups.Li x = GaloisGroups.E2E.Li x := rfl

section Components

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (Equiv.Perm (ZMod p))}
  {Frob : ℕ → Equiv.Perm (ZMod p)} {D k : ℕ}

/-- The components of a `KPointCount` realized by number fields: degree, log discriminant and the
prime counting function are those of `M j`. -/
structure KPointFields (T : GaloisGroups.KPointCount G Frob D k) where
  M : T.J → Type
  [field : ∀ j, Field (M j)]
  [nf : ∀ j, NumberField (M j)]
  deg_eq : ∀ j, T.deg j = Module.finrank ℚ (M j)
  logDisc_eq : ∀ j, T.logDisc j = Real.log (absDisc (M j))
  count_eq : ∀ j x, T.count j x =
    ({𝔭 : Ideal (𝓞 (M j)) | 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x}.ncard : ℝ)

attribute [instance] KPointFields.field KPointFields.nf

end Components

/-- [FSW26] (a) with a given constant `c₁` for one `δ`, the body of `FSWChebotarev.part_a`. -/
def FSWPartA (δ c₁ : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L], ZetaZeroFree L δ → ∀ (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ),
      2 < x →
      |((chebPrimes K L C 0 x).ncard : ℝ) - classDensity K L C * Li x| ≤
        c₁ * classDensity K L C * x ^ (1 - δ) *
          Real.log (absDisc L ^ (1 / δ) * x ^ (Module.finrank ℚ L))

/-- `FSWComponents` from [FSW26] (a) with the constant `c`: the constant `max c 1` works. -/
theorem fswComponents_of_partA {δ c : ℝ} (hδ : 0 < δ) (hc : FSWPartA δ c) :
    ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (Equiv.Perm (ZMod p)))
      (Frob : ℕ → Equiv.Perm (ZMod p)) (D k : ℕ) (T : GaloisGroups.KPointCount G Frob D k)
      (F : KPointFields T), (∀ j, ZetaZeroFree (F.M j) δ) →
        GaloisGroups.FSWComponents T δ (max c 1) := by
  refine fun p _ G Frob D k T F hz j x hx => ?_
  have h := hc (F.M j) (F.M j) (hz j) (ConjClasses.mk 1) x hx
  rw [chebPrimes_self, classDensity_self, one_mul, mul_one, ← li_eq] at h
  rw [F.count_eq, F.logDisc_eq, F.deg_eq]
  have hΔ := one_le_absDisc (F.M j)
  have hx0 : 0 < x := by linarith
  have hlog : Real.log (absDisc (F.M j) ^ (1 / δ) * x ^ Module.finrank ℚ (F.M j)) =
      Real.log (absDisc (F.M j)) / δ + Module.finrank ℚ (F.M j) * Real.log x := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith), Real.log_pow]
    ring
  rw [hlog] at h
  refine h.trans ?_
  have hnn : 0 ≤ x ^ (1 - δ) * (Real.log (absDisc (F.M j)) / δ +
      Module.finrank ℚ (F.M j) * Real.log x) := by
    have := Real.log_nonneg hΔ
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)
    positivity
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn

/-- **`FSWComponents` from [FSW26] (a).** There is `c₁ ≥ 1` such that every `KPointCount` whose
components are number fields with `ζ_{M_j}` zero-free in `Re s > 1 - δ` satisfies
`FSWComponents T δ c₁`. -/
theorem fswComponents_of_fsw {δ : ℝ} (hδ : 0 < δ) (hFSW : FSWChebotarev δ) :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (Equiv.Perm (ZMod p)))
      (Frob : ℕ → Equiv.Perm (ZMod p)) (D k : ℕ) (T : GaloisGroups.KPointCount G Frob D k)
      (F : KPointFields T), (∀ j, ZetaZeroFree (F.M j) δ) → GaloisGroups.FSWComponents T δ c₁ := by
  obtain ⟨c, hc⟩ := hFSW.part_a
  exact ⟨max c 1, le_max_right _ _, fswComponents_of_partA hδ hc⟩

end Trivial

section Disc

open Polynomial

/-- The tower inequality `Δ_M^{[L:M]} ≤ Δ_L`, in logarithmic form. -/
theorem finrank_mul_log_absDisc_le (M L : Type) [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra M L] :
    (Module.finrank M L : ℝ) * Real.log (absDisc M) ≤ Real.log (absDisc L) := by
  have h := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow M (𝓞 M) L (𝓞 L)
  have hdvd : (NumberField.discr M).natAbs ^ Module.finrank M L ∣ (NumberField.discr L).natAbs :=
    ⟨_, by rw [h, mul_comm]⟩
  have hL0 : (NumberField.discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero L)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hdvd
  have hM := one_le_absDisc M
  have habs : ∀ (N : Type) [Field N] [NumberField N],
      absDisc N = ((NumberField.discr N).natAbs : ℝ) := fun N _ _ => by
    unfold absDisc; rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← Real.log_pow, habs M, habs L]
  apply Real.log_le_log (by rw [← habs M]; positivity)
  exact_mod_cast hle

variable {p : ℕ} [hp : Fact p.Prime] {G : Subgroup (Equiv.Perm (ZMod p))}
  {Frob : ℕ → Equiv.Perm (ZMod p)} {D k : ℕ}

/-- Components realized by number fields inside the splitting field of `f`. -/
structure KPointFieldsIn (f : ℤ[X]) (T : GaloisGroups.KPointCount G Frob D k)
    extends KPointFields T where
  alg : ∀ j, Algebra (M j) (fQ f).SplittingField

attribute [instance] KPointFieldsIn.alg

/-- `[L : ℚ] ≤ p!` for the splitting field of a separable polynomial of degree `p`. -/
theorem finrank_splittingField_le_factorial {f : ℤ[X]} (hf : f.Monic) (hdeg : f.natDegree = p)
    (hsep : (fQ f).Separable) : Module.finrank ℚ (fQ f).SplittingField ≤ p.factorial := by
  haveI : Fact (((fQ f).map (algebraMap ℚ (fQ f).SplittingField)).Splits) :=
    ⟨SplittingField.splits _⟩
  classical
  rw [← Polynomial.Gal.card_of_separable hsep]
  calc Nat.card (fQ f).Gal
      ≤ Nat.card (Equiv.Perm ((fQ f).rootSet (fQ f).SplittingField)) :=
        Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective _ _)
    _ = p.factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm,
          card_rootSet_eq_natDegree hsep (SplittingField.splits _), hf.natDegree_map, hdeg]

/-- **`DiscComponents` from Serre's bound.** Let `f ∈ ℤ[X]` be monic of prime degree `p` with
`D = |disc f| ≠ 0`. If the components of `T` are number fields inside the splitting field of `f`,
then `0 ≤ log Δ_{M_j} ≤ p^7 log D`. -/
theorem discComponents_of_serre (hSerre : SerreDiscBound) {f : ℤ[X]} (hf : f.Monic)
    (hdeg : f.natDegree = p) (hd : f.discr ≠ 0) (hD : D = f.discr.natAbs)
    (T : GaloisGroups.KPointCount G Frob D k) (F : KPointFieldsIn f T) :
    GaloisGroups.DiscComponents T 7 := by
  set L := (fQ f).SplittingField
  have hsep : (fQ f).Separable :=
    separable_map_of_discr hf _ (by rw [eq_intCast, Int.cast_ne_zero]; exact hd)
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  intro j
  rw [F.logDisc_eq]
  refine ⟨Real.log_nonneg (one_le_absDisc _), ?_⟩
  set M := F.M j
  have hser := serre_bound_log_discr hSerre hf hd L
  have htow := finrank_mul_log_absDisc_le M L
  have hmul : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ M * Module.finrank M L := by
    rw [← Module.finrank_mul_finrank ℚ M L]; push_cast; ring
  have hr : (1 : ℝ) ≤ Module.finrank M L := by exact_mod_cast Module.finrank_pos
  have hnM : (Module.finrank ℚ M : ℝ) ≤ (p : ℝ) ^ 3 := by
    have := T.deg_le j; rw [F.deg_eq] at this; exact_mod_cast this
  have hnL : (Module.finrank ℚ L : ℝ) ≤ (p : ℝ) ^ p := by
    have := finrank_splittingField_le_factorial hf hdeg hsep
    exact_mod_cast this.trans (Nat.factorial_le_pow p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hnL1 : (1 : ℝ) ≤ Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hlogL : Real.log (Module.finrank ℚ L) ≤ p * p := by
    calc Real.log (Module.finrank ℚ L) ≤ Real.log ((p : ℝ) ^ p) :=
          Real.log_le_log (by linarith) hnL
      _ = p * Real.log p := by rw [Real.log_pow]
      _ ≤ p * p := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hD1 : 0 ≤ Real.log (f.discr.natAbs) := Real.log_natCast_nonneg _
  have hcoef : ((Module.finrank ℚ L : ℝ) - 1) +
      (Module.finrank ℚ L : ℝ) * Real.log (Module.finrank ℚ L) / Real.log 2 ≤
      Module.finrank ℚ L * (1 + 2 * (p * p)) := by
    have hlog0 : 0 ≤ Real.log (Module.finrank ℚ L) := Real.log_nonneg hnL1
    have : (Module.finrank ℚ L : ℝ) * Real.log (Module.finrank ℚ L) / Real.log 2 ≤
        Module.finrank ℚ L * (2 * (p * p)) := by
      rw [div_le_iff₀ (by linarith)]
      have hA : (Module.finrank ℚ L : ℝ) * Real.log (Module.finrank ℚ L) ≤
          Module.finrank ℚ L * (p * p) := mul_le_mul_of_nonneg_left hlogL (by linarith)
      have hpp : (0 : ℝ) ≤ Module.finrank ℚ L * (p * p) := by positivity
      have hB : (Module.finrank ℚ L : ℝ) * (p * p) ≤
          Module.finrank ℚ L * (2 * (p * p)) * Real.log 2 := by nlinarith
      linarith
    linarith
  have hlogD : Real.log D = Real.log (f.discr.natAbs) := by rw [hD]
  have hchain : (Module.finrank M L : ℝ) * Real.log (absDisc M) ≤
      Module.finrank ℚ L * (1 + 2 * (p * p)) * Real.log (f.discr.natAbs) :=
    htow.trans (hser.trans (mul_le_mul_of_nonneg_right hcoef hD1))
  have h1 : (Module.finrank M L : ℝ) * Real.log (absDisc M) ≤
      (Module.finrank M L : ℝ) * ((Module.finrank ℚ M) * (1 + 2 * (p * p)) * Real.log D) := by
    rw [hlogD]
    calc _ ≤ _ := hchain
      _ = _ := by rw [hmul]; ring
  have h2 := le_of_mul_le_mul_left h1 (by linarith)
  have hDlog : 0 ≤ Real.log D := by rw [hlogD]; exact hD1
  have hp3 : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
  have hfin : (p : ℝ) ^ 3 * (1 + 2 * (p * p)) ≤ (p : ℝ) ^ 7 := by
    have h4 : (4 : ℝ) ≤ p * p := by nlinarith
    have h35 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : (p : ℝ) ^ 7 = (p : ℝ) ^ 5 * (p * p) := by ring
    rw [this]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < p) 5]
  calc Real.log (absDisc M) ≤ (Module.finrank ℚ M) * (1 + 2 * (p * p)) * Real.log D := h2
    _ ≤ (p : ℝ) ^ 3 * (1 + 2 * (p * p)) * Real.log D := by gcongr
    _ ≤ (p : ℝ) ^ 7 * Real.log D := mul_le_mul_of_nonneg_right hfin hDlog
end Disc

section Assembly

open Polynomial

/-- **Theorem C2 (3) with an explicit FSW constant.** If every `KPointCount` with zero-free
components satisfies `FSWComponents T δ c₁` (`c₁ ≥ 1`), the certificate bound holds with the
exponent constant `C(c₁) = 18 + 8 (⌈8 (c₁ + 2)⌉ + 18)`, which depends on `c₁` alone. -/
theorem certC2_of_constant {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hserre : SerreDiscBound) {c₁ : ℝ} (hc₁ : 1 ≤ c₁)
    (hF : ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (Equiv.Perm (ZMod p)))
      (Frob : ℕ → Equiv.Perm (ZMod p)) (D k : ℕ) (T : GaloisGroups.KPointCount G Frob D k)
      (F : KPointFields T), (∀ j, ZetaZeroFree (F.M j) δ) → GaloisGroups.FSWComponents T δ c₁) :
    ∀ (p : ℕ) [Fact p.Prime] (f : ℤ[X]), f.Monic → f.natDegree = p →
      ∀ (G : Subgroup (Equiv.Perm (ZMod p))), (∀ x y : ZMod p, ∃ g ∈ G, g x = y) →
      ¬ Group.IsSolvable G → ∀ (Frob : ℕ → Equiv.Perm (ZMod p)) (D : ℕ), D = f.discr.natAbs →
      2 ≤ D → ∀ (T2 : GaloisGroups.KPointCount G Frob D 2) (T3 : GaloisGroups.KPointCount G Frob D 3),
      KPointFieldsIn f T2 → KPointFieldsIn f T3 →
        ∃ q, q.Prime ∧ ¬ q ∣ D ∧ (q : ℝ) ≤ ((p : ℝ) * Real.log D / δ) ^
            (((7 + 7 + 4 + 8 * (⌈4 * (2 * (c₁ + 2))⌉₊ + (7 + 7) + 4) : ℕ) : ℝ) / δ) ∧
          2 ≤ GaloisGroups.fixCount (Frob q) ∧ GaloisGroups.fixCount (Frob q) ≤ p - 1 := by
  intro p _ f hf hdeg G htrans hns Frob D hD hD2 T2 T3 F2 F3
  have hd : f.discr ≠ 0 := by
    intro h0; rw [hD, h0] at hD2; simp at hD2
  exact GaloisGroups.certC2_exists G htrans hns Frob D hD2 hδ0 hδ hc₁ 7 T2 T3
    (hF p G Frob D 2 T2 F2.toKPointFields fun j => hQRH _)
    (hF p G Frob D 3 T3 F3.toKPointFields fun j => hQRH _)
    (discComponents_of_serre hserre hf hdeg hd hD T2 F2)
    (discComponents_of_serre hserre hf hdeg hd hD T3 F3)

/-- **Theorem C2 (3) from WP-0's literature Props.** Assume `QRH δ` (`0 < δ ≤ 1/2`) and
`AnalyticLiterature`. There is `C` such that for every monic `f ∈ ℤ[X]` of prime degree `p` with
`D = |disc f| ≥ 2`, transitive non-solvable `G` with Frobenius elements `Frob q`, and `k`-point data
`T₂`, `T₃` (`KPointCount`) whose components are number fields inside the splitting field of `f`,
some prime `q ∤ D` with `q ≤ (δ^{-1} p log D)^{C/δ}` has `2 ≤ fix(Frob_q) ≤ p - 1`. The count is
the towers package's `certC2_exists`; this theorem supplies `FSWComponents` and `DiscComponents`. -/
theorem certC2_of_literature {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : ℤ[X]), f.Monic → f.natDegree = p →
      ∀ (G : Subgroup (Equiv.Perm (ZMod p))), (∀ x y : ZMod p, ∃ g ∈ G, g x = y) →
      ¬ Group.IsSolvable G → ∀ (Frob : ℕ → Equiv.Perm (ZMod p)) (D : ℕ), D = f.discr.natAbs →
      2 ≤ D → ∀ (T2 : GaloisGroups.KPointCount G Frob D 2) (T3 : GaloisGroups.KPointCount G Frob D 3),
      KPointFieldsIn f T2 → KPointFieldsIn f T3 →
        ∃ q, q.Prime ∧ ¬ q ∣ D ∧ (q : ℝ) ≤ ((p : ℝ) * Real.log D / δ) ^ ((C : ℝ) / δ) ∧
          2 ≤ GaloisGroups.fixCount (Frob q) ∧ GaloisGroups.fixCount (Frob q) ≤ p - 1 := by
  obtain ⟨c₁, hc₁, hF⟩ := fswComponents_of_fsw hδ0 (hlit.fsw δ hδ0 hδ)
  exact ⟨_, certC2_of_constant hδ0 hδ hQRH hlit.serre hc₁ hF⟩

end Assembly

end GaloisGroups.E2E.NumberTheory