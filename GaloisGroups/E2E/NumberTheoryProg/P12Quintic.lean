import GaloisGroups.E2E.NumberTheoryProg.P12Primes
import GaloisGroups.E2E.NumberTheory.HenselLabels

/-!
# Proposition 1.2, E.4 with computable data: the quintic `g = A(X) + y θ X`

The program computes integers `A_0, …, A_4, y` by CRT from three primes `ℓ₁, ℓ₂, ℓ₃` with roots
`r_j` of `h mod ℓ_j`, an irreducible quintic modulo `ℓ₂` and an irreducible quadratic `u` modulo
`ℓ₃` [Sho90]. Here `QuinticData` records the congruences the program establishes, and
`exists_qsetup` turns them into the repository's `QSetup` (Eisenstein at `𝔭₁ = (ℓ₁, θ - r₁)`,
separable modulo the other primes above `ℓ₁`, `ℓ₁` unramified), together with the separability of
`g` over `F` and the symmetric Galois group (`galActionHom_surjective_of_frob` at
`𝔭₂ = (ℓ₂, θ - r₂)` and `𝔭₃ = (ℓ₃, θ - r₃)`).

Only the coefficient of `X` involves `θ`; this keeps the norm polynomial a homogenization of `h`
(`normPoly_spec`) and makes the coordinate of a root `ξ` of `N` explicit: `θ^σ = -A(ξ)/(yξ)`.

* `DegOne.resEquiv`: `ZMod ℓ ≃+* 𝓞 F ⧸ 𝔭` for a degree-one prime.
* `gF`, `coeff_gF`, `gF_monic`, `natDegree_gF`, `gF_map_mk`.
* `separable_X_pow_five_add`: `X^5 + cX` is separable for `c ≠ 0`, `2 ≠ 0`.
* `QuinticData`, **`exists_qsetup`**.
-/

open Polynomial NumberField

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

section Residue

variable {F : Type*} [Field F] [NumberField F] {θ : 𝓞 F}

namespace DegOne

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {r : ℤ} (P : DegOne θ ℓ r)

theorem natCast_eq_zero : ((ℓ : ℕ) : 𝓞 F ⧸ P.𝔭) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk P.𝔭), Ideal.Quotient.eq_zero_iff_mem]; exact P.hℓ

theorem charP : CharP (𝓞 F ⧸ P.𝔭) ℓ := ⟨fun n => by
  rw [← map_natCast (Ideal.Quotient.mk P.𝔭), Ideal.Quotient.eq_zero_iff_mem]
  have := P.int_mem_iff (n : ℤ)
  rw [Int.cast_natCast, Int.natCast_dvd_natCast] at this
  exact this⟩

/-- `ZMod ℓ → 𝓞 F ⧸ 𝔭`. -/
noncomputable def resHom : ZMod ℓ →+* 𝓞 F ⧸ P.𝔭 :=
  @ZMod.castHom ℓ ℓ (dvd_refl ℓ) _ _ P.charP

theorem resHom_intCast (c : ℤ) : P.resHom (c : ZMod ℓ) = Ideal.Quotient.mk P.𝔭 (c : 𝓞 F) := by
  rw [map_intCast, map_intCast]

theorem resHom_bijective (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hD : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr) : Function.Bijective P.resHom := by
  haveI := P.max
  letI := Ideal.Quotient.field P.𝔭
  refine ⟨P.resHom.injective, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := P.exists_int hθ hD x
  refine ⟨(a : ZMod ℓ), ?_⟩
  rw [resHom_intCast, eq_comm, Ideal.Quotient.eq]
  exact ha

/-- The residue field of a degree-one prime. -/
noncomputable def resEquiv (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hD : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr) : ZMod ℓ ≃+* 𝓞 F ⧸ P.𝔭 :=
  RingEquiv.ofBijective P.resHom (P.resHom_bijective hθ hD)

theorem resEquiv_toRingHom (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hD : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr) : (P.resEquiv hθ hD).toRingHom = P.resHom :=
  RingHom.ext fun _ => rfl

theorem irreducible_map_resHom (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hD : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr) {p : (ZMod ℓ)[X]} (hp : Irreducible p) :
    Irreducible (p.map P.resHom) := by
  have : p.map P.resHom = Polynomial.mapEquiv (P.resEquiv hθ hD) p := by
    rw [Polynomial.mapEquiv_apply, ← P.resEquiv_toRingHom hθ hD]; rfl
  rw [this]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv (P.resEquiv hθ hD)).toMulEquiv).2 hp

theorem mk_theta : Ideal.Quotient.mk P.𝔭 θ = Ideal.Quotient.mk P.𝔭 (r : 𝓞 F) :=
  Ideal.Quotient.eq.2 P.hr

theorem mk_comp_intCast : (Ideal.Quotient.mk P.𝔭).comp (Int.castRingHom (𝓞 F)) =
    P.resHom.comp (Int.castRingHom (ZMod ℓ)) := RingHom.ext_int _ _

end DegOne

end Residue

section Quintic

variable {F : Type*} [Field F] [NumberField F] (θ : 𝓞 F)

/-- The quintic `g = A(X) + y θ X ∈ 𝓞 F [X]`. -/
noncomputable def gF (A : ℤ[X]) (y : ℤ) : (𝓞 F)[X] :=
  A.map (Int.castRingHom (𝓞 F)) + C ((y : 𝓞 F) * θ) * X

theorem coeff_gF (A : ℤ[X]) (y : ℤ) (n : ℕ) :
    (gF θ A y).coeff n = (A.coeff n : 𝓞 F) + if n = 1 then (y : 𝓞 F) * θ else 0 := by
  rw [gF, coeff_add, coeff_map, coeff_C_mul_X, eq_intCast]

variable {θ}

theorem degree_C_mul_X_lt {R : Type*} [CommRing R] (c : R) : (C c * X).degree < 5 :=
  (degree_C_mul_X_le c).trans_lt (by norm_num)

theorem gF_monic {A : ℤ[X]} (hA : A.Monic) (hd : A.natDegree = 5) (y : ℤ) : (gF θ A y).Monic := by
  have hm : (A.map (Int.castRingHom (𝓞 F))).Monic := hA.map _
  have hdeg : (A.map (Int.castRingHom (𝓞 F))).natDegree = 5 := by rw [hA.natDegree_map, hd]
  refine hm.add_of_left ?_
  rw [degree_eq_natDegree hm.ne_zero, hdeg]
  exact_mod_cast degree_C_mul_X_lt _

theorem natDegree_gF {A : ℤ[X]} (hA : A.Monic) (hd : A.natDegree = 5) (y : ℤ) :
    (gF θ A y).natDegree = 5 := by
  have hm : (A.map (Int.castRingHom (𝓞 F))).Monic := hA.map _
  have hdeg : (A.map (Int.castRingHom (𝓞 F))).natDegree = 5 := by rw [hA.natDegree_map, hd]
  rw [gF, natDegree_add_eq_left_of_degree_lt, hdeg]
  rw [degree_eq_natDegree hm.ne_zero, hdeg]
  exact_mod_cast degree_C_mul_X_lt _

theorem gF_map_mk {ℓ : ℕ} [Fact ℓ.Prime] {r : ℤ} (P : DegOne θ ℓ r) (A : ℤ[X]) (y : ℤ) :
    (gF θ A y).map (Ideal.Quotient.mk P.𝔭) =
      ((A + C (y * r) * X).map (Int.castRingHom (ZMod ℓ))).map P.resHom := by
  have e : gF θ A y = (A + C (y * r) * X).map (Int.castRingHom (𝓞 F)) +
      C ((y : 𝓞 F) * (θ - (r : 𝓞 F))) * X := by
    ext n
    rw [gF, coeff_add, coeff_add, coeff_map, coeff_map, coeff_add, coeff_C_mul_X, coeff_C_mul_X,
      coeff_C_mul_X]
    split_ifs <;> simp <;> ring
  have h0 : Ideal.Quotient.mk P.𝔭 ((y : 𝓞 F) * (θ - (r : 𝓞 F))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (P.𝔭.mul_mem_left _ P.hr)
  rw [e, Polynomial.map_add, Polynomial.map_map, P.mk_comp_intCast, ← Polynomial.map_map,
    Polynomial.map_mul, map_C, map_X, h0, C_0, zero_mul, add_zero]
/-- `X^5 + cX` is separable for `c ≠ 0` in characteristic `≠ 2`. -/
theorem separable_X_pow_five_add {k : Type*} [Field k] (c : k) (hc : c ≠ 0) (h2 : (2 : k) ≠ 0) :
    (X ^ 5 + C c * X).Separable := by
  have e : (X ^ 5 + C c * X : k[X]) = X * (X ^ 4 - C (-c)) := by rw [C_neg]; ring
  rw [e]
  refine separable_X.mul (separable_X_pow_sub_C (-c) ?_ (neg_ne_zero.2 hc)) ?_
  · have : ((4 : ℕ) : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  · refine ⟨-C c⁻¹ * X ^ 3, C c⁻¹, ?_⟩
    have hcc : C c⁻¹ * C c = (1 : k[X]) := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
    rw [C_neg]
    linear_combination hcc

end Quintic

section Setup

/-- The congruences established by the program for the quintic `g = A + yθX` (E.4). -/
structure QuinticData (h : ℤ[X]) where
  A : ℤ[X]
  y : ℤ
  l₁ : ℕ
  l₂ : ℕ
  l₃ : ℕ
  r₁ : ℤ
  r₂ : ℤ
  r₃ : ℤ
  u : (ZMod l₃)[X]
  m : ℤ
  p₁ : l₁.Prime
  p₂ : l₂.Prime
  p₃ : l₃.Prime
  d12 : l₁ ≠ l₂
  d13 : l₁ ≠ l₃
  d23 : l₂ ≠ l₃
  n₁ : ¬ l₁ ∣ 30 * h.discr.natAbs
  n₂ : ¬ l₂ ∣ 30 * h.discr.natAbs
  n₃ : ¬ l₃ ∣ 30 * h.discr.natAbs
  hr₁ : (l₁ : ℤ) ∣ h.eval r₁
  hr₂ : (l₂ : ℤ) ∣ h.eval r₂
  hr₃ : (l₃ : ℤ) ∣ h.eval r₃
  hA : A.Monic
  hAd : A.natDegree = 5
  e2 : (l₁ : ℤ) ∣ A.coeff 2
  e3 : (l₁ : ℤ) ∣ A.coeff 3
  e4 : (l₁ : ℤ) ∣ A.coeff 4
  e0 : A.coeff 0 = l₁ * m
  em : ¬ (l₁ : ℤ) ∣ m
  e1 : (l₁ : ℤ) ∣ A.coeff 1 + y * r₁
  ey : ¬ (l₁ : ℤ) ∣ y
  irr₂ : Irreducible ((A + C (y * r₂) * X).map (Int.castRingHom (ZMod l₂)))
  um : u.Monic
  ui : Irreducible u
  ud : u.natDegree = 2
  fac₃ : (A + C (y * r₃) * X).map (Int.castRingHom (ZMod l₃)) =
    u * ∏ i : Fin 3, (X - C (((i : ℕ) : ℤ) : ZMod l₃))

theorem not_dvd_discr_of {h : ℤ[X]} {l : ℕ} (hn : ¬ l ∣ 30 * h.discr.natAbs) :
    ¬ (l : ℤ) ∣ h.discr := fun hdv => hn (dvd_mul_of_dvd_right (Int.natCast_dvd.1 hdv) 30)

theorem ge_seven_of {h : ℤ[X]} {l : ℕ} (hp : l.Prime) (hn : ¬ l ∣ 30 * h.discr.natAbs) : 7 ≤ l := by
  have h30 : ¬ l ∣ 30 := fun hdv => hn (dvd_mul_of_dvd_left hdv _)
  have h2 := hp.two_le
  by_contra hlt
  interval_cases l <;> revert hp h30 <;> decide

variable {F : Type*} [Field F] [NumberField F]

theorem ramificationIdx_eq_one_of {θ : 𝓞 F} (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hD : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr) (𝔮 : Ideal (𝓞 F)) (h𝔮 : 𝔮.IsPrime)
    (hm : (ℓ : 𝓞 F) ∈ 𝔮) : 𝔮.ramificationIdx ℤ = 1 := by
  have hdF : ¬ (ℓ : ℤ) ∣ NumberField.discr F := fun hdv =>
    hD (hdv.trans (discr_dvd_discr_minpoly θ hθ))
  have := (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F)
    (Nat.prime_iff_prime_int.1 hℓ)).1 hdF 𝔮 h𝔮 (by simpa using hm)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := ℤ)

/-- The roots of `u ∏ (X - a_i)` over a residue field: three, as in `exists_quintic_symm`. -/
theorem natCard_rootSet_u_mul {R k : Type*} [CommRing R] [Field k] [Finite k] [Algebra R k]
    (g : R[X]) (hg : g.Monic) (u : k[X]) (a : Fin 3 → k) (hui : Irreducible u)
    (hud : u.natDegree = 2) (ha : Function.Injective a)
    (hg3 : g.map (algebraMap R k) = u * ∏ i, (X - C (a i))) :
    Nat.card (g.rootSet k) + 2 = 5 := by
  classical
  have hset : g.rootSet k = Set.range a := by
    ext x
    rw [mem_rootSet', Set.mem_range]
    constructor
    · rintro ⟨-, hx⟩
      have : (g.map (algebraMap R k)).IsRoot x := by
        rw [IsRoot.def, ← eval₂_id, eval₂_map]
        simpa [aeval_def] using hx
      rw [hg3, isRoot_u_mul_lin u a hui hud] at this
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(hg.map _).ne_zero, ?_⟩
      have : (g.map (algebraMap R k)).IsRoot (a i) := by
        rw [hg3, isRoot_u_mul_lin u a hui hud]; exact ⟨i, rfl⟩
      rw [aeval_def, eval₂_eq_eval_map]; exact this
  rw [hset, Nat.card_range_of_injective ha]
  simp

set_option maxHeartbeats 1600000 in
/-- **E.4 from the computed data.** The quintic `g = A + yθX` with the congruences of
`QuinticData` gives the repository's `QSetup` with `g`, `𝔭₁ = (ℓ₁, θ - r₁)`, `ℓ = ℓ₁`, and `g` is
separable over `F` with symmetric Galois group in every Galois extension where it splits. -/
theorem exists_qsetup {h : ℤ[X]} (Q : QuinticData h) (θ : 𝓞 F)
    (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤) (hmin : minpoly ℤ θ = h) :
    ∃ S : QSetup F, S.θ = θ ∧ S.g = gF θ Q.A Q.y ∧
      (S.g.map (algebraMap (𝓞 F) F)).Separable ∧
      ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
        [Fact (((S.g.map (algebraMap (𝓞 F) F)).map (algebraMap F M)).Splits)],
        Function.Surjective (Polynomial.Gal.galActionHom (S.g.map (algebraMap (𝓞 F) F)) M) := by
  classical
  haveI f₁ : Fact Q.l₁.Prime := ⟨Q.p₁⟩
  haveI f₂ : Fact Q.l₂.Prime := ⟨Q.p₂⟩
  haveI f₃ : Fact Q.l₃.Prime := ⟨Q.p₃⟩
  have hD₁ : ¬ (Q.l₁ : ℤ) ∣ (minpoly ℤ θ).discr := by rw [hmin]; exact not_dvd_discr_of Q.n₁
  have hD₂ : ¬ (Q.l₂ : ℤ) ∣ (minpoly ℤ θ).discr := by rw [hmin]; exact not_dvd_discr_of Q.n₂
  have hD₃ : ¬ (Q.l₃ : ℤ) ∣ (minpoly ℤ θ).discr := by rw [hmin]; exact not_dvd_discr_of Q.n₃
  have h7₁ := ge_seven_of Q.p₁ Q.n₁
  have h7₃ := ge_seven_of Q.p₃ Q.n₃
  obtain ⟨P₁⟩ := exists_degOne θ hθ Q.p₁ hD₁ (by rw [hmin]; exact Q.hr₁)
  obtain ⟨P₂⟩ := exists_degOne θ hθ Q.p₂ hD₂ (by rw [hmin]; exact Q.hr₂)
  obtain ⟨P₃⟩ := exists_degOne θ hθ Q.p₃ hD₃ (by rw [hmin]; exact Q.hr₃)
  haveI := P₁.max
  haveI := P₂.max
  haveI := P₃.max
  set g := gF θ Q.A Q.y with hg
  have hgm : g.Monic := gF_monic Q.hA Q.hAd Q.y
  have hgd : g.natDegree = 5 := natDegree_gF Q.hA Q.hAd Q.y
  have hunr := ramificationIdx_eq_one_of hθ Q.p₁ hD₁
  -- the coefficient of `X`
  have hc1 : (Q.A.coeff 1 : 𝓞 F) + (Q.y : 𝓞 F) * θ =
      ((Q.A.coeff 1 + Q.y * Q.r₁ : ℤ) : 𝓞 F) + (Q.y : 𝓞 F) * (θ - (Q.r₁ : 𝓞 F)) := by
    push_cast; ring
  -- Eisenstein at `𝔭₁`
  have heis : g.IsEisensteinAt P₁.𝔭 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hgm.leadingCoeff]; exact (Ideal.ne_top_iff_one _).1 P₁.max.ne_top
    · intro n hn
      rw [hgd] at hn
      rw [hg, coeff_gF]
      interval_cases n
      · simp only [if_neg (by norm_num : (0 : ℕ) ≠ 1), add_zero, P₁.int_mem_iff, Q.e0]
        exact Dvd.intro _ rfl
      · rw [if_pos rfl, hc1]
        exact P₁.𝔭.add_mem ((P₁.int_mem_iff _).2 Q.e1) (P₁.𝔭.mul_mem_left _ P₁.hr)
      · simp only [if_neg (by norm_num : (2 : ℕ) ≠ 1), add_zero, P₁.int_mem_iff]; exact Q.e2
      · simp only [if_neg (by norm_num : (3 : ℕ) ≠ 1), add_zero, P₁.int_mem_iff]; exact Q.e3
      · simp only [if_neg (by norm_num : (4 : ℕ) ≠ 1), add_zero, P₁.int_mem_iff]; exact Q.e4
    · rw [hg, coeff_gF, if_neg (by norm_num), add_zero, Q.e0]
      intro hmem
      push_cast at hmem
      have hprim := (Ideal.isPrimary_iff.1 (isPrimary_pow_of_isMaximal P₁.𝔭 two_ne_zero)).2 hmem
      rcases hprim with hl | hm
      · have hspan : (Ideal.span {(Q.l₁ : ℤ)}).IsPrime :=
          (Ideal.span_singleton_prime (by exact_mod_cast Q.p₁.ne_zero)).2
            (Nat.prime_iff_prime_int.1 Q.p₁)
        haveI := hspan
        haveI : P₁.𝔭.LiesOver (Ideal.span {(Q.l₁ : ℤ)}) :=
          ⟨(under_eq_span_of_mem' P₁.𝔭 Q.p₁ P₁.hℓ).symm⟩
        have hsq : (Q.l₁ : ℤ) ∉ Ideal.span {(Q.l₁ : ℤ)} ^ 2 := by
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          intro hd
          have : (Q.l₁ : ℤ) ^ 2 ≤ Q.l₁ := Int.le_of_dvd (by exact_mod_cast Q.p₁.pos) hd
          nlinarith [Q.p₁.two_le]
        have := algebraMap_not_mem_sq (S := 𝓞 F) (by
            rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast Q.p₁.ne_zero) P₁.ne_bot
          (hunr P₁.𝔭 P₁.max.isPrime P₁.hℓ) hsq (by exact_mod_cast Q.p₁.ne_zero)
        apply this
        simpa using hl
      · rw [Ideal.radical_pow P₁.𝔭 two_ne_zero, P₁.max.isPrime.radical, P₁.int_mem_iff] at hm
        exact Q.em hm
  -- separable modulo the other primes above `ℓ₁`
  have hsepo : ∀ 𝔮 : Ideal (𝓞 F), 𝔮.IsMaximal → 𝔮 ≠ P₁.𝔭 → (Q.l₁ : 𝓞 F) ∈ 𝔮 →
      (g.map (Ideal.Quotient.mk 𝔮)).Separable := by
    intro 𝔮 hm hne hq
    haveI := hm
    letI := Ideal.Quotient.field 𝔮
    have hint : ∀ a : ℤ, (Q.l₁ : ℤ) ∣ a → Ideal.Quotient.mk 𝔮 (a : 𝓞 F) = 0 := by
      rintro a ⟨t, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem]; push_cast; exact 𝔮.mul_mem_right _ hq
    set c := Ideal.Quotient.mk 𝔮 ((Q.y : 𝓞 F) * (θ - (Q.r₁ : 𝓞 F)))
    have hc : c ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      intro hmem
      rcases hm.isPrime.mem_or_mem hmem with hy | hθr
      · exact int_not_mem hm.ne_top hq (isCoprime_of_not_dvd Q.p₁ Q.ey) hy
      · exact hne (P₁.unique hθ hD₁ 𝔮 hq hθr)
    have h2 : (2 : 𝓞 F ⧸ 𝔮) ≠ 0 := by
      have : ((2 : ℤ) : 𝓞 F) ∉ 𝔮 := int_not_mem hm.ne_top hq (isCoprime_of_not_dvd Q.p₁ (by
        intro hd
        have := Int.le_of_dvd (by norm_num) hd
        omega))
      rw [Ne, ← map_ofNat (Ideal.Quotient.mk 𝔮), Ideal.Quotient.eq_zero_iff_mem]
      simpa using this
    have heq : g.map (Ideal.Quotient.mk 𝔮) = X ^ 5 + C c * X := by
      apply eq_of_coeff_quintic (hgm.map _) ((monic_X_pow 5).add_of_left (by
          rw [degree_X_pow]; exact_mod_cast degree_C_mul_X_lt c))
        (by rw [hgm.natDegree_map, hgd])
        (by rw [natDegree_add_eq_left_of_degree_lt (by
          rw [degree_X_pow]; exact_mod_cast degree_C_mul_X_lt c), natDegree_X_pow])
      intro i
      have hlt := i.2
      rw [coeff_map, hg, coeff_gF, coeff_add, coeff_X_pow, coeff_C_mul_X,
        if_neg (by omega : (i : ℕ) ≠ 5), zero_add]
      by_cases h1 : (i : ℕ) = 1
      · rw [if_pos h1, if_pos h1, h1, hc1, map_add, hint _ Q.e1, zero_add]
      · rw [if_neg h1, if_neg h1, add_zero]
        apply hint
        have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 4 := by omega
        rcases hi with hi | hi | hi | hi <;> rw [hi]
        · rw [Q.e0]; exact Dvd.intro _ rfl
        · exact Q.e2
        · exact Q.e3
        · exact Q.e4
    rw [heq]
    exact separable_X_pow_five_add c hc h2
  -- irreducible modulo `𝔭₂`
  have hirr₂ : Irreducible (g.map (Ideal.Quotient.mk P₂.𝔭)) := by
    rw [hg, gF_map_mk P₂]
    exact P₂.irreducible_map_resHom hθ hD₂ Q.irr₂
  -- the factorization modulo `𝔭₃`
  set a₃ : Fin 3 → 𝓞 F ⧸ P₃.𝔭 := fun i => P₃.resHom (((i : ℕ) : ℤ) : ZMod Q.l₃)
  letI := Ideal.Quotient.field P₃.𝔭
  have ha₃ : Function.Injective a₃ := by
    intro i j hij
    have h := P₃.resHom.injective hij
    simp only [Int.cast_natCast] at h
    have hi : (i : ℕ) < Q.l₃ := by have := i.2; omega
    have hj : (j : ℕ) < Q.l₃ := by have := j.2; omega
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
    exact Fin.ext hv
  have hg3 : g.map (Ideal.Quotient.mk P₃.𝔭) = Q.u.map P₃.resHom * ∏ i, (X - C (a₃ i)) := by
    rw [hg, gF_map_mk P₃, Q.fac₃, Polynomial.map_mul, Polynomial.map_prod]
    simp [a₃]
  have hu₃ : Irreducible (Q.u.map P₃.resHom) := P₃.irreducible_map_resHom hθ hD₃ Q.ui
  have hud₃ : (Q.u.map P₃.resHom).natDegree = 2 := by
    rw [natDegree_map_eq_of_injective P₃.resHom.injective, Q.ud]
  haveI : Finite (𝓞 F ⧸ P₃.𝔭) := Ideal.finiteQuotientOfFreeOfNeBot P₃.𝔭 P₃.ne_bot
  have hsep₃ : (g.map (Ideal.Quotient.mk P₃.𝔭)).Separable := by
    rw [hg3]; exact separable_u_mul_lin _ a₃ hu₃ hud₃ ha₃
  have hroots₃ : Nat.card (g.rootSet (𝓞 F ⧸ P₃.𝔭)) + 2 = 5 :=
    natCard_rootSet_u_mul g hgm _ a₃ hu₃ hud₃ ha₃ (by
      rw [Ideal.Quotient.algebraMap_eq]; exact hg3)
  -- separability over `F`
  have hgsepF : (g.map (algebraMap (𝓞 F) F)).Separable := by
    letI := Ideal.Quotient.field P₂.𝔭
    haveI : Finite (𝓞 F ⧸ P₂.𝔭) := Ideal.finiteQuotientOfFreeOfNeBot P₂.𝔭 P₂.ne_bot
    have hs2 : (g.map (Ideal.Quotient.mk P₂.𝔭)).Separable :=
      PerfectField.separable_of_irreducible hirr₂
    have hd := discr_map_ne_zero_of_separable hgm (Ideal.Quotient.mk P₂.𝔭) hs2 (by rw [hgd]; norm_num)
    have hd' : g.discr ≠ 0 := fun h0 => hd (by rw [h0, map_zero])
    apply separable_map_of_discr hgm
    intro h0
    exact hd' ((FaithfulSMul.algebraMap_injective (𝓞 F) F) (by rw [h0, map_zero]))
  refine ⟨QSetup.mk θ hθ g hgm hgd P₁.𝔭 P₁.max P₁.ne_bot Q.l₁ Q.p₁ P₁.hℓ (P₁.exists_int hθ hD₁)
    heis hsepo hunr hD₁, rfl, rfl, hgsepF, ?_⟩
  intro M _ _ _ _ _
  exact galActionHom_surjective_of_frob hgm Nat.prime_five hgd P₂.𝔭 P₃.𝔭 P₂.ne_bot P₃.ne_bot
    hirr₂ hsep₃ hroots₃

end Setup

end GaloisGroups.E2E.NumberTheoryProg