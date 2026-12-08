import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas

/-!
# Subcase 2a transport: contragredient matrices, Lagrange resolvents, Kummer law

Algebraic core of FB §3.1 step 2 (blueprint module 8, `Sub2aTransport`, `(A2)`). Pure algebra, no
oracle.

1. `ContragredientRel ℓ h k M`: the defining relation of the contragredient matrix `M(h, k)`.
   Its right-action law is `subcase2a_contragredient_mul`, reused through `ContragredientRel.mul`.
2. `lagrangeRes χ β d = ∑_q χ(q)⁻¹ β(q)^d`: the Lagrange resolvents `y_{1,a}`. A field
   homomorphism maps them to the resolvents of the transported data, which gives
   `y_{c,a} = τ̂_c(y_{1,a})` (`map_lagrangeRes`).
3. The Kummer law. Let `σ` be the block action `c ↦ c^g`, `M c a b` the exponents of the
   contragredient matrices (natural representatives), and `Y_v = ∏_{c,a} y_{c,a}^{v_{c,a}}`.
   The reduced exponent is `v^g = rawExp σ M v % p`, and the quotient `rawExp / p` produces the
   factor `(y^p)^{⌊·⌋}` absorbed into `U_v(g)` (`kummerU`). Suppose a ring homomorphism `φ`
   satisfies the reference relation `φ(y_{c,a}) = U_{c,a} ∏_b y_{σc,b}^{M_{a,b}(c)}`, and a ring
   homomorphism `ψ` satisfies `ψ(y_{c,b}) = ζ^{ε_{c,b}} y_{c,b}` and `ψ(U) = U` with `ζ^p = 1`.
   Then `ψ(φ(Y_v)) = ζ^{⟨v^g, ε⟩} U_v(g) Y_{v^g}` (`kummer_law`), where `ψ ∘ φ` is the lift `g̃`.
   The hypotheses are the transport facts for `g̃`; their derivation from the Galois action on
   `E_{c,j}(ζ_p)` is not part of this file.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

/-! ## 1. Contragredient matrices -/

section Contragredient

variable {G R : Type*} [Group G] [CommRing R] {e : ℕ}

/-- Defining relation of the contragredient matrix `M(h, k)` for the characters `ℓ_0, …, ℓ_{e-1}`
(FB §3.1 step 2): `k · ℓ_a(h q h⁻¹) = ∑_b M_{a,b} ℓ_b(q)` for all `a` and `q`. -/
def ContragredientRel (ℓ : Fin e → G → R) (h : G) (k : R) (M : Matrix (Fin e) (Fin e) R) : Prop :=
  ∀ (a : Fin e) (q : G), k * ℓ a (h * q * h⁻¹) = ∑ b : Fin e, M a b * ℓ b q

/-- Right-action law of the contragredient matrices: the relations for `(h₁, k₁, M₁)` and
`(h₂, k₂, M₂)` give the relation for `(h₁ h₂, k₁ k₂, M₁ M₂)`. -/
theorem ContragredientRel.mul {ℓ : Fin e → G → R} {h₁ h₂ : G} {k₁ k₂ : R}
    {M₁ M₂ : Matrix (Fin e) (Fin e) R}
    (H₁ : ContragredientRel ℓ h₁ k₁ M₁) (H₂ : ContragredientRel ℓ h₂ k₂ M₂) :
    ContragredientRel ℓ (h₁ * h₂) (k₁ * k₂) (M₁ * M₂) :=
  subcase2a_contragredient_mul ℓ h₁ h₂ k₁ k₂ M₁ M₂ H₁ H₂

/-- The pair `(1, 1)` is realised by the identity matrix (FB §3.1 step 2 with `ĥ_0 = 1`). -/
theorem contragredientRel_one (ℓ : Fin e → G → R) :
    ContragredientRel ℓ 1 1 (1 : Matrix (Fin e) (Fin e) R) := by
  intro a q
  simp [Matrix.one_apply]

end Contragredient

/-! ## 2. Lagrange resolvents -/

section Resolvents

variable {Q L L' : Type*} [Fintype Q] [Field L] [Field L']

/-- The Lagrange resolvent `∑_{q ∈ Q} χ(q)⁻¹ β(q)^d` (FB §3.1 step 2: `y_{1,a}` for the character
`χ = χ_a`, the roots `β = β_{1,j,·}` and the exponent `d = d_a`). -/
noncomputable def lagrangeRes (χ β : Q → L) (d : ℕ) : L :=
  ∑ q, (χ q)⁻¹ * β q ^ d

/-- A field homomorphism maps the resolvent of `(χ, β)` to the resolvent of the transported data.
With `φ = τ̂_c` this is `y_{c,a} = τ̂_c(y_{1,a})`. -/
theorem map_lagrangeRes (φ : L →+* L') (χ β : Q → L) (d : ℕ) :
    φ (lagrangeRes χ β d) = lagrangeRes (fun q => φ (χ q)) (fun q => φ (β q)) d := by
  simp [lagrangeRes, map_sum, map_mul, map_pow, map_inv₀]

end Resolvents

/-! ## 3. The Kummer law for a transported family -/

section Kummer

variable {L : Type*} [CommRing L] {r e : ℕ}

/-- Raw exponent of the target coordinate `(c', b)`: `∑_{c : σ c = c'} ∑_a M_{a,b}(c) v_{c,a}`,
where `σ c = c^g` is the block action. The reduced exponent is `v^g = rawExp % p`. -/
def rawExp (σ : Equiv.Perm (Fin r)) (M : Fin r → Fin e → Fin e → ℕ) (v : Fin r → Fin e → ℕ)
    (c' : Fin r) (b : Fin e) : ℕ :=
  ∑ c, if σ c = c' then ∑ a, M c a b * v c a else 0

/-- `Y_v = ∏_{c,a} y_{c,a}^{v_{c,a}}`. -/
def kummerMono (y : Fin r → Fin e → L) (v : Fin r → Fin e → ℕ) : L :=
  ∏ c, ∏ a, y c a ^ v c a

/-- The reduced transported exponent `v^g ∈ {0, …, p-1}^{r e}`. -/
def transportExp (p : ℕ) (σ : Equiv.Perm (Fin r)) (M : Fin r → Fin e → Fin e → ℕ)
    (v : Fin r → Fin e → ℕ) : Fin r → Fin e → ℕ :=
  fun c' b => rawExp σ M v c' b % p

/-- The factor `U_v(g) = (∏_{c,a} U_{c,a}^{v_{c,a}}) · ∏_{c',b} (y_{c',b}^p)^{⌊rawExp / p⌋}`. -/
def kummerU (p : ℕ) (σ : Equiv.Perm (Fin r)) (M : Fin r → Fin e → Fin e → ℕ)
    (U y : Fin r → Fin e → L) (v : Fin r → Fin e → ℕ) : L :=
  (∏ c, ∏ a, U c a ^ v c a) * ∏ c', ∏ b, (y c' b ^ p) ^ (rawExp σ M v c' b / p)

/-- Reindexing along a function `σ`: `∏_c F(σ c)^{S c} = ∏_{c'} F(c')^{∑_c [σ c = c'] S c}`. -/
private lemma prod_comp_pow (σ : Equiv.Perm (Fin r)) (F : Fin r → L) (S : Fin r → ℕ) :
    ∏ c, F (σ c) ^ S c = ∏ c', F c' ^ (∑ c, if σ c = c' then S c else 0) := by
  have hsingle : ∀ c, ∏ c', F c' ^ (if σ c = c' then S c else 0) = F (σ c) ^ S c := by
    intro c
    have h1 : ∀ c', F c' ^ (if σ c = c' then S c else 0) =
        if σ c = c' then F c' ^ S c else 1 := by
      intro c'
      split_ifs
      · rfl
      · exact pow_zero _
    simp [h1]
  calc ∏ c, F (σ c) ^ S c
      = ∏ c, ∏ c', F c' ^ (if σ c = c' then S c else 0) :=
        Finset.prod_congr rfl fun c _ => (hsingle c).symm
    _ = ∏ c', ∏ c, F c' ^ (if σ c = c' then S c else 0) := by
        rw [Finset.prod_comm]
    _ = ∏ c', F c' ^ (∑ c, if σ c = c' then S c else 0) :=
        Finset.prod_congr rfl fun c' _ => by rw [Finset.prod_pow_eq_pow_sum]

/-- The double product over `(c, a, b)` regroups by target coordinates `(c', b)`. -/
private lemma prod_rawExp (σ : Equiv.Perm (Fin r)) (y : Fin r → Fin e → L)
    (M : Fin r → Fin e → Fin e → ℕ) (v : Fin r → Fin e → ℕ) :
    ∏ c, ∏ a, ∏ b, y (σ c) b ^ (M c a b * v c a) =
      ∏ c', ∏ b, y c' b ^ rawExp σ M v c' b := by
  have h1 : ∀ c, ∏ a, ∏ b, y (σ c) b ^ (M c a b * v c a) =
      ∏ b, y (σ c) b ^ (∑ a, M c a b * v c a) := by
    intro c
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  have h2 : ∀ b, ∏ c, y (σ c) b ^ (∑ a, M c a b * v c a) =
      ∏ c', y c' b ^ rawExp σ M v c' b := fun b =>
    prod_comp_pow σ (fun c' => y c' b) (fun c => ∑ a, M c a b * v c a)
  simp only [h1]
  rw [Finset.prod_comm]
  simp only [h2]
  exact Finset.prod_comm

/-- **Reference transport of `Y_v`.** If `φ(y_{c,a}) = U_{c,a} ∏_b y_{σc,b}^{M_{a,b}(c)}`, then
`φ(Y_v) = U_v(g) · Y_{v^g}`. -/
theorem kummer_law_ref (p : ℕ) (σ : Equiv.Perm (Fin r)) (M : Fin r → Fin e → Fin e → ℕ)
    (U y : Fin r → Fin e → L) (φ : L →+* L)
    (hφ : ∀ c a, φ (y c a) = U c a * ∏ b, y (σ c) b ^ M c a b) (v : Fin r → Fin e → ℕ) :
    φ (kummerMono y v) = kummerU p σ M U y v * kummerMono y (transportExp p σ M v) := by
  have hsplit : ∀ (x : L) (n : ℕ), x ^ n = x ^ (n % p) * (x ^ p) ^ (n / p) := by
    intro x n
    conv_lhs => rw [← Nat.mod_add_div n p]
    rw [pow_add, pow_mul]
  have hterm : ∀ c a, (U c a * ∏ b, y (σ c) b ^ M c a b) ^ v c a =
      U c a ^ v c a * ∏ b, y (σ c) b ^ (M c a b * v c a) := by
    intro c a
    rw [mul_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← pow_mul]
  have hchain : φ (kummerMono y v) =
      (∏ c, ∏ a, U c a ^ v c a) * ∏ c', ∏ b, y c' b ^ rawExp σ M v c' b := by
    calc φ (kummerMono y v)
        = ∏ c, ∏ a, (U c a ^ v c a * ∏ b, y (σ c) b ^ (M c a b * v c a)) := by
          simp only [kummerMono, map_prod, map_pow, hφ, hterm]
      _ = (∏ c, ∏ a, U c a ^ v c a) * ∏ c, ∏ a, ∏ b, y (σ c) b ^ (M c a b * v c a) := by
          simp only [Finset.prod_mul_distrib]
      _ = (∏ c, ∏ a, U c a ^ v c a) * ∏ c', ∏ b, y c' b ^ rawExp σ M v c' b := by
          rw [prod_rawExp σ y M v]
  have hsplitP : ∏ c', ∏ b, y c' b ^ rawExp σ M v c' b =
      (∏ c', ∏ b, (y c' b ^ p) ^ (rawExp σ M v c' b / p)) *
        ∏ c', ∏ b, y c' b ^ (rawExp σ M v c' b % p) := by
    calc ∏ c', ∏ b, y c' b ^ rawExp σ M v c' b
        = ∏ c', ∏ b, (y c' b ^ (rawExp σ M v c' b % p) *
            (y c' b ^ p) ^ (rawExp σ M v c' b / p)) :=
          Finset.prod_congr rfl fun c' _ => Finset.prod_congr rfl fun b _ => hsplit _ _
      _ = (∏ c', ∏ b, (y c' b ^ p) ^ (rawExp σ M v c' b / p)) *
            ∏ c', ∏ b, y c' b ^ (rawExp σ M v c' b % p) := by
          simp only [Finset.prod_mul_distrib]
          ring
  rw [hchain, hsplitP]
  simp only [kummerU, kummerMono, transportExp]
  ring

/-- The character factor `ζ^{⟨w, ε⟩}` for a target-indexed exponent `w`. -/
private lemma map_kummerMono (ψ : L →+* L) (ζ : L) (ε : Fin r → Fin e → ℕ)
    (y : Fin r → Fin e → L) (hψy : ∀ c a, ψ (y c a) = ζ ^ ε c a * y c a)
    (w : Fin r → Fin e → ℕ) :
    ψ (kummerMono y w) = ζ ^ (∑ c, ∑ a, ε c a * w c a) * kummerMono y w := by
  have hterm : ∀ c a, (ζ ^ ε c a * y c a) ^ w c a = ζ ^ (ε c a * w c a) * y c a ^ w c a := by
    intro c a
    rw [mul_pow, ← pow_mul]
  calc ψ (kummerMono y w)
      = ∏ c, ∏ a, (ζ ^ (ε c a * w c a) * y c a ^ w c a) := by
        simp only [kummerMono, map_prod, map_pow, hψy, hterm]
    _ = (∏ c, ∏ a, ζ ^ (ε c a * w c a)) * ∏ c, ∏ a, y c a ^ w c a := by
        simp only [Finset.prod_mul_distrib]
    _ = ζ ^ (∑ c, ∑ a, ε c a * w c a) * kummerMono y w := by
        simp only [Finset.prod_pow_eq_pow_sum, kummerMono]

/-- The factor `U_v(g)` is fixed by `ψ`: `ψ(U) = U` and `ψ(y^p) = y^p` because `ζ^p = 1`. -/
private lemma map_kummerU (p : ℕ) (σ : Equiv.Perm (Fin r)) (M : Fin r → Fin e → Fin e → ℕ)
    (U y : Fin r → Fin e → L) (ψ : L →+* L) (ζ : L) (hζ : ζ ^ p = 1)
    (ε : Fin r → Fin e → ℕ) (hψy : ∀ c a, ψ (y c a) = ζ ^ ε c a * y c a)
    (hψU : ∀ c a, ψ (U c a) = U c a) (v : Fin r → Fin e → ℕ) :
    ψ (kummerU p σ M U y v) = kummerU p σ M U y v := by
  have hD : ∀ c b, (ζ ^ ε c b * y c b) ^ p = y c b ^ p := by
    intro c b
    rw [mul_pow, ← pow_mul, mul_comm (ε c b) p, pow_mul, hζ, one_pow, one_mul]
  simp only [kummerU, map_mul, map_prod, map_pow, hψU, hψy, hD]

/-- **Kummer law.** Let `φ` be the reference lift and `ψ` the Galois-type correction
(`ψ(y_{c,b}) = ζ^{ε_{c,b}} y_{c,b}`, `ψ(U) = U`, `ζ^p = 1`). Then the lift `ψ ∘ φ` satisfies
`Y_v^{g̃} = ζ^{⟨v^g, ε⟩} · U_v(g) · Y_{v^g}`. -/
theorem kummer_law (p : ℕ) (σ : Equiv.Perm (Fin r)) (M : Fin r → Fin e → Fin e → ℕ)
    (U y : Fin r → Fin e → L) (ζ : L) (hζ : ζ ^ p = 1) (ε : Fin r → Fin e → ℕ)
    (φ ψ : L →+* L)
    (hφ : ∀ c a, φ (y c a) = U c a * ∏ b, y (σ c) b ^ M c a b)
    (hψy : ∀ c b, ψ (y c b) = ζ ^ ε c b * y c b)
    (hψU : ∀ c a, ψ (U c a) = U c a) (v : Fin r → Fin e → ℕ) :
    ψ (φ (kummerMono y v)) =
      ζ ^ (∑ c, ∑ a, ε c a * transportExp p σ M v c a) * kummerU p σ M U y v *
        kummerMono y (transportExp p σ M v) := by
  rw [kummer_law_ref p σ M U y φ hφ v, map_mul,
    map_kummerU p σ M U y ψ ζ hζ ε hψy hψU v,
    map_kummerMono ψ ζ ε y hψy (transportExp p σ M v)]
  ring

end Kummer

end GaloisGroups.E2E.Primitive
