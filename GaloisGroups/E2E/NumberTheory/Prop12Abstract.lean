import GaloisGroups.E2E.NumberTheory.Prop12Core
import GaloisGroups.E2E.Galois.Separation

/-!
# Proposition 1.2: the roots of `f` as a product-structured `G`-set

Paper reference: proof of Proposition 1.2, "The polynomial `f`" and "Its Galois group". A group `G`
acts on a field `L` by automorphisms and permutes `5k` distinct numbers `ξ_{i,j}` (`i < k`,
`j < 5`) in product form: `g ξ_{i,j} = ξ_{τ_g i, s_g(i) j}`. Then `G` acts on `Ω = [5]^k`
(`Blocks.act`), and for `c` with `w ↦ Σ_i τ_c(ξ_{i,w_i})` injective, `G` acts on the roots
`Φ w = Σ_i τ_c(ξ_{i,w_i})` of `f` as on `Ω` (`Blocks.phi_smul`).

* `Blocks`: the data.
* `Blocks.tau_mul`, `Blocks.s_mul`: `τ` and `s` form a cocycle (uniqueness from injectivity).
* `Blocks.act`: the action of `G` on `Fin k → Fin 5`.
-/

open Equiv

namespace GaloisGroups.E2E.NumberTheory

/-- `5k` distinct elements `ξ_{i,j}` of a field `L` on which `G` acts in product form. -/
structure Blocks (G : Type*) [Group G] (L : Type*) [Field L] [MulSemiringAction G L] (k : ℕ) where
  ξ : Fin k → Fin 5 → L
  inj : ∀ i j i' j', ξ i j = ξ i' j' → i = i' ∧ j = j'
  τ : G → Perm (Fin k)
  s : G → Fin k → Perm (Fin 5)
  act : ∀ g i j, g • ξ i j = ξ (τ g i) (s g i j)

namespace Blocks

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] {k : ℕ} (B : Blocks G L k)

theorem coords_eq {i j i' j' : _} (h : B.ξ i j = B.ξ i' j') : i = i' ∧ j = j' := B.inj _ _ _ _ h

theorem tau_one : B.τ 1 = 1 := by
  refine Equiv.ext fun i => ?_
  have h := B.act 1 i 0
  rw [one_smul] at h
  exact (B.coords_eq h).1.symm

theorem s_one (i : Fin k) : B.s 1 i = 1 := by
  refine Equiv.ext fun j => ?_
  have h := B.act 1 i j
  rw [one_smul] at h
  exact (B.coords_eq h).2.symm

theorem tau_mul (g h : G) : B.τ (g * h) = B.τ g * B.τ h := by
  refine Equiv.ext fun i => ?_
  have h1 := B.act (g * h) i 0
  rw [mul_smul, B.act h i 0, B.act g _ _] at h1
  exact (B.coords_eq h1).1.symm

theorem s_mul (g h : G) (i : Fin k) : B.s (g * h) i = B.s g (B.τ h i) * B.s h i := by
  refine Equiv.ext fun j => ?_
  have h1 := B.act (g * h) i j
  rw [mul_smul, B.act h i j, B.act g _ _] at h1
  exact (B.coords_eq h1).2.symm


/-- The action of `g` on `Fin k → Fin 5`: coordinate `l` receives `s_g(τ_g⁻¹ l)` applied to the
value in coordinate `τ_g⁻¹ l`. -/
def actFun (g : G) (w : Fin k → Fin 5) : Fin k → Fin 5 :=
  fun l => B.s g ((B.τ g)⁻¹ l) (w ((B.τ g)⁻¹ l))

theorem actFun_one (w : Fin k → Fin 5) : B.actFun 1 w = w := by
  funext l
  simp [actFun, B.tau_one, B.s_one]

theorem actFun_mul (g h : G) (w : Fin k → Fin 5) :
    B.actFun (g * h) w = B.actFun g (B.actFun h w) := by
  funext l
  simp only [actFun]
  rw [B.tau_mul, B.s_mul, mul_inv_rev]
  simp [Perm.mul_apply]

/-- `G` acts on `Fin k → Fin 5`. -/
def mulAction : MulAction G (Fin k → Fin 5) where
  smul := B.actFun
  one_smul := B.actFun_one
  mul_smul := B.actFun_mul

theorem actFun_apply_tau (g : G) (w : Fin k → Fin 5) (l : Fin k) :
    B.actFun g w (B.τ g l) = B.s g l (w l) := by
  simp [actFun]

/-- The product structure on `Fin k → Fin 5`. -/
def prodStructure : @ProdStructure G (Fin k → Fin 5) _ B.mulAction k :=
  letI := B.mulAction
  { e := Equiv.refl _
    τ := B.τ
    s := B.s
    form := fun g z l => B.actFun_apply_tau g z l }

/-- **Primitivity of the action on `Fin k → Fin 5`.** -/
theorem isPreprimitive (i₀ : Fin k)
    (htop : ∀ i j : Fin k, ∃ g : G, B.τ g i = j)
    (hcoord : ∀ a ∈ alternatingGroup (Fin 5), ∃ g : G, B.τ g i₀ = i₀ ∧ B.s g i₀ = a)
    (hinert : ∃ g : G, ∃ c : Perm (Fin 5), c ≠ 1 ∧ B.τ g = 1 ∧ B.s g i₀ = c ∧
      ∀ l, l ≠ i₀ → B.s g l = 1) :
    letI := B.mulAction
    MulAction.IsPreprimitive G (Fin k → Fin 5) := by
  letI := B.mulAction
  exact isPreprimitive_of_prod B.prodStructure i₀ htop hcoord hinert



section Phi

variable [CharZero L] [DecidableEq L]

/-- The root `Φ_c(w) = Σ_i τ_c(ξ_{i,w_i})`, `τ_c(X) = Σ_{j=1}^d c^j X^j`. -/
def Phi (d : ℕ) (c : ℕ) (w : Fin k → Fin 5) : L :=
  ∑ i, ∑ j ∈ Finset.Icc 1 d, (c : L) ^ j * (B.ξ i (w i)) ^ j

/-- The `k`-set `{ξ_{i,w_i}}`. -/
def nu (w : Fin k → Fin 5) : Finset L := Finset.univ.image fun i => B.ξ i (w i)

theorem nu_card (w : Fin k → Fin 5) : (B.nu w).card = k := by
  rw [nu, Finset.card_image_of_injective _ (fun i i' h => (B.coords_eq h).1), Finset.card_univ,
    Fintype.card_fin]

theorem nu_injective : Function.Injective (B.nu (L := L) (k := k) (G := G)) := by
  intro w w' h
  funext i
  have hmem : B.ξ i (w i) ∈ B.nu w' := by rw [← h]; simp [nu]
  obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 hmem
  obtain ⟨rfl, h2⟩ := B.coords_eq hi'
  exact h2.symm

omit [CharZero L] in
theorem Phi_eq_phi (d c : ℕ) (w : Fin k → Fin 5) :
    B.Phi d c w = GaloisGroups.phi d (c : L) (B.nu w) := by
  rw [GaloisGroups.phi, nu, Finset.sum_image (fun i _ i' _ h => (B.coords_eq h).1)]
  rfl

/-- **E.6: the choice of `c`.** -/
theorem exists_Phi_injective :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 2 * k * ((5 ^ k).choose 2) + 1 ∧ Function.Injective (B.Phi (2 * k) c) := by
  obtain ⟨c, h1, h2, h3⟩ := GaloisGroups.exists_separating_nat (L := L) (X := Fin k → Fin 5)
    B.nu B.nu_injective (t := k) (d := 2 * k) B.nu_card le_rfl
  refine ⟨c, h1, ?_, ?_⟩
  · simpa [Fintype.card_fun, Fintype.card_fin] using h2
  · intro w w' h
    apply h3
    simp only [← B.Phi_eq_phi]
    exact h

/-- `Φ` is equivariant. -/
theorem Phi_smul (d c : ℕ) (g : G) (w : Fin k → Fin 5) :
    g • B.Phi d c w = B.Phi d c (B.actFun g w) := by
  have hc : ∀ n : ℕ, g • (n : L) = n := fun n => map_natCast (MulSemiringAction.toRingHom G L g) n
  have h1 : g • B.Phi d c w = ∑ i, ∑ j ∈ Finset.Icc 1 d,
      (c : L) ^ j * (B.ξ (B.τ g i) (B.s g i (w i))) ^ j := by
    simp only [Phi, Finset.smul_sum, smul_mul', smul_pow', hc, B.act]
  have h2 : B.Phi d c (B.actFun g w) = ∑ i, ∑ j ∈ Finset.Icc 1 d,
      (c : L) ^ j * (B.ξ (B.τ g i) (B.actFun g w (B.τ g i))) ^ j :=
    (Equiv.sum_comp (B.τ g) (fun l => ∑ j ∈ Finset.Icc 1 d,
      (c : L) ^ j * (B.ξ l (B.actFun g w l)) ^ j)).symm
  rw [h1, h2]
  simp only [B.actFun_apply_tau]
end Phi

end Blocks

end GaloisGroups.E2E.NumberTheory