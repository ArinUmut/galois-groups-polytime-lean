import Mathlib
import GaloisGroups.E2E.Interface.ClassicalDefs
import GaloisGroups.E2E.Classical.Orders
import GaloisGroups.E2E.Classical.OuterQuotient

/-!
# Element orders in the classical groups (WP-5; Proposition 4.9, inventory D.24)

* `orderOf_linearEquiv_le`: an element of `GL(V)`, `dim V = d ≥ 1`, `|K| = q`, has order at most
  `q^d - 1`. Its powers lie in `K[g]`, which by Cayley–Hamilton is the image of the polynomials of
  degree `< d` (`q^d` of them), and none of them is `0`.
* `orderOf_GammaL_le`: in `ΓL(V)` the order is at most `e (q^d - 1)`, `e = |Aut K|`
  (`g^m ∈ GL(V)` for `m` the order of `σ_g`).
* `orderOf_PGammaL_le`: the same bound in `PΓL(V)`.
* `orderOf_AGammaL_le`: in `AΓL(V)` the order is at most `p e (q^d - 1)`, `p = char K` (a power of
  `π` with trivial linear part is a translation, of order dividing `p`).
* `elementOrderBound_proof`: the contract `ElementOrderBound` (`κ ≤ n²` in Proposition 4.9).
-/

noncomputable section

namespace GaloisGroups.E2E

open Equiv Polynomial

open scoped LinearAlgebra.Projectivization

section GLOrd

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Nontrivial V]

/-- **Orders in `GL(V)`**: `ord(g) ≤ q^d - 1`. -/
theorem orderOf_linearEquiv_le (L : V ≃ₗ[K] V) :
    orderOf L + 1 ≤ Fintype.card K ^ Module.finrank K V := by
  classical
  set d := Module.finrank K V
  let f : Module.End K V := LinearEquiv.automorphismGroup.toLinearMapMonoidHom L
  have hord : orderOf f = orderOf L :=
    orderOf_injective _ (fun a b h => LinearEquiv.toLinearMap_injective h) L
  set χ := LinearMap.charpoly f
  have hχ : χ.Monic := LinearMap.charpoly_monic f
  have hχd : χ.degree = d := by
    rw [degree_eq_natDegree hχ.ne_zero, LinearMap.charpoly_natDegree]
  have hroot : aeval f χ = 0 := LinearMap.aeval_self_charpoly f
  have hpow : ∀ k : ℕ, aeval f (X ^ k %ₘ χ) = f ^ k := fun k => by
    rw [aeval_modByMonic_eq_self_of_root hroot, map_pow, aeval_X]
  have hmem : ∀ k : ℕ, X ^ k %ₘ χ ∈ degreeLT K d := fun k => by
    rw [mem_degreeLT, ← hχd]
    exact degree_modByMonic_lt _ hχ
  have hne : ∀ k : ℕ, f ^ k ≠ 0 := fun k h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have : (L ^ k) v = 0 := by
      have := LinearMap.congr_fun h v
      rw [← map_pow] at this
      exact this
    exact hv ((L ^ k).injective (this.trans (map_zero _).symm))
  let ψ : Option (Fin (orderOf f)) → degreeLT K d := fun o =>
    match o with
    | none => 0
    | some k => ⟨X ^ (k : ℕ) %ₘ χ, hmem k⟩
  have hψ : Function.Injective ψ := by
    rintro (_ | i) (_ | j) h
    · rfl
    · have := congrArg (fun p : degreeLT K d => aeval f (p : K[X])) h
      simp only [ψ, Submodule.coe_zero, map_zero] at this
      exact absurd (this.trans (hpow j)).symm (hne j)
    · have := congrArg (fun p : degreeLT K d => aeval f (p : K[X])) h
      simp only [ψ, Submodule.coe_zero, map_zero] at this
      exact absurd ((hpow i).symm.trans this) (hne i)
    · have := congrArg (fun p : degreeLT K d => aeval f (p : K[X])) h
      simp only [ψ] at this
      rw [hpow, hpow] at this
      exact congrArg some (Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 this))
  have : Finite (degreeLT K d) := Finite.of_equiv _ (degreeLTEquiv K d).toEquiv.symm
  have hcard := Nat.card_le_card_of_injective ψ hψ
  rw [Nat.card_eq_fintype_card (α := Option (Fin (orderOf f))), Fintype.card_option, Fintype.card_fin,
    Nat.card_congr (degreeLTEquiv K d).toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := K),
    Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin] at hcard
  rwa [← hord]

theorem orderOf_linearToPerm (L : V ≃ₗ[K] V) : orderOf (linearToPerm K V L) = orderOf L :=
  orderOf_injective _ (linearToPerm_injective K V) L

end GLOrd

section GammaL

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Nontrivial V]

/-- **Orders in `ΓL(V)`**: `ord(g) ≤ |Aut K| · (q^d - 1)`. -/
theorem orderOf_GammaL_le (g : GammaL K V) :
    orderOf g ≤ Nat.card (RingAut K) * (Fintype.card K ^ Module.finrank K V - 1) := by
  have : Finite V := Module.finite_of_finite K
  have : Finite (RingAut K) := Finite.of_injective (fun σ : RingAut K => (σ : K ≃ K))
    fun a b h => RingEquiv.ext fun x => congrArg (fun e : K ≃ K => e x) h
  set m := orderOf (gammaSigma K V g)
  have hm : gammaSigma K V (g ^ m) = 1 := by rw [map_pow, pow_orderOf_eq_one]
  obtain ⟨L, hL⟩ := (mem_ker_gammaSigma _).1 hm
  have h1 : orderOf (g ^ m) = orderOf L := by
    rw [← Subgroup.orderOf_coe, ← hL, orderOf_linearToPerm]
  have h2 := orderOf_linearEquiv_le L
  have hdvd : orderOf g ∣ m * orderOf (g ^ m) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, pow_orderOf_eq_one]
  have hm_le : m ≤ Nat.card (RingAut K) := orderOf_le_card
  have hpos : 0 < m * orderOf (g ^ m) :=
    Nat.mul_pos (orderOf_pos _) (orderOf_pos _)
  calc orderOf g ≤ m * orderOf (g ^ m) := Nat.le_of_dvd hpos hdvd
    _ ≤ Nat.card (RingAut K) * (Fintype.card K ^ Module.finrank K V - 1) := by
      rw [h1]
      exact Nat.mul_le_mul hm_le (by omega)

/-- **Orders in `PΓL(V)`**: `ord(π) ≤ |Aut K| · (q^d - 1)`. -/
theorem orderOf_PGammaL_le {π : Perm (ℙ K V)} (hπ : π ∈ PGammaL K V) :
    orderOf π ≤ Nat.card (RingAut K) * (Fintype.card K ^ Module.finrank K V - 1) := by
  have : Finite V := Module.finite_of_finite K
  rw [PGammaL_eq_range] at hπ
  obtain ⟨g, rfl⟩ := hπ
  exact (Nat.le_of_dvd (orderOf_pos g) (orderOf_map_dvd _ g)).trans (orderOf_GammaL_le g)

end GammaL

section Affine

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Nontrivial V]

theorem addRight_pow (b : V) (n : ℕ) : (Equiv.addRight b) ^ n = Equiv.addRight (n • b) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext x
    simp only [Perm.mul_apply, Equiv.coe_addRight, succ_nsmul]
    abel

/-- **Orders in `AΓL(V)`**: `ord(π) ≤ p · |Aut K| · (q^d - 1)` for `char K = p`. -/
theorem orderOf_AGammaL_le (p : ℕ) [CharP K p] (hp : 0 < p) (π : AGammaL K V) :
    orderOf π ≤ p * (Nat.card (RingAut K) * (Fintype.card K ^ Module.finrank K V - 1)) := by
  have : Finite V := Module.finite_of_finite K
  set m := orderOf (linHom π)
  have hm : linHom (π ^ m) = 1 := by rw [map_pow, pow_orderOf_eq_one]
  -- `π^m` is a translation
  have htr : ((π ^ m : AGammaL K V) : Perm V) = Equiv.addRight (((π ^ m : AGammaL K V) : Perm V) 0) := by
    have h := (mem_AGammaL_iff.1 (π ^ m).2).2
    have hl : linPerm ((π ^ m : AGammaL K V) : Perm V) = 1 := congrArg Subtype.val hm
    rw [hl] at h
    refine h.trans (Equiv.ext fun x => ?_)
    rw [affPerm_apply]
    rfl
  have hp1 : (π ^ m) ^ p = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, htr, addRight_pow]
    ext x
    simp [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p]
  have hdvd : orderOf π ∣ m * p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hp1]
  calc orderOf π ≤ m * p := Nat.le_of_dvd (Nat.mul_pos (orderOf_pos _) hp) hdvd
    _ = p * m := mul_comm _ _
    _ ≤ p * (Nat.card (RingAut K) * (Fintype.card K ^ Module.finrank K V - 1)) :=
      Nat.mul_le_mul_left _ (orderOf_GammaL_le _)

end Affine

/-! ### The contract `ElementOrderBound` -/

theorem elementOrderBound_proof (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 1 ≤ e) :
    (∀ d : ℕ, 3 ≤ d → ∀ g ∈ PGammaL (GaloisField p e) (Fin d → GaloisField p e),
      orderOf g * (p ^ e - 1) ^ 2 ≤ ((p ^ e) ^ d - 1) ^ 2) ∧
    (∀ a : ℕ, 1 ≤ a → ∀ g ∈ AGammaL (GaloisField p e) (Fin a → GaloisField p e),
      orderOf g ≤ ((p ^ e) ^ a) ^ 2) := by
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hq := fintype_card_galoisField' p e (by omega)
  have hA := card_ringAut_galoisField p (by omega : e ≠ 0)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
  have heq : e < p ^ e := lt_of_lt_of_le Nat.lt_two_pow_self hq2
  obtain ⟨r, hr⟩ : ∃ r, p ^ e = r + 1 := ⟨p ^ e - 1, by omega⟩
  refine ⟨fun d hd g hg => ?_, fun a ha g hg => ?_⟩
  · have : Nontrivial (Fin d → GaloisField p e) := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      infer_instance
    have h := orderOf_PGammaL_le hg
    rw [hA, hq, Module.finrank_fin_fun] at h
    rw [hr] at h ⊢
    rw [Nat.add_sub_cancel]
    have her : e ≤ r := by omega
    set N := (r + 1) ^ d - 1
    have hN : r * r * r ≤ N := by
      have h3 : (r + 1) ^ 3 ≤ (r + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
      have : r * r * r + 1 ≤ (r + 1) ^ 3 := by nlinarith
      omega
    calc orderOf g * r ^ 2 ≤ e * N * r ^ 2 := Nat.mul_le_mul_right _ h
      _ = N * (e * r ^ 2) := by ring
      _ ≤ N * (r * r * r) := by
        apply Nat.mul_le_mul_left
        calc e * r ^ 2 ≤ r * r ^ 2 := Nat.mul_le_mul_right _ her
          _ = r * r * r := by ring
      _ ≤ N * N := Nat.mul_le_mul_left _ hN
      _ = N ^ 2 := by ring
  · have : Nontrivial (Fin a → GaloisField p e) := by
      have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
      infer_instance
    have h := orderOf_AGammaL_le (K := GaloisField p e) p (by omega) ⟨g, hg⟩
    rw [← Subgroup.orderOf_coe] at h
    rw [hA, hq, Module.finrank_fin_fun] at h
    -- `p e ≤ p^e`
    have hpe : p * e ≤ p ^ e := by
      obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
      have h2f : f + 1 ≤ 2 ^ f := Nat.lt_two_pow_self
      have : 2 ^ f ≤ p ^ f := Nat.pow_le_pow_left hp2 f
      calc p * (f + 1) ≤ p * p ^ f := Nat.mul_le_mul_left _ (h2f.trans this)
        _ = p ^ (f + 1) := by ring
    calc orderOf g ≤ p * (e * ((p ^ e) ^ a - 1)) := h
      _ = (p * e) * ((p ^ e) ^ a - 1) := by ring
      _ ≤ p ^ e * (p ^ e) ^ a := Nat.mul_le_mul hpe (Nat.sub_le _ _)
      _ = (p ^ e) ^ (a + 1) := by ring
      _ ≤ (p ^ e) ^ (2 * a) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = ((p ^ e) ^ a) ^ 2 := by ring

end GaloisGroups.E2E

end
