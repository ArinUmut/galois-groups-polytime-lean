import GaloisGroups.E2E.Classical.ElementOrders
import GaloisGroups.E2E.Classical.ContractsWP5
import GaloisGroups.E2E.Classical.QuadFormsAction
import GaloisGroups.E2E.Geometry.Families

/-!
# Element-order bounds for the model group `A`

`ModelOK` requires every element of `A` to have order at most `n²`. For family (P) this follows
from the literature bound `ElementOrderBound` (`Classical/ElementOrders.lean`) and
`Projectivization.card'`.
-/

open Polynomial Equiv

open scoped LinearAlgebra.Projectivization

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

/-- **Family (P): every element of `tr ψ.symm PΓL_d(q)` has order at most `n²`,** where
`n = |ℙ(F_q^d)|`. -/
theorem orderOf_mem_tr_PGammaL_le {p e d n : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 3 ≤ d)
    (ψ : Fin n ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e))
    {π : Perm (Fin n)}
    (hπ : π ∈ tr ψ.symm (PGammaL (GaloisField p e) (Fin d → GaloisField p e))) :
    orderOf π ≤ n ^ 2 := by
  have hσ : ψ.permCongr π ∈ PGammaL (GaloisField p e) (Fin d → GaloisField p e) :=
    (mem_tr).1 hπ
  have hord := (elementOrderBound p e he).1 d hd (ψ.permCongr π) hσ
  have ho : orderOf (ψ.permCongr π) = orderOf π := by
    simpa using MulEquiv.orderOf_eq (Equiv.permCongrHom ψ) π
  rw [ho] at hord
  have hcard := Projectivization.card' (GaloisField p e) (Fin d → GaloisField p e)
  have hV : Nat.card (Fin d → GaloisField p e) = (p ^ e) ^ d := by
    rw [Nat.card_fun]
    simp [GaloisField.card p e (by omega)]
  have hnP : n = Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) := by
    rw [← Nat.card_fin n, Nat.card_congr ψ]
  have hcardK : Nat.card (GaloisField p e) = p ^ e := GaloisField.card p e (by omega)
  rw [hV, hcardK] at hcard
  rw [← hnP] at hcard
  have hsub : (p ^ e) ^ d - 1 = n * (p ^ e - 1) := by omega
  have hq2 : 2 ≤ p ^ e := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
      _ ≤ p ^ e := Nat.pow_le_pow_left hp2 e
  have hpos : 0 < p ^ e - 1 := by omega
  have hsq : ((p ^ e) ^ d - 1) ^ 2 = n ^ 2 * (p ^ e - 1) ^ 2 := by
    rw [hsub]
    ring
  rw [hsq] at hord
  exact le_of_mul_le_mul_right hord (by positivity)

/-- **Family (L): every element of `tr ψ.symm AΓL_a(q)` has order at most `n²`,** where
`n = q^a`. -/
theorem orderOf_mem_tr_AGammaL_le {p e a n : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha : 3 ≤ a)
    (ψ : Fin n ≃ (Fin a → GaloisField p e))
    {π : Perm (Fin n)}
    (hπ : π ∈ tr ψ.symm (AGammaL (GaloisField p e) (Fin a → GaloisField p e))) :
    orderOf π ≤ n ^ 2 := by
  have hσ : ψ.permCongr π ∈ AGammaL (GaloisField p e) (Fin a → GaloisField p e) :=
    (mem_tr).1 hπ
  have ho : orderOf (ψ.permCongr π) = orderOf π := by
    simpa using MulEquiv.orderOf_eq (Equiv.permCongrHom ψ) π
  rw [← ho]
  haveI : NeZero e := ⟨by omega⟩
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  haveI : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  have hb := orderOf_AGammaL_le (K := GaloisField p e) (V := Fin a → GaloisField p e) (p := p)
    (Fact.out : p.Prime).pos ⟨ψ.permCongr π, hσ⟩
  have hcardK : Nat.card (GaloisField p e) = p ^ e := GaloisField.card p e (by omega)
  have hcardF : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card, hcardK]
  have hfin : Module.finrank (GaloisField p e) (Fin a → GaloisField p e) = a :=
    Module.finrank_fin_fun (GaloisField p e)
  have hRa : Nat.card (RingAut (GaloisField p e)) = e := card_ringAut_galoisField p (by omega)
  rw [hcardF, hfin, hRa] at hb
  have hn : n = (p ^ e) ^ a := by
    calc n = Nat.card (Fin n) := (Nat.card_fin n).symm
      _ = Nat.card (Fin a → GaloisField p e) := Nat.card_congr ψ
      _ = Nat.card (GaloisField p e) ^ Nat.card (Fin a) := Nat.card_fun
      _ = (p ^ e) ^ a := by rw [hcardK, Nat.card_fin]
  set q := p ^ e with hq
  have hb' : orderOf (ψ.permCongr π) ≤ p * (e * (q ^ a - 1)) := by
    simpa [hq] using hb
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
      _ ≤ p ^ e := Nat.pow_le_pow_left hp2 e
  have hp_le : p ≤ q := by
    rw [hq]
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have he_le : e ≤ q := by
    have h1 : e ≤ 2 ^ e - 1 := by
      have := Nat.lt_two_pow_self (n := e)
      omega
    have h2 : 2 ^ e ≤ q := by
      rw [hq]
      exact Nat.pow_le_pow_left hp2 e
    omega
  have hq2a : q ^ 2 ≤ q ^ a := Nat.pow_le_pow_right (by omega) (by omega)
  calc orderOf (ψ.permCongr π) ≤ p * (e * (q ^ a - 1)) := hb'
    _ ≤ q * (q * q ^ a) := by
        have h1 : p * (e * (q ^ a - 1)) ≤ q * (q * (q ^ a - 1)) := by gcongr
        have h2 : q * (q * (q ^ a - 1)) ≤ q * (q * q ^ a) := by
          gcongr
          exact Nat.sub_le _ _
        exact h1.trans h2
    _ = q ^ (a + 2) := by ring
    _ ≤ q ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (q ^ a) ^ 2 := by rw [pow_mul]; ring
    _ = n ^ 2 := by rw [hn, hq]

/-- **Family (Y): every element of `tr ψ.symm AΓSp(B)` has order at most `n²`,** where `n = q^m`.
The bound follows from `AΓSp ≤ AΓL` and the affine bound. -/
theorem orderOf_mem_tr_AGammaSp_le {p e m n : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hm : 4 ≤ m)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e))
    (ψ : Fin n ≃ (Fin m → GaloisField p e))
    {π : Perm (Fin n)}
    (hπ : π ∈ tr ψ.symm (AGammaSp (GaloisField p e) B)) :
    orderOf π ≤ n ^ 2 := by
  have hσ : ψ.permCongr π ∈ AGammaSp (GaloisField p e) B := (mem_tr).1 hπ
  have hle : AGammaSp (GaloisField p e) B ≤
      AGammaL (GaloisField p e) (Fin m → GaloisField p e) :=
    affineImage_mono (fun _ hg => GammaSp_add (GaloisField p e) B hg)
      (fun _ hg => GammaL_add (GaloisField p e) (Fin m → GaloisField p e) hg)
      (GaloisGroups.E2E.Geometry.GammaSp_le_GammaL (GaloisField p e) B)
  have hπ' : π ∈ tr ψ.symm (AGammaL (GaloisField p e) (Fin m → GaloisField p e)) :=
    (mem_tr).2 (hle hσ)
  exact orderOf_mem_tr_AGammaL_le he (by omega) ψ hπ'

/-- **Family (Q): every element of `tr ψ.symm Sp_{2d}(2)` on `Ω^ε` has order at most `n²`,** where
`n = |Ω^ε|`. An element is induced by a symplectic linear map, whose order is at most `2^{2d}-1`, and
`2^d ≤ n`. -/
theorem orderOf_mem_tr_Sp2dOmega_le {d : ℕ} {ε : ℤ} {n : ℕ}
    (hd : 3 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (ψ : Fin n ≃ OmegaEps (stdSympF2 d) d ε)
    {π : Perm (Fin n)} (hπ : π ∈ tr ψ.symm (Sp2dOmega d ε)) :
    orderOf π ≤ n ^ 2 := by
  have hσ : ψ.permCongr π ∈ Sp2dOmega d ε := (mem_tr).1 hπ
  have ho : orderOf (ψ.permCongr π) = orderOf π := by
    simpa using MulEquiv.orderOf_eq (Equiv.permCongrHom ψ) π
  rw [← ho]
  obtain ⟨g, hg⟩ : ∃ g : sympPerms d, omegaAct d ε g = ψ.permCongr π := by
    have hmem : ψ.permCongr π ∈ (omegaAct d ε).range := by
      rw [range_omegaAct]
      exact hσ
    exact MonoidHom.mem_range.1 hmem
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hdiv : orderOf (ψ.permCongr π) ∣ orderOf g := by
    rw [← hg]
    exact orderOf_map_dvd (omegaAct d ε) g
  have hle1 : orderOf (ψ.permCongr π) ≤ orderOf g :=
    Nat.le_of_dvd (orderOf_pos g) hdiv
  have hg_bound : orderOf (g : Perm (V2 d)) ≤ 2 ^ (2 * d) - 1 := by
    have hL := orderOf_linearEquiv_le (K := ZMod 2) (V := V2 d)
      (linOfAdd (g : Perm (V2 d)) g.2.1)
    have hoL : orderOf (linOfAdd (g : Perm (V2 d)) g.2.1) = orderOf (g : Perm (V2 d)) := by
      rw [← orderOf_linearToPerm]
      rfl
    rw [hoL] at hL
    have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    have hfin : Module.finrank (ZMod 2) (V2 d) = 2 * d := by
      simp [V2, Module.finrank_prod, two_mul]
    rw [hcard, hfin] at hL
    omega
  have hg_bound' : orderOf g ≤ 2 ^ (2 * d) - 1 := by
    rw [← Subgroup.orderOf_coe]
    exact hg_bound
  have hn : n = Nat.card (OmegaEps (stdSympF2 d) d ε) := by
    rw [← Nat.card_fin n, Nat.card_congr ψ]
  have hnd : 2 ^ d ≤ n := by
    rw [hn]
    rcases hε with rfl | rfl
    · rw [card_omegaPlus (by omega)]
      have h2 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
      calc 2 ^ d = 1 * 2 ^ d := (one_mul _).symm
        _ ≤ 2 ^ (d - 1) * 2 ^ d := Nat.mul_le_mul_right _ h2
        _ ≤ 2 ^ (d - 1) * (2 ^ d + 1) := Nat.mul_le_mul_left _ (Nat.le_add_right _ 1)
    · rw [card_omegaMinus (by omega)]
      have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
        rw [← Nat.pow_succ']
        congr 1
        omega
      have h2 : 2 ≤ 2 ^ (d - 1) := by
        calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsub : 2 ^ (d - 1) ≤ 2 ^ d - 1 := by omega
      calc 2 ^ d = 2 * 2 ^ (d - 1) := h2d
        _ = 2 ^ (d - 1) * 2 := by ring
        _ ≤ 2 ^ (d - 1) * 2 ^ (d - 1) := by nlinarith
        _ ≤ 2 ^ (d - 1) * (2 ^ d - 1) := Nat.mul_le_mul_left _ hsub
  have hnd2 : 2 ^ (2 * d) ≤ n ^ 2 := by
    have h2 : 2 ^ (2 * d) = (2 ^ d) ^ 2 := by
      rw [show 2 * d = d * 2 by omega, pow_mul]
    calc 2 ^ (2 * d) = (2 ^ d) ^ 2 := h2
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hnd 2
  calc orderOf (ψ.permCongr π) ≤ orderOf g := hle1
    _ ≤ 2 ^ (2 * d) - 1 := hg_bound'
    _ ≤ 2 ^ (2 * d) := Nat.sub_le _ _
    _ ≤ n ^ 2 := hnd2

end GaloisGroups.E2E.OuterSubs
