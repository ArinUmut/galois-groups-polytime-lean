import GaloisGroups.E2E.Geometry.DispatchCorrect2
import GaloisGroups.E2E.Geometry.QBranch
import GaloisGroups.E2E.Geometry.QGen3

/-!
# The dispatcher on family (Q) (step 4)

`recogLocal_Q`: the dispatcher routes (Q) to `qGens` (`C_* = ∅`, `n` not a power of two); the pair-class
involutions generate `G` by `qGens_generate`, and the output is `(G, G)`. The hypothesis `3481 < n` of
Proposition 4.5 gives `d ≥ 4`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

theorem not_pow2_of_odd_factor {a b j : ℕ} (ha : 0 < a) (hb : 3 ≤ b) (hodd : b % 2 = 1)
    (h : a * b = 2 ^ j) : False := by
  have hdvd : b ∣ 2 ^ j := ⟨a, by rw [← h]; ring⟩
  obtain ⟨i, hi, hbi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp at hbi; omega
  · have : 2 ∣ b := by rw [hbi]; exact dvd_pow_self 2 (by omega)
    omega

variable {n : ℕ} [NeZero n] {G : Subgroup (Perm (Fin n))}
  {out3 : List (List (Finset (Fin n)))} {outT3 : List (List (Fin 3 ↪ Fin n))}
  {outT4 : List (List (Fin 4 ↪ Fin n))}

theorem recogLocal_Q (hW : WittQuadraticChar2) (hQF : QuadFormFacts)
    (hSG : SymplecticTransvectionsGenerate) (hn : 3481 < n)
    (hout : OrbitOK G out3) (h3 : TupOK G 3 outT3) (h4 : TupOK G 4 outT4) {d : ℕ} {ε : ℤ}
    (hd : 3 ≤ d) (hε : ε = 1 ∨ ε = -1) (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε)
    (hG : tr ι G = Sp2dOmega d ε) : GoodOut G (recogLocal n out3 outT3 outT4) := by
  have hNE : cstarNEB out3 = false :=
    cstar_empty_to_false hout fun s => cstar_empty_Q hW hd hε ι hG s
  have hcardn : n = Nat.card (OmegaEps (stdSympF2 d) d ε) := by
    rw [← Nat.card_congr ι]; simp
  have hpow : isPow2 n = false := by
    unfold isPow2
    simp only [decide_eq_false_iff_not]
    intro hp
    obtain ⟨hp1, hp2, -⟩ := hQF d (by omega)
    have h2d : 8 ≤ 2 ^ d := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    have hev : 2 ^ d % 2 = 0 := by
      have : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      omega
    rcases hε with rfl | rfl
    · rw [hp1] at hcardn
      exact not_pow2_of_odd_factor (a := 2 ^ (d - 1)) (b := 2 ^ d + 1) (j := Nat.log 2 n)
        (by positivity) (by omega) (by omega) (by rw [hp, hcardn])
    · rw [hp2] at hcardn
      exact not_pow2_of_odd_factor (a := 2 ^ (d - 1)) (b := 2 ^ d - 1) (j := Nat.log 2 n)
        (by positivity) (by omega) (by omega) (by rw [hp, hcardn])
  have hd4 : 4 ≤ d := by
    by_contra hlt
    obtain rfl : d = 3 := by omega
    obtain ⟨hp1, hp2, -⟩ := hQF 3 (by omega)
    rcases hε with rfl | rfl
    · rw [hp1] at hcardn; norm_num at hcardn; omega
    · rw [hp2] at hcardn; norm_num at hcardn; omega
  have hgen := qGens_generate hd4 hε ι hG h3 h4 hSG
  refine ⟨qGens outT3 outT4, qGens outT3 outT4, ?_, ?_, ?_, ?_, ?_⟩
  · unfold recogLocal
    rw [dif_neg (NeZero.ne n)]
    simp [hNE, hpow]
  · rw [hgen]
  · rw [hgen, Subgroup.subgroupOf_self]; exact inferInstance
  · rw [hgen]
  · rw [hgen]; exact goodPair_self G (NeZero.one_le)

end GaloisGroups.E2E.Geometry
