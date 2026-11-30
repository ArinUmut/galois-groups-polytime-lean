import GaloisGroups.E2E.Geometry.Recognition

/-!
# Correctness of the recognition program (the contract `RecognitionSpec'`)

`classify`: for `G` meeting the hypotheses of Proposition 4.5 and orbit data of `G`, `recogLocal` returns
good generators. `recogProg_correct`: `RecAlg AB (recogProg progR progT)`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Polynomial MulAction

theorem classify (lit : Literature) (hOQ : OuterQuotientSpec) (hQF : QuadFormFacts)
    (hSG : SymplecticTransvectionsGenerate) {n : ℕ} [NeZero n]
    (G : Subgroup (Perm (Fin n))) (out3 : List (List (Finset (Fin n))))
    (outT3 : List (List (Fin 3 ↪ Fin n))) (outT4 : List (List (Fin 4 ↪ Fin n)))
    (hout : OrbitOK G out3) (h3 : TupOK G 3 outT3) (h4 : TupOK G 4 outT4)
    (h2tr : IsMultiplyPretransitive G (Fin n) 2) (h3tr : ¬ IsMultiplyPretransitive G (Fin n) 3)
    (hn : 3481 < n) (hG : n ^ 4 < Nat.card G) : GoodOut G (recogLocal n out3 outT3 outT4) := by
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hsp : SpTransPairs := spTransPairs_of_witt lit.wittSymplectic
  rcases prop45 lit.burnside lit.twoTransitiveList lit.hering gammaLOrderBound pGammaL2OrderBound
      hyperplanePointIso slTransIndepPairs G h2tr h3tr (by rw [hc]; exact hn)
      (by rw [hc]; exact hG) with ⟨p, hp, e, d, he, hd, ψ, hS, hA⟩ | ⟨p, hp, e, a, he, ha, hK, ι, hS, hA⟩ |
      ⟨p, hp, e, m, he, hm, -, B, hBa, hBn, ι, hS, hA⟩ | ⟨d, ε, hd, hε, ι, hGι⟩
  · exact recogLocal_P pslTransNoncollinear hOQ hout p he hd ψ hS hA
  · exact recogLocal_L slTransIndepPairs hOQ hout p he ha hK ι hS hA
  · have hq2 : 2 ≤ Nat.card (GaloisField p e) := Finite.one_lt_card
    by_cases hK : Nat.card (GaloisField p e) = 2
    · exact recogLocal_Y2 hsp hSG hout h3 h4 p hm hK hBa hBn ι hS hA
    · exact recogLocal_Y3 hsp hSG hout p hm (by omega) hBa hBn ι hS hA
  · exact recogLocal_Q lit.wittQuadratic hQF hSG hn hout h3 h4 hd hε ι hGι

theorem cost_helper (K0 t n I c : ℕ) (ht : 1 ≤ t) (hn : n ≤ I)
    (h : c ≤ K0 * (n ^ t + I + 2) ^ K0) : c ≤ (I + 2) ^ (K0 * (t + 1) + K0) := by
  set N := I + 2 with hN
  have hN2 : 2 ≤ N := by omega
  have h1 : n ^ t ≤ N ^ t := Nat.pow_le_pow_left (by omega) t
  have h2 : N ≤ N ^ t := Nat.le_self_pow (by omega) N
  have h3 : n ^ t + I + 2 ≤ N ^ (t + 1) := by
    calc n ^ t + I + 2 ≤ N ^ t + N ^ t := by omega
      _ = 2 * N ^ t := by ring
      _ ≤ N * N ^ t := Nat.mul_le_mul_right _ hN2
      _ = N ^ (t + 1) := by ring
  have h4 : (n ^ t + I + 2) ^ K0 ≤ N ^ ((t + 1) * K0) := by
    calc (n ^ t + I + 2) ^ K0 ≤ (N ^ (t + 1)) ^ K0 := Nat.pow_le_pow_left h3 K0
      _ = N ^ ((t + 1) * K0) := by rw [← pow_mul]
  have h5 : K0 ≤ N ^ K0 :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hN2 K0)
  calc c ≤ K0 * (n ^ t + I + 2) ^ K0 := h
    _ ≤ N ^ K0 * N ^ ((t + 1) * K0) := Nat.mul_le_mul h5 h4
    _ = N ^ (K0 * (t + 1) + K0) := by rw [← pow_add]; congr 1; ring

theorem natDegree_le_inSize (f : ℤ[X]) (a : List (ℚ × ℚ)) : f.natDegree ≤ inSize f a := by
  unfold inSize polySize
  have : ∑ _i ∈ Finset.range (f.natDegree + 1), 1 ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) :=
    Finset.sum_le_sum fun i _ => by unfold bitLen; omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
  omega

theorem recogProg_correct (AB : GOracle → Prop)
    (progR : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List (Finset (Fin f.natDegree)))))
    (progT : TupProg) (hR : OrbAlg AB progR) (hT : TupAlg AB progT) (hOQ : OuterQuotientSpec)
    (hQF : QuadFormFacts) (hSG : SymplecticTransvectionsGenerate) :
    RecAlg AB (recogProg progR progT) := by
  intro O hO
  refine ⟨fun lit f a ℓ hgood => ?_, fun hAB => ?_⟩
  · have hR1 := (hR O hO).1 f a ℓ 3 hgood
    have hT3 := (hT O hO).1 f a ℓ 3 hgood
    have hT4 := (hT O hO).1 f a ℓ 4 hgood
    have key : Prop45Hyp f ℓ → GoodOut (GalLab f ℓ) ((recogProg progR progT f a).run O) := by
      intro hP
      obtain ⟨hk2, hk3, hn, hG⟩ := hP
      haveI : NeZero f.natDegree := ⟨by omega⟩
      rw [recogProg_run]
      exact classify lit hOQ hQF hSG (GalLab f ℓ) _ _ _ ⟨hR1.1, hR1.2.2⟩ ⟨hT3.1, hT3.2⟩
        ⟨hT4.1, hT4.2⟩ ((isKTransitiveGal_iff ℓ 2).1 hk2)
        (fun h => hk3 ((isKTransitiveGal_iff ℓ 3).2 h)) hn hG
    refine ⟨fun hP => ?_, fun S A hrun hP => ?_⟩
    · obtain ⟨gS, gA, h, -⟩ := key hP
      exact ⟨(gS, gA), h⟩
    · obtain ⟨gS, gA, h, h1, h2, h3, h4⟩ := key hP
      rw [hrun] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨h1, h2, h3, h4.1, h4.2.1, h4.2.2⟩
  · obtain ⟨K1, h1⟩ := (hR O hO).2 hAB 3
    obtain ⟨K2, h2⟩ := (hT O hO).2 hAB 3
    obtain ⟨K3, h3⟩ := (hT O hO).2 hAB 4
    refine ⟨max (K1 * (3 + 1) + K1) (max (K2 * (3 + 1) + K2) (K3 * (4 + 1) + K3)) + 2, fun f a => ?_⟩
    rw [recogProg_cost]
    have hn := natDegree_le_inSize f a
    have c1 := cost_helper K1 3 f.natDegree (inSize f a) _ (by norm_num) hn (h1 f a)
    have c2 := cost_helper K2 3 f.natDegree (inSize f a) _ (by norm_num) hn (h2 f a)
    have c3 := cost_helper K3 4 f.natDegree (inSize f a) _ (by norm_num) hn (h3 f a)
    set N := inSize f a + 2 with hN
    set M := max (K1 * (3 + 1) + K1) (max (K2 * (3 + 1) + K2) (K3 * (4 + 1) + K3)) with hM
    have hN2 : 2 ≤ N := by omega
    have hN1 : 1 ≤ N := by omega
    have e1 : N ^ (K1 * (3 + 1) + K1) ≤ N ^ M := Nat.pow_le_pow_right hN1 (le_max_left _ _)
    have e2 : N ^ (K2 * (3 + 1) + K2) ≤ N ^ M :=
      Nat.pow_le_pow_right hN1 ((le_max_left _ _).trans (le_max_right _ _))
    have e3 : N ^ (K3 * (4 + 1) + K3) ≤ N ^ M :=
      Nat.pow_le_pow_right hN1 ((le_max_right _ _).trans (le_max_right _ _))
    have hsum : (progR f a 3).cost O + (progT f a 3).cost O + (progT f a 4).cost O ≤ 3 * N ^ M := by
      omega
    have h3N : 3 * N ^ M ≤ N ^ (M + 2) := by
      calc 3 * N ^ M ≤ N ^ 2 * N ^ M := Nat.mul_le_mul_right _ (by nlinarith)
        _ = N ^ (M + 2) := by ring
    calc _ ≤ N ^ (M + 2) := hsum.trans h3N
      _ ≤ (M + 2) * N ^ (M + 2) := Nat.le_mul_of_pos_left _ (by omega)

end GaloisGroups.E2E.Geometry