import Mathlib
import GaloisGroups.E2E.Core.SymPolyErr
import GaloisGroups.E2E.Core.ResolventInt
import GaloisGroups.E2E.Core.MatchLabel

/-!
# The integer polynomial of a Galois-stable family of expressions (B.6–B.8, `SymPolySpec`)

`symPolyP f a E` computes approximations of the labelled roots to `P = symExp M Δ s` bits
(`M = |E|`, `Δ = Σ_j mvSize E_j`, `s = size f`), evaluates every `E_j` exactly at these
approximations, multiplies out `∏_j (X - ẽ_j)` over `ℚ(i)` and rounds the real parts of the
coefficients. When the multiset of values `{E_j(α)}` is `G`-stable, the result is the integer
polynomial `∏_j (X - E_j(α))` (`symPoly_spec`); the cost is polynomial in
`n + size f + size a + Σ mvSize E_j` (`symPoly_cost`). Together: `SymPolySpec` under the
answer-size hypothesis (`symPolySpecA`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

/-- The precision of `symPolyP`. -/
def symPrec (f : ℤ[X]) (E : List (MvPolynomial (Fin f.natDegree) ℤ)) : ℕ :=
  symExp E.length (E.map mvSize).sum (polySize f)

/-- **The program of `SymPolySpec`.**

Uncharged local steps: as `evalMvP`; this program for `MvPolynomial` expressions is not computable, and `symPolySLPP` is its computable form for straight-line expressions. -/
def symPolyP (f : ℤ[X]) (a : List (ℚ × ℚ)) (E : List (MvPolynomial (Fin f.natDegree) ℤ)) :
    GProg ℤ[X] := do
  let c ← labApproxP f a (symPrec f E)
  let vals ← E.mapM fun Ej => evalMvP (fun i => c.getD i (0, 0)) Ej
  let pc ← prodLinP vals
  let zs ← roundListP pc
  pure (intPoly zs)

variable {O : GOracle}

theorem run_symPolyP (hO : Level0Spec O) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (E : List (MvPolynomial (Fin f.natDegree) ℤ)) :
    (symPolyP f a E).run O = intPoly ((prodLin (E.map fun Ej =>
      (evalMvP (fun i => ((labApproxP f a (symPrec f E)).run O).getD i (0, 0)) Ej).run O)).map
        fun z => round z.1) := by
  simp only [symPolyP, Prog.run_bind, Prog.run_mapM, run_prodLinP hO, run_roundListP hO,
    Prog.run_pure']

theorem list_prod_eq_fin_prod {β : Type*} [CommMonoid β] {γ : Type*} (l : List γ) (g : γ → β) :
    (l.map g).prod = ∏ i : Fin l.length, g l[i] := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    change _ = ∏ i : Fin (l.length + 1), g (x :: l)[i]
    rw [Fin.prod_univ_succ]
    simp

theorem mvSize_le_sum {n : ℕ} {E : List (MvPolynomial (Fin n) ℤ)} {Ej : MvPolynomial (Fin n) ℤ}
    (h : Ej ∈ E) : mvSize Ej ≤ (E.map mvSize).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

/-- **Correctness of `symPolyP`.** -/
theorem symPoly_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (E : List (MvPolynomial (Fin f.natDegree) ℤ))
    (hstab : ∀ π ∈ GalLab f ℓ, (E.map fun Ej => exprVal ℓ (MvPolynomial.rename π Ej) :
      Multiset ℂ) = (E.map (exprVal ℓ) : Multiset ℂ)) :
    ((symPolyP f a E).run O).map (Int.castRingHom ℂ) =
      (E.map fun Ej => X - C (exprVal ℓ Ej)).prod := by
  have ⟨hm, hirr, _, _⟩ := hg
  have hsep : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  obtain ⟨R, -, hR⟩ := exists_int_poly_of_stable hm hsep ℓ E hstab
  set P := symPrec f E
  set c := (labApproxP f a P).run O
  obtain ⟨-, hc⟩ := labApprox_spec hO hg P
  set x' : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  set vals := E.map fun Ej => (evalMvP x' Ej).run O
  rw [run_symPolyP hO, intPoly_round_eq, length_prodLin, List.length_map, Nat.add_sub_cancel,
    cpoly_prodLin]
  -- the products as products over `Fin M`
  set M := E.length
  set Δ := (E.map mvSize).sum
  set s := polySize f
  set e : Fin M → ℂ := fun i => exprVal ℓ E[i]
  set e' : Fin M → ℂ := fun i => MvPolynomial.aeval (fun k => toC (x' k)) E[i]
  have hval : (vals.map fun z => X - C (toC z)).prod = ∏ i ∈ Finset.univ, (X - C (e' i)) := by
    rw [List.map_map, list_prod_eq_fin_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Function.comp, e']
    rw [toC_run_evalMvP hO]
  have hRf : R.map (Int.castRingHom ℂ) = ∏ i ∈ Finset.univ, (X - C (e i)) := by
    rw [hR, list_prod_eq_fin_prod]
  rw [hval]
  have hcard : (Finset.univ : Finset (Fin M)).card = M := by simp
  have hbnd : ∀ i ∈ (Finset.univ : Finset (Fin M)), ‖e i‖ ≤ 2 ^ (Δ * (s + 2)) := by
    intro i _
    have hΔi : mvSize E[i] ≤ Δ := mvSize_le_sum (List.getElem_mem i.2)
    have h := norm_aeval_le E[i] (R := 2 ^ s) (one_le_pow₀ (by norm_num))
      fun k => norm_root_le hm (ℓ k).2
    refine h.trans ?_
    calc (4 : ℝ) ^ mvSize E[i] * (2 ^ s) ^ mvSize E[i] = 2 ^ (mvSize E[i] * (s + 2)) := by
          rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (Δ * (s + 2)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔi)
  have herr : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      ‖e' i - e i‖ ≤ ((2 : ℝ) ^ P)⁻¹ * 2 ^ (Δ * (s + 4)) := by
    intro i _
    have hΔi : mvSize E[i] ≤ Δ := mvSize_le_sum (List.getElem_mem i.2)
    have hδ1 : ((2 : ℝ) ^ P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hxy : ∀ k, ‖toC (x' k) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ P)⁻¹ := fun k => by
      have := (hc k).le
      rwa [zpow_neg, zpow_natCast] at this
    have h := norm_aeval_sub_le E[i] (R := 2 ^ s) (one_le_pow₀ (by norm_num)) (by positivity)
      hδ1 (fun k => norm_root_le hm (ℓ k).2) hxy
    refine h.trans ((err_le _ s (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ hΔi)) (by positivity)
  have hsmall := rounding_condition M Δ s P le_rfl
  rw [← hcard] at hsmall
  have key := roundPoly_prod_eq Finset.univ e e' hRf (by positivity) (by positivity) hbnd herr
    hsmall
  rw [hcard] at key
  rw [key, hR]
/-! ### Sizes of the intermediate values -/

theorem small_of_den_dvd (q : ℚ) {D : ℕ} (h : q.den ∣ D) : Small D 1 (ratSize q) q := by
  obtain ⟨m, hm⟩ := h
  refine ⟨⟨q.num * m, ?_⟩, ?_⟩
  · rw [pow_one, hm]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  · have := abs_le_two_pow_ratSize q
    exact_mod_cast this

theorem cSmall_run_evalMvP (hO : Level0Spec O) {n D W : ℕ} {x : Fin n → ℚ × ℚ}
    (hx : ∀ i, CSmall D 1 W (x i)) (E : MvPolynomial (Fin n) ℤ) :
    CSmall D (mvSize E) (mvSize E * (W + 3)) ((evalMvP x E).run O) := by
  have hrun : (evalMvP x E).run O =
      E.support.toList.foldl (fun acc s => cadd acc (monoVal x s (E.coeff s))) (0, 0) := by
    rw [evalMvP, run_foldlM]
    congr 1
    funext acc s
    simp only [Prog.run_bind, run_monoP hO, run_caddP hO]
  rw [hrun]
  set Δ := mvSize E with hΔ
  have key : ∀ (l : List (Fin n →₀ ℕ)) (acc : ℚ × ℚ) (j : ℕ), (∀ s ∈ l, s ∈ E.support) →
      CSmall D Δ (Δ * (W + 2) + j) acc →
      CSmall D Δ (Δ * (W + 2) + j + l.length)
        (l.foldl (fun acc s => cadd acc (monoVal x s (E.coeff s))) acc) := by
    intro l
    induction l with
    | nil => intro acc j _ h; simpa using h
    | cons s l ih =>
      intro acc j hl hacc
      have hmono := cSmall_monoVal hx E (hl s List.mem_cons_self)
      rw [← hΔ] at hmono
      rw [List.foldl_cons]
      have h1 := ih _ (j + 1) (fun s hs => hl s (List.mem_cons_of_mem _ hs))
        (hacc.cadd (hmono.mono le_rfl (by omega : Δ * (W + 2) ≤ Δ * (W + 2) + j)))
      refine h1.mono le_rfl (by simp; omega)
  have h := key E.support.toList (0, 0) 0 (fun s hs => Finset.mem_toList.1 hs)
    ⟨small_zero _ _ _, small_zero _ _ _⟩
  refine h.mono le_rfl ?_
  rw [Finset.length_toList]
  have := card_support_le_mvSize E
  rw [← hΔ] at this
  nlinarith

theorem cSmall_mulLinAux {D Kd Me kp mp : ℕ} {e : ℚ × ℚ} (he : CSmall D Kd Me e) :
    ∀ prev l, CSmall D kp mp prev → (∀ q ∈ l, CSmall D kp mp q) →
      ∀ r ∈ mulLinAux e prev l, CSmall D (kp + Kd) (mp + Me + 2) r
  | prev, [], hprev, _, r, hr => by
    simp only [mulLinAux, List.mem_singleton] at hr
    subst hr
    exact hprev.mono (by omega) (by omega)
  | prev, q :: qs, hprev, hl, r, hr => by
    simp only [mulLinAux, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact (hprev.mono (Nat.le_add_right kp Kd) (by omega : mp ≤ mp + Me + 1)).csub
        ((he.cmul (hl q List.mem_cons_self)).mono (by omega) (by omega))
    · exact cSmall_mulLinAux he q qs (hl q List.mem_cons_self)
        (fun r hr => hl r (List.mem_cons_of_mem q hr)) r hr

theorem cSmall_prodLin {D Kd Me : ℕ} (es : List (ℚ × ℚ)) (hes : ∀ e ∈ es, CSmall D Kd Me e) :
    ∀ q ∈ prodLin es, CSmall D (es.length * Kd) (1 + es.length * (Me + 2)) q := by
  have key : ∀ (l : List (ℚ × ℚ)) (p : List (ℚ × ℚ)) (j : ℕ), (∀ e ∈ l, CSmall D Kd Me e) →
      (∀ q ∈ p, CSmall D (j * Kd) (1 + j * (Me + 2)) q) →
      ∀ q ∈ l.foldl mulLin p, CSmall D ((j + l.length) * Kd) (1 + (j + l.length) * (Me + 2)) q := by
    intro l
    induction l with
    | nil => intro p j _ hp; simpa using hp
    | cons e l ih =>
      intro p j hl hp q hq
      rw [List.foldl_cons] at hq
      have h1 := ih (mulLin p e) (j + 1) (fun e he => hl e (List.mem_cons_of_mem _ he))
        (fun r hr => (cSmall_mulLinAux (hl e List.mem_cons_self) (0, 0) p
          ⟨small_zero _ _ _, small_zero _ _ _⟩ hp r hr).mono (by ring_nf; omega)
            (by ring_nf; omega)) q hq
      simp only [List.length_cons]
      exact h1.mono (by ring_nf; omega) (by ring_nf; omega)
  intro q hq
  have := key es [(1, 0)] 0 hes (fun q hq => by
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨⟨⟨1, by simp⟩, by simp⟩, small_zero _ _ _⟩) q hq
  simpa using this

/-! ### Cost -/

theorem evalSize_mono {Δ Δ' W W' d d' : ℕ} (h1 : Δ ≤ Δ') (h2 : W ≤ W') (h3 : d ≤ d') :
    evalSize Δ W d ≤ evalSize Δ' W' d' := by
  unfold evalSize
  have : Δ * (W + 3) ≤ Δ' * (W' + 3) := Nat.mul_le_mul h1 (by omega)
  have : (Δ + 1) * d ≤ (Δ' + 1) * d' := Nat.mul_le_mul (by omega) h3
  omega

theorem prodSize_mono {M M' K K' Me Me' d d' : ℕ} (h1 : M ≤ M') (h2 : K ≤ K') (h3 : Me ≤ Me')
    (h4 : d ≤ d') : prodSize M K Me d ≤ prodSize M' K' Me' d' := by
  unfold prodSize
  have : M * (Me + 2) ≤ M' * (Me' + 2) := Nat.mul_le_mul h1 (by omega)
  have : (M + 1) * K * d ≤ (M' + 1) * K' * d' :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h4
  omega

theorem symExp_mono {M M' Δ Δ' s s' : ℕ} (h1 : M ≤ M') (h2 : Δ ≤ Δ') (h3 : s ≤ s') :
    symExp M Δ s ≤ symExp M' Δ' s' := by
  unfold symExp
  have e1 : Δ * (s + 2) ≤ Δ' * (s' + 2) := Nat.mul_le_mul h2 (by omega)
  have e2 : (M + 1) * (Δ * (s + 2) + 3) ≤ (M' + 1) * (Δ' * (s' + 2) + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e3 : Δ * (s + 4) ≤ Δ' * (s' + 4) := Nat.mul_le_mul h2 (by omega)
  omega

theorem length_le_mvSize_sum {n : ℕ} (E : List (MvPolynomial (Fin n) ℤ)) :
    E.length ≤ (E.map mvSize).sum := by
  induction E with
  | nil => simp
  | cons Ej E ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : 1 ≤ mvSize Ej := by unfold mvSize; omega
    omega

theorem den_le_two_pow (q : ℚ) : q.den ≤ 2 ^ ratSize q := by
  have := den_le_two_pow_ratSize q
  exact_mod_cast this

/-- **Cost of `symPolyP`.** -/
theorem symPoly_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a E, (symPolyP f a E).cost O ≤
      K * (f.natDegree + inSize f a + (E.map mvSize).sum + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let SP : ℕ → ℕ := fun X => symExp X X X
  let E' : ℕ → ℕ := fun X => (X + SP X) + matchExp (X + SP X) (X + SP X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let d : ℕ → ℕ := fun X => 2 * W X * X
  let S : ℕ → ℕ := fun X => evalSize X (W X) (d X) + prodSize X X (X * (W X + 3)) (d X) +
    (1 + X * (X * (W X + 3) + 2) + 2 * (X * X * d X) + 4)
  let Q : ℕ → ℕ := fun X => X * (6 * X + 2) + X * (8 * (X + 1)) + X + 1
  let G : ℕ → ℕ := fun X => K₁ * (X + SP X + 2) ^ K₁ + Q X * (K₀ * (S X + 2) ^ K₀)
  have hSP : PolyB SP := by
    have := polyB_add (polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
      (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 2))) (polyB_const 3)))
      (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 4)))) (polyB_const 2)
    exact polyB_mono this fun X => by simp only [SP, symExp]; omega
  have hXS : PolyB fun X => X + SP X := polyB_add polyB_id hSP
  have hE' : PolyB E' := polyB_add (polyB_add hXS (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + SP X) polyB_matchExp hXS)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hd : PolyB d := polyB_mul (polyB_mul (polyB_const 2) hW) polyB_id
  have hS : PolyB S := by
    refine polyB_add (polyB_add ?_ ?_) ?_
    · exact polyB_mono (polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add
        (polyB_mul polyB_id (polyB_add hW (polyB_const 3))) hW) (polyB_mul (polyB_const 2)
        (polyB_mul (polyB_add polyB_id (polyB_const 1)) hd))) (polyB_const 4))) fun X => le_rfl
    · exact polyB_mono (polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add (polyB_add
        (polyB_add (polyB_const 1) (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id
          (polyB_add hW (polyB_const 3))) (polyB_const 2)))) (polyB_mul polyB_id
          (polyB_add hW (polyB_const 3)))) (polyB_const 1)) (polyB_mul (polyB_const 2)
          (polyB_mul (polyB_mul (polyB_add polyB_id (polyB_const 1)) polyB_id) hd)))
          (polyB_const 4))) fun X => le_rfl
    · exact polyB_add (polyB_add (polyB_add (polyB_const 1) (polyB_mul polyB_id
        (polyB_add (polyB_mul polyB_id (polyB_add hW (polyB_const 3))) (polyB_const 2))))
        (polyB_mul (polyB_const 2) (polyB_mul (polyB_mul polyB_id polyB_id) hd))) (polyB_const 4)
  have hQ : PolyB Q := polyB_add (polyB_add (polyB_add (polyB_mul polyB_id
    (polyB_add (polyB_mul (polyB_const 6) polyB_id) (polyB_const 2))) (polyB_mul polyB_id
    (polyB_mul (polyB_const 8) (polyB_add polyB_id (polyB_const 1))))) polyB_id) (polyB_const 1)
  have hG : PolyB G := polyB_add (polyB_mul (polyB_const K₁)
    (polyB_pow (polyB_add hXS (polyB_const 2)) K₁))
    (polyB_mul hQ (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hS (polyB_const 2)) K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a E => le_trans ?_ (hK (f.natDegree + inSize f a + (E.map mvSize).sum))⟩
  set X := f.natDegree + inSize f a + (E.map mvSize).sum with hX
  have hMΔ : E.length ≤ (E.map mvSize).sum := length_le_mvSize_sum E
  have hin : inSize f a ≤ X := by omega
  have hps : polySize f ≤ X := by unfold inSize at hin; omega
  have hn : f.natDegree ≤ X := by omega
  have hΔX : (E.map mvSize).sum ≤ X := by omega
  have hP : symPrec f E ≤ SP X := symExp_mono (by omega) hΔX hps
  set P := symPrec f E
  set c := (labApproxP f a P).run O
  set P' := matchPrec f a P
  have hP' : P' ≤ E' X := by
    have h1 := matchPrec_le f a P
    have h2 := matchExp_mono (n := inSize f a + P) (n' := X + SP X)
      (T := inSize f a + P + 2) (T' := X + SP X + 2) (by omega) (by omega)
    simp only [E']; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (X + E' X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  have hcsize : ∀ k, approxSize (c.getD k (0, 0)) ≤ W X := fun k =>
    (approxSize_getD_le hcw k).trans (by simp only [W]; omega)
  set x' : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  set D := ∏ i : Fin f.natDegree, ((x' i).1.den * (x' i).2.den)
  have hD0 : 0 < D := Finset.prod_pos fun i _ => by positivity
  have hDd : D ≤ 2 ^ d X := by
    have hfac : ∀ i ∈ (Finset.univ : Finset (Fin f.natDegree)),
        (x' i).1.den * (x' i).2.den ≤ 2 ^ W X * 2 ^ W X := by
      intro i _
      have h : approxSize (x' i) ≤ W X := hcsize i
      have h1 := den_le_two_pow (x' i).1
      have h2 := den_le_two_pow (x' i).2
      have e1 : 2 ^ ratSize (x' i).1 ≤ 2 ^ W X :=
        Nat.pow_le_pow_right (by norm_num) (by unfold approxSize at h; omega)
      have e2 : 2 ^ ratSize (x' i).2 ≤ 2 ^ W X :=
        Nat.pow_le_pow_right (by norm_num) (by unfold approxSize at h; omega)
      exact Nat.mul_le_mul (h1.trans e1) (h2.trans e2)
    calc D ≤ ∏ _i : Fin f.natDegree, (2 ^ W X * 2 ^ W X) := Finset.prod_le_prod' hfac
      _ = 2 ^ (2 * W X * f.natDegree) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add, ← pow_mul]; ring_nf
      _ ≤ 2 ^ d X := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hn)
  have hx : ∀ i, CSmall D 1 (W X) (x' i) := by
    intro i
    have h : approxSize (x' i) ≤ W X := hcsize i
    unfold approxSize at h
    have hd1 : (x' i).1.den ∣ D :=
      dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hd2 : (x' i).2.den ∣ D :=
      dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have h1 : Small D 1 (W X) (x' i).1 :=
      (small_of_den_dvd (x' i).1 hd1).mono le_rfl (by omega)
    have h2 : Small D 1 (W X) (x' i).2 :=
      (small_of_den_dvd (x' i).2 hd2).mono le_rfl (by omega)
    exact ⟨h1, h2⟩
  set vals := E.map fun Ej => (evalMvP x' Ej).run O
  have hvals : ∀ v ∈ vals, CSmall D (E.map mvSize).sum ((E.map mvSize).sum * (W X + 3)) v := by
    intro v hv
    obtain ⟨Ej, hEj, rfl⟩ := List.mem_map.1 hv
    exact (cSmall_run_evalMvP hO hx Ej).mono (mvSize_le_sum hEj)
      (Nat.mul_le_mul_right _ (mvSize_le_sum hEj))
  have hvlen : vals.length = E.length := List.length_map _
  have hpc := cSmall_prodLin vals hvals
  rw [hvlen] at hpc
  -- the costs of the four stages
  have hc1 : (labApproxP f a P).cost O ≤ K₁ * (X + SP X + 2) ^ K₁ :=
    (hK₁ f a P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hc2 : (E.mapM fun Ej => evalMvP x' Ej).cost O ≤ (X * (6 * X + 2)) * (K₀ * (S X + 2) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rw [allQ_mapM]
      intro Ej hEj
      refine allQ_mono O (fun q hq => ?_) _ (allQ_evalMvP hO hD0 hDd hx Ej)
      have := evalSize_mono (mvSize_le_sum hEj |>.trans hΔX) (le_refl (W X)) (le_refl (d X))
      simp only [S]; omega
    · rw [queries_mapM]
      have h := List.sum_le_sum (l := E) (f := fun Ej => (evalMvP x' Ej).queries O)
        (g := fun Ej => mvSize Ej * (6 * X + 2)) fun Ej hEj =>
          (queries_evalMvP_le x' Ej).trans (Nat.mul_le_mul_left _ (by
            have := mvSize_le_sum hEj; omega))
      rw [List.sum_map_mul_right] at h
      exact h.trans (Nat.mul_le_mul_right _ hΔX)
  have hc3 : (prodLinP vals).cost O ≤ (X * (8 * (X + 1))) * (K₀ * (S X + 2) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · refine allQ_mono O (fun q hq => ?_) _ (allQ_prodLinP hO hD0 hDd vals hvals)
      have := prodSize_mono (M := vals.length) (M' := X) (K := (E.map mvSize).sum) (K' := X)
        (Me := (E.map mvSize).sum * (W X + 3)) (Me' := X * (W X + 3)) (d := d X) (d' := d X)
        (by omega) hΔX (Nat.mul_le_mul_right _ hΔX) le_rfl
      simp only [S]; omega
    · refine (queries_prodLinP vals).trans ?_
      rw [hvlen]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have hc4 : (roundListP (prodLin vals)).cost O ≤ (X + 1) * (K₀ * (S X + 2) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rw [roundListP, allQ_mapM]
      intro z hz
      change Query.size (.prim (.qround z.1)) ≤ S X ∧ True
      refine ⟨?_, trivial⟩
      simp only [Query.size, PrimOp.size]
      have h := ratSize_le_of_small hD0 hDd (hpc z hz).1
      have e1 : 1 + E.length * ((E.map mvSize).sum * (W X + 3) + 2) ≤
          1 + X * (X * (W X + 3) + 2) :=
        by have := Nat.mul_le_mul (by omega : E.length ≤ X)
            (by have := Nat.mul_le_mul_right (W X + 3) hΔX; omega :
              (E.map mvSize).sum * (W X + 3) + 2 ≤ X * (W X + 3) + 2); omega
      have e2 : E.length * (E.map mvSize).sum * d X ≤ X * X * d X :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) hΔX) le_rfl
      simp only [S]
      omega
    · rw [queries_roundListP, length_prodLin, hvlen]; omega
  simp only [symPolyP, Prog.cost_bind, Prog.cost_pure', Prog.run_mapM, run_prodLinP hO]
  change (labApproxP f a P).cost O + ((E.mapM fun Ej => evalMvP x' Ej).cost O +
    ((prodLinP vals).cost O + ((roundListP (prodLin vals)).cost O + 0))) ≤ G X
  have hQT : Q X * (K₀ * (S X + 2) ^ K₀) = X * (6 * X + 2) * (K₀ * (S X + 2) ^ K₀) +
      X * (8 * (X + 1)) * (K₀ * (S X + 2) ^ K₀) + (X + 1) * (K₀ * (S X + 2) ^ K₀) := by
    simp only [Q]; ring
  change _ ≤ K₁ * (X + SP X + 2) ^ K₁ + Q X * (K₀ * (S X + 2) ^ K₀)
  rw [hQT]
  omega

/-- `SymPolySpec` with the answer-size hypothesis added to the oracle assumptions. -/
def SymPolySpecA : Prop :=
  ∃ prog : (f : ℤ[X]) → List (ℚ × ℚ) → List (MvPolynomial (Fin f.natDegree) ℤ) → GProg ℤ[X],
    ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      (∀ f a ℓ (E : List (MvPolynomial (Fin f.natDegree) ℤ)), GoodInput f a ℓ →
        (∀ π ∈ GalLab f ℓ, (E.map fun Ej => exprVal ℓ (MvPolynomial.rename π Ej) : Multiset ℂ) =
          (E.map (exprVal ℓ) : Multiset ℂ)) →
        ((prog f a E).run O).map (Int.castRingHom ℂ) = (E.map fun Ej => X - C (exprVal ℓ Ej)).prod) ∧
      ∃ K : ℕ, ∀ f a E, (prog f a E).cost O ≤
        K * (f.natDegree + inSize f a + (E.map mvSize).sum + 2) ^ K

/-- **Contract `SymPolySpec`**, under the answer-size hypothesis. -/
theorem symPolySpecA : SymPolySpecA :=
  ⟨symPolyP, fun _ hO hA =>
    ⟨fun _ _ _ E hg hstab => symPoly_spec hO hg E hstab, symPoly_cost hO hA⟩⟩

end

end GaloisGroups.E2E.Core
