import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreB

/-!
# `F3.cl b = 1` affine outer solver core, part C

`orthOddCosets?_spec`, modularized across its basis, Frobenius, reflection,
scalar-quotient (`M.a0` odd and even), coset-uniqueness, and coset-cover clusters.
-/
set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP

open scoped Pointwise commutatorElement Matrix

noncomputable section
section Part1B_Cosets

variable {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]

private lemma orthOddCtx_nonempty (C : OrthCtx ℓ M) (hp2 : M.p ≠ 2) (hLit : PrimitiveLiterature)
    (es : List (Fin M.a0 → Fin M.q)) (d δ₀ : Fin M.q) (hδ₀ : C.ρ δ₀ ≠ 0 ∧ ¬ IsSquare (C.ρ δ₀))
    (hes : orthOddOrthoBasis? M δ₀ = some (es, d)) :
    Nonempty (OrthOddCtx C es d δ₀) := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  have htwoNe : (2 : K) ≠ 0 := by
    intro h2; have hpc := (CharP.cast_eq_zero_iff K M.p 2).1 (by simpa using h2)
    have hle := Nat.le_of_dvd (by decide) hpc; have := (Fact.out : M.p.Prime).two_le; omega
  obtain ⟨he_len, hd_mem, horth, hQ_last⟩ := (orthOddOrthoBasis?_spec C hp2 hδ₀).2 es d hes
  have hd_ne : C.ρ d ≠ 0 := by rcases hd_mem with rfl | rfl; exact C.h1 ▸ one_ne_zero; exact hδ₀.1
  have hQ_all : ∀ i : Fin M.a0, Q (vecOf C.ρ (es[i.1]'(by omega))) = if i.1 + 1 = M.a0 then C.ρ d else 1 := fun i =>
    hQ_last ⟨i.1, by omega⟩
  have hQ_ne : ∀ i : Fin M.a0, Q (vecOf C.ρ (es[i.1]'(by omega))) ≠ 0 := fun i => by
    rw [hQ_all i]; split_ifs; exact hd_ne; exact one_ne_zero
  have htwoK : C.ρ (M.ops.add M.ops.one M.ops.one) = 2 := by rw [C.hadd, C.h1]; ring
  have hd_val : ∀ i : Fin M.a0, C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) =
      2 * Q (vecOf C.ρ (es[i.1]'(by omega))) := fun i => by
    simp only [orthOddDenoms, List.getElem_map, List.getElem_range, hQ_all i]
    by_cases hi : i.1 + 1 = M.a0 <;> simp [hi, C.hmul, htwoK]
  have hdne : ∀ i : Fin M.a0, C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) ≠ 0 := fun i => by
    rw [hd_val i]; exact mul_ne_zero htwoNe (hQ_ne i)
  have hB_eq : ∀ u v, C.ρ (ffPolarBilin M.ops M.qMat u v) = B (vecOf C.ρ u) (vecOf C.ρ v) :=
    fun u v => ffPolarBilin_eq C.h0 C.hadd C.hmul M.qMat u v
  have horth_d : ∀ i j : Fin M.a0, B (vecOf C.ρ (es[i.1]'(by omega))) (vecOf C.ρ (es[j.1]'(by omega))) =
      if i = j then C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) else 0 := fun i j => by
    rw [horth ⟨i.1, by omega⟩ ⟨j.1, by omega⟩, hd_val i]; simp only [Fin.ext_iff]; rfl
  have ⟨hli, htop⟩ := ortho_coords_lin_basis (a0 := M.a0) (K := K) (fun u v => B u v)
    (fun u v w => map_add (B u) v w) (fun u c v => by simp [map_smul])
    ((orthOddDenoms M d).map C.ρ) (es.map (vecOf C.ρ)) (by simp [he_len]) (by simp [orthOddDenoms])
    (fun i j => by
      have hi : i.1 < M.a0 := by have h := i.2; simp only [List.length_map, he_len] at h; exact h
      have hj : j.1 < M.a0 := by have h := j.2; simp only [List.length_map, he_len] at h; exact h
      simpa [List.getElem_map, Fin.ext_iff] using horth_d ⟨i.1, hi⟩ ⟨j.1, hj⟩)
    (fun i => by
      have hi : i.1 < M.a0 := by have h := i.2; simp only [List.length_map, he_len] at h; exact h
      simpa [List.getElem_map] using hdne ⟨i.1, hi⟩)
  have hlg_ex : ∃ γ : Fin M.q, M.ops.mul (M.ops.mul γ γ) d == M.ops.pow d M.p := by
    rcases hd_mem with rfl | rfl
    · exact ⟨M.ops.one, beq_iff_eq.2 (C.ρ.injective (by rw [C.hmul, C.hmul, ffPow_eq C.ρ C.h1 C.hmul, C.h1, mul_one, mul_one, one_pow]))⟩
    · refine ⟨M.ops.pow d ((M.p - 1) / 2), beq_iff_eq.2 (C.ρ.injective ?_)⟩
      have hpodd : (M.p - 1) / 2 + (M.p - 1) / 2 + 1 = M.p := by
        have := (Fact.out : M.p.Prime).eq_two_or_odd.resolve_left hp2; omega
      rw [C.hmul, C.hmul, ffPow_eq C.ρ C.h1 C.hmul, ffPow_eq C.ρ C.h1 C.hmul, ← pow_add, ← pow_succ, hpodd]
  have hlg_some : ((List.finRange M.q).find? fun γ => M.ops.mul (M.ops.mul γ γ) d == M.ops.pow d M.p).isSome := by
    cases hf : (List.finRange M.q).find? _ with
    | some _ => rfl
    | none => obtain ⟨γ, hγ⟩ := hlg_ex; exact absurd (List.find?_eq_none.1 hf γ (List.mem_finRange γ)) (by simp [hγ])
  obtain ⟨γ0, hγ0⟩ := Option.isSome_iff_exists.1 hlg_some
  have hγ0_eq : (C.ρ γ0) ^ 2 * C.ρ d = (C.ρ d) ^ M.p := by
    have := beq_iff_eq.1 (List.find?_some (p := fun γ => M.ops.mul (M.ops.mul γ γ) d == M.ops.pow d M.p) hγ0)
    simpa [C.hmul, ffPow_eq C.ρ C.h1 C.hmul, sq] using congrArg C.ρ this
  have hγ_cyc : orthOddGammaSeq M.p (C.ρ γ0) (2 * M.fDeg) = 1 := by
    have hγ_fDeg : (orthOddGammaSeq M.p (C.ρ γ0) M.fDeg) ^ 2 = 1 := by
      have h1 := orthOddGammaSeq_sq hγ0_eq M.fDeg; rw [sigmaP_pow_fDeg C.hfDeg] at h1
      exact mul_right_cancel₀ hd_ne (h1.trans (one_mul _).symm)
    rw [two_mul, orthOddGammaSeq_add, sigmaP_pow_fDeg C.hfDeg, ← sq, hγ_fDeg]
  have hQ0 : Q (vecOf C.ρ (es[0]'(by rw [he_len]; have := C.ha15; omega))) = 1 := by
    simpa [show 0 + 1 ≠ M.a0 by have := C.ha15; omega] using hQ_all ⟨0, by have := C.ha15; omega⟩
  have hQ1 : Q (vecOf C.ρ (es[1]'(by rw [he_len]; have := C.ha15; omega))) = 1 := by
    simpa [show 1 + 1 ≠ M.a0 by have := C.ha15; omega] using hQ_all ⟨1, by have := C.ha15; omega⟩
  have hB01 : B (vecOf C.ρ (es[0]'(by rw [he_len]; have := C.ha15; omega)))
      (vecOf C.ρ (es[1]'(by rw [he_len]; have := C.ha15; omega))) = 0 := by
    have := horth ⟨0, by have := C.ha15; omega⟩ ⟨1, by have := C.ha15; omega⟩
    simpa [B, QuadraticMap.polarBilin_apply_apply] using this
  have hxw_ex : ∃ xw : Fin f.natDegree, evalQuadMat M.ops M.a0 M.qMat (M.coord xw) == δ₀ := by
    obtain ⟨a, b, _, hab⟩ := ffSumSqRep?_exists (a := M.ops.one) (b := M.ops.one) C.hfDeg C.hq hp2 C.ρ C.hadd C.hmul
      (by rw [C.h1]; exact one_ne_zero) (by rw [C.h1]; exact one_ne_zero) δ₀
    let e0 := vecOf C.ρ (es[0]'(by rw [he_len]; have := C.ha15; omega))
    let e1 := vecOf C.ρ (es[1]'(by rw [he_len]; have := C.ha15; omega))
    let w0 : V := C.ρ a • e0 + C.ρ b • e1
    have hQw0 : Q w0 = C.ρ δ₀ := by
      dsimp only [w0]; rw [QuadraticMap.map_add Q]
      change Q (C.ρ a • e0) + Q (C.ρ b • e1) + B (C.ρ a • e0) (C.ρ b • e1) = C.ρ δ₀
      rw [QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, hQ0, hQ1,
        map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul, hB01, mul_zero, mul_zero, add_zero]
      simpa [C.h1, sq] using hab
    refine ⟨C.ι.symm w0, beq_iff_eq.2 (C.ρ.injective ?_)⟩
    rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat,
      show (fun i => C.ρ (M.coord (C.ι.symm w0) i)) = w0 from funext fun j => by
        rw [← C.hι (C.ι.symm w0) j]; simp, hQw0]
  have hxw_some : ((List.finRange f.natDegree).find? fun x => evalQuadMat M.ops M.a0 M.qMat (M.coord x) == δ₀).isSome := by
    cases hf : (List.finRange f.natDegree).find? _ with
    | some _ => rfl
    | none => obtain ⟨xw, hxw⟩ := hxw_ex; exact absurd (List.find?_eq_none.1 hf xw (List.mem_finRange xw)) (by simp [hxw])
  obtain ⟨xw, hxw⟩ := Option.isSome_iff_exists.1 hxw_some
  have hwQ : Q (vecOf C.ρ (M.coord xw)) = C.ρ δ₀ := by
    have := congrArg C.ρ (beq_iff_eq.1 (List.find?_some (p := fun x => evalQuadMat M.ops M.a0 M.qMat (M.coord x) == δ₀) hxw))
    rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat] at this
    exact this
  exact ⟨⟨hp2, hδ₀, hLit, htwoNe, he_len, hd_mem, hd_ne, hQ_all, hdne, hB_eq, horth_d,
    hli, le_of_eq htop.symm, γ0, hγ0, hγ0_eq, hγ_cyc, xw, hxw, hwQ, hQ0⟩⟩

private lemma orthOddFrob_Q {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (r : ℕ) (v : Fin M.a0 → GaloisField M.p M.fDeg) :
    quadFormOfMat C.ρ M.qMat (orthOddFrob S r v) = (quadFormOfMat C.ρ M.qMat v) ^ (M.p ^ r) := by
  let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q; let denoms := orthOddDenoms M d
  have _ : es.length = M.a0 := S.he_len
  have _ : denoms.length = M.a0 := orthOddDenoms_length M d
  have hv0 : v = ∑ i : Fin es.length, (B (vecOf C.ρ es[i.1]) v / C.ρ (denoms[i.1]'(by omega))) • vecOf C.ρ es[i.1] := by
    have hz := (orthOddFrobPow_zero C es d S.γ0 S.he_len S.hB_eq S.horth_d S.hdne v).symm
    dsimp only [orthOddFrobPow] at hz
    simpa only [orthOddGammaSeq_zero, pow_zero, pow_one, ite_self, one_mul] using hz
  have he_orth : ∀ i j : Fin es.length, i ≠ j → B (vecOf C.ρ es[i.1]) (vecOf C.ρ es[j.1]) = 0 := fun i j hij => by
    have := S.horth_d ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    simp only [Fin.ext_iff] at this
    rw [ite_eq_right (fun h => hij (Fin.ext h))] at this; exact this
  have hQ_lhs : Q (orthOddFrob S r v) = ∑ i : Fin es.length,
      ((if i.1 + 1 = es.length then orthOddGammaSeq M.p (C.ρ S.γ0) r else 1) *
        (B (vecOf C.ρ es[i.1]) v / C.ρ (denoms[i.1]'(by omega))) ^ (M.p ^ r)) ^ 2 * Q (vecOf C.ρ es[i.1]) :=
    orth_Q_sum Q (fun i : Fin es.length => vecOf C.ρ es[i.1]) he_orth _
  have hQ_rhs : (Q v) ^ (M.p ^ r) = ∑ i : Fin es.length,
      ((B (vecOf C.ρ es[i.1]) v / C.ρ (denoms[i.1]'(by omega))) ^ 2 * Q (vecOf C.ρ es[i.1])) ^ (M.p ^ r) := by
    conv_lhs => rw [hv0, orth_Q_sum Q (fun i : Fin es.length => vecOf C.ρ es[i.1]) he_orth _]
    rw [← sigmaP_pow_apply r, map_sum]; exact Finset.sum_congr rfl fun i _ => sigmaP_pow_apply r _
  rw [hQ_lhs, hQ_rhs]; refine Finset.sum_congr rfl fun i _ => ?_
  have hQi := S.hQ_all ⟨i.1, by omega⟩; dsimp only at hQi; rw [hQi]
  by_cases hi : i.1 + 1 = M.a0
  · have hi' : i.1 + 1 = es.length := by omega
    rw [ite_eq_left hi', ite_eq_left hi]
    have hγr := orthOddGammaSeq_sq S.hγ0_eq r
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (M.p ^ r) 2]
    linear_combination ((B (vecOf C.ρ es[i.1]) v / C.ρ (denoms[i.1]'(by omega))) ^ (2 * M.p ^ r)) * hγr
  · have hi' : i.1 + 1 ≠ es.length := by omega
    rw [ite_eq_right hi', ite_eq_right hi]; ring

private lemma orthOddFrob_pow {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (r : ℕ) : (orthOddFrob S 1) ^ r = orthOddFrob S r := by
  induction r with
  | zero => exact Equiv.ext fun v => by rw [pow_zero]; exact (orthOddFrobPow_zero C es d S.γ0 S.he_len S.hB_eq S.horth_d S.hdne v).symm
  | succ r ih => rw [pow_succ, ih]; exact Equiv.ext fun v => (orthOddFrobPow_mul C es d S.γ0 S.he_len S.horth_d S.hdne r 1 v).trans (by congr 1; omega)

private lemma orthOddFrob_inv {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) :
    (orthOddFrob S 1)⁻¹ = orthOddFrob S (2 * M.fDeg - 1) := by
  rw [inv_eq_iff_mul_eq_one, ← orthOddFrob_pow S (2 * M.fDeg - 1), ← pow_succ']
  have h2f : 2 * M.fDeg - 1 + 1 = 2 * M.fDeg := by have := C.hfDeg; omega
  rw [h2f, orthOddFrob_pow S]
  exact Equiv.ext (orthOddFrobPow_cyc C es d S.γ0 S.he_len S.hB_eq S.horth_d S.hdne S.hγ_cyc)

private lemma orthOddFrob_mem {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (r : ℕ) :
    orthOddFrob S r ∈ GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat) := by
  have hθ : ∀ x : GaloisField M.p M.fDeg, (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r) x = x ^ (M.p ^ r) := fun x =>
    sigmaP_pow_apply r x
  have hadd : ∀ x y, orthOddFrob S r (x + y) = orthOddFrob S r x + orthOddFrob S r y := fun x y => by
    change orthOddFrobPow C es d S.γ0 S.he_len r (x + y) =
      orthOddFrobPow C es d S.γ0 S.he_len r x + orthOddFrobPow C es d S.γ0 S.he_len r y
    dsimp only [orthOddFrobPow]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, add_div, add_pow_char_pow, mul_add, add_smul]
  have hsmul : ∀ (a : GaloisField M.p M.fDeg) x,
      orthOddFrob S r (a • x) = (sigmaP ^ r) a • orthOddFrob S r x := fun a x => by
    change orthOddFrobPow C es d S.γ0 S.he_len r (a • x) = (sigmaP ^ r) a • orthOddFrobPow C es d S.γ0 S.he_len r x
    dsimp only [orthOddFrobPow]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_div_assoc, mul_pow, hθ, smul_smul]; congr 1; ring
  exact ⟨⟨sigmaP ^ r, hadd, hsmul⟩, sigmaP ^ r, 1, one_ne_zero, hsmul,
    fun x => by rw [one_mul, hθ]; exact orthOddFrob_Q S r x⟩

private lemma orthOddFrob_smul {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (r : ℕ) (a : GaloisField M.p M.fDeg) (x : Fin M.a0 → GaloisField M.p M.fDeg) :
    orthOddFrob S r (a • x) = a ^ (M.p ^ r) • orthOddFrob S r x := by
  change orthOddFrobPow C es d S.γ0 S.he_len r (a • x) = a ^ (M.p ^ r) • orthOddFrobPow C es d S.γ0 S.he_len r x
  dsimp only [orthOddFrobPow]; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_div_assoc, mul_pow, smul_smul]; congr 1; ring

private lemma orthOddFrob_affPerm {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) :
    let fwd := basisFrobPow M.ops (ffPolarBilin M.ops M.qMat) (orthOddDenoms M d) es S.γ0 M.p
    affPerm? M fwd (Nat.iterate fwd (2 * M.fDeg - 1)) = some (C.ι.symm.permCongr (orthOddFrob S 1)) := by
  intro fwd
  have hfwd_vec : ∀ v, vecOf C.ρ (fwd v) = orthOddFrob S 1 (vecOf C.ρ v) := fun v => by
    have hv := basisFrobPow_vecOf C.ρ C.h0 C.h1 C.hadd C.hmul (ffPolarBilin M.ops M.qMat)
      (fun u v => QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) u v) S.hB_eq (orthOddDenoms M d) es
      S.he_len (orthOddDenoms_length M d) S.hdne S.γ0 M.p v
    rw [hv]; dsimp only [orthOddFrob, orthOddFrobPerm, Equiv.coe_fn_mk, orthOddFrobPow]
    refine Finset.sum_congr rfl fun i _ => ?_; simp [orthOddGammaSeq]
  have hfwd_it : ∀ k v, vecOf C.ρ (Nat.iterate fwd k v) = orthOddFrob S k (vecOf C.ρ v) := fun k => by
    induction k with
    | zero => intro v; exact (orthOddFrobPow_zero C es d S.γ0 S.he_len S.hB_eq S.horth_d S.hdne _).symm
    | succ k ih => intro v; rw [Function.iterate_succ_apply', hfwd_vec, ih]; exact orthOddFrobPow_mul C es d S.γ0 S.he_len S.horth_d S.hdne 1 k _
  refine affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (orthOddFrob S 1)
    (T := fwd) (Tinv := Nat.iterate fwd (2 * M.fDeg - 1)) (fun v => (hfwd_vec v).symm) fun v => ?_
  change (orthOddFrob S 1)⁻¹ (vecOf C.ρ v) = vecOf C.ρ (Nat.iterate fwd (2 * M.fDeg - 1) v)
  rw [hfwd_it, orthOddFrob_inv S]

private lemma orthOddRefl_vec {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (u : Fin M.a0 → Fin M.q) (hu : quadFormOfMat C.ρ M.qMat (vecOf C.ρ u) ≠ 0)
    (x : Fin M.a0 → Fin M.q) :
    vecOf C.ρ (orthOddRefl M u x) = reflV (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ u) hu (vecOf C.ρ x) := by
  have hQu : C.ρ (evalQuadMat M.ops M.a0 M.qMat u) = quadFormOfMat C.ρ M.qMat (vecOf C.ρ u) :=
    evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat u
  rw [orthOddRefl, vecOf_vSub C.ρ C.h0 C.hadd, vecOf_vScale C.ρ C.hmul,
    ffDiv_eq C.ρ C.h1 C.hmul (hQu ▸ hu), hQu, S.hB_eq]; rfl

private lemma orthOdd_refl_some {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) :
    let e0ff := es[0]'(by rw [S.he_len]; have := C.ha15; omega)
    es.headD (vZero M.ops M.a0) = e0ff ∧
    affPerm? M (fun x => orthOddRefl M e0ff (orthOddRefl M (M.coord S.xw) x))
      (fun x => orthOddRefl M (M.coord S.xw) (orthOddRefl M e0ff x)) =
      some (C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)) ∧
    affPerm? M (orthOddRefl M e0ff) (orthOddRefl M e0ff) =
      some (C.ι.symm.permCongr (orthOddRe0 S).toEquiv) := by
  intro e0ff
  have hre_inv : (orthOddRe0 S).toEquiv⁻¹ = (orthOddRe0 S).toEquiv := Equiv.ext fun _ => rfl
  have hrw_inv : (orthOddRw0 S).toEquiv⁻¹ = (orthOddRw0 S).toEquiv := Equiv.ext fun _ => rfl
  refine ⟨by cases es with | nil => have h0 := S.he_len; rw [List.length_nil] at h0; have := C.ha15; omega | cons _ _ => rfl,
    affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)
      (T := fun x => orthOddRefl M e0ff (orthOddRefl M (M.coord S.xw) x))
      (Tinv := fun x => orthOddRefl M (M.coord S.xw) (orthOddRefl M e0ff x))
      (fun x => by
        change (orthOddRe0 S).toEquiv ((orthOddRw0 S).toEquiv (vecOf C.ρ x)) = vecOf C.ρ _
        rw [orthOddRefl_vec S e0ff (S.hQ0 ▸ one_ne_zero), orthOddRefl_vec S (M.coord S.xw) (S.hwQ ▸ S.hδ₀.1)]; rfl)
      (fun x => by
        change ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)⁻¹ (vecOf C.ρ x) = vecOf C.ρ _
        rw [mul_inv_rev, Perm.mul_apply, hre_inv, hrw_inv,
          orthOddRefl_vec S (M.coord S.xw) (S.hwQ ▸ S.hδ₀.1), orthOddRefl_vec S e0ff (S.hQ0 ▸ one_ne_zero)]; rfl),
    affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (orthOddRe0 S).toEquiv
      (T := orthOddRefl M e0ff) (Tinv := orthOddRefl M e0ff)
      (fun x => (orthOddRefl_vec S e0ff (S.hQ0 ▸ one_ne_zero) x).symm)
      (fun x => by
        change (orthOddRe0 S).toEquiv⁻¹ (vecOf C.ρ x) = vecOf C.ρ (orthOddRefl M e0ff x)
        rw [hre_inv]; exact (orthOddRefl_vec S e0ff (S.hQ0 ▸ one_ne_zero) x).symm)⟩

private lemma orthOdd_polar_setup {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    ((SOV K V Q).subgroupOf (GOV K V Q)).index = 2 ∧
    ((OmegaV K V Q).subgroupOf (SOV K V Q)).index = 2 ∧
    (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv ∈ SOV K V Q ∧
    (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv ∉ OmegaV K V Q := by
  intro K V Q
  obtain ⟨_, _, _, _, _, hodd⟩ := S.hLit.classicalPolarTrans.2 M.p M.fDeg M.a0 Q C.hfDeg
    (by have := C.ha15; omega) C.hQnd
  obtain ⟨hidx_GS, hidx_SO, hr_ex⟩ := hodd S.hp2
  obtain ⟨r_vw, hr_SOV, hr_fn, hr_iff⟩ := hr_ex
    (vecOf C.ρ (es[0]'(by rw [S.he_len]; have := C.ha15; omega))) (vecOf C.ρ (M.coord S.xw))
    (S.hQ0 ▸ one_ne_zero) (S.hwQ ▸ S.hδ₀.1)
  have hsym : ∀ a b, QuadraticMap.polarBilin Q a b = QuadraticMap.polarBilin Q b a := fun a b => by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  have hreq : r_vw = (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv := Equiv.ext fun x => by
    rw [hr_fn x, hsym x, hsym _ (vecOf C.ρ _)]; rfl
  subst hreq
  refine ⟨hidx_GS, hidx_SO, hr_SOV, fun hOm => S.hδ₀.2 ?_⟩
  have hsq := hr_iff.1 hOm; rw [S.hQ0, S.hwQ, one_div] at hsq
  rcases hsq with ⟨u, hu⟩; refine ⟨u⁻¹, ?_⟩
  have h1 := congrArg Inv.inv hu; simpa [mul_inv] using h1

private lemma orthOdd_cos_match {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (gV : Perm (Fin M.a0 → GaloisField M.p M.fDeg)) (r0 r : ℕ)
    (c0 c : (GaloisField M.p M.fDeg)ˣ) (hr0 : r0 < M.fDeg) (hr : r < M.fDeg)
    (hgG : gV ∈ GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))
    (hQ0 : ∀ v, quadFormOfMat C.ρ M.qMat (gV v) = (c0 : GaloisField M.p M.fDeg) * (quadFormOfMat C.ρ M.qMat v) ^ (M.p ^ r0))
    (hBc : ∀ u v, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (gV u) (gV v) =
      (c : GaloisField M.p M.fDeg) * (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) u v) ^ (M.p ^ r)) :
    r0 = r ∧ c0 = c := by
  let K := GaloisField M.p M.fDeg; let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  let e0 := vecOf C.ρ (es[0]'(by rw [S.he_len]; have := C.ha15; omega))
  have h2pow : ∀ k, (2 : K) ^ (M.p ^ k) = 2 := fun k => by
    rw [← sigmaP_pow_apply k, ← Nat.cast_two, map_natCast, Nat.cast_two]
  have hB0 : ∀ u v, B (gV u) (gV v) = (c0 : K) * (B u v) ^ (M.p ^ r0) := fun u v => by
    have hadd : gV (u + v) = gV u + gV v := by obtain ⟨⟨_, ha, _⟩, _⟩ := hgG; exact ha u v
    rw [polarBilin_eq_sub Q, polarBilin_eq_sub Q u v, ← hadd, hQ0, hQ0, hQ0,
      ← sigmaP_pow_apply r0, ← sigmaP_pow_apply r0, ← sigmaP_pow_apply r0,
      ← mul_sub, ← mul_sub, ← RingEquiv.map_sub, ← RingEquiv.map_sub, sigmaP_pow_apply r0]
  have h1 : (c0 : K) = (c : K) := by
    have hb0 := hB0 e0 e0; have hbc := hBc e0 e0
    rw [polar_self_eq Q e0, S.hQ0, mul_one, h2pow r0] at hb0
    rw [polar_self_eq Q e0, S.hQ0, mul_one, h2pow r] at hbc
    exact mul_right_cancel₀ S.htwoNe (hb0.symm.trans hbc)
  refine ⟨sigmaP_pow_inj' (p := M.p) (fDeg := M.fDeg) C.hfDeg hr0 hr fun a => ?_, Units.ext h1⟩
  have ha1 := hBc e0 (a • e0); rw [hB0 e0 (a • e0), h1] at ha1
  have hBae : B e0 (a • e0) = 2 * a := by rw [map_smul, smul_eq_mul, polar_self_eq Q e0, S.hQ0, mul_one, mul_comm]
  rw [hBae, mul_pow, mul_pow, h2pow r0, h2pow r] at ha1
  have h2c : ((c : K) * 2) * a ^ M.p ^ r0 = ((c : K) * 2) * a ^ M.p ^ r := by linear_combination ha1
  simpa [sigmaP_pow_apply] using mul_left_cancel₀ (mul_ne_zero c.ne_zero S.htwoNe) h2c

private lemma orthOdd_negIL_some (C : OrthCtx ℓ M) :
    affPerm? M (vNeg M.ops) (vNeg M.ops) = some (C.ι.symm.permCongr (orthOddNegIL M).toEquiv) :=
  affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (orthOddNegIL M).toEquiv (T := vNeg M.ops) (Tinv := vNeg M.ops)
    (fun v => by
      change (orthOddNegIL M).toEquiv (vecOf C.ρ v) = vecOf C.ρ (vNeg M.ops v)
      rw [vecOf_vNeg C.ρ C.h0 C.hadd]; ext i; simp [orthOddNegIL, orthOddScL])
    (fun v => by
      change (orthOddNegIL M).toEquiv⁻¹ (vecOf C.ρ v) = vecOf C.ρ (vNeg M.ops v)
      rw [vecOf_vNeg C.ρ C.h0 C.hadd]; ext i
      change ((-1 : (GaloisField M.p M.fDeg)ˣ)⁻¹ : (GaloisField M.p M.fDeg)ˣ) • vecOf C.ρ v i = -vecOf C.ρ v i
      simp [Units.smul_def])

private lemma orthOdd_cos_uniq_core {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀)
    (bL : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (hbL_Q : ∀ x, quadFormOfMat C.ρ M.qMat (bL x) = quadFormOfMat C.ρ M.qMat x)
    (hbL_det : LinearMap.det bL.toLinearMap = -1)
    (hbL_inv : bL.toEquiv⁻¹ = bL.toEquiv)
    (r1 r2 : ℕ) (m1 m2 : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (c1 c2 : (GaloisField M.p M.fDeg)ˣ) (b1 b2 g1 g2 : Bool)
    (hr1 : r1 < M.fDeg) (hr2 : r2 < M.fDeg)
    (hm1 : ∀ v, quadFormOfMat C.ρ M.qMat (m1 v) = (c1 : GaloisField M.p M.fDeg) * quadFormOfMat C.ρ M.qMat v)
    (hm2 : ∀ v, quadFormOfMat C.ρ M.qMat (m2 v) = (c2 : GaloisField M.p M.fDeg) * quadFormOfMat C.ρ M.qMat v) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    let c1V := orthOddFrob S r1 * m1.toEquiv * (if b1 then bL.toEquiv else 1) * (if g1 then (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv else 1)
    let c2V := orthOddFrob S r2 * m2.toEquiv * (if b2 then bL.toEquiv else 1) * (if g2 then (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv else 1)
    c1V⁻¹ * c2V ∈ OmegaV K V Q →
    r1 = r2 ∧ (c1 ^ (M.p ^ r1) = c2 ^ (M.p ^ r2)) ∧ (m1 = m2 → b1 = b2 ∧ g1 = g2) := by
  intro K V Q c1V c2V hOm
  let B := QuadraticMap.polarBilin Q
  have ⟨_, _, hgSO_mem, hgSO_nOm⟩ := orthOdd_polar_setup S
  let d1 : Perm V := if g1 then (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv else 1
  let d2 : Perm V := if g2 then (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv else 1
  have hd1_SO : d1 ∈ SOV K V Q := by cases g1; exact (SOV K V Q).one_mem; exact hgSO_mem
  have hd2_SO : d2 ∈ SOV K V Q := by cases g2; exact (SOV K V Q).one_mem; exact hgSO_mem
  let g0₁V := orthOddFrob S r1 * m1.toEquiv * (if b1 then bL.toEquiv else 1)
  let g0₂V := orthOddFrob S r2 * m2.toEquiv * (if b2 then bL.toEquiv else 1)
  have h_SO : g0₁V⁻¹ * g0₂V ∈ SOV K V Q := by
    have heq : g0₁V⁻¹ * g0₂V = d1 * (c1V⁻¹ * c2V) * d2⁻¹ := by dsimp only [c1V, c2V, g0₁V, g0₂V, d1, d2]; group
    rw [heq]; exact (SOV K V Q).mul_mem ((SOV K V Q).mul_mem hd1_SO (OmegaV_le_SOV Q hOm)) ((SOV K V Q).inv_mem hd2_SO)
  obtain ⟨hL, hL_eq, hL_Q⟩ := (inf_le_left : SOV K V Q ≤ GOV K V Q) h_SO
  have hhV : ∀ x, g0₂V x = g0₁V (hL x) := fun x =>
    congrArg (fun p : Perm V => p x) (eq_mul_of_inv_mul_eq hL_eq)
  have hprop : ∀ r (m : V ≃ₗ[K] V) (c : Kˣ) (b : Bool) (hm : ∀ v, Q (m v) = (c : K) * Q v),
      let gV := orthOddFrob S r * m.toEquiv * (if b then bL.toEquiv else 1)
      gV ∈ GammaOV K V Q ∧ (∀ v, Q (gV v) = ((c ^ (M.p ^ r) : Kˣ) : K) * (Q v) ^ (M.p ^ r)) := fun r m c b hm => by
    let gV := orthOddFrob S r * m.toEquiv * (if b then bL.toEquiv else 1)
    have hm_G : m.toEquiv ∈ GammaOV K V Q :=
      ⟨GLV_le_GammaL K V ⟨m, rfl⟩, RingEquiv.refl K, c, c.ne_zero, fun a x => map_smul m a x, fun v => by simpa using hm v⟩
    have hb_G : (if b then bL.toEquiv else 1) ∈ GOV K V Q := by
      cases b; exact (GOV K V Q).one_mem; exact ⟨bL, rfl, hbL_Q⟩
    refine ⟨(GammaOV K V Q).mul_mem ((GammaOV K V Q).mul_mem (orthOddFrob_mem S r) hm_G) (GOV_le_GammaOV Q hb_G), fun v => by
      have hQb : ∀ y, Q ((if b then bL.toEquiv else 1) y) = Q y := fun y => by
        cases b; rfl; exact hbL_Q y
      change Q (orthOddFrob S r (m ((if b then bL.toEquiv else 1) v))) = _
      rw [orthOddFrob_Q S, hm, hQb, mul_pow, Units.val_pow_eq_pow_val]⟩
  obtain ⟨hG1, hQ1⟩ := hprop r1 m1 c1 b1 hm1
  obtain ⟨hG2, hQ2⟩ := hprop r2 m2 c2 b2 hm2
  have hB1 : ∀ u v, B (g0₁V u) (g0₁V v) = ((c1 ^ (M.p ^ r1) : Kˣ) : K) * (B u v) ^ (M.p ^ r1) := fun u v => by
    have hadd : g0₁V (u + v) = g0₁V u + g0₁V v := by obtain ⟨⟨_, ha, _⟩, _⟩ := hG1; exact ha u v
    rw [polarBilin_eq_sub Q, polarBilin_eq_sub Q u v, ← hadd, hQ1, hQ1, hQ1,
      ← sigmaP_pow_apply r1, ← sigmaP_pow_apply r1, ← sigmaP_pow_apply r1,
      ← mul_sub, ← mul_sub, ← RingEquiv.map_sub, ← RingEquiv.map_sub, sigmaP_pow_apply r1]
  have hB2' : ∀ u v, B (g0₂V u) (g0₂V v) = ((c1 ^ (M.p ^ r1) : Kˣ) : K) * (B u v) ^ (M.p ^ r1) := fun u v => by
    rw [hhV u, hhV v, hB1, show B (hL u) (hL v) = B u v by
      rw [polarBilin_eq_sub Q, polarBilin_eq_sub Q u v, ← map_add, hL_Q, hL_Q, hL_Q]]
  obtain ⟨hr21, hc_eq⟩ := orthOdd_cos_match S g0₂V r2 r1 (c2 ^ (M.p ^ r2)) (c1 ^ (M.p ^ r1)) hr2 hr1 hG2 hQ2 hB2'
  refine ⟨hr21.symm, hc_eq.symm, fun hm_eq => ?_⟩
  subst hr21; subst hm_eq
  have hb_eq : b1 = b2 := by
    have hlin_id : hL.toEquiv = (if b1 then bL.toEquiv else 1)⁻¹ * (if b2 then bL.toEquiv else 1) := by
      rw [← hL_eq]; dsimp only [g0₁V, g0₂V]; group
    have hL' : LinearMap.det hL.toLinearMap = 1 := (mem_SLV_iff_det hL).1 (hL_eq.symm ▸ h_SO.2)
    have hdet_b : LinearMap.det hL.toLinearMap = if b1 = b2 then (1 : K) else -1 := by
      have h_eq : ∀ b : Bool, (if b then bL.toEquiv else 1) = (if b then bL else LinearEquiv.refl K V).toEquiv := fun b => by cases b <;> rfl
      have h_le : hL = if b1 then (if b2 then LinearEquiv.refl K V else bL) else (if b2 then bL else LinearEquiv.refl K V) := LinearEquiv.ext fun v => by
        cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ite_true, ite_false, inv_one, inv_mul_cancel, one_mul, mul_one] at hlin_id
        · simpa [Perm.mul_apply] using congrArg (fun p : Perm V => p v) hlin_id
        · simpa [Perm.mul_apply] using congrArg (fun p : Perm V => p v) hlin_id
        · rw [hbL_inv] at hlin_id; simpa [Perm.mul_apply] using congrArg (fun p : Perm V => p v) hlin_id
        · simpa [Perm.mul_apply] using congrArg (fun p : Perm V => p v) hlin_id
      rw [h_le]; cases b1 <;> cases b2 <;> simp [hbL_det]
    rw [hL'] at hdet_b; by_contra hne; rw [ite_eq_right hne] at hdet_b; exact S.htwoNe (by linear_combination hdet_b)
  subst hb_eq
  have hg_eq : g1 = g2 := by
    have hd_om : d1⁻¹ * d2 ∈ OmegaV K V Q := by
      rw [show d1⁻¹ * d2 = c1V⁻¹ * c2V by dsimp only [c1V, c2V, d1, d2]; group]; exact hOm
    cases g1 <;> cases g2
    · rfl
    · exact absurd (by simpa [d1, d2] using hd_om) hgSO_nOm
    · exact absurd (by simpa [d1, d2] using (OmegaV K V Q).inv_mem hd_om) hgSO_nOm
    · rfl
  exact ⟨rfl, hg_eq⟩

private lemma orthOdd_cos_cover_tail {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀)
    (bL : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (hbL_mem : bL.toEquiv ∈ GOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))
    (hbL_not_SO : bL.toEquiv ∉ SOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))
    (mP : Perm (Fin f.natDegree)) (mV gV : Perm (Fin M.a0 → GaloisField M.p M.fDeg))
    (hm : mP = C.ι.symm.permCongr mV)
    (hhV_G : mV⁻¹ * gV ∈ GOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat)) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    ∃ (b g : Bool) (s : Perm (Fin f.natDegree)), s ∈ Geometry.tr C.ι.symm (OmegaV K V Q) ∧
      C.ι.symm.permCongr gV =
        (if g then (mP * (if b then C.ι.symm.permCongr bL.toEquiv else 1)) * C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)
          else (mP * (if b then C.ι.symm.permCongr bL.toEquiv else 1))) * s := by
  intro K V Q
  have ⟨hidx_GS, hidx_SO, hgSO_mem, hgSO_nOm⟩ := orthOdd_polar_setup S
  rcases subgroup_index_two_cosets (inf_le_left : SOV K V Q ≤ GOV K V Q) hidx_GS hbL_mem hbL_not_SO (mV⁻¹ * gV) hhV_G with hSO | ⟨uV, huV, hu_eq⟩ <;>
  rcases subgroup_index_two_cosets (OmegaV_le_SOV Q) hidx_SO hgSO_mem hgSO_nOm (by first | exact uV | exact mV⁻¹ * gV) (by first | exact huV | exact hSO) with hOm | ⟨sV, hsV, hs_eq⟩
  · refine ⟨false, false, C.ι.symm.permCongr (mV⁻¹ * gV), ⟨_, hOm, rfl⟩, ?_⟩
    rw [hm]; simp only [Bool.false_eq_true, ↓reduceIte, mul_one, ← Equiv.permCongr_mul]; exact congrArg C.ι.symm.permCongr (by group)
  · refine ⟨false, true, C.ι.symm.permCongr sV, ⟨_, hsV, rfl⟩, ?_⟩
    have hgV_eq := eq_mul_of_inv_mul_eq hs_eq
    rw [hm]; simp only [Bool.false_eq_true, ↓reduceIte, mul_one, ← Equiv.permCongr_mul]; exact congrArg C.ι.symm.permCongr (by rw [hgV_eq]; group)
  · refine ⟨true, false, C.ι.symm.permCongr uV, ⟨_, hOm, rfl⟩, ?_⟩
    have hgV_eq := eq_mul_of_inv_mul_eq hu_eq
    rw [hm]; simp only [Bool.false_eq_true, ↓reduceIte, ← Equiv.permCongr_mul]; exact congrArg C.ι.symm.permCongr (by rw [hgV_eq]; group)
  · refine ⟨true, true, C.ι.symm.permCongr sV, ⟨_, hsV, rfl⟩, ?_⟩
    have h1 := eq_mul_of_inv_mul_eq hu_eq
    rw [hm]; simp only [↓reduceIte, ← Equiv.permCongr_mul]; exact congrArg C.ι.symm.permCongr (by rw [h1, hs_eq]; group)

private lemma orthOdd_cos_cover_wrap {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀)
    (bL : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (hbL_mem : bL.toEquiv ∈ GOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))
    (hbL_nSO : bL.toEquiv ∉ SOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))
    (pList : List (Perm (Fin f.natDegree))) {sP : Perm (Fin f.natDegree)} (hsP : sP ∈ pList)
    {r : ℕ} (hr : r < M.fDeg) (mV gV : Perm (Fin M.a0 → GaloisField M.p M.fDeg))
    (hm_eq : C.ι.symm.permCongr mV = (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * sP)
    (hhV : mV⁻¹ * gV ∈ GOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat)) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    let rcFn := (List.range M.fDeg).flatMap fun r => pList.flatMap fun s =>
      [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s,
       (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s * C.ι.symm.permCongr bL.toEquiv]
    ∃ c ∈ rcFn.flatMap (fun g0 => [g0, g0 * C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)]),
      ∃ s ∈ Geometry.tr C.ι.symm (OmegaV K V Q), C.ι.symm.permCongr gV = c * s := by
  intro K V Q rcFn
  let base := (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * sP
  obtain ⟨b, g', s, hs, hcov⟩ := orthOdd_cos_cover_tail S bL hbL_mem hbL_nSO base mV gV hm_eq.symm hhV
  have hbase : base * (if b then C.ι.symm.permCongr bL.toEquiv else 1) = if b then base * C.ι.symm.permCongr bL.toEquiv else base := by
    cases b <;> simp
  rw [hbase] at hcov
  have hmemB : (if b then base * C.ι.symm.permCongr bL.toEquiv else base) ∈ rcFn := by
    refine List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_flatMap.2 ⟨sP, hsP, ?_⟩⟩
    cases b; exact List.mem_cons_self; exact List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))
  have hmem0 : ∀ g0 ∈ rcFn, (if g' then g0 * C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv) else g0) ∈
      rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)] := fun g0 hg0 => by
    cases g'; exact List.mem_flatMap.2 ⟨g0, hg0, List.mem_cons_self⟩
    exact List.mem_flatMap.2 ⟨g0, hg0, List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))⟩
  cases g' <;> exact ⟨_, hmem0 _ hmemB, s, hs, hcov⟩

private lemma orthOdd_quot_GOV {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (r : ℕ)
    (mL : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (c0 c : GaloisField M.p M.fDeg) (hc0 : c0 ≠ 0) (hc : c ≠ 0) (hc_pow : c0 ^ (M.p ^ r) = c)
    (hm_Q : ∀ v, quadFormOfMat C.ρ M.qMat (mL v) = c0 * quadFormOfMat C.ρ M.qMat v)
    (gV : Perm (Fin M.a0 → GaloisField M.p M.fDeg))
    (hgL : gV ∈ GammaL (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg))
    (hs : ∀ a x, gV (a • x) = (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r) a • gV x)
    (hQg : ∀ v, quadFormOfMat C.ρ M.qMat (gV v) = c * quadFormOfMat C.ρ M.qMat v ^ M.p ^ r) :
    (orthOddFrob S r * mL.toEquiv)⁻¹ * gV ∈
      GOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat) := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  let mV := orthOddFrob S r * mL.toEquiv; let hV := mV⁻¹ * gV
  have hgV_add : ∀ x y, gV (x + y) = gV x + gV y := by obtain ⟨_, ha, _⟩ := hgL; exact ha
  have hm_G : mL.toEquiv ∈ GammaOV K V Q :=
    ⟨GLV_le_GammaL K V ⟨mL, rfl⟩, RingEquiv.refl K, c0, hc0, fun a x => map_smul mL a x, fun v => by simpa using hm_Q v⟩
  have hmV_G : mV ∈ GammaOV K V Q := (GammaOV K V Q).mul_mem (orthOddFrob_mem S r) hm_G
  have hmV_add : ∀ x y, mV (x + y) = mV x + mV y := by obtain ⟨⟨_, ha, _⟩, _⟩ := hmV_G; exact ha
  have hmV_sm : ∀ (a : K) (x : V), mV (a • x) = a ^ (M.p ^ r) • mV x := fun a x => by
    change orthOddFrob S r (mL (a • x)) = a ^ (M.p ^ r) • orthOddFrob S r (mL x); rw [map_smul, orthOddFrob_smul S r]
  let hVL : V ≃ₗ[K] V :=
    { toEquiv := hV, map_add' := fun x y => mV.injective (by simp [hV, Perm.mul_apply, hgV_add, hmV_add]),
      map_smul' := fun a x => mV.injective (by simp [hV, Perm.mul_apply, hs, hmV_sm, sigmaP_pow_apply]) }
  refine ⟨hVL, rfl, fun v => ?_⟩
  have hmQ : Q (mV (hV v)) = c0 ^ (M.p ^ r) * (Q (hV v)) ^ (M.p ^ r) := by
    change Q (orthOddFrob S r (mL (hV v))) = _; rw [orthOddFrob_Q S, hm_Q, mul_pow]
  have hmV_hv : mV (hV v) = gV v := by simp [hV, mV, Perm.mul_apply]
  rw [hmV_hv, hQg v, hc_pow] at hmQ
  exact (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r).injective (mul_left_cancel₀ hc (by
    rw [sigmaP_pow_apply r, sigmaP_pow_apply r]; exact hmQ.symm))

private lemma orthOdd_rcFn_nodup {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (pList : List (Perm (Fin f.natDegree))) (hp_nd : pList.Nodup)
    (bP : Perm (Fin f.natDegree))
    (hrc_inj : ∀ r1 ∈ List.range M.fDeg, ∀ r2 ∈ List.range M.fDeg, ∀ s1 ∈ pList, ∀ s2 ∈ pList, ∀ b1 b2 : Bool,
      ((C.ι.symm.permCongr (orthOddFrob S 1) ^ r1) * s1 * (if b1 then bP else 1)) =
      ((C.ι.symm.permCongr (orthOddFrob S 1) ^ r2) * s2 * (if b2 then bP else 1)) →
      r1 = r2 ∧ s1 = s2 ∧ b1 = b2) :
    ((List.range M.fDeg).flatMap fun r => pList.flatMap fun s =>
      [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s,
       (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s * bP]).Nodup := by
  have hmid_nd : ∀ r, (pList.flatMap fun s => [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s,
      (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s * bP]).Nodup := fun r =>
    flatMap_pair_nodup pList (fun s => (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s)
      (fun s => (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s * bP) hp_nd
      (fun s1 hs1 s2 hs2 he => by
        have hcon : (C.ι.symm.permCongr (orthOddFrob S 1) ^ 0) * s1 * 1 =
            (C.ι.symm.permCongr (orthOddFrob S 1) ^ 0) * s2 * bP := by
          rw [mul_assoc] at he; have := mul_left_cancel he
          simpa using this
        exact absurd (hrc_inj 0 (List.mem_range.2 C.hfDeg) 0 (List.mem_range.2 C.hfDeg) s1 hs1 s2 hs2 false true hcon).2.2 (by decide))
      (fun _ _ _ _ he => mul_left_cancel he)
      (fun _ _ _ _ he => mul_left_cancel (mul_right_cancel he))
  refine List.nodup_flatMap.2 ⟨fun r _ => hmid_nd r, List.pairwise_iff_getElem.2 ?_⟩
  intro i j hi hj hij; dsimp only [Function.onFun]; rw [List.disjoint_iff_ne]; intro x hx y hy hxy; subst hxy
  rcases List.mem_flatMap.1 hx with ⟨s1, hs1, hx1⟩; rcases List.mem_flatMap.1 hy with ⟨s2, hs2, hy1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hy1
  rcases hx1 with rfl | rfl <;> rcases hy1 with he | he
  · exact absurd (hrc_inj _ (List.getElem_mem hi) _ (List.getElem_mem hj) s1 hs1 s2 hs2 false false he).1 (by simp [Nat.ne_of_lt hij])
  · exact absurd (hrc_inj _ (List.getElem_mem hi) _ (List.getElem_mem hj) s1 hs1 s2 hs2 false true he).1 (by simp [Nat.ne_of_lt hij])
  · exact absurd (hrc_inj _ (List.getElem_mem hi) _ (List.getElem_mem hj) s1 hs1 s2 hs2 true false he).1 (by simp [Nat.ne_of_lt hij])
  · exact absurd (hrc_inj _ (List.getElem_mem hi) _ (List.getElem_mem hj) s1 hs1 s2 hs2 true true he).1 (by simp [Nat.ne_of_lt hij])

private lemma orthOdd_cosets_diff_det {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀)
    (bL : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (hbL_Q : ∀ x, quadFormOfMat C.ρ M.qMat (bL x) = quadFormOfMat C.ρ M.qMat x)
    (hbL_det : LinearMap.det bL.toLinearMap = -1)
    (_hbL_inv : bL.toEquiv⁻¹ = bL.toEquiv)
    {gi gj bi bj : Bool} {giP gjP : Perm (Fin f.natDegree)}
    {mV : Perm (Fin M.a0 → GaloisField M.p M.fDeg)}
    (hi_eq : giP = C.ι.symm.permCongr (mV * (if bi then bL.toEquiv else 1) * (if gi then (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv else 1)))
    (hj_eq : gjP = C.ι.symm.permCongr (mV * (if bj then bL.toEquiv else 1) * (if gj then (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv else 1)))
    (hne : giP ≠ gjP) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    let re0 := orthOddRe0 S; let rw0 := orthOddRw0 S
    ∃ L : V ≃ₗ[K] V, giP⁻¹ * gjP = C.ι.symm.permCongr L.toEquiv ∧ (∀ x, Q (L x) = Q x) ∧
      (LinearMap.det L.toLinearMap = -1 ∨ L.toEquiv = re0.toEquiv * rw0.toEquiv ∨ L.toEquiv = (re0.toEquiv * rw0.toEquiv)⁻¹) := by
  intro K V Q re0 rw0
  have ⟨_, _, hgSO_mem, _⟩ := orthOdd_polar_setup S
  let gsoL : V ≃ₗ[K] V := rw0.trans re0
  let g1L : V ≃ₗ[K] V := if gi then gsoL.symm else LinearEquiv.refl K V
  let g2L : V ≃ₗ[K] V := if gj then gsoL else LinearEquiv.refl K V
  let b1L : V ≃ₗ[K] V := if bi then bL.symm else LinearEquiv.refl K V
  let b2L : V ≃ₗ[K] V := if bj then bL else LinearEquiv.refl K V
  let L : V ≃ₗ[K] V := ((g2L.trans b2L).trans b1L).trans g1L
  have hre_inv : re0.toEquiv⁻¹ = re0.toEquiv := Equiv.ext fun _ => rfl
  have hrw_inv : rw0.toEquiv⁻¹ = rw0.toEquiv := Equiv.ext fun _ => rfl
  have hgso_to : gsoL.toEquiv = re0.toEquiv * rw0.toEquiv := rfl
  have hL_to : L.toEquiv = (if gi then re0.toEquiv * rw0.toEquiv else 1)⁻¹ *
      ((if bi then bL.toEquiv else 1)⁻¹ * (if bj then bL.toEquiv else 1)) * (if gj then re0.toEquiv * rw0.toEquiv else 1) :=
    Equiv.ext fun v => by
      simp only [L, LinearEquiv.coe_toEquiv, LinearEquiv.trans_apply, Perm.mul_apply]
      have h1 : ∀ y, g1L y = (if gi then re0.toEquiv * rw0.toEquiv else 1)⁻¹ y := fun y => by
        cases gi; rfl; change rw0.symm (re0.symm y) = (re0.toEquiv * rw0.toEquiv)⁻¹ y
        rw [mul_inv_rev, Perm.mul_apply, hre_inv, hrw_inv]; rfl
      have h2 : ∀ y, g2L y = (if gj then re0.toEquiv * rw0.toEquiv else 1) y := fun y => by cases gj <;> rfl
      have h3 : ∀ y, b1L y = (if bi then bL.toEquiv else 1)⁻¹ y := fun y => by cases bi <;> rfl
      have h4 : ∀ y, b2L y = (if bj then bL.toEquiv else 1) y := fun y => by cases bj <;> rfl
      rw [h1, h3, h4, h2]
  have hQ_gso : ∀ y, Q (gsoL y) = Q y := fun y => by
    dsimp only [gsoL, LinearEquiv.trans_apply]; rw [orthOddRe0_Q S]; dsimp only [rw0, orthOddRw0]; rw [reflV_Q]
  have hL_Q : ∀ x, Q (L x) = Q x := fun x => by
    have hg1 : ∀ y, Q (g1L y) = Q y := fun y => by
      cases gi; rfl; change Q (gsoL.symm y) = Q y; conv_rhs => rw [← gsoL.apply_symm_apply y, hQ_gso]
    have hg2 : ∀ y, Q (g2L y) = Q y := fun y => by cases gj; rfl; exact hQ_gso y
    have hb2 : ∀ y, Q (b2L y) = Q y := fun y => by cases bj; rfl; exact hbL_Q y
    have hb1 : ∀ y, Q (b1L y) = Q y := fun y => by
      cases bi; rfl; change Q (bL.symm y) = Q y; conv_rhs => rw [← bL.apply_symm_apply y, hbL_Q]
    simp only [L, LinearEquiv.trans_apply, hg1, hb1, hb2, hg2]
  have heq_tr : giP⁻¹ * gjP = C.ι.symm.permCongr L.toEquiv := by
    dsimp only [re0, rw0] at hL_to
    rw [hi_eq, hj_eq, ← permCongr_inv_perm, ← Equiv.permCongr_mul, hL_to]; exact congrArg C.ι.symm.permCongr (by group)
  refine ⟨L, heq_tr, hL_Q, ?_⟩
  by_cases hbb : bi = bj
  · subst hbb; right
    have hL_simp : L.toEquiv = (if gi then re0.toEquiv * rw0.toEquiv else 1)⁻¹ * (if gj then re0.toEquiv * rw0.toEquiv else 1) := by rw [hL_to]; group
    cases gi <;> cases gj
    · exact absurd (by rw [hi_eq, hj_eq]) hne
    · left; simp [hL_simp]
    · right; simp [hL_simp]
    · exact absurd (by rw [hi_eq, hj_eq]) hne
  · left
    have hdet_inv : ∀ (e : V ≃ₗ[K] V) (c : K), LinearMap.det e.toLinearMap = c → LinearMap.det e.symm.toLinearMap = c⁻¹ := fun e c hc => by
      have hm : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext v; simp
      have hd := congrArg LinearMap.det hm; rw [LinearMap.det_comp, hc, LinearMap.det_id] at hd
      exact eq_inv_of_mul_eq_one_left hd
    have hd_so : LinearMap.det gsoL.toLinearMap = 1 := (mem_SLV_iff_det gsoL).1 (by change re0.toEquiv * rw0.toEquiv ∈ SLV K V; exact hgSO_mem.2)
    have hgj_det : LinearMap.det g2L.toLinearMap = 1 := by cases gj; simp [g2L]; exact hd_so
    have hgi_det : LinearMap.det g1L.toLinearMap = 1 := by cases gi; simp [g1L]; dsimp only [g1L]; simpa [inv_one] using hdet_inv gsoL 1 hd_so
    have hb21_det : LinearMap.det (b2L.trans b1L).toLinearMap = -1 := by
      cases bi <;> cases bj
      · exact absurd rfl hbb
      · simpa [b1L, b2L] using hbL_det
      · simpa [b1L, b2L, inv_neg, inv_one] using hdet_inv bL (-1) hbL_det
      · exact absurd rfl hbb
    rw [show L = g2L.trans ((b2L.trans b1L).trans g1L) from LinearEquiv.ext fun _ => rfl,
      ← LinearEquiv.coe_det, LinearEquiv.det_trans, LinearEquiv.det_trans,
      Units.val_mul, Units.val_mul, LinearEquiv.coe_det, LinearEquiv.coe_det, LinearEquiv.coe_det,
      hgj_det, hb21_det, hgi_det, one_mul, mul_one]

private lemma orthOdd_cosets_finish {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (rcFn : List (Perm (Fin f.natDegree)))
    (bL : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (hbL_Q : ∀ x, quadFormOfMat C.ρ M.qMat (bL x) = quadFormOfMat C.ρ M.qMat x)
    (hbL_det : LinearMap.det bL.toLinearMap = -1)
    (hbL_inv : bL.toEquiv⁻¹ = bL.toEquiv)
    (rOf : Perm (Fin f.natDegree) → ℕ)
    (mOf : Perm (Fin f.natDegree) → (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (c0Of cOf : Perm (Fin f.natDegree) → (GaloisField M.p M.fDeg)ˣ)
    (bOf : Perm (Fin f.natDegree) → Bool)
    (hcos_some : orthOddCosets? M es d δ₀ = some (rcFn, C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv),
      rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)]))
    (hrc_nd : rcFn.Nodup) (hrc1 : (1 : Perm (Fin f.natDegree)) ∈ rcFn) (hrc_len : rcFn.length ≤ M.fDeg * (2 * M.q))
    (hrc_cov : ∀ g ∈ Geometry.tr C.ι.symm (GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat)),
      ∃ c ∈ rcFn.flatMap (fun g0 => [g0, g0 * C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)]),
        ∃ s ∈ Geometry.tr C.ι.symm (OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat)), g = c * s)
    (hrc_prop : ∀ g0 ∈ rcFn, rOf g0 < M.fDeg ∧
      g0 = C.ι.symm.permCongr (orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then bL.toEquiv else 1)) ∧
      (∀ v, quadFormOfMat C.ρ M.qMat (mOf g0 v) = (c0Of g0 : GaloisField M.p M.fDeg) * quadFormOfMat C.ρ M.qMat v) ∧
      (cOf g0 : GaloisField M.p M.fDeg) = (c0Of g0 : GaloisField M.p M.fDeg) ^ (M.p ^ rOf g0) ∧
      (orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then bL.toEquiv else 1)) ∈
        GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat) ∧
      (∀ v, quadFormOfMat C.ρ M.qMat ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then bL.toEquiv else 1)) v) =
        (cOf g0 : GaloisField M.p M.fDeg) * (quadFormOfMat C.ρ M.qMat v) ^ (M.p ^ rOf g0)) ∧
      (∀ u v, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat)
          ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then bL.toEquiv else 1)) u)
          ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then bL.toEquiv else 1)) v) =
        (cOf g0 : GaloisField M.p M.fDeg) * (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) u v) ^ (M.p ^ rOf g0)))
    (huniq_cos : ∀ g0₁ ∈ rcFn, ∀ g0₂ ∈ rcFn, ∀ g1 g2 : Bool,
      ((orthOddFrob S (rOf g0₁) * (mOf g0₁).toEquiv * (if bOf g0₁ then bL.toEquiv else 1) *
          (if g1 then (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv else 1))⁻¹ *
        (orthOddFrob S (rOf g0₂) * (mOf g0₂).toEquiv * (if bOf g0₂ then bL.toEquiv else 1) *
          (if g2 then (orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv else 1))) ∈
        OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat) →
      g0₁ = g0₂ ∧ g1 = g2)
    (hm_uniq : ∀ g0₁ ∈ rcFn, ∀ g0₂ ∈ rcFn, rOf g0₁ = rOf g0₂ → cOf g0₁ = cOf g0₂ → mOf g0₁ = mOf g0₂) :
    OrthOddCosetsPost S := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  let re0 := orthOddRe0 S; let rw0 := orthOddRw0 S; let B := QuadraticMap.polarBilin Q
  refine ⟨⟨_, _, _, hcos_some⟩, ?_⟩
  intro rc gSO cosetsA0 hcos
  obtain ⟨hrc_eq, h2⟩ := Prod.mk.inj (Option.some.inj (hcos.symm.trans hcos_some))
  obtain ⟨hgSO_eq, hcos_eq⟩ := Prod.mk.inj h2
  subst rc; rw [hgSO_eq, hcos_eq]
  have ⟨_, _, hgSO_mem, hgSO_nOm⟩ := orthOdd_polar_setup S
  have hcos_disj : ∀ (i j : Fin (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).length) s,
      s ∈ Geometry.tr C.ι.symm (OmegaV K V Q) →
      (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get i =
        (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get j * s → i = j := fun i j s hs heq => by
    refine Fin.ext (congrArg Fin.val (flatMap_map_coset_uniq rcFn (fun _ => [false, true])
      (fun g0 g => if g then g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv) else g0) hrc_nd (fun _ _ => by decide)
      (fun g0₁ hg1 g1 _ g0₂ hg2 g2 _ t ht he => by
        obtain ⟨_, hg01, _⟩ := hrc_prop g0₁ hg1; obtain ⟨_, hg02, _⟩ := hrc_prop g0₂ hg2
        rcases ht with ⟨tV, htV, rfl⟩
        have hV := congrArg C.ι.permCongr he; rw [hg01, hg02] at hV
        have he1 : orthOddFrob S (rOf g0₁) * (mOf g0₁).toEquiv * (if bOf g0₁ then bL.toEquiv else 1) *
              (if g1 then re0.toEquiv * rw0.toEquiv else 1) =
            orthOddFrob S (rOf g0₂) * (mOf g0₂).toEquiv * (if bOf g0₂ then bL.toEquiv else 1) *
              (if g2 then re0.toEquiv * rw0.toEquiv else 1) * tV := by
          cases g1 <;> cases g2 <;> simpa [Equiv.permCongr_mul, permCongr_cancel] using hV
        have hc_om : ((orthOddFrob S (rOf g0₁) * (mOf g0₁).toEquiv * (if bOf g0₁ then bL.toEquiv else 1) *
              (if g1 then re0.toEquiv * rw0.toEquiv else 1))⁻¹ *
            (orthOddFrob S (rOf g0₂) * (mOf g0₂).toEquiv * (if bOf g0₂ then bL.toEquiv else 1) *
              (if g2 then re0.toEquiv * rw0.toEquiv else 1))) ∈ OmegaV K V Q := by
          rw [he1, show ∀ a : Perm V, (a * tV)⁻¹ * a = tV⁻¹ from fun a => by group]; exact (OmegaV K V Q).inv_mem htV
        exact huniq_cos g0₁ hg1 g0₂ hg2 g1 g2 hc_om)
      ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩ s hs (by simpa using heq)))
  have h0v : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig]; exact C.h0
  refine ⟨⟨_, hgSO_mem, rfl⟩, (fun ⟨gV, hgV, hg⟩ => hgSO_nOm (by
    have hV := congrArg C.ι.permCongr hg
    change C.ι.permCongr (C.ι.symm.permCongr gV) =
      C.ι.permCongr (C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)) at hV
    rw [permCongr_cancel, permCongr_cancel] at hV; exact hV ▸ hgV)),
    ⟨vecOf C.ρ (es[0]'(by rw [S.he_len]; have := C.ha15; omega)), vecOf C.ρ (M.coord S.xw), S.hQ0, S.hwQ, by rw [permCongr_cancel]; rfl⟩,
    ?_, hrc1, List.mem_flatMap.2 ⟨1, hrc1, List.mem_cons_self⟩, ?_, hrc_cov, hcos_disj, hrc_len, ?_, ?_⟩
  · intro c hc; rcases List.mem_flatMap.1 hc with ⟨g0, hg0, hcm⟩; obtain ⟨_, hg0_eq, _, _, hG, _, _⟩ := hrc_prop g0 hg0
    rcases List.mem_cons.1 hcm with rfl | hcm'
    · exact ⟨_, hG, hg0_eq.symm⟩
    · rcases List.mem_singleton.1 hcm' with rfl; rw [hg0_eq, ← Equiv.permCongr_mul]
      exact ⟨_, (GammaOV K V Q).mul_mem hG (GOV_le_GammaOV Q hgSO_mem.1), rfl⟩
  · intro g0 hg0; obtain ⟨hr, hg0_eq, _, _, hG, hQ, hB⟩ := hrc_prop g0 hg0
    refine ⟨⟨_, hG, hg0_eq.symm⟩, ?_, rOf g0, cOf g0, hr,
      fun v => by (conv_lhs => rw [hg0_eq, permCongr_cancel]); exact hQ v,
      fun u v => by (conv_lhs => rw [hg0_eq, permCongr_cancel]); exact hB u v⟩
    rw [hg0_eq, Equiv.permCongr_apply]
    rw [show C.ι.symm.symm M.origin = 0 from by rw [Equiv.symm_symm, h0v], GammaL_map_zero K V hG.1, ← h0v, C.ι.symm_apply_apply]
  · simp only [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]
    exact Nat.mul_le_mul_right 2 hrc_len
  · intro i j hij
    have hex : ∀ k : Fin (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).length,
        ∃ (g : Bool) (g0 : Perm (Fin f.natDegree)), g0 ∈ rcFn ∧
          (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get k =
            C.ι.symm.permCongr (orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then bL.toEquiv else 1) *
              (if g then re0.toEquiv * rw0.toEquiv else 1)) ∧
          ∀ u v, B (C.ι.permCongr ((rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get k) u)
            (C.ι.permCongr ((rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get k) v) =
            (cOf g0 : K) * (B u v) ^ (M.p ^ rOf g0) := fun k => by
      rcases List.mem_flatMap.1 (List.getElem_mem k.2) with ⟨g0, hg0, hkm⟩
      obtain ⟨_, hg0_eq, _, _, _, _, hB⟩ := hrc_prop g0 hg0
      have hB' : ∀ (g : Bool), (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get k =
          (if g then g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv) else g0) →
          C.ι.symm.permCongr (orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then bL.toEquiv else 1) *
              (if g then re0.toEquiv * rw0.toEquiv else 1)) =
            (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get k ∧
          ∀ u v, B (C.ι.permCongr ((rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get k) u)
            (C.ι.permCongr ((rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get k) v) =
            (cOf g0 : K) * (B u v) ^ (M.p ^ rOf g0) := fun g hk => ⟨by
        cases g
        · rw [hk, ite_eq_right Bool.false_ne_true]; (conv_rhs => rw [hg0_eq]); simp
        · rw [hk, ite_eq_left rfl]; (conv_rhs => rw [hg0_eq, ← Equiv.permCongr_mul]); simp, fun u v => by
        cases g
        · (conv_lhs => rw [hk, ite_eq_right Bool.false_ne_true, hg0_eq, permCongr_cancel]); exact hB u v
        · (conv_lhs => rw [hk, ite_eq_left rfl, hg0_eq, ← Equiv.permCongr_mul, permCongr_cancel])
          change B ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * if bOf g0 = true then bL.toEquiv else 1) (re0 (rw0 u)))
            ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * if bOf g0 = true then bL.toEquiv else 1) (re0 (rw0 v))) = _
          rw [hB]; congr 1; congr 1; rw [polarBilin_eq_sub Q, polarBilin_eq_sub Q u v]
          have hre0_add : re0 (rw0 (u + v)) = re0 (rw0 u) + re0 (rw0 v) := by rw [map_add, map_add]
          have hre0_Q : ∀ z, Q (re0 (rw0 z)) = Q z := fun z => by dsimp only [re0, rw0]; rw [orthOddRe0_Q]; exact reflV_Q Q _ _ _
          rw [← hre0_add, hre0_Q, hre0_Q, hre0_Q]⟩
      rcases List.mem_cons.1 hkm with h1 | h2
      · have h := hB' false (by simpa using h1); exact ⟨false, g0, hg0, h.1.symm, h.2⟩
      · have h := hB' true (by simpa using List.mem_singleton.1 h2); exact ⟨true, g0, hg0, h.1.symm, h.2⟩
    obtain ⟨gi, g0i, hg0i, hi_eq, hBi⟩ := hex i; obtain ⟨gj, g0j, hg0j, hj_eq, hBj⟩ := hex j
    refine ⟨rOf g0i, rOf g0j, cOf g0i, cOf g0j, (hrc_prop g0i hg0i).1, (hrc_prop g0j hg0j).1, hBi, hBj, ?_⟩
    by_cases hrc : rOf g0i ≠ rOf g0j ∨ cOf g0i ≠ cOf g0j
    · rcases hrc with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · push Not at hrc; obtain ⟨hr_eq, hc_eq⟩ := hrc
      have hmij := hm_uniq g0i hg0i g0j hg0j hr_eq hc_eq
      have hj_eq' := hj_eq; rw [← hr_eq, ← hmij] at hj_eq'
      right; right
      have hne : (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get i ≠
          (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]).get j :=
        fun h => hij (hcos_disj i j 1 (Geometry.tr C.ι.symm (OmegaV K V Q)).one_mem (by rw [mul_one, h]))
      obtain ⟨L, heq, hLQ, hdet⟩ := orthOdd_cosets_diff_det S bL hbL_Q hbL_det hbL_inv hi_eq hj_eq' hne
      exact ⟨L, heq, hLQ, by simpa [permCongr_cancel] using hdet⟩

private lemma orthOdd_stepSq_inv (C : OrthCtx ℓ M) (l acc : List (Fin M.q))
    (h1 : acc.Nodup) (h1m : M.ops.one ∈ acc) (h2 : ∀ x ∈ acc, x ≠ M.ops.zero)
    (h3 : ∀ x ∈ acc, ∀ y ∈ acc, C.ρ x ^ 2 = C.ρ y ^ 2 → x = y)
    (hl_nd : l.Nodup) (hl : ∀ z ∈ l, z ≠ M.ops.zero ∧ (z ≠ M.ops.one → z ∉ acc)) :
    let r := l.foldl (orthOddStepSq M) acc
    r.Nodup ∧ M.ops.one ∈ r ∧ (∀ x ∈ r, x ≠ M.ops.zero) ∧
    (∀ x ∈ r, ∀ y ∈ r, C.ρ x ^ 2 = C.ρ y ^ 2 → x = y) ∧
    (∀ x ∈ acc, x ∈ r) ∧ (∀ x ∈ l, ∃ y ∈ r, y = x ∨ y = ffNeg M.ops x) := by
  induction l generalizing acc with
  | nil => exact ⟨h1, h1m, h2, h3, fun _ h => h, fun _ h => by cases h⟩
  | cons a xs ih =>
      obtain ⟨ha_not_xs, hxs_nd⟩ := List.nodup_cons.1 hl_nd
      have ha0 := (hl a List.mem_cons_self).1; have ha_not_acc := (hl a List.mem_cons_self).2
      have hstep : (orthOddStepSq M acc a).Nodup ∧ M.ops.one ∈ orthOddStepSq M acc a ∧
          (∀ x ∈ orthOddStepSq M acc a, x ≠ M.ops.zero) ∧
          (∀ x ∈ orthOddStepSq M acc a, ∀ y ∈ orthOddStepSq M acc a, C.ρ x ^ 2 = C.ρ y ^ 2 → x = y) ∧
          (∀ z ∈ xs, z ≠ M.ops.zero ∧ (z ≠ M.ops.one → z ∉ orthOddStepSq M acc a)) ∧
          (∀ x ∈ acc, x ∈ orthOddStepSq M acc a) := by
        dsimp only [orthOddStepSq]; split_ifs with hif
        · exact ⟨h1, h1m, h2, h3, fun z hz => hl z (List.mem_cons_of_mem _ hz), fun _ h => h⟩
        · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hif
          have ha_mem : a ∉ acc := ha_not_acc hif.1; have hneg_mem : ffNeg M.ops a ∉ acc := hif.2
          have hnodup' : (acc ++ [a]).Nodup := List.nodup_append.2 ⟨h1, List.nodup_singleton _, fun x hx y hy he => by
            simp at hy; subst hy; subst he; exact ha_mem hx⟩
          have hinj' : ∀ x ∈ acc ++ [a], ∀ y ∈ acc ++ [a], C.ρ x ^ 2 = C.ρ y ^ 2 → x = y := fun x hx y hy hsq => by
            have hsq_eq : ∀ u ∈ acc, C.ρ u ^ 2 = C.ρ a ^ 2 → False := fun u hu hu_eq => by
              rcases mul_eq_zero.1 (by linear_combination hu_eq : (C.ρ u - C.ρ a) * (C.ρ u + C.ρ a) = 0) with h | h
              · exact ha_mem (C.ρ.injective (sub_eq_zero.1 h) ▸ hu)
              · exact hneg_mem ((show ffNeg M.ops a = u from C.ρ.injective (by rw [ffNeg_eq C.ρ C.h0 C.hadd]; linear_combination -h)) ▸ hu)
            rcases List.mem_append.1 hx with hx1 | hx2 <;> rcases List.mem_append.1 hy with hy1 | hy2
            · exact h3 x hx1 y hy1 hsq
            · simp at hy2; subst hy2; exact absurd hsq (hsq_eq x hx1)
            · simp at hx2; subst hx2; exact absurd hsq.symm (hsq_eq y hy1)
            · simp at hx2 hy2; rw [hx2, hy2]
          refine ⟨hnodup', List.mem_append_left _ h1m, fun x hx => ?_, hinj', fun z hz => ?_, fun _ h => List.mem_append_left _ h⟩
          · rcases List.mem_append.1 hx with hx | hx; exact h2 x hx; simp at hx; subst hx; exact ha0
          · exact ⟨(hl z (List.mem_cons_of_mem _ hz)).1, fun hz1 hm => by
              rcases List.mem_append.1 hm with hm | hm
              · exact (hl z (List.mem_cons_of_mem _ hz)).2 hz1 hm
              · simp at hm; exact ha_not_xs (hm ▸ hz)⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ih (orthOddStepSq M acc a) hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hxs_nd hstep.2.2.2.2.1
      refine ⟨r1, r2, r3, r4, fun x hx => r5 x (hstep.2.2.2.2.2 x hx), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxm
      · rw [List.foldl_cons]; by_cases hif : (x == M.ops.one || decide (ffNeg M.ops x ∈ acc)) = true
        · have hs : orthOddStepSq M acc x = acc := by simp [orthOddStepSq, hif]
          rw [hs] at r2 r5 ⊢
          rcases Bool.or_eq_true_iff.1 hif with h1 | hn
          · exact ⟨M.ops.one, r2, Or.inl (beq_iff_eq.1 h1).symm⟩
          · exact ⟨ffNeg M.ops x, r5 _ (decide_eq_true_iff.1 hn), Or.inr rfl⟩
        · have hs : orthOddStepSq M acc x = acc ++ [x] := by simp [orthOddStepSq, hif]
          rw [hs] at r5 ⊢
          exact ⟨x, r5 _ (List.mem_append_right _ (List.mem_singleton_self _)), Or.inl rfl⟩
      · exact r6 x hxm

private lemma orthOdd_rc_prop {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀)
    (bL : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (hbL_Q : ∀ y, quadFormOfMat C.ρ M.qMat (bL y) = quadFormOfMat C.ρ M.qMat y)
    (r : ℕ) (mL : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (c0 : GaloisField M.p M.fDeg) (hc0 : c0 ≠ 0)
    (hqm : ∀ v, quadFormOfMat C.ρ M.qMat (mL v) = c0 * quadFormOfMat C.ρ M.qMat v) (b : Bool) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    let gV := orthOddFrob S r * mL.toEquiv * (if b then bL.toEquiv else 1)
    gV ∈ GammaOV K V Q ∧
    (∀ v, Q (gV v) = c0 ^ (M.p ^ r) * (Q v) ^ (M.p ^ r)) ∧
    (∀ u v, QuadraticMap.polarBilin Q (gV u) (gV v) = c0 ^ (M.p ^ r) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ r)) := by
  intro K V Q gV
  let B := QuadraticMap.polarBilin Q
  have hm_G : mL.toEquiv ∈ GammaOV K V Q :=
    ⟨GLV_le_GammaL K V ⟨mL, rfl⟩, RingEquiv.refl K, c0, hc0, fun a x => map_smul mL a x, fun v => by simpa using hqm v⟩
  have hb_G : (if b then bL.toEquiv else 1) ∈ GOV K V Q := by
    cases b; exact (GOV K V Q).one_mem; exact ⟨bL, rfl, hbL_Q⟩
  have hG : gV ∈ GammaOV K V Q := (GammaOV K V Q).mul_mem ((GammaOV K V Q).mul_mem (orthOddFrob_mem S r) hm_G) (GOV_le_GammaOV Q hb_G)
  have hQ : ∀ v, Q (gV v) = c0 ^ (M.p ^ r) * (Q v) ^ (M.p ^ r) := fun v => by
    have hQb : ∀ y, Q ((if b then bL.toEquiv else 1) y) = Q y := fun y => by cases b; rfl; exact hbL_Q y
    change Q (orthOddFrob S r (mL ((if b then bL.toEquiv else 1) v))) = _; rw [orthOddFrob_Q S, hqm, hQb, mul_pow]
  have hB : ∀ u v, B (gV u) (gV v) = c0 ^ (M.p ^ r) * (B u v) ^ (M.p ^ r) := fun u v => by
    have hadd : gV (u + v) = gV u + gV v := by obtain ⟨⟨_, ha, _⟩, _⟩ := hG; exact ha u v
    rw [polarBilin_eq_sub Q, polarBilin_eq_sub Q u v, ← hadd, hQ, hQ, hQ]
    simp only [← sigmaP_pow_apply r, ← mul_sub, ← RingEquiv.map_sub]
  exact ⟨hG, hQ, hB⟩

private lemma orthOdd_odd_c_isSquare {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (ha_par : M.a0 % 2 = 1) (c' : GaloisField M.p M.fDeg) (hc'0 : c' ≠ 0)
    (g1L : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg))
    (hg1_Q : ∀ v, quadFormOfMat C.ρ M.qMat (g1L v) = c' * quadFormOfMat C.ρ M.qMat v) : IsSquare c' := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  let B := QuadraticMap.polarBilin Q; let denoms := orthOddDenoms M d
  let esK := es.map (vecOf C.ρ)
  let b_orth : Module.Basis (Fin esK.length) K V := Module.Basis.mk S.hli S.htop
  have hesK_len : esK.length = M.a0 := by simp [esK, S.he_len]
  let A := LinearMap.toMatrix b_orth b_orth g1L.toLinearMap
  let G : Matrix (Fin esK.length) (Fin esK.length) K :=
    Matrix.diagonal fun i => C.ρ (denoms[i.1]'(by rw [orthOddDenoms_length]; omega))
  have hb_app : ∀ i : Fin esK.length, b_orth i = esK[i.1] := fun i => Module.Basis.mk_apply S.hli S.htop i
  have horth_b : ∀ k l : Fin esK.length, B (b_orth k) (b_orth l) = G k l := fun k l => by
    rw [hb_app k, hb_app l]; simp only [G, Matrix.diagonal_apply, esK, List.getElem_map, denoms]
    simpa only [Fin.ext_iff] using S.horth_d ⟨k.1, by omega⟩ ⟨l.1, by omega⟩
  have hbi : ∀ x : Fin esK.length, g1L (b_orth x) = ∑ k : Fin esK.length, A k x • b_orth k := fun x =>
    (b_orth.sum_repr (g1L (b_orth x))).symm.trans (Finset.sum_congr rfl fun k _ => by
      change b_orth.repr (g1L.toLinearMap (b_orth x)) k • b_orth k = A k x • b_orth k
      rw [← LinearMap.toMatrix_apply])
  have hAGA : Aᵀ * G * A = c' • G := by
    ext i j
    have hBg : B (g1L (b_orth i)) (g1L (b_orth j)) = c' * B (b_orth i) (b_orth j) := by
      rw [polarBilin_eq_sub Q, polarBilin_eq_sub Q (b_orth i) (b_orth j), ← map_add, hg1_Q, hg1_Q, hg1_Q]; ring
    rw [hbi i, hbi j, horth_b i j] at hBg
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hBg
    simp_rw [horth_b] at hBg
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact Eq.trans (Finset.sum_congr rfl fun l _ => mul_comm _ _) hBg
  have hdet_eq := congrArg Matrix.det hAGA
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at hdet_eq
  rw [show c' ^ esK.length = c' ^ M.a0 from congrArg (c' ^ ·) hesK_len] at hdet_eq
  have hG0 : Matrix.det G ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => S.hdne ⟨i.1, by omega⟩
  have hdet_sq : (Matrix.det A) ^ 2 = c' ^ M.a0 := by
    have := mul_right_cancel₀ hG0 (by linear_combination hdet_eq : Matrix.det A * Matrix.det A * Matrix.det G = c' ^ M.a0 * Matrix.det G)
    simpa [sq] using this
  have h2m : M.a0 / 2 * 2 + 1 = M.a0 := by omega
  have hc_pow : c' ^ M.a0 = (c' ^ (M.a0 / 2)) ^ 2 * c' := by
    calc c' ^ M.a0 = c' ^ (M.a0 / 2 * 2 + 1) := by rw [h2m]
      _ = (c' ^ (M.a0 / 2)) ^ 2 * c' := by rw [pow_add, pow_one, pow_mul]
  rw [hc_pow] at hdet_sq
  have hpow0 : c' ^ (M.a0 / 2) ≠ 0 := pow_ne_zero _ hc'0
  refine ⟨Matrix.det A / (c' ^ (M.a0 / 2)), ?_⟩
  rw [div_mul_div_comm, ← sq, ← sq, eq_div_iff (pow_ne_zero 2 hpow0), hdet_sq, mul_comm]

private lemma orthOdd_cosets_prefix {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) :
    orthOddCosets? M es d δ₀ =
      if M.a0 % 2 == 1 then
        let sqReps := (orthOddNz M).foldl (orthOddStepSq M) [M.ops.one]
        (sqReps.mapM fun lam => affPerm? M (vScale M.ops lam) (vScale M.ops (ffInv M.ops lam))).bind fun sP =>
          (affPerm? M (vNeg M.ops) (vNeg M.ops)).map fun negI =>
            let rc := (List.range M.fDeg).flatMap fun r => sP.flatMap fun s =>
              [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s, (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s * negI]
            (rc, C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv),
              rc.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)])
      else
        ((orthOddNz M).mapM (orthOddScaleEven? M es d)).bind fun mP =>
          (affPerm? M (orthOddRefl M (es[0]'(by rw [S.he_len]; have := C.ha15; omega)))
            (orthOddRefl M (es[0]'(by rw [S.he_len]; have := C.ha15; omega)))).map fun r0 =>
            let rc := (List.range M.fDeg).flatMap fun r => mP.flatMap fun m =>
              [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * m, (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * m * r0]
            (rc, C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv),
              rc.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)]) := by
  obtain ⟨he0ff, href1, href2⟩ := orthOdd_refl_some S
  rw [orthOddCosets?_eq]; dsimp only; simp only [S.hγ0, Option.bind_some]
  rw [he0ff, orthOddFrob_affPerm S]; simp only [S.hxw, Option.bind_some]; rw [href1]; rfl

private lemma orthOdd_rcFn_nodup_len {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (pList : List (Perm (Fin f.natDegree))) (hp_nd : pList.Nodup)
    (hp_len : pList.length ≤ M.q) (bP : Perm (Fin f.natDegree))
    (hrc_inj : ∀ r1 ∈ List.range M.fDeg, ∀ r2 ∈ List.range M.fDeg, ∀ s1 ∈ pList, ∀ s2 ∈ pList, ∀ b1 b2 : Bool,
      ((C.ι.symm.permCongr (orthOddFrob S 1) ^ r1) * s1 * (if b1 then bP else 1)) =
      ((C.ι.symm.permCongr (orthOddFrob S 1) ^ r2) * s2 * (if b2 then bP else 1)) →
      r1 = r2 ∧ s1 = s2 ∧ b1 = b2) :
    let rcFn := (List.range M.fDeg).flatMap fun r => pList.flatMap fun s =>
      [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s, (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s * bP]
    rcFn.Nodup ∧ rcFn.length ≤ M.fDeg * (2 * M.q) := by
  refine ⟨orthOdd_rcFn_nodup S pList hp_nd bP hrc_inj, ?_⟩
  have hmid : ∀ r, (pList.flatMap fun s => [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s,
      (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s * bP]).length = 2 * pList.length := fun r => by
    rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  rw [List.length_flatMap]; simp_rw [hmid]; simp [List.map_const', List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hp_len)

private lemma orthOdd_scLP_some (C : OrthCtx ℓ M) (lam : Fin M.q) (h0 : C.ρ lam ≠ 0) :
    affPerm? M (vScale M.ops lam) (vScale M.ops (ffInv M.ops lam)) =
      some (C.ι.symm.permCongr (orthOddScL (Units.mk0 (C.ρ lam) h0)).toEquiv) :=
  affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn _
    (fun v => by show (orthOddScL _).toEquiv (vecOf C.ρ v) = vecOf C.ρ (vScale M.ops lam v); rw [vecOf_vScale C.ρ C.hmul lam v]; rfl)
    (fun v => by show (orthOddScL _).toEquiv⁻¹ (vecOf C.ρ v) = vecOf C.ρ (vScale M.ops (ffInv M.ops lam) v); rw [vecOf_vScale C.ρ C.hmul, ffInv_eq C.ρ C.h1 C.hmul h0]; rfl)

private lemma orthOdd_flat2_len {α : Type*} (k : ℕ) (g : ℕ → α × α) :
    ((List.range k).flatMap fun r => [(g r).1, (g r).2]).length = 2 * k := by
  induction k with | zero => simp | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, ih]; simp; omega

private lemma orthOdd_flat2_get {α : Type*} (k : ℕ) (g : ℕ → α × α) (r : ℕ) (hr : r < k) :
    ((List.range k).flatMap fun r => [(g r).1, (g r).2])[2 * r]'(by rw [orthOdd_flat2_len]; omega) = (g r).1 ∧
    ((List.range k).flatMap fun r => [(g r).1, (g r).2])[2 * r + 1]'(by rw [orthOdd_flat2_len]; omega) = (g r).2 := by
  induction k with | zero => omega | succ k ih =>
    have happ : (List.range (k + 1)).flatMap (fun r => [(g r).1, (g r).2]) =
        ((List.range k).flatMap fun r => [(g r).1, (g r).2]) ++ [(g k).1, (g k).2] := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [happ]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hr) with hr' | rfl
    · rw [List.getElem_append_left (by rw [orthOdd_flat2_len]; omega), List.getElem_append_left (by rw [orthOdd_flat2_len]; omega)]; exact ih hr'
    · rw [List.getElem_append_right (by rw [orthOdd_flat2_len]), List.getElem_append_right (by rw [orthOdd_flat2_len]; omega)]
      simp [show 2 * r - r * 2 = 0 by omega, show 2 * r + 1 - r * 2 = 1 by omega]

private lemma orthOdd_odd_cos_cover {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (ha_par : M.a0 % 2 = 1)
    (sqReps : List (Fin M.q)) (sP0 : List (Perm (Fin f.natDegree)))
    (hsq_nz : ∀ x ∈ sqReps, x ≠ M.ops.zero)
    (hsq_cov : ∀ x ∈ orthOddNz M, ∃ y ∈ sqReps, y = x ∨ y = ffNeg M.ops x)
    (hsP0_m2 : ∀ lam ∈ sqReps, ∃ s ∈ sP0, ∃ (h0 : C.ρ lam ≠ 0),
      s = C.ι.symm.permCongr (orthOddScL (Units.mk0 (C.ρ lam) h0)).toEquiv)
    (g : Perm (Fin f.natDegree))
    (hg : g ∈ Geometry.tr C.ι.symm (GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    let rcFn := (List.range M.fDeg).flatMap fun r => sP0.flatMap fun s =>
      [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s,
       (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s * C.ι.symm.permCongr (orthOddNegIL M).toEquiv]
    ∃ c ∈ rcFn.flatMap (fun g0 => [g0, g0 * C.ι.symm.permCongr ((orthOddRe0 S).toEquiv * (orthOddRw0 S).toEquiv)]),
      ∃ s ∈ Geometry.tr C.ι.symm (OmegaV K V Q), g = c * s := by
  intro K V Q rcFn
  let B := QuadraticMap.polarBilin Q; let negIL := orthOddNegIL M; let denoms := orthOddDenoms M d
  rcases hg with ⟨gV, hgV, rfl⟩
  obtain ⟨hgL, θ, c, hc0, hs, hQg⟩ := hgV
  obtain ⟨r, hr, rfl⟩ := ringAut_eq_sigmaP_pow C.hfDeg θ
  have hneg_det : LinearMap.det negIL.toLinearMap = -1 := by
    have hL : negIL.toLinearMap = (-1 : K) • LinearMap.id := LinearMap.ext fun v => rfl
    rw [hL, LinearMap.det_smul, Module.finrank_fin_fun, LinearMap.det_id, mul_one]
    exact Odd.neg_one_pow (Nat.odd_iff.2 ha_par)
  have hnegI_GOV : negIL.toEquiv ∈ GOV K V Q := ⟨negIL, rfl, fun v => orthOddNegIL_Q M Q v⟩
  have hneg_not_SO : negIL.toEquiv ∉ SOV K V Q := fun h => by
    have hd := (mem_SLV_iff_det negIL).1 h.2; rw [hneg_det] at hd; exact S.htwoNe (by linear_combination -hd)
  let c' : K := c ^ (M.p ^ (M.fDeg - r))
  have hc'0 : c' ≠ 0 := pow_ne_zero _ hc0
  have hc'_pow : c' ^ (M.p ^ r) = c := by
    dsimp [c']; rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hr)]; exact sigmaP_pow_fDeg C.hfDeg c
  let g1V := (orthOddFrob S r)⁻¹ * gV
  have hg1_G : g1V ∈ GammaOV K V Q := (GammaOV K V Q).mul_mem ((GammaOV K V Q).inv_mem (orthOddFrob_mem S r))
    ⟨hgL, sigmaP ^ r, c, hc0, hs, hQg⟩
  have hg1_sm : ∀ (a : K) (x : V), g1V (a • x) = a • g1V x := fun a x => (orthOddFrob S r).injective (by
    dsimp only [g1V]
    rw [← Perm.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul, hs, sigmaP_pow_apply, orthOddFrob_smul S r,
      ← Perm.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul])
  have hg1_add : ∀ x y, g1V (x + y) = g1V x + g1V y := by obtain ⟨⟨_, ha, _⟩, _⟩ := hg1_G; exact ha
  let g1L : V ≃ₗ[K] V := { toEquiv := g1V, map_add' := hg1_add, map_smul' := hg1_sm }
  have hg1_Q : ∀ v, Q (g1L v) = c' * Q v := fun v => by
    have hfv := orthOddFrob_Q S r (g1V v)
    dsimp only [g1V] at hfv
    rw [← Perm.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul, hQg v] at hfv
    have hg1_v : (g1L v : V) = ((orthOddFrob S r)⁻¹ * gV) v := rfl
    exact (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r).injective (by
      rw [map_mul, sigmaP_pow_apply r c', hc'_pow, sigmaP_pow_apply r, hg1_v, hfv])
  have hc'_sq : IsSquare c' := orthOdd_odd_c_isSquare S ha_par c' hc'0 g1L hg1_Q
  rcases hc'_sq with ⟨u, hu⟩
  have hu_nz : C.ρ.symm u ∈ orthOddNz M := (mem_orthOddNz M _).2 fun h => by
    have hu0 : u = 0 := by simpa [C.h0] using congrArg C.ρ h
    rw [hu0, mul_zero] at hu; exact hc'0 hu
  obtain ⟨lam, hlam, hlam_eq⟩ := hsq_cov (C.ρ.symm u) hu_nz
  have h0 : C.ρ lam ≠ 0 := fun h => hsq_nz lam hlam (C.ρ.injective (h.trans C.h0.symm))
  have hlam_sq : C.ρ lam ^ 2 = c' := by
    rcases hlam_eq with rfl | rfl
    · rw [Equiv.apply_symm_apply, sq, ← hu]
    · rw [ffNeg_eq C.ρ C.h0 C.hadd, Equiv.apply_symm_apply, neg_sq, sq, ← hu]
  let mV := orthOddFrob S r * (orthOddScL (Units.mk0 (C.ρ lam) h0)).toEquiv
  have hhV_G := orthOdd_quot_GOV S r (orthOddScL (Units.mk0 (C.ρ lam) h0)) (C.ρ lam ^ 2) c (pow_ne_zero 2 h0) hc0
    (by rw [hlam_sq, hc'_pow]) (fun v => by simpa [sq] using orthOddScL_Q Q (Units.mk0 (C.ρ lam) h0) v) gV hgL hs (fun v => by simpa [sigmaP_pow_apply] using hQg v)
  obtain ⟨sP, hsP, _, hsP_eq⟩ := hsP0_m2 lam hlam
  exact orthOdd_cos_cover_wrap S negIL hnegI_GOV hneg_not_SO sP0 hsP hr mV gV
    (by rw [hsP_eq, ← permCongr_pow_perm, orthOddFrob_pow S, ← Equiv.permCongr_mul]) hhV_G

private theorem orthOddCosets?_spec_odd {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (ha_par : M.a0 % 2 = 1) :
    OrthOddCosetsPost S := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  let nz := orthOddNz M; let re0 := orthOddRe0 S; let rw0 := orthOddRw0 S; let negIL := orthOddNegIL M
  let sqReps := nz.foldl (orthOddStepSq M) [M.ops.one]
  obtain ⟨hsq_nd, hsq_1, hsq_nz, hsq_inj, _, hsq_cov⟩ := orthOdd_stepSq_inv C nz [M.ops.one]
    (List.nodup_singleton _) List.mem_cons_self
    (fun x hx h0 => one_ne_zero (by simp only [List.mem_singleton] at hx; subst hx; rw [← C.h1, ← C.h0, h0]))
    (fun x hx y hy _ => by simp at hx hy; rw [hx, hy]) (orthOddNz_nodup M)
    (fun z hz => ⟨(mem_orthOddNz M z).1 hz, fun hz1 hm => hz1 (by simp at hm; exact hm)⟩)
  have hsq_len : sqReps.length ≤ M.q := by
    simpa using (List.toFinset_card_of_nodup hsq_nd).symm ▸ (Finset.card_le_univ sqReps.toFinset).trans (by simp)
  have hneg_det : LinearMap.det negIL.toLinearMap = -1 := by
    rw [show negIL.toLinearMap = (-1 : K) • LinearMap.id from rfl, LinearMap.det_smul, Module.finrank_fin_fun,
      LinearMap.det_id, mul_one]; exact Odd.neg_one_pow (Nat.odd_iff.2 ha_par)
  have hneg_inv : negIL.toEquiv⁻¹ = negIL.toEquiv := Equiv.ext fun v => by change ((-1 : Kˣ)⁻¹ : Kˣ) • v = (-1 : Kˣ) • v; simp
  have hsP_spec := list_mapM_prop (fun lam => affPerm? M (vScale M.ops lam) (vScale M.ops (ffInv M.ops lam)))
    (fun lam p => ∃ h0 : C.ρ lam ≠ 0, p = C.ι.symm.permCongr (orthOddScL (Units.mk0 (C.ρ lam) h0)).toEquiv) sqReps
    fun lam hlam => let h0 : C.ρ lam ≠ 0 := fun h => hsq_nz lam hlam (C.ρ.injective (h.trans C.h0.symm))
      ⟨_, orthOdd_scLP_some C lam h0, h0, rfl⟩
  obtain ⟨sP0, hsP0⟩ := hsP_spec.1; have hsP0_m := hsP_spec.2 sP0 hsP0
  have hsP_nd : sP0.Nodup := list_mapM_nodup _ sqReps sP0 hsq_nd hsP0 fun a1 ha1 a2 ha2 b hb1 hb2 => by
    have h01 : C.ρ a1 ≠ 0 := fun h => hsq_nz a1 ha1 (C.ρ.injective (h.trans C.h0.symm))
    have h02 : C.ρ a2 ≠ 0 := fun h => hsq_nz a2 ha2 (C.ρ.injective (h.trans C.h0.symm))
    have heq := congrArg C.ι.permCongr (Option.some.inj ((hb1.symm.trans (orthOdd_scLP_some C a1 h01)).symm.trans
      (hb2.symm.trans (orthOdd_scLP_some C a2 h02))))
    rw [permCongr_cancel, permCongr_cancel] at heq
    have hv := congrArg (fun p : Perm V => p (vecOf C.ρ (es[0]'(by rw [S.he_len]; have := C.ha15; omega)))) heq
    exact C.ρ.injective (smul_left_injective K (fun h => one_ne_zero (by rw [← S.hQ0, h, map_zero])) hv)
  let rcFn := (List.range M.fDeg).flatMap fun r => sP0.flatMap fun s =>
    [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s, (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * s * C.ι.symm.permCongr negIL.toEquiv]
  have hrc_mem : ∀ g0 ∈ rcFn, ∃ (r : ℕ) (lam : Fin M.q) (h0 : C.ρ lam ≠ 0) (b : Bool), r < M.fDeg ∧ lam ∈ sqReps ∧
      g0 = C.ι.symm.permCongr (orthOddFrob S r * (orthOddScL (Units.mk0 (C.ρ lam) h0)).toEquiv * (if b then negIL.toEquiv else 1)) := by
    intro g0 hg0; rcases List.mem_flatMap.1 hg0 with ⟨r, hr, hs⟩; rcases List.mem_flatMap.1 hs with ⟨s, hsP, hm⟩
    obtain ⟨lam, hlam, _, h0, rfl⟩ := hsP0_m.1 s hsP
    rcases List.mem_cons.1 hm with rfl | hm'
    · exact ⟨r, lam, h0, false, List.mem_range.1 hr, hlam, by rw [← permCongr_pow_perm, orthOddFrob_pow S, ← Equiv.permCongr_mul]; simp⟩
    · rcases List.mem_singleton.1 hm' with rfl
      exact ⟨r, lam, h0, true, List.mem_range.1 hr, hlam, by rw [← permCongr_pow_perm, orthOddFrob_pow S, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul]; simp⟩
  have hcos_some : orthOddCosets? M es d δ₀ = some (rcFn, C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv),
      rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]) := by
    rw [orthOdd_cosets_prefix S]; simp only [ha_par, beq_self_eq_true, ↓reduceIte]; rw [hsP0]; simp only [Option.bind_some, orthOdd_negIL_some C, Option.map_some]; rfl
  have huniq_lam : ∀ r1 r2 lam1 lam2 h01 h02 (b1 b2 g1 g2 : Bool), r1 < M.fDeg → r2 < M.fDeg → lam1 ∈ sqReps → lam2 ∈ sqReps →
      ((orthOddFrob S r1 * (orthOddScL (Units.mk0 (C.ρ lam1) h01)).toEquiv * (if b1 then negIL.toEquiv else 1) *
          (if g1 then re0.toEquiv * rw0.toEquiv else 1))⁻¹ *
        (orthOddFrob S r2 * (orthOddScL (Units.mk0 (C.ρ lam2) h02)).toEquiv * (if b2 then negIL.toEquiv else 1) *
          (if g2 then re0.toEquiv * rw0.toEquiv else 1))) ∈ OmegaV K V Q →
      r1 = r2 ∧ lam1 = lam2 ∧ b1 = b2 ∧ g1 = g2 := fun r1 r2 lam1 lam2 h01 h02 b1 b2 g1 g2 hr1 hr2 hl1 hl2 hOm => by
    obtain ⟨rfl, hceq, hbg⟩ := orthOdd_cos_uniq_core S negIL (fun v => orthOddNegIL_Q M Q v) hneg_det hneg_inv
      r1 r2 (orthOddScL _) (orthOddScL _) (Units.mk0 (C.ρ lam1) h01 ^ 2) (Units.mk0 (C.ρ lam2) h02 ^ 2) b1 b2 g1 g2 hr1 hr2
      (fun v => by simpa [Units.val_pow_eq_pow_val] using orthOddScL_Q Q (Units.mk0 (C.ρ lam1) h01) v)
      (fun v => by simpa [Units.val_pow_eq_pow_val] using orthOddScL_Q Q (Units.mk0 (C.ρ lam2) h02) v) hOm
    have hlam_eq : lam1 = lam2 := hsq_inj lam1 hl1 lam2 hl2 ((sigmaP (p := M.p) (fDeg := M.fDeg) ^ r1).injective (by
      have := congrArg Units.val hceq; simpa [sigmaP_pow_apply, Units.val_pow_eq_pow_val] using this))
    subst hlam_eq; obtain ⟨rfl, rfl⟩ := hbg rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  have ⟨hrc_nd, hrc_len⟩ := orthOdd_rcFn_nodup_len S sP0 hsP_nd (by rw [list_mapM_length _ _ _ hsP0]; exact hsq_len)
    (C.ι.symm.permCongr negIL.toEquiv) fun r1 hr1 r2 hr2 s1 hs1 s2 hs2 b1 b2 heq => by
      obtain ⟨lam1, hlam1, _, h01, rfl⟩ := hsP0_m.1 s1 hs1
      obtain ⟨lam2, hlam2, _, h02, rfl⟩ := hsP0_m.1 s2 hs2
      have heV : orthOddFrob S r1 * (orthOddScL (Units.mk0 (C.ρ lam1) h01)).toEquiv * (if b1 then negIL.toEquiv else 1) =
          orthOddFrob S r2 * (orthOddScL (Units.mk0 (C.ρ lam2) h02)).toEquiv * (if b2 then negIL.toEquiv else 1) := by
        have h := congrArg C.ι.permCongr heq
        cases b1 <;> cases b2 <;> simpa [← permCongr_pow_perm, orthOddFrob_pow S, ← Equiv.permCongr_mul, permCongr_cancel] using h
      obtain ⟨rfl, rfl, rfl, _⟩ := huniq_lam r1 r2 lam1 lam2 h01 h02 b1 b2 false false (List.mem_range.1 hr1) (List.mem_range.1 hr2)
        hlam1 hlam2 (by simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; rw [heV, inv_mul_cancel]; exact (OmegaV K V Q).one_mem)
      exact ⟨rfl, rfl, rfl⟩
  have hrc1 : (1 : Perm (Fin f.natDegree)) ∈ rcFn := by
    obtain ⟨s1, hs1P, _, h0, hs1_eq⟩ := hsP0_m.2 M.ops.one hsq_1
    refine List.mem_flatMap.2 ⟨0, List.mem_range.2 C.hfDeg, List.mem_flatMap.2 ⟨s1, hs1P, List.mem_cons.2 (Or.inl ?_)⟩⟩
    rw [pow_zero, one_mul, hs1_eq, show (orthOddScL (Units.mk0 (C.ρ M.ops.one) h0)).toEquiv = (1 : Perm V) from
      Equiv.ext fun x => by change (C.ρ M.ops.one : K) • x = x; rw [C.h1, one_smul], permCongr_one_perm]
  have hrc_ex : ∀ g0, ∃ (r : ℕ) (lam : Fin M.q) (h0 : C.ρ lam ≠ 0) (b : Bool), g0 ∈ rcFn → r < M.fDeg ∧ lam ∈ sqReps ∧
      g0 = C.ι.symm.permCongr (orthOddFrob S r * (orthOddScL (Units.mk0 (C.ρ lam) h0)).toEquiv * (if b then negIL.toEquiv else 1)) := fun g0 => by
    by_cases h : g0 ∈ rcFn
    · obtain ⟨r, lam, h0, b, hr, hl, heq⟩ := hrc_mem g0 h; exact ⟨r, lam, h0, b, fun _ => ⟨hr, hl, heq⟩⟩
    · exact ⟨0, M.ops.one, C.h1 ▸ one_ne_zero, false, fun hm => absurd hm h⟩
  let rOf g0 := (hrc_ex g0).choose; let lamOf g0 := (hrc_ex g0).choose_spec.choose
  let h0Of g0 : C.ρ (lamOf g0) ≠ 0 := (hrc_ex g0).choose_spec.choose_spec.choose
  let bOf g0 := (hrc_ex g0).choose_spec.choose_spec.choose_spec.choose
  let mOf g0 : V ≃ₗ[K] V := orthOddScL (Units.mk0 (C.ρ (lamOf g0)) (h0Of g0))
  let c0Of g0 : Kˣ := Units.mk0 (C.ρ (lamOf g0)) (h0Of g0) ^ 2
  let cOf g0 : Kˣ := Units.mk0 (C.ρ (lamOf g0)) (h0Of g0) ^ (2 * M.p ^ rOf g0)
  have hw_spec : ∀ g0 ∈ rcFn, rOf g0 < M.fDeg ∧ lamOf g0 ∈ sqReps ∧
      g0 = C.ι.symm.permCongr (orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then negIL.toEquiv else 1)) :=
    fun g0 hg0 => (hrc_ex g0).choose_spec.choose_spec.choose_spec.choose_spec hg0
  have hrc_prop : ∀ g0 ∈ rcFn, rOf g0 < M.fDeg ∧
      g0 = C.ι.symm.permCongr (orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then negIL.toEquiv else 1)) ∧
      (∀ v, Q (mOf g0 v) = (c0Of g0 : K) * Q v) ∧ (cOf g0 : K) = (c0Of g0 : K) ^ (M.p ^ rOf g0) ∧
      (orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then negIL.toEquiv else 1)) ∈ GammaOV K V Q ∧
      (∀ v, Q ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then negIL.toEquiv else 1)) v) = (cOf g0 : K) * (Q v) ^ (M.p ^ rOf g0)) ∧
      (∀ u v, QuadraticMap.polarBilin Q ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then negIL.toEquiv else 1)) u)
        ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then negIL.toEquiv else 1)) v) =
        (cOf g0 : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ rOf g0)) := fun g0 hg0 => by
    have hs := hw_spec g0 hg0
    obtain ⟨hG, hQ, hB⟩ := orthOdd_rc_prop S negIL (orthOddNegIL_Q M Q) (rOf g0) (mOf g0) (C.ρ (lamOf g0) ^ 2)
      (pow_ne_zero 2 (h0Of g0)) (fun v => by simpa [mOf, sq] using orthOddScL_Q Q (Units.mk0 (C.ρ (lamOf g0)) (h0Of g0)) v) (bOf g0)
    refine ⟨hs.1, hs.2.2, fun v => by dsimp only [c0Of, mOf]; rw [Units.val_pow_eq_pow_val, Units.val_mk0, orthOddScL_Q]; simp [Units.val_mk0],
      by simp [cOf, c0Of, Units.val_pow_eq_pow_val, pow_mul], hG,
      fun v => by simpa [cOf, Units.val_pow_eq_pow_val, pow_mul] using hQ v,
      fun u v => by simpa [cOf, Units.val_pow_eq_pow_val, pow_mul] using hB u v⟩
  refine orthOdd_cosets_finish S rcFn negIL (fun v => orthOddNegIL_Q M Q v) hneg_det hneg_inv rOf mOf c0Of cOf bOf
    hcos_some hrc_nd hrc1 hrc_len (orthOdd_odd_cos_cover S ha_par sqReps sP0 hsq_nz hsq_cov
      (fun lam hlam => let ⟨s, hs, _, h0, heq⟩ := hsP0_m.2 lam hlam; ⟨s, hs, h0, heq⟩)) hrc_prop ?_ ?_
  · intro g0₁ hg1 g0₂ hg2 g1 g2 hOm; have hs1 := hw_spec g0₁ hg1; have hs2 := hw_spec g0₂ hg2
    obtain ⟨hr, hl, hb, hg⟩ := huniq_lam _ _ _ _ (h0Of g0₁) (h0Of g0₂) (bOf g0₁) (bOf g0₂) g1 g2 hs1.1 hs2.1 hs1.2.1 hs2.2.1 hOm
    exact ⟨by rw [hs1.2.2, hs2.2.2, hr, show mOf g0₁ = mOf g0₂ from by dsimp only [mOf]; congr 1; exact Units.ext (congrArg C.ρ hl), hb], hg⟩
  · intro g0₁ hg1 g0₂ hg2 hr hc; have hs1 := hw_spec g0₁ hg1; have hs2 := hw_spec g0₂ hg2
    have hl : lamOf g0₁ = lamOf g0₂ := hsq_inj _ hs1.2.1 _ hs2.2.1 ((sigmaP (p := M.p) (fDeg := M.fDeg) ^ rOf g0₂).injective (by
      have h := congrArg Units.val hc; dsimp only [cOf, Units.val_pow_eq_pow_val, Units.val_mk0] at h; rw [hr] at h
      simpa [pow_mul, sigmaP_pow_apply] using h))
    dsimp only [mOf]; congr 1; exact Units.ext (congrArg C.ρ hl)

private lemma orthOdd_scaleEven_ex {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (ha_even : M.a0 % 2 = 0) (lam : Fin M.q) (hlam : lam ∈ orthOddNz M) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    ∃ (mL : V ≃ₗ[K] V),
      orthOddScaleEven? M es d lam = some (C.ι.symm.permCongr mL.toEquiv) ∧
      (∀ v, Q (mL v) = C.ρ lam * Q v) ∧
      (∀ u v, QuadraticMap.polarBilin Q (mL u) (mL v) = C.ρ lam * QuadraticMap.polarBilin Q u v) := by
  intro K V Q
  let B := QuadraticMap.polarBilin Q; let denoms := orthOddDenoms M d; let m := M.a0 / 2
  have hm2 : 2 * m = M.a0 := by omega
  have hlam0 : C.ρ lam ≠ 0 := fun h => (mem_orthOddNz M lam).1 hlam (C.ρ.injective (h.trans C.h0.symm))
  by_cases hl1 : lam = M.ops.one
  · subst hl1; refine ⟨LinearEquiv.refl K V, ?_, fun v => by simp [C.h1], fun u v => by simp [C.h1]⟩
    dsimp only [orthOddScaleEven?]; simp only [beq_self_eq_true, ↓reduceIte]
    exact affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn _ (T := id) (Tinv := id) (fun _ => rfl) (fun _ => rfl)
  · obtain ⟨a1, b1, ha1, h1_eq⟩ := ffSumSqRep?_exists (a := M.ops.one) (b := M.ops.one)
      C.hfDeg C.hq S.hp2 C.ρ C.hadd C.hmul (by rw [C.h1]; exact one_ne_zero) (by rw [C.h1]; exact one_ne_zero) lam
    obtain ⟨a2, b2, ha2, h2_eq⟩ := ffSumSqRep?_exists (a := M.ops.one) (b := d)
      C.hfDeg C.hq S.hp2 C.ρ C.hadd C.hmul (by rw [C.h1]; exact one_ne_zero) S.hd_ne lam
    rw [C.h1] at h1_eq h2_eq; simp only [one_mul] at h1_eq h2_eq
    let α1 := C.ρ a1; let β1 := C.ρ b1; let α2 := C.ρ a2; let β2 := C.ρ b2; let il := (C.ρ lam)⁻¹
    let cFn (v : V) (j : ℕ) (hj : j < M.a0) : K :=
      B (vecOf C.ρ (es[j]'(by rw [S.he_len]; exact hj))) v / C.ρ (denoms[j]'(by rw [orthOddDenoms_length]; exact hj))
    have hcFn_add : ∀ u v j hj, cFn (u + v) j hj = cFn u j hj + cFn v j hj := fun u v j hj => by dsimp only [cFn]; rw [map_add, add_div]
    have hcFn_smul : ∀ (a : K) v j hj, cFn (a • v) j hj = a * cFn v j hj := fun a v j hj => by dsimp only [cFn]; rw [map_smul, smul_eq_mul, mul_div_assoc]
    have hv_pairs : ∀ v : V, v = ∑ i : Fin m, (cFn v (2 * i.1) (by omega) • vecOf C.ρ (es[2 * i.1]'(by rw [S.he_len]; omega)) +
        cFn v (2 * i.1 + 1) (by omega) • vecOf C.ρ (es[2 * i.1 + 1]'(by rw [S.he_len]; omega))) := fun v => by
      have h0 : v = ∑ j : Fin es.length, cFn v j.1 (Nat.lt_of_lt_of_eq j.2 S.he_len) • vecOf C.ρ es[j.1] := by
        have hz := (orthOddFrobPow_zero C es d S.γ0 S.he_len S.hB_eq S.horth_d S.hdne v).symm
        dsimp only [orthOddFrobPow] at hz
        simpa only [orthOddGammaSeq_zero, pow_zero, pow_one, ite_self, one_mul] using hz
      let g0 : ℕ → V := fun j => if h : j < M.a0 then cFn v j h • vecOf C.ρ (es[j]'(by rw [S.he_len]; exact h)) else 0
      have h0' : v = ∑ j : Fin es.length, g0 j.1 :=
        h0.trans (Finset.sum_congr rfl fun j _ => by dsimp only [g0]; simp [Nat.lt_of_lt_of_eq j.2 S.he_len])
      conv_lhs => rw [h0', fin_sum_cast (S.he_len.trans hm2.symm) g0, orthOdd_sum_pairs m]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [g0]; split_ifs <;> first | exfalso; omega | rfl
    let mapPairsK (p1 q1 p2 q2 : K) (v : V) : V := ∑ i : Fin m,
      let d' : K := if i.1 + 1 = m then C.ρ d else 1
      let α := if i.1 + 1 = m then p2 else p1; let β := if i.1 + 1 = m then q2 else q1
      let x := cFn v (2 * i.1) (by omega); let y := cFn v (2 * i.1 + 1) (by omega)
      (α * x - d' * β * y) • vecOf C.ρ (es[2 * i.1]'(by rw [S.he_len]; omega)) +
        (β * x + α * y) • vecOf C.ρ (es[2 * i.1 + 1]'(by rw [S.he_len]; omega))
    have hmapK_c : ∀ p1 q1 p2 q2 v (i : Fin m),
        cFn (mapPairsK p1 q1 p2 q2 v) (2 * i.1) (by omega) = (if i.1 + 1 = m then p2 else p1) * cFn v (2 * i.1) (by omega) -
          (if i.1 + 1 = m then C.ρ d else 1) * (if i.1 + 1 = m then q2 else q1) * cFn v (2 * i.1 + 1) (by omega) ∧
        cFn (mapPairsK p1 q1 p2 q2 v) (2 * i.1 + 1) (by omega) = (if i.1 + 1 = m then q2 else q1) * cFn v (2 * i.1) (by omega) +
          (if i.1 + 1 = m then p2 else p1) * cFn v (2 * i.1 + 1) (by omega) := fun p1 q1 p2 q2 v i => by
      dsimp only [cFn, mapPairsK]; rw [map_sum, map_sum]
      have hterm : ∀ k (hk : k = 2 * i.1 ∨ k = 2 * i.1 + 1) (j : Fin m),
          B (vecOf C.ρ (es[k]'(by rw [S.he_len]; omega)))
            (((if j.1 + 1 = m then p2 else p1) * cFn v (2 * j.1) (by omega) -
                (if j.1 + 1 = m then C.ρ d else 1) * (if j.1 + 1 = m then q2 else q1) * cFn v (2 * j.1 + 1) (by omega)) •
              vecOf C.ρ (es[2 * j.1]'(by rw [S.he_len]; omega)) +
              ((if j.1 + 1 = m then q2 else q1) * cFn v (2 * j.1) (by omega) +
                (if j.1 + 1 = m then p2 else p1) * cFn v (2 * j.1 + 1) (by omega)) •
              vecOf C.ρ (es[2 * j.1 + 1]'(by rw [S.he_len]; omega))) =
            if j = i then (if k = 2 * i.1 then
                ((if i.1 + 1 = m then p2 else p1) * cFn v (2 * i.1) (by omega) -
                  (if i.1 + 1 = m then C.ρ d else 1) * (if i.1 + 1 = m then q2 else q1) * cFn v (2 * i.1 + 1) (by omega)) *
                C.ρ (denoms[2 * i.1]'(by rw [orthOddDenoms_length]; omega))
              else ((if i.1 + 1 = m then q2 else q1) * cFn v (2 * i.1) (by omega) +
                  (if i.1 + 1 = m then p2 else p1) * cFn v (2 * i.1 + 1) (by omega)) *
                C.ρ (denoms[2 * i.1 + 1]'(by rw [orthOddDenoms_length]; omega))) else 0 := fun k hk j => by
        simp only [map_add, map_smul, smul_eq_mul]
        have hk0 := S.horth_d ⟨k, by omega⟩ ⟨2 * j.1, by omega⟩; have hk1 := S.horth_d ⟨k, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
        simp only [Fin.ext_iff] at hk0 hk1
        rcases hk with rfl | rfl
        · rw [ite_eq_right (by omega)] at hk1; rw [hk1, mul_zero, add_zero]
          by_cases hji : j = i
          · subst hji; rw [ite_eq_left rfl] at hk0; rw [ite_eq_left rfl, ite_eq_left rfl, hk0]
          · rw [ite_eq_right (fun h : 2 * i.1 = 2 * j.1 => hji (Fin.ext (by omega)))] at hk0; rw [ite_eq_right hji, hk0, mul_zero]
        · rw [ite_eq_right (by omega)] at hk0; rw [hk0, mul_zero, zero_add]
          by_cases hji : j = i
          · subst hji; rw [ite_eq_left rfl] at hk1; rw [ite_eq_left rfl, ite_eq_right (show 2 * j.1 + 1 ≠ 2 * j.1 by omega), hk1]
          · rw [ite_eq_right (fun h : 2 * i.1 + 1 = 2 * j.1 + 1 => hji (Fin.ext (by omega)))] at hk1; rw [ite_eq_right hji, hk1, mul_zero]
      rw [Finset.sum_congr rfl fun j _ => hterm (2 * i.1) (Or.inl rfl) j, Finset.sum_congr rfl fun j _ => hterm (2 * i.1 + 1) (Or.inr rfl) j]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_eq_right (show 2 * i.1 + 1 ≠ 2 * i.1 by omega)]
      exact ⟨mul_div_cancel_right₀ _ (S.hdne ⟨2 * i.1, by omega⟩), mul_div_cancel_right₀ _ (S.hdne ⟨2 * i.1 + 1, by omega⟩)⟩
    have hil : il * C.ρ lam = 1 := inv_mul_cancel₀ hlam0
    have hinv_pair : ∀ v (i : Fin m),
        let d' := if i.1 + 1 = m then C.ρ d else 1; let α := if i.1 + 1 = m then α2 else α1; let β := if i.1 + 1 = m then β2 else β1
        let x := cFn v (2 * i.1) (by omega); let y := cFn v (2 * i.1 + 1) (by omega)
        (α * il) * (α * x - d' * β * y) - d' * (-(β * il)) * (β * x + α * y) = x ∧
        (-(β * il)) * (α * x - d' * β * y) + (α * il) * (β * x + α * y) = y ∧
        α * ((α * il) * x - d' * (-(β * il)) * y) - d' * β * ((-(β * il)) * x + (α * il) * y) = x ∧
        β * ((α * il) * x - d' * (-(β * il)) * y) + α * ((-(β * il)) * x + (α * il) * y) = y := fun v i => by
      by_cases hi : i.1 + 1 = m <;> simp only [hi, ↓reduceIte] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        first
        | linear_combination (congrArg (fun z => cFn v (2 * i.1) (by omega) * il * z) h2_eq) + (congrArg (fun z => cFn v (2 * i.1) (by omega) * z) hil)
        | linear_combination (congrArg (fun z => cFn v (2 * i.1 + 1) (by omega) * il * z) h2_eq) + (congrArg (fun z => cFn v (2 * i.1 + 1) (by omega) * z) hil)
        | linear_combination (congrArg (fun z => cFn v (2 * i.1) (by omega) * il * z) h1_eq) + (congrArg (fun z => cFn v (2 * i.1) (by omega) * z) hil)
        | linear_combination (congrArg (fun z => cFn v (2 * i.1 + 1) (by omega) * il * z) h1_eq) + (congrArg (fun z => cFn v (2 * i.1 + 1) (by omega) * z) hil)
    let mL : V ≃ₗ[K] V :=
      { toFun := mapPairsK α1 β1 α2 β2, invFun := mapPairsK (α1 * il) (-(β1 * il)) (α2 * il) (-(β2 * il))
        map_add' := fun u v => by dsimp only [mapPairsK]; simp_rw [hcFn_add]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by module
        map_smul' := fun a v => by
          dsimp only [mapPairsK]; simp_rw [hcFn_smul, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_add, smul_smul, smul_smul]; simp only [RingHom.id_apply]; congr 1 <;> exact congrArg (· • _) (by ring)
        left_inv := fun v => by
          conv_rhs => rw [hv_pairs v]
          refine Finset.sum_congr rfl fun i _ => ?_
          obtain ⟨hc0, hc1⟩ := hmapK_c α1 β1 α2 β2 v i; have hp := hinv_pair v i
          by_cases hi : i.1 + 1 = m <;> simp only [hi, ↓reduceIte] at hc0 hc1 hp ⊢ <;> rw [hc0, hc1, hp.1, hp.2.1]
        right_inv := fun v => by
          conv_rhs => rw [hv_pairs v]
          refine Finset.sum_congr rfl fun i _ => ?_
          obtain ⟨hc0, hc1⟩ := hmapK_c (α1 * il) (-(β1 * il)) (α2 * il) (-(β2 * il)) v i; have hp := hinv_pair v i
          by_cases hi : i.1 + 1 = m <;> simp only [hi, ↓reduceIte] at hc0 hc1 hp ⊢ <;> rw [hc0, hc1, hp.2.2.1, hp.2.2.2] }
    have hperm_eq : ∀ (inv : Bool) (v : Fin M.a0 → Fin M.q),
        vecOf C.ρ (orthOddMapPairs M es d lam a1 b1 a2 b2 inv v) = (if inv then mL.symm else mL) (vecOf C.ρ v) := fun inv v => by
      dsimp only [orthOddMapPairs]
      let cs := orthoCoords M.ops (ffPolarBilin M.ops M.qMat) denoms es v
      have hcs_len : cs.length = M.a0 := by simp [cs, orthoCoords, List.length_zip, S.he_len, denoms, orthOddDenoms_length]
      have hcs_val : ∀ j (hj : j < M.a0), C.ρ (cs.getD j M.ops.zero) = cFn (vecOf C.ρ v) j hj := fun j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcs_len ▸ hj), Option.getD_some]
        simp only [cs, orthoCoords, List.getElem_map, List.getElem_zip]; rw [ffDiv_eq C.ρ C.h1 C.hmul (S.hdne ⟨j, hj⟩), S.hB_eq]
      let fn : ℕ → Fin M.q × Fin M.q := fun i =>
        let isL := i + 1 == m; let d' := if isL then d else M.ops.one; let (α, β) := if isL then (a2, b2) else (a1, b1)
        let il' := if inv then ffInv M.ops lam else M.ops.one
        let (α', β') := if inv then (M.ops.mul α il', ffNeg M.ops (M.ops.mul β il')) else (α, β)
        (ffSub M.ops (M.ops.mul α' (cs.getD (2 * i) M.ops.zero)) (M.ops.mul (M.ops.mul d' β') (cs.getD (2 * i + 1) M.ops.zero)),
          M.ops.add (M.ops.mul β' (cs.getD (2 * i) M.ops.zero)) (M.ops.mul α' (cs.getD (2 * i + 1) M.ops.zero)))
      let flat := (List.range m).flatMap fun i => [(fn i).1, (fn i).2]
      have hflat_len : flat.length = es.length := by rw [orthOdd_flat2_len, S.he_len, hm2]
      have hflat_get : ∀ i : Fin m, flat[2 * i.1]'(by rw [hflat_len, S.he_len]; omega) = (fn i.1).1 ∧
          flat[2 * i.1 + 1]'(by rw [hflat_len, S.he_len]; omega) = (fn i.1).2 := fun i => orthOdd_flat2_get m fn i.1 i.2
      let gRecon : ℕ → V := fun j => if h : j < M.a0 then
        C.ρ (flat[j]'(by rw [hflat_len, S.he_len]; exact h)) • vecOf C.ρ (es[j]'(by rw [S.he_len]; exact h)) else 0
      have hrecon_cast : (∑ j : Fin es.length, C.ρ flat[j.1] • vecOf C.ρ es[j.1]) = ∑ j : Fin es.length, gRecon j.1 :=
        Finset.sum_congr rfl fun j _ => by dsimp only [gRecon]; simp [Nat.lt_of_lt_of_eq j.2 S.he_len]
      change vecOf C.ρ (orthoRecon M.ops es flat) = (if inv then mL.symm else mL) (vecOf C.ρ v)
      rw [orthoRecon_eq C.ρ C.h0 C.hadd C.hmul es flat hflat_len, hrecon_cast, fin_sum_cast (S.he_len.trans hm2.symm) gRecon, orthOdd_sum_pairs m]
      have hfn_eval : ∀ (i : Fin m),
          C.ρ (fn i.1).1 = (if i.1 + 1 = m then (if inv then α2 * il else α2) else (if inv then α1 * il else α1)) * cFn (vecOf C.ρ v) (2 * i.1) (by omega) -
            (if i.1 + 1 = m then C.ρ d else 1) * (if i.1 + 1 = m then (if inv then -(β2 * il) else β2) else (if inv then -(β1 * il) else β1)) * cFn (vecOf C.ρ v) (2 * i.1 + 1) (by omega) ∧
          C.ρ (fn i.1).2 = (if i.1 + 1 = m then (if inv then -(β2 * il) else β2) else (if inv then -(β1 * il) else β1)) * cFn (vecOf C.ρ v) (2 * i.1) (by omega) +
            (if i.1 + 1 = m then (if inv then α2 * il else α2) else (if inv then α1 * il else α1)) * cFn (vecOf C.ρ v) (2 * i.1 + 1) (by omega) := fun i => by
        dsimp only [fn]; rw [ffSub_eq C.ρ C.h0 C.hadd, C.hadd, C.hmul, C.hmul, C.hmul, C.hmul, C.hmul, hcs_val (2 * i.1) (by omega), hcs_val (2 * i.1 + 1) (by omega)]
        cases inv <;> by_cases hi : i.1 + 1 = m <;> simp [hi, C.h1, C.hmul, ffInv_eq C.ρ C.h1 C.hmul hlam0, ffNeg_eq C.ρ C.h0 C.hadd, α1, β1, α2, β2, il, mul_assoc]
      have hrhs : (if inv then mL.symm else mL) (vecOf C.ρ v) = ∑ i : Fin m,
          (((if i.1 + 1 = m then (if inv then α2 * il else α2) else (if inv then α1 * il else α1)) * cFn (vecOf C.ρ v) (2 * i.1) (by omega) -
              (if i.1 + 1 = m then C.ρ d else 1) * (if i.1 + 1 = m then (if inv then -(β2 * il) else β2) else (if inv then -(β1 * il) else β1)) * cFn (vecOf C.ρ v) (2 * i.1 + 1) (by omega)) •
            vecOf C.ρ (es[2 * i.1]'(by rw [S.he_len]; omega)) +
            ((if i.1 + 1 = m then (if inv then -(β2 * il) else β2) else (if inv then -(β1 * il) else β1)) * cFn (vecOf C.ρ v) (2 * i.1) (by omega) +
              (if i.1 + 1 = m then (if inv then α2 * il else α2) else (if inv then α1 * il else α1)) * cFn (vecOf C.ρ v) (2 * i.1 + 1) (by omega)) •
            vecOf C.ρ (es[2 * i.1 + 1]'(by rw [S.he_len]; omega))) := by
        cases inv <;> [change mapPairsK α1 β1 α2 β2 (vecOf C.ρ v) = _; change mapPairsK (α1 * il) (-(β1 * il)) (α2 * il) (-(β2 * il)) (vecOf C.ρ v) = _] <;>
          [dsimp only [mapPairsK]; dsimp only [mapPairsK]] <;> exact Finset.sum_congr rfl fun (i : Fin m) _ => by by_cases hi : i.1 + 1 = m <;> simp [hi]
      rw [hrhs]; refine Finset.sum_congr rfl fun (i : Fin m) _ => ?_; have hi_lt := i.2; dsimp only [gRecon]
      rw [dite_eq_left (by omega : 2 * i.1 < M.a0), dite_eq_left (by omega : 2 * i.1 + 1 < M.a0), (hflat_get i).1, (hflat_get i).2, (hfn_eval i).1, (hfn_eval i).2]
    have hQ_mL : ∀ v, Q (mL v) = C.ρ lam * Q v := fun v => by
      have hQp : ∀ (c0 c1 : Fin m → K),
          Q (∑ i : Fin m, (c0 i • vecOf C.ρ (es[2 * i.1]'(by rw [S.he_len]; omega)) +
            c1 i • vecOf C.ρ (es[2 * i.1 + 1]'(by rw [S.he_len]; omega)))) =
          ∑ i : Fin m, (c0 i ^ 2 + (if i.1 + 1 = m then C.ρ d else 1) * c1 i ^ 2) := fun c0 c1 => by
        let u : Fin m → V := fun i => c0 i • vecOf C.ρ (es[2 * i.1]'(by rw [S.he_len]; omega)) +
          c1 i • vecOf C.ρ (es[2 * i.1 + 1]'(by rw [S.he_len]; omega))
        have hu_orth : ∀ i j : Fin m, i ≠ j → B (u i) (u j) = 0 := fun i j hij => by
          have hi_lt := i.2; have hj_lt := j.2
          have h00 := S.horth_d ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩; have h01 := S.horth_d ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
          have h10 := S.horth_d ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩; have h11 := S.horth_d ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
          simp only [Fin.ext_iff] at h00 h01 h10 h11
          have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h); rw [ite_eq_right (by omega)] at h00 h01 h10 h11
          change QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (u i) (u j) = 0; dsimp only [u]
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h00, h01, h10, h11, mul_zero, add_zero]
        have huQ : ∀ i : Fin m, Q (u i) = c0 i ^ 2 + (if i.1 + 1 = m then C.ρ d else 1) * c1 i ^ 2 := fun i => by
          have hi_lt := i.2; have hB01 := S.horth_d ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩
          simp only [Fin.ext_iff] at hB01; rw [ite_eq_right (by omega)] at hB01
          have hQ0' := S.hQ_all ⟨2 * i.1, by omega⟩; rw [ite_eq_right (by have := hm2; omega : 2 * i.1 + 1 ≠ M.a0)] at hQ0'
          have hQ1' := S.hQ_all ⟨2 * i.1 + 1, by omega⟩
          simp_rw [show (2 * i.1 + 1 + 1 = M.a0) ↔ (i.1 + 1 = m) by rw [← hm2]; omega] at hQ1'
          dsimp only [u]
          rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply Q, LinearMap.map_smul, LinearMap.map_smul₂,
            smul_eq_mul, smul_eq_mul, show QuadraticMap.polarBilin Q _ _ = 0 from hB01, mul_zero, mul_zero, add_zero,
            QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, hQ0', hQ1', mul_one]
          split_ifs <;> ring
        simpa only [one_smul, one_pow, one_mul, huQ] using orth_Q_sum Q u hu_orth (fun _ => (1 : K))
      have hvQ : Q v = ∑ i : Fin m, (cFn v (2 * i.1) (by omega) ^ 2 + (if i.1 + 1 = m then C.ρ d else 1) * cFn v (2 * i.1 + 1) (by omega) ^ 2) := by
        conv_lhs => rw [hv_pairs v]; exact hQp _ _
      have hmQ := hQp (fun i => (if i.1 + 1 = m then α2 else α1) * cFn v (2 * i.1) (by omega) -
          (if i.1 + 1 = m then C.ρ d else 1) * (if i.1 + 1 = m then β2 else β1) * cFn v (2 * i.1 + 1) (by omega))
        (fun i => (if i.1 + 1 = m then β2 else β1) * cFn v (2 * i.1) (by omega) +
          (if i.1 + 1 = m then α2 else α1) * cFn v (2 * i.1 + 1) (by omega))
      rw [show Q (mL v) = _ from hmQ, hvQ, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 + 1 = m <;> simp only [hi, ↓reduceIte]
      · calc _ = (α2 ^ 2 + C.ρ d * β2 ^ 2) * (cFn v (2 * i.1) (by omega) ^ 2 + C.ρ d * cFn v (2 * i.1 + 1) (by omega) ^ 2) := by ring
          _ = _ := by rw [h2_eq]
      · calc _ = (α1 ^ 2 + β1 ^ 2) * (cFn v (2 * i.1) (by omega) ^ 2 + cFn v (2 * i.1 + 1) (by omega) ^ 2) := by ring
          _ = _ := by rw [h1_eq, one_mul]
    have hB_mL : ∀ u v, B (mL u) (mL v) = C.ρ lam * B u v := fun u v => by
      rw [polarBilin_eq_sub Q, polarBilin_eq_sub Q u v, ← map_add, hQ_mL, hQ_mL, hQ_mL]; ring
    refine ⟨mL, ?_, hQ_mL, hB_mL⟩
    rw [orthOddScaleEven?_step M es d lam hl1 ha1 ha2]
    exact affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn mL.toEquiv
      (fun v => (hperm_eq false v).symm) (fun v => (hperm_eq true v).symm)

private lemma orthOdd_even_cos_cover {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (mP0 : List (Perm (Fin f.natDegree)))
    (hmP0_m2 : ∀ lam ∈ orthOddNz M, ∃ m ∈ mP0,
      ∃ (mL : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg)),
        m = C.ι.symm.permCongr mL.toEquiv ∧ orthOddScaleEven? M es d lam = some m ∧
        (∀ v, quadFormOfMat C.ρ M.qMat (mL v) = C.ρ lam * quadFormOfMat C.ρ M.qMat v) ∧
        (∀ u v, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (mL u) (mL v) =
          C.ρ lam * QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) u v))
    (g : Perm (Fin f.natDegree))
    (hg : g ∈ Geometry.tr C.ι.symm (GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    let re0 := orthOddRe0 S
    let rcFn := (List.range M.fDeg).flatMap fun r => mP0.flatMap fun m =>
      [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * m,
       (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * m * C.ι.symm.permCongr re0.toEquiv]
    ∃ c ∈ rcFn.flatMap (fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * (orthOddRw0 S).toEquiv)]),
      ∃ s ∈ Geometry.tr C.ι.symm (OmegaV K V Q), g = c * s := by
  intro K V Q re0 rcFn
  rcases hg with ⟨gV, hgV, rfl⟩; obtain ⟨hgL, θ, c, hc0, hs, hQg⟩ := hgV
  obtain ⟨r, hr, rfl⟩ := ringAut_eq_sigmaP_pow C.hfDeg θ
  have hr0_mem : re0.toEquiv ∈ GOV K V Q := ⟨re0, rfl, fun x => orthOddRe0_Q S x⟩
  have hr0_det : LinearMap.det re0.toLinearMap = -1 := reflV_det Q S.htwoNe _ _
  have hr0_not_SO : re0.toEquiv ∉ SOV K V Q := fun h => by
    have hd := (mem_SLV_iff_det re0).1 h.2; rw [hr0_det] at hd; exact S.htwoNe (by linear_combination -hd)
  let c' : K := c ^ (M.p ^ (M.fDeg - r)); have hc'0 : c' ≠ 0 := pow_ne_zero _ hc0
  have hc'_pow : c' ^ (M.p ^ r) = c := by dsimp [c']; rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hr)]; exact sigmaP_pow_fDeg C.hfDeg c
  let lam := C.ρ.symm c'
  have hlam_nz : lam ∈ orthOddNz M := (mem_orthOddNz M _).2 fun h => hc'0 (by simpa [lam, C.h0] using congrArg C.ρ h)
  obtain ⟨mP, hmP, mL, hmL_eq, _, hqm, _⟩ := hmP0_m2 lam hlam_nz
  have hlam0 : C.ρ lam ≠ 0 := by simpa [lam] using hc'0
  let mV := orthOddFrob S r * mL.toEquiv
  have hhV_G := orthOdd_quot_GOV S r mL (C.ρ lam) c hlam0 hc0 (by simp [lam, hc'_pow]) hqm gV hgL hs (fun v => by simpa [sigmaP_pow_apply] using hQg v)
  exact orthOdd_cos_cover_wrap S re0 hr0_mem hr0_not_SO mP0 hmP hr mV gV
    (by rw [hmL_eq, ← permCongr_pow_perm, orthOddFrob_pow S, ← Equiv.permCongr_mul]) hhV_G

private theorem orthOddCosets?_spec_even {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (ha_even : M.a0 % 2 = 0) :
    OrthOddCosetsPost S := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  let nz := orthOddNz M; let B := QuadraticMap.polarBilin Q; let re0 := orthOddRe0 S; let rw0 := orthOddRw0 S
  have hmP_ex : ∀ lam ∈ nz, ∃ (mL : V ≃ₗ[K] V), orthOddScaleEven? M es d lam = some (C.ι.symm.permCongr mL.toEquiv) ∧
      (∀ v, Q (mL v) = C.ρ lam * Q v) ∧ (∀ u v, B (mL u) (mL v) = C.ρ lam * B u v) := orthOdd_scaleEven_ex S ha_even
  have hmP_spec := list_mapM_prop (orthOddScaleEven? M es d) (fun lam p => ∃ (mL : V ≃ₗ[K] V), p = C.ι.symm.permCongr mL.toEquiv ∧
      orthOddScaleEven? M es d lam = some p ∧ (∀ v, Q (mL v) = C.ρ lam * Q v) ∧ (∀ u v, B (mL u) (mL v) = C.ρ lam * B u v)) nz
    fun lam hlam => let ⟨mL, hs, hq, hb⟩ := hmP_ex lam hlam; ⟨_, hs, mL, rfl, hs, hq, hb⟩
  obtain ⟨mP0, hmP0⟩ := hmP_spec.1; have hmP0_m := hmP_spec.2 mP0 hmP0
  have hmP_nd : mP0.Nodup := list_mapM_nodup (orthOddScaleEven? M es d) nz mP0 (orthOddNz_nodup M) hmP0 fun a1 ha1 a2 ha2 b hb1 hb2 => by
    obtain ⟨m1, hs1, hq1, _⟩ := hmP_ex a1 ha1; obtain ⟨m2, hs2, hq2, _⟩ := hmP_ex a2 ha2
    have heq := congrArg C.ι.permCongr (Option.some.inj ((hb1.symm.trans hs1).symm.trans (hb2.symm.trans hs2)))
    rw [permCongr_cancel, permCongr_cancel] at heq
    have hv := congrArg (fun p : Perm V => Q (p (vecOf C.ρ (es[0]'(by rw [S.he_len]; have := C.ha15; omega))))) heq
    dsimp only [LinearEquiv.coe_toEquiv] at hv; rw [hq1, hq2, S.hQ0, mul_one, mul_one] at hv; exact C.ρ.injective hv
  let rcFn := (List.range M.fDeg).flatMap fun r => mP0.flatMap fun m =>
    [(C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * m, (C.ι.symm.permCongr (orthOddFrob S 1) ^ r) * m * C.ι.symm.permCongr re0.toEquiv]
  have hrc_mem : ∀ g0 ∈ rcFn, ∃ (r : ℕ) (lam : Fin M.q) (mL : V ≃ₗ[K] V) (b : Bool), r < M.fDeg ∧ lam ∈ nz ∧ C.ρ lam ≠ 0 ∧
      orthOddScaleEven? M es d lam = some (C.ι.symm.permCongr mL.toEquiv) ∧ (∀ v, Q (mL v) = C.ρ lam * Q v) ∧
      (∀ u v, B (mL u) (mL v) = C.ρ lam * B u v) ∧ g0 = C.ι.symm.permCongr (orthOddFrob S r * mL.toEquiv * (if b then re0.toEquiv else 1)) := by
    intro g0 hg0; rcases List.mem_flatMap.1 hg0 with ⟨r, hr, hm⟩; rcases List.mem_flatMap.1 hm with ⟨m, hmP, hc⟩
    obtain ⟨lam, hlam, _, mL, rfl, hs, hq, hb⟩ := hmP0_m.1 m hmP
    have hlam0 : C.ρ lam ≠ 0 := fun h => (mem_orthOddNz M lam).1 hlam (C.ρ.injective (h.trans C.h0.symm))
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact ⟨r, lam, mL, false, List.mem_range.1 hr, hlam, hlam0, hs, hq, hb, by rw [← permCongr_pow_perm, orthOddFrob_pow S, ← Equiv.permCongr_mul]; simp⟩
    · rcases List.mem_singleton.1 hc' with rfl
      exact ⟨r, lam, mL, true, List.mem_range.1 hr, hlam, hlam0, hs, hq, hb, by rw [← permCongr_pow_perm, orthOddFrob_pow S, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul]; simp⟩
  have href := orthOdd_refl_some S
  have hcos_some : orthOddCosets? M es d δ₀ = some (rcFn, C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv),
      rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr (re0.toEquiv * rw0.toEquiv)]) := by
    rw [orthOdd_cosets_prefix S, show (M.a0 % 2 == 1) = false from Bool.eq_false_iff.2 (by simp [ha_even])]
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [show orthOddNz M = nz from rfl, hmP0, Option.bind_some, href.2.2, Option.map_some]
  have hr0_det : LinearMap.det re0.toLinearMap = -1 := reflV_det Q S.htwoNe _ _
  have hr0_inv : re0.toEquiv⁻¹ = re0.toEquiv := Equiv.ext fun _ => rfl
  have huniq : ∀ r1 r2 lam1 lam2 (m1 m2 : V ≃ₗ[K] V) (h01 : C.ρ lam1 ≠ 0) (h02 : C.ρ lam2 ≠ 0)
      (hs1 : orthOddScaleEven? M es d lam1 = some (C.ι.symm.permCongr m1.toEquiv))
      (hs2 : orthOddScaleEven? M es d lam2 = some (C.ι.symm.permCongr m2.toEquiv))
      (hq1 : ∀ v, Q (m1 v) = C.ρ lam1 * Q v) (hq2 : ∀ v, Q (m2 v) = C.ρ lam2 * Q v) (b1 b2 g1 g2 : Bool), r1 < M.fDeg → r2 < M.fDeg →
      ((orthOddFrob S r1 * m1.toEquiv * (if b1 then re0.toEquiv else 1) * (if g1 then re0.toEquiv * rw0.toEquiv else 1))⁻¹ *
        (orthOddFrob S r2 * m2.toEquiv * (if b2 then re0.toEquiv else 1) * (if g2 then re0.toEquiv * rw0.toEquiv else 1))) ∈ OmegaV K V Q →
      r1 = r2 ∧ lam1 = lam2 ∧ b1 = b2 ∧ g1 = g2 := fun r1 r2 lam1 lam2 m1 m2 h01 h02 hs1 hs2 hq1 hq2 b1 b2 g1 g2 hr1 hr2 hOm => by
    obtain ⟨rfl, hceq, hbg⟩ := orthOdd_cos_uniq_core S re0 (fun v => orthOddRe0_Q S v) hr0_det hr0_inv
      r1 r2 m1 m2 (Units.mk0 (C.ρ lam1) h01) (Units.mk0 (C.ρ lam2) h02) b1 b2 g1 g2 hr1 hr2 hq1 hq2 hOm
    have hlam_eq : lam1 = lam2 := C.ρ.injective ((sigmaP (p := M.p) (fDeg := M.fDeg) ^ r1).injective (by
      have := congrArg Units.val hceq; simpa [sigmaP_pow_apply, Units.val_mk0] using this))
    subst hlam_eq
    have hm12 : m1 = m2 := LinearEquiv.ext fun v => by
      have := congrArg (fun p : Perm (Fin f.natDegree) => C.ι.permCongr p v) (Option.some.inj (hs1.symm.trans hs2)); simpa [Equiv.permCongr_apply] using this
    obtain ⟨rfl, rfl⟩ := hbg hm12; exact ⟨rfl, rfl, rfl, rfl⟩
  have hnz_len : nz.length ≤ M.q := (List.toFinset_card_of_nodup (orthOddNz_nodup M)).symm ▸ (Finset.card_le_univ nz.toFinset).trans (by simp)
  have ⟨hrc_nd, hrc_len⟩ := orthOdd_rcFn_nodup_len S mP0 hmP_nd (by rw [list_mapM_length _ _ _ hmP0]; exact hnz_len)
    (C.ι.symm.permCongr re0.toEquiv) fun r1 hr1 r2 hr2 m1 hm1 m2 hm2 b1 b2 heq => by
      obtain ⟨lam1, hlam1, _, mL1, rfl, hs1, hq1, _⟩ := hmP0_m.1 m1 hm1
      obtain ⟨lam2, hlam2, _, mL2, rfl, hs2, hq2, _⟩ := hmP0_m.1 m2 hm2
      have h01 : C.ρ lam1 ≠ 0 := fun h => (mem_orthOddNz M lam1).1 hlam1 (C.ρ.injective (h.trans C.h0.symm))
      have h02 : C.ρ lam2 ≠ 0 := fun h => (mem_orthOddNz M lam2).1 hlam2 (C.ρ.injective (h.trans C.h0.symm))
      have heV : orthOddFrob S r1 * mL1.toEquiv * (if b1 then re0.toEquiv else 1) =
          orthOddFrob S r2 * mL2.toEquiv * (if b2 then re0.toEquiv else 1) := by
        have h := congrArg C.ι.permCongr heq
        cases b1 <;> cases b2 <;> simpa [← permCongr_pow_perm, orthOddFrob_pow S, ← Equiv.permCongr_mul, permCongr_cancel] using h
      obtain ⟨rfl, rfl, rfl, _⟩ := huniq r1 r2 lam1 lam2 mL1 mL2 h01 h02 hs1 hs2 hq1 hq2 b1 b2 false false (List.mem_range.1 hr1) (List.mem_range.1 hr2)
        (by simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; rw [heV, inv_mul_cancel]; exact (OmegaV K V Q).one_mem)
      exact ⟨rfl, Option.some.inj (hs1.symm.trans hs2), rfl⟩
  have h1_nz : M.ops.one ∈ nz := (mem_orthOddNz M _).2 (fun h => one_ne_zero (by rw [← C.h1, ← C.h0, h]))
  have h0_tr : C.ρ M.ops.one ≠ 0 := C.h1 ▸ one_ne_zero
  have hrc1 : (1 : Perm (Fin f.natDegree)) ∈ rcFn := by
    obtain ⟨m1, hm1P, hs1, _, _, _, _, _⟩ := hmP0_m.2 M.ops.one h1_nz
    have hs_id : orthOddScaleEven? M es d M.ops.one = some 1 := by
      dsimp only [orthOddScaleEven?]; simp only [beq_self_eq_true, ↓reduceIte]
      have ha := affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn 1 (T := id) (Tinv := id) (fun _ => rfl) (fun _ => by simp)
      rw [permCongr_one_perm] at ha; exact ha
    refine List.mem_flatMap.2 ⟨0, List.mem_range.2 C.hfDeg, List.mem_flatMap.2 ⟨m1, hm1P, List.mem_cons.2 (Or.inl ?_)⟩⟩
    rw [pow_zero, one_mul, Option.some.inj (hs1.symm.trans hs_id)]
  have hrc_ex : ∀ g0, ∃ (r : ℕ) (lam : Fin M.q) (h0 : C.ρ lam ≠ 0) (mL : V ≃ₗ[K] V) (b : Bool), g0 ∈ rcFn →
      r < M.fDeg ∧ lam ∈ nz ∧ orthOddScaleEven? M es d lam = some (C.ι.symm.permCongr mL.toEquiv) ∧
      (∀ v, Q (mL v) = C.ρ lam * Q v) ∧ (∀ u v, B (mL u) (mL v) = C.ρ lam * B u v) ∧
      g0 = C.ι.symm.permCongr (orthOddFrob S r * mL.toEquiv * (if b then re0.toEquiv else 1)) := fun g0 => by
    by_cases h : g0 ∈ rcFn
    · obtain ⟨r, lam, mL, b, hr, hl, h0, hs, hq, hb, heq⟩ := hrc_mem g0 h; exact ⟨r, lam, h0, mL, b, fun _ => ⟨hr, hl, hs, hq, hb, heq⟩⟩
    · exact ⟨0, M.ops.one, h0_tr, LinearEquiv.refl K V, false, fun hm => absurd hm h⟩
  let rOf g0 := (hrc_ex g0).choose; let lamOf g0 := (hrc_ex g0).choose_spec.choose
  let h0Of g0 : C.ρ (lamOf g0) ≠ 0 := (hrc_ex g0).choose_spec.choose_spec.choose
  let mOf g0 := (hrc_ex g0).choose_spec.choose_spec.choose_spec.choose
  let bOf g0 := (hrc_ex g0).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let c0Of g0 : Kˣ := Units.mk0 (C.ρ (lamOf g0)) (h0Of g0); let cOf g0 : Kˣ := Units.mk0 (C.ρ (lamOf g0)) (h0Of g0) ^ (M.p ^ rOf g0)
  have hw_spec : ∀ g0 ∈ rcFn, rOf g0 < M.fDeg ∧ lamOf g0 ∈ nz ∧ orthOddScaleEven? M es d (lamOf g0) = some (C.ι.symm.permCongr (mOf g0).toEquiv) ∧
      (∀ v, Q (mOf g0 v) = C.ρ (lamOf g0) * Q v) ∧ (∀ u v, B (mOf g0 u) (mOf g0 v) = C.ρ (lamOf g0) * B u v) ∧
      g0 = C.ι.symm.permCongr (orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then re0.toEquiv else 1)) :=
    fun g0 hg0 => (hrc_ex g0).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec hg0
  have hrc_prop : ∀ g0 ∈ rcFn, rOf g0 < M.fDeg ∧
      g0 = C.ι.symm.permCongr (orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then re0.toEquiv else 1)) ∧
      (∀ v, Q (mOf g0 v) = (c0Of g0 : K) * Q v) ∧ (cOf g0 : K) = (c0Of g0 : K) ^ (M.p ^ rOf g0) ∧
      (orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then re0.toEquiv else 1)) ∈ GammaOV K V Q ∧
      (∀ v, Q ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then re0.toEquiv else 1)) v) = (cOf g0 : K) * (Q v) ^ (M.p ^ rOf g0)) ∧
      (∀ u v, QuadraticMap.polarBilin Q ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then re0.toEquiv else 1)) u)
        ((orthOddFrob S (rOf g0) * (mOf g0).toEquiv * (if bOf g0 then re0.toEquiv else 1)) v) =
        (cOf g0 : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ rOf g0)) := fun g0 hg0 => by
    have hs := hw_spec g0 hg0
    obtain ⟨hG, hQ, hB⟩ := orthOdd_rc_prop S re0 (orthOddRe0_Q S) (rOf g0) (mOf g0) (C.ρ (lamOf g0)) (h0Of g0) hs.2.2.2.1 (bOf g0)
    refine ⟨hs.1, hs.2.2.2.2.2, fun v => hs.2.2.2.1 v, by simp [cOf, c0Of, Units.val_pow_eq_pow_val], hG,
      fun v => by simpa [cOf, Units.val_pow_eq_pow_val] using hQ v,
      fun u v => by simpa [cOf, Units.val_pow_eq_pow_val] using hB u v⟩
  refine orthOdd_cosets_finish S rcFn re0 (fun y => orthOddRe0_Q S y) hr0_det hr0_inv rOf mOf c0Of cOf bOf
    hcos_some hrc_nd hrc1 hrc_len (orthOdd_even_cos_cover S mP0
      (fun lam hlam => let ⟨m, hm, _, mL, heq, hs, hq, hb⟩ := hmP0_m.2 lam hlam; ⟨m, hm, mL, heq, hs, hq, hb⟩)) hrc_prop ?_ ?_
  · intro g0₁ hg1 g0₂ hg2 g1 g2 hOm; have hs1 := hw_spec g0₁ hg1; have hs2 := hw_spec g0₂ hg2
    obtain ⟨hr, hl, hb, hg⟩ := huniq _ _ _ _ (mOf g0₁) (mOf g0₂) (h0Of g0₁) (h0Of g0₂) hs1.2.2.1 hs2.2.2.1
      hs1.2.2.2.1 hs2.2.2.2.1 (bOf g0₁) (bOf g0₂) g1 g2 hs1.1 hs2.1 hOm
    have hm12 : mOf g0₁ = mOf g0₂ := LinearEquiv.ext fun v => by
      rw [← hl] at hs2; have h1 := congrArg C.ι.permCongr (Option.some.inj (hs1.2.2.1.symm.trans hs2.2.2.1))
      rw [permCongr_cancel, permCongr_cancel] at h1; exact congrArg (fun p : Perm V => p v) h1
    exact ⟨by rw [hs1.2.2.2.2.2, hs2.2.2.2.2.2, hr, hb, hm12], hg⟩
  · intro g0₁ hg1 g0₂ hg2 hr hc; have hs1 := hw_spec g0₁ hg1; have hs2 := hw_spec g0₂ hg2
    have hl : lamOf g0₁ = lamOf g0₂ := C.ρ.injective ((sigmaP (p := M.p) (fDeg := M.fDeg) ^ rOf g0₂).injective (by
      have h := congrArg Units.val hc; dsimp only [cOf, Units.val_pow_eq_pow_val, Units.val_mk0] at h; rw [hr] at h
      simpa [sigmaP_pow_apply] using h))
    exact LinearEquiv.ext fun v => by
      rw [← hl] at hs2; have h1 := congrArg C.ι.permCongr (Option.some.inj (hs1.2.2.1.symm.trans hs2.2.2.1))
      rw [permCongr_cancel, permCongr_cancel] at h1; exact congrArg (fun p : Perm V => p v) h1

theorem orthOddCosets?_spec (C : OrthCtx ℓ M) (hp2 : M.p ≠ 2) (hLit : PrimitiveLiterature)
    (es : List (Fin M.a0 → Fin M.q)) (d δ₀ : Fin M.q) (hδ₀ : C.ρ δ₀ ≠ 0 ∧ ¬ IsSquare (C.ρ δ₀))
    (hes : orthOddOrthoBasis? M δ₀ = some (es, d)) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    (∃ rc gSO cosetsA0, orthOddCosets? M es d δ₀ = some (rc, gSO, cosetsA0)) ∧
    (∀ rc gSO cosetsA0, orthOddCosets? M es d δ₀ = some (rc, gSO, cosetsA0) →
      gSO ∈ Geometry.tr C.ι.symm (SOV K V Q) ∧ gSO ∉ Geometry.tr C.ι.symm (OmegaV K V Q) ∧
      (∃ (e0 w : V) (he0 : Q e0 = 1) (hw : Q w = C.ρ δ₀),
        C.ι.permCongr gSO = (reflV Q e0 (he0 ▸ one_ne_zero)).toEquiv * (reflV Q w (hw ▸ hδ₀.1)).toEquiv) ∧
      (∀ c ∈ cosetsA0, c ∈ Geometry.tr C.ι.symm (GammaOV K V Q)) ∧
      (1 : Perm (Fin f.natDegree)) ∈ rc ∧ (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 ∧
      (∀ g0 ∈ rc, g0 ∈ Geometry.tr C.ι.symm (GammaOV K V Q) ∧ g0 M.origin = M.origin ∧
        ∃ (r : ℕ) (c : Kˣ), r < M.fDeg ∧ (∀ v : V, Q (C.ι.permCongr g0 v) = (c : K) * (Q v) ^ (M.p ^ r)) ∧
          ∀ u v : V, QuadraticMap.polarBilin Q (C.ι.permCongr g0 u) (C.ι.permCongr g0 v) =
            (c : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ r)) ∧
      (∀ g ∈ Geometry.tr C.ι.symm (GammaOV K V Q),
        ∃ c ∈ cosetsA0, ∃ s ∈ Geometry.tr C.ι.symm (OmegaV K V Q), g = c * s) ∧
      (∀ (i j : Fin cosetsA0.length) s, s ∈ Geometry.tr C.ι.symm (OmegaV K V Q) →
        cosetsA0.get i = cosetsA0.get j * s → i = j) ∧
      rc.length ≤ M.fDeg * (2 * M.q) ∧ cosetsA0.length ≤ M.fDeg * (2 * M.q) * 2 ∧
      (∀ i j : Fin cosetsA0.length, i ≠ j → ∃ (ri rj : ℕ) (ci cj : Kˣ), ri < M.fDeg ∧ rj < M.fDeg ∧
        (∀ u v : V, QuadraticMap.polarBilin Q (C.ι.permCongr (cosetsA0.get i) u) (C.ι.permCongr (cosetsA0.get i) v) =
          (ci : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ ri)) ∧
        (∀ u v : V, QuadraticMap.polarBilin Q (C.ι.permCongr (cosetsA0.get j) u) (C.ι.permCongr (cosetsA0.get j) v) =
          (cj : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ rj)) ∧
        (ri ≠ rj ∨ ci ≠ cj ∨
          (∃ L : V ≃ₗ[K] V, (cosetsA0.get i)⁻¹ * (cosetsA0.get j) = C.ι.symm.permCongr L.toEquiv ∧
            (∀ x, Q (L x) = Q x) ∧
            (LinearMap.det L.toLinearMap = -1 ∨ L.toEquiv = C.ι.permCongr gSO ∨ L.toEquiv = (C.ι.permCongr gSO)⁻¹))))) := by
  classical
  obtain ⟨S⟩ := orthOddCtx_nonempty C hp2 hLit es d δ₀ hδ₀ hes
  by_cases ha_par : M.a0 % 2 = 1
  · exact orthOddCosets?_spec_odd S ha_par
  · exact orthOddCosets?_spec_even S (by omega)

end Part1B_Cosets

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
