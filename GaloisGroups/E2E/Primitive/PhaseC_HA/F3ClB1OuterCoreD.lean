import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreC

/-!
# `F3.cl b = 1` affine outer solver core, part D

`orthEvenCosets?_spec`, split across its hyperbolic-basis/shift context, Artin–Schreier
Frobenius permutation, coset uniqueness, and final coset-cover assembly.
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

private def orthEvenPairShift? {n : ℕ} (M : F3ClB1Model n) (e f : Fin M.a0 → Fin M.q) : Option (Fin M.q) :=
  if evalQuadMat M.ops M.a0 M.qMat e == M.ops.zero && evalQuadMat M.ops M.a0 M.qMat f == M.ops.zero then some M.ops.zero
  else (List.finRange M.q).find? fun u =>
    M.ops.add (M.ops.mul u u) u == M.ops.add (M.ops.pow (evalQuadMat M.ops M.a0 M.qMat f) M.p) (evalQuadMat M.ops M.a0 M.qMat f)

private def orthEvenFwd {n : ℕ} (M : F3ClB1Model n)
    (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) (shifts : List (Fin M.q))
    (v : Fin M.a0 → Fin M.q) : Fin M.a0 → Fin M.q :=
  (ps.zip shifts).foldl (fun acc ((e, f), u) =>
    let y := M.ops.pow (ffPolarBilin M.ops M.qMat e v) M.p
    let x' := M.ops.add (M.ops.pow (ffPolarBilin M.ops M.qMat f v) M.p) (M.ops.mul u y)
    vAdd M.ops acc (vAdd M.ops (vScale M.ops x' e) (vScale M.ops y f))) (vZero M.ops M.a0)

private lemma orthEvenCosets?_eq {n : ℕ} (M : F3ClB1Model n)
    (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) :
    orthEvenCosets? M ps =
      (ps.mapM fun (e, f) => orthEvenPairShift? M e f).bind fun shifts =>
        let fwd := orthEvenFwd M ps shifts
        (affPerm? M fwd (Nat.iterate fwd (2 * M.fDeg - 1))).bind fun φp =>
          (((List.finRange M.q).filter fun c => c != M.ops.zero).mapM fun μ =>
            affPerm? M (vScale M.ops μ) (vScale M.ops (ffInv M.ops μ))).bind fun scalP =>
            ((List.finRange n).find? fun x => evalQuadMat M.ops M.a0 M.qMat (M.coord x) == M.ops.one).bind fun xw0 =>
              let w0 := M.coord xw0
              let tv (v : Fin M.a0 → Fin M.q) := vAdd M.ops v (vScale M.ops (ffPolarBilin M.ops M.qMat v w0) w0)
              (affPerm? M tv tv).map fun tw0 =>
                let rc := (List.range M.fDeg).flatMap fun r => scalP.map fun s => (φp ^ r) * s
                (rc, tw0, rc.flatMap fun g0 => [g0, g0 * tw0]) := rfl

private structure OrthEvenCtx (C : OrthCtx ℓ M) (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) where
  hp2 : M.p = 2
  hLit : PrimitiveLiterature
  hchar2 : CharP (GaloisField M.p M.fDeg) 2
  h2eq0 : (2 : GaloisField M.p M.fDeg) = 0
  hadd_self : ∀ a : GaloisField M.p M.fDeg, a + a = 0
  hneg_eq : ∀ a : GaloisField M.p M.fDeg, -a = a
  hadd_sq : ∀ a b : GaloisField M.p M.fDeg, (a + b) ^ 2 = a ^ 2 + b ^ 2
  hB_self : ∀ v : Fin M.a0 → GaloisField M.p M.fDeg, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) v v = 0
  hB_eq : ∀ u v, C.ρ (ffPolarBilin M.ops M.qMat u v) =
    QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ u) (vecOf C.ρ v)
  ha_even : M.a0 % 2 = 0
  hps_len : ps.length = M.a0 / 2
  hpair_B : ∀ i : Fin ps.length,
    QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1 ∧
    (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 ∨ quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 1) ∧
    (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 → quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2) = 0)
  hpair_orth : ∀ i j : Fin ps.length, i ≠ j →
    QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0 ∧
    QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = 0 ∧
    QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0
  hm_pos : 0 < ps.length
  hm2 : 2 * ps.length = M.a0
  shifts : List (Fin M.q)
  hshifts : ps.mapM (fun (e, f) => orthEvenPairShift? M e f) = some shifts
  hsh_len : shifts.length = ps.length
  hsh_at : ∀ i : Fin ps.length,
    (C.ρ (shifts[i.1]'(by omega))) ^ 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) +
      C.ρ (shifts[i.1]'(by omega)) + quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2) =
      (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2)) ^ 2
  hv_hyp : ∀ v : Fin M.a0 → GaloisField M.p M.fDeg,
    v = ∑ i : Fin ps.length,
      (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].2) v • vecOf C.ρ ps[i.1].1 +
       QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) v • vecOf C.ρ ps[i.1].2)
  hQ_hyp : ∀ (a b : Fin ps.length → GaloisField M.p M.fDeg),
    quadFormOfMat C.ρ M.qMat (∑ i : Fin ps.length, (a i • vecOf C.ρ ps[i.1].1 + b i • vecOf C.ρ ps[i.1].2)) =
    ∑ i : Fin ps.length, (a i ^ 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) + a i * b i +
      b i ^ 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2))

private lemma orthEven_pairShift_ex (C : OrthCtx ℓ M) (hp2 : M.p = 2)
    (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)))
    (hpair_B : ∀ i : Fin ps.length,
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1 ∧
      (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 ∨ quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 1) ∧
      (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 → quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2) = 0))
    (p : (Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)) (hp : p ∈ ps) :
    ∃ u : Fin M.q, orthEvenPairShift? M p.1 p.2 = some u ∧
      (C.ρ u) ^ 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ p.1) + C.ρ u +
        quadFormOfMat C.ρ M.qMat (vecOf C.ρ p.2) = (quadFormOfMat C.ρ M.qMat (vecOf C.ρ p.2)) ^ 2 := by
  classical
  let K := GaloisField M.p M.fDeg; let Q := quadFormOfMat C.ρ M.qMat
  have hchar2 : CharP K 2 := ⟨fun n => by simpa [hp2] using CharP.cast_eq_zero_iff K M.p n⟩
  have hadd_self : ∀ a : K, a + a = 0 := fun a => by rw [← two_mul, show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_mul]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨_, hQe_cases, hQe_f⟩ := hpair_B ⟨i, hi⟩
  by_cases h00 : evalQuadMat M.ops M.a0 M.qMat ps[i].1 == M.ops.zero && evalQuadMat M.ops M.a0 M.qMat ps[i].2 == M.ops.zero
  · have h0' := Bool.and_eq_true_iff.1 h00
    have hQe0 : Q (vecOf C.ρ ps[i].1) = 0 := by
      show Q (fun j => C.ρ (ps[i].1 j)) = 0
      simpa [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat, C.h0] using congrArg C.ρ (beq_iff_eq.1 h0'.1)
    have hQf0 : Q (vecOf C.ρ ps[i].2) = 0 := by
      show Q (fun j => C.ρ (ps[i].2 j)) = 0
      simpa [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat, C.h0] using congrArg C.ρ (beq_iff_eq.1 h0'.2)
    refine ⟨M.ops.zero, by dsimp only [orthEvenPairShift?]; rw [h00]; rfl, ?_⟩
    dsimp only [Q] at hQe0 hQf0; rw [hQe0, hQf0]; simp [C.h0]
  · have hQe1 : Q (vecOf C.ρ ps[i].1) = 1 := hQe_cases.resolve_left fun h => h00 (Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (C.ρ.injective (by
      rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat, C.h0]; exact h)),
      beq_iff_eq.2 (C.ρ.injective (by rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat, C.h0]; exact hQe_f h))⟩)
    let qf : Fin M.q := evalQuadMat M.ops M.a0 M.qMat ps[i].2
    have hqf_pow : C.ρ (M.ops.pow qf M.p) = (C.ρ qf) ^ 2 := by
      rw [ffPow_eq C.ρ C.h1 C.hmul]; exact congrArg ((C.ρ qf) ^ ·) hp2
    have hex_u : ∃ u : Fin M.q, (M.ops.add (M.ops.mul u u) u == M.ops.add (M.ops.pow qf M.p) qf) = true :=
      ⟨qf, beq_iff_eq.2 (C.ρ.injective (by rw [C.hadd, C.hadd, C.hmul, hqf_pow, sq]))⟩
    obtain ⟨u, hu, hu_eq⟩ := find?_finRange_some_of_ex hex_u
    refine ⟨u, by
      dsimp only [orthEvenPairShift?]
      rw [show (evalQuadMat M.ops M.a0 M.qMat ps[i].1 == M.ops.zero && evalQuadMat M.ops M.a0 M.qMat ps[i].2 == M.ops.zero) = false from by
        cases h : (evalQuadMat M.ops M.a0 M.qMat ps[i].1 == M.ops.zero && evalQuadMat M.ops M.a0 M.qMat ps[i].2 == M.ops.zero) with
        | true => exact absurd h h00 | false => rfl]
      exact hu, ?_⟩
    have huK := congrArg C.ρ (beq_iff_eq.1 hu_eq)
    rw [C.hadd, C.hadd, C.hmul, hqf_pow] at huK
    have hqfQ : C.ρ qf = Q (vecOf C.ρ ps[i].2) := evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat ps[i].2
    rw [hqfQ] at huK
    rw [hQe1, mul_one]; rw [← sq] at huK; rw [huK, add_assoc, hadd_self, add_zero]

private lemma orthEven_shifts (C : OrthCtx ℓ M) (hp2 : M.p = 2)
    (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)))
    (hpair_B : ∀ i : Fin ps.length,
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1 ∧
      (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 ∨ quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 1) ∧
      (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 → quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2) = 0)) :
    ∃ shifts : List (Fin M.q), ∃ hshifts : ps.mapM (fun (e, f) => orthEvenPairShift? M e f) = some shifts,
      shifts.length = ps.length ∧
      ∀ i : Fin ps.length,
        (C.ρ (shifts[i.1]'(by rw [list_mapM_length _ _ _ hshifts]; exact i.2))) ^ 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) +
          C.ρ (shifts[i.1]'(by rw [list_mapM_length _ _ _ hshifts]; exact i.2)) + quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2) =
          (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2)) ^ 2 := by
  have hsh_spec := list_mapM_prop (fun (p : (Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)) => orthEvenPairShift? M p.1 p.2)
    (fun p u => (C.ρ u) ^ 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ p.1) + C.ρ u +
      quadFormOfMat C.ρ M.qMat (vecOf C.ρ p.2) = (quadFormOfMat C.ρ M.qMat (vecOf C.ρ p.2)) ^ 2)
    ps (orthEven_pairShift_ex C hp2 ps hpair_B)
  obtain ⟨shifts, hshifts0⟩ := hsh_spec.1
  have hshifts : (ps.mapM fun (e, f) => orthEvenPairShift? M e f) = some shifts := by
    rwa [show (fun (e, f) => orthEvenPairShift? M e f) =
      (fun (p : (Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)) => orthEvenPairShift? M p.1 p.2) from
      funext fun ⟨_, _⟩ => rfl]
  have hsh_len : shifts.length = ps.length := list_mapM_length _ _ _ hshifts
  have hsh_rel : ∀ (l : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) (sh : List (Fin M.q)),
      l.mapM (fun p => orthEvenPairShift? M p.1 p.2) = some sh →
      (∀ p ∈ l, ∀ u, orthEvenPairShift? M p.1 p.2 = some u →
        (C.ρ u) ^ 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ p.1) + C.ρ u +
          quadFormOfMat C.ρ M.qMat (vecOf C.ρ p.2) = (quadFormOfMat C.ρ M.qMat (vecOf C.ρ p.2)) ^ 2) →
      ∀ (i : ℕ) (hi : i < l.length) (hsi : i < sh.length),
        (C.ρ (sh[i]'hsi)) ^ 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ l[i].1) +
          C.ρ (sh[i]'hsi) + quadFormOfMat C.ρ M.qMat (vecOf C.ρ l[i].2) =
          (quadFormOfMat C.ρ M.qMat (vecOf C.ρ l[i].2)) ^ 2 := by
    intro l; induction l with
    | nil => intro sh _ _ i hi; cases hi
    | cons x xs ih =>
      intro sh hsh hP i hi hsi
      cases hx : orthEvenPairShift? M x.1 x.2 with
      | none => simp [List.mapM_cons, hx] at hsh
      | some u =>
        cases hs : xs.mapM (fun p => orthEvenPairShift? M p.1 p.2) with
        | none => simp [List.mapM_cons, hx, hs] at hsh
        | some us =>
          simp only [List.mapM_cons, hx, hs, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hsh
          subst hsh; rcases i with _ | i
          · exact hP x List.mem_cons_self u hx
          · exact ih us hs (fun p hp => hP p (List.mem_cons_of_mem _ hp)) i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hsi)
  exact ⟨shifts, hshifts, hsh_len, fun i => hsh_rel ps shifts hshifts0
    (fun p hp u hu => by obtain ⟨u', hu', hq⟩ := orthEven_pairShift_ex C hp2 ps hpair_B p hp; cases hu.symm.trans hu'; exact hq)
    i.1 i.2 (by rw [list_mapM_length _ _ _ hshifts]; exact i.2)⟩

private lemma orthEven_hv_hyp (C : OrthCtx ℓ M)
    (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) (hm2 : 2 * ps.length = M.a0)
    (hB_self : ∀ v : Fin M.a0 → GaloisField M.p M.fDeg, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) v v = 0)
    (hpair_B : ∀ i : Fin ps.length,
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1 ∧
      (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 ∨ quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 1) ∧
      (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 → quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2) = 0))
    (hpair_orth : ∀ i j : Fin ps.length, i ≠ j →
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0 ∧
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = 0 ∧
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0) :
    ∀ v : Fin M.a0 → GaloisField M.p M.fDeg,
      v = ∑ i : Fin ps.length,
        (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].2) v • vecOf C.ρ ps[i.1].1 +
         QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) v • vecOf C.ρ ps[i.1].2) := by
  classical
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  let eV (i : Fin ps.length) : V := vecOf C.ρ ps[i.1].1
  let fV (i : Fin ps.length) : V := vecOf C.ρ ps[i.1].2
  let vecs : Fin (2 * ps.length) → V := fun j => if j.1 % 2 = 0 then eV ⟨j.1 / 2, by omega⟩ else fV ⟨j.1 / 2, by omega⟩
  have hBe : ∀ (i : Fin ps.length) (j : Fin (2 * ps.length)), B (eV i) (vecs j) = if j.1 = 2 * i.1 + 1 then 1 else 0 := fun i j => by
    dsimp only [vecs]; by_cases hp : j.1 % 2 = 0
    · rw [ite_eq_left hp, ite_eq_right (by omega : j.1 ≠ 2 * i.1 + 1)]
      by_cases hdiv : j.1 / 2 = i.1
      · rw [show (⟨j.1 / 2, by omega⟩ : Fin ps.length) = i from Fin.ext hdiv]; exact hB_self _
      · exact (hpair_orth i ⟨j.1 / 2, by omega⟩ (fun h => hdiv (congrArg Fin.val h).symm)).1
    · rw [ite_eq_right hp]; by_cases hdiv : j.1 / 2 = i.1
      · rw [ite_eq_left (by omega : j.1 = 2 * i.1 + 1), show (⟨j.1 / 2, by omega⟩ : Fin ps.length) = i from Fin.ext hdiv]; exact (hpair_B i).1
      · rw [ite_eq_right (by omega : j.1 ≠ 2 * i.1 + 1)]; exact (hpair_orth i ⟨j.1 / 2, by omega⟩ (fun h => hdiv (congrArg Fin.val h).symm)).2.1
  have hBf : ∀ (i : Fin ps.length) (j : Fin (2 * ps.length)), B (fV i) (vecs j) = if j.1 = 2 * i.1 then 1 else 0 := fun i j => by
    dsimp only [vecs]; by_cases hp : j.1 % 2 = 0
    · rw [ite_eq_left hp]; by_cases hdiv : j.1 / 2 = i.1
      · rw [ite_eq_left (by omega : j.1 = 2 * i.1), show (⟨j.1 / 2, by omega⟩ : Fin ps.length) = i from Fin.ext hdiv]
        exact (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans
          ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (hpair_B i).1))
      · rw [ite_eq_right (by omega : j.1 ≠ 2 * i.1)]
        exact (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans
          ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (hpair_orth ⟨j.1 / 2, by omega⟩ i (fun h => hdiv (congrArg Fin.val h))).2.1))
    · rw [ite_eq_right hp, ite_eq_right (by omega : j.1 ≠ 2 * i.1)]; by_cases hdiv : j.1 / 2 = i.1
      · rw [show (⟨j.1 / 2, by omega⟩ : Fin ps.length) = i from Fin.ext hdiv]; exact hB_self _
      · exact (hpair_orth i ⟨j.1 / 2, by omega⟩ (fun h => hdiv (congrArg Fin.val h).symm)).2.2
  have hli : LinearIndependent K vecs := by
    rw [Fintype.linearIndependent_iff]; intro g hg idx; let i : Fin ps.length := ⟨idx.1 / 2, by have := idx.2; omega⟩
    by_cases hp : idx.1 % 2 = 0
    · have hs := congrArg (B (fV i)) hg; rw [map_sum, map_zero] at hs; simp_rw [map_smul, smul_eq_mul, hBf i] at hs
      rw [Finset.sum_eq_single idx (fun j _ hj => by rw [ite_eq_right (fun h => hj (Fin.ext (by dsimp [i] at h; have h1 := j.2; have h2 := idx.2; omega))), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left (by dsimp [i]; have h2 := idx.2; omega : idx.1 = 2 * i.1), mul_one] at hs; exact hs
    · have hs := congrArg (B (eV i)) hg; rw [map_sum, map_zero] at hs; simp_rw [map_smul, smul_eq_mul, hBe i] at hs
      rw [Finset.sum_eq_single idx (fun j _ hj => by rw [ite_eq_right (fun h => hj (Fin.ext (by dsimp [i] at h; have h1 := j.2; have h2 := idx.2; omega))), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left (by dsimp [i]; have h2 := idx.2; omega : idx.1 = 2 * i.1 + 1), mul_one] at hs; exact hs
  have htop : Submodule.span K (Set.range vecs) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun, hm2])
  intro v; rw [← sub_eq_zero]; apply C.hQnd.2; intro w; rw [map_sub, sub_eq_zero]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := K) (v := vecs)).1 (htop ▸ Submodule.mem_top (x := w))
  have hlin : ∀ z : V, B w z = ∑ j : Fin (2 * ps.length), c j * B (vecs j) z := fun z => by
    rw [← hc, map_sum]; simp only [LinearMap.sum_apply, LinearMap.map_smul₂, smul_eq_mul]
  rw [hlin, hlin]; refine Finset.sum_congr rfl fun j _ => congrArg (c j * ·) ?_
  let i : Fin ps.length := ⟨j.1 / 2, by omega⟩
  have hBe_s : B (eV i) (∑ k : Fin ps.length, (B (fV k) v • eV k + B (eV k) v • fV k)) = B (eV i) v := by
    rw [map_sum, Finset.sum_eq_single i (fun k _ hk => by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, (hpair_orth i k hk.symm).1, (hpair_orth i k hk.symm).2.1, mul_zero, mul_zero, add_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hB_self, (hpair_B i).1, mul_zero, mul_one, zero_add]
  have hBf_s : B (fV i) (∑ k : Fin ps.length, (B (fV k) v • eV k + B (eV k) v • fV k)) = B (fV i) v := by
    rw [map_sum, Finset.sum_eq_single i (fun k _ hk => by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (hpair_orth k i hk).2.1)),
        (hpair_orth i k hk.symm).2.2, mul_zero, mul_zero, add_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hB_self, mul_zero, add_zero,
      (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (hpair_B i).1)),
      mul_one]
  dsimp only [vecs]; split_ifs
  · exact hBe_s.symm
  · exact hBf_s.symm

private lemma orthEven_hQ_hyp (C : OrthCtx ℓ M) (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)))
    (hpair_B : ∀ i : Fin ps.length,
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1 ∧
      (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 ∨ quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 1) ∧
      (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 → quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2) = 0))
    (hpair_orth : ∀ i j : Fin ps.length, i ≠ j →
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0 ∧
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = 0 ∧
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0) :
    ∀ (a b : Fin ps.length → GaloisField M.p M.fDeg),
      quadFormOfMat C.ρ M.qMat (∑ i : Fin ps.length, (a i • vecOf C.ρ ps[i.1].1 + b i • vecOf C.ρ ps[i.1].2)) =
      ∑ i : Fin ps.length, (a i ^ 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) + a i * b i +
        b i ^ 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2)) := by
  classical
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  let eV (i : Fin ps.length) : V := vecOf C.ρ ps[i.1].1
  let fV (i : Fin ps.length) : V := vecOf C.ρ ps[i.1].2
  intro a b
  have hsum : ∀ s : Finset (Fin ps.length), Q (∑ i ∈ s, (a i • eV i + b i • fV i)) =
      ∑ i ∈ s, (a i ^ 2 * Q (eV i) + a i * b i + b i ^ 2 * Q (fV i)) := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, QuadraticMap.map_add Q, ih, ← QuadraticMap.polarBilin_apply_apply]
        have hB0 : B (a i • eV i + b i • fV i) (∑ j ∈ s, (a j • eV j + b j • fV j)) = 0 := by
          rw [map_sum]; refine Finset.sum_eq_zero fun j hj => ?_
          have hij : i ≠ j := fun h => hi (h ▸ hj)
          have h1 : B (eV i) (eV j) = 0 := (hpair_orth i j hij).1
          have h2 : B (eV i) (fV j) = 0 := (hpair_orth i j hij).2.1
          have h3 : B (fV i) (eV j) = 0 := (QuadraticMap.polarBilin_apply_apply Q _ _).trans
            ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (hpair_orth j i hij.symm).2.1))
          have h4 : B (fV i) (fV j) = 0 := (hpair_orth i j hij).2.2
          simp [h1, h2, h3, h4]
        change Q (a i • eV i + b i • fV i) + _ + B (a i • eV i + b i • fV i) _ = _
        rw [hB0, add_zero, QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, QuadraticMap.map_smul, QuadraticMap.map_smul,
          LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, show QuadraticMap.polarBilin Q (eV i) (fV i) = B (eV i) (fV i) from rfl,
          (hpair_B i).1, mul_one]; ring
  exact hsum Finset.univ

private lemma orthEvenCtx_nonempty (C : OrthCtx ℓ M) (hp2 : M.p = 2) (hLit : PrimitiveLiterature)
    (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) (hps : orthEvenBasis? M = some ps) :
    Nonempty (OrthEvenCtx C ps) := by
  classical
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  have hchar2 : CharP K 2 := ⟨fun n => by simpa [hp2] using CharP.cast_eq_zero_iff K M.p n⟩
  have h2eq0 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd_self : ∀ a : K, a + a = 0 := fun a => by rw [← two_mul, h2eq0, zero_mul]
  have hneg_eq : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_right (hadd_self a)).symm
  have hadd_sq : ∀ a b : K, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by rw [add_sq, h2eq0]; ring
  have hB_self : ∀ v : V, B v v = 0 := fun v => by rw [polar_self_eq Q v, h2eq0, zero_mul]
  have hB_eq : ∀ u v, C.ρ (ffPolarBilin M.ops M.qMat u v) = B (vecOf C.ρ u) (vecOf C.ρ v) :=
    fun u v => ffPolarBilin_eq C.h0 C.hadd C.hmul M.qMat u v
  obtain ⟨ha_even, _, hba⟩ := orthEvenBasis?_spec C hp2
  obtain ⟨hps_len, hpair_B, hpair_orth⟩ := hba ps hps
  have hm_pos : 0 < ps.length := by have := C.ha15; omega
  have hm2 : 2 * ps.length = M.a0 := by omega
  obtain ⟨shifts, hshifts, hsh_len, hsh_at⟩ := orthEven_shifts C hp2 ps hpair_B
  exact ⟨⟨hp2, hLit, hchar2, h2eq0, hadd_self, hneg_eq, hadd_sq, hB_self, hB_eq, ha_even, hps_len, hpair_B, hpair_orth,
    hm_pos, hm2, shifts, hshifts, hsh_len, hsh_at,
    orthEven_hv_hyp C ps hm2 hB_self hpair_B hpair_orth,
    orthEven_hQ_hyp C ps hpair_B hpair_orth⟩⟩

private def orthEvenUiter {K : Type*} [Field K] (u : K) : ℕ → K := Nat.rec 0 (fun _ acc => acc ^ 2 + u)

private lemma orthEvenUiter_zero {K : Type*} [Field K] (u : K) : orthEvenUiter u 0 = 0 := rfl

private lemma orthEvenUiter_add {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (u : GaloisField M.p M.fDeg) (a b : ℕ) :
    orthEvenUiter u (a + b) = (orthEvenUiter u a) ^ (2 ^ b) + orthEvenUiter u b := by
  induction b with
  | zero => simp [orthEvenUiter_zero]
  | succ b ih =>
      rw [← add_assoc, show orthEvenUiter u (a + b + 1) = (orthEvenUiter u (a + b)) ^ 2 + u from rfl,
        ih, S.hadd_sq, ← pow_mul, ← pow_succ, add_assoc]
      rfl

private lemma orthEvenUiter_cyc {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (u : GaloisField M.p M.fDeg) : orthEvenUiter u (2 * M.fDeg) = 0 := by
  rw [two_mul, orthEvenUiter_add S, show (2 : ℕ) ^ M.fDeg = M.p ^ M.fDeg by rw [S.hp2], sigmaP_pow_fDeg C.hfDeg, S.hadd_self]

private def orthEvenFrobPow {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (r : ℕ) (v : Fin M.a0 → GaloisField M.p M.fDeg) : Fin M.a0 → GaloisField M.p M.fDeg :=
  let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  ∑ i : Fin ps.length, (((B (vecOf C.ρ ps[i.1].2) v) ^ (2 ^ r) +
      orthEvenUiter (C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega))) r * (B (vecOf C.ρ ps[i.1].1) v) ^ (2 ^ r)) • vecOf C.ρ ps[i.1].1 +
    (B (vecOf C.ρ ps[i.1].1) v) ^ (2 ^ r) • vecOf C.ρ ps[i.1].2)

private lemma orthEvenFrobPow_zero {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (v : Fin M.a0 → GaloisField M.p M.fDeg) : orthEvenFrobPow S 0 v = v := by
  dsimp only [orthEvenFrobPow]; simp only [pow_zero, pow_one, orthEvenUiter_zero, zero_mul, add_zero]
  exact (S.hv_hyp v).symm

private lemma orthEvenFrobPow_B {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (r : ℕ) (v : Fin M.a0 → GaloisField M.p M.fDeg) (i : Fin ps.length) :
    let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
    B (vecOf C.ρ ps[i.1].1) (orthEvenFrobPow S r v) = (B (vecOf C.ρ ps[i.1].1) v) ^ (2 ^ r) ∧
    B (vecOf C.ρ ps[i.1].2) (orthEvenFrobPow S r v) = (B (vecOf C.ρ ps[i.1].2) v) ^ (2 ^ r) +
      orthEvenUiter (C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega))) r * (B (vecOf C.ρ ps[i.1].1) v) ^ (2 ^ r) := by
  let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  dsimp only [orthEvenFrobPow]; constructor <;> rw [map_sum, Finset.sum_eq_single i]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, S.hB_self, (S.hpair_B i).1, mul_zero, zero_add, mul_one]
  · intro k _ hk; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, (S.hpair_orth i k hk.symm).1, (S.hpair_orth i k hk.symm).2.1, mul_zero, mul_zero, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, S.hB_self, mul_zero, add_zero,
      (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (S.hpair_B i).1)), mul_one]
  · intro k _ hk; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (S.hpair_orth k i hk).2.1)),
      (S.hpair_orth i k hk.symm).2.2, mul_zero, mul_zero, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma orthEvenFrobPow_succ {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (k : ℕ) (v : Fin M.a0 → GaloisField M.p M.fDeg) :
    orthEvenFrobPow S 1 (orthEvenFrobPow S k v) = orthEvenFrobPow S (k + 1) v := by
  let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  let w := orthEvenFrobPow S k v
  change ∑ i : Fin ps.length, (((B (vecOf C.ρ ps[i.1].2) w) ^ (2 ^ 1) +
      orthEvenUiter (C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega))) 1 * (B (vecOf C.ρ ps[i.1].1) w) ^ (2 ^ 1)) • vecOf C.ρ ps[i.1].1 +
    (B (vecOf C.ρ ps[i.1].1) w) ^ (2 ^ 1) • vecOf C.ρ ps[i.1].2) =
    ∑ i : Fin ps.length, (((B (vecOf C.ρ ps[i.1].2) v) ^ (2 ^ (k + 1)) +
      orthEvenUiter (C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega))) (k + 1) * (B (vecOf C.ρ ps[i.1].1) v) ^ (2 ^ (k + 1))) • vecOf C.ρ ps[i.1].1 +
    (B (vecOf C.ρ ps[i.1].1) v) ^ (2 ^ (k + 1)) • vecOf C.ρ ps[i.1].2)
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2⟩ := orthEvenFrobPow_B S k v i
  have h1' : B (vecOf C.ρ ps[i.1].1) w = B (vecOf C.ρ ps[i.1].1) v ^ 2 ^ k := h1
  have h2' : B (vecOf C.ρ ps[i.1].2) w = B (vecOf C.ρ ps[i.1].2) v ^ 2 ^ k +
      orthEvenUiter (C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega))) k * B (vecOf C.ρ ps[i.1].1) v ^ 2 ^ k := h2
  rw [h1', h2']
  refine congrArg₂ (· + ·) (congrArg₂ (· • ·) ?_ rfl) (congrArg₂ (· • ·) ?_ rfl)
  · rw [pow_one, S.hadd_sq, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']
    rw [show orthEvenUiter (C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega))) 1 =
      C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega)) from by dsimp [orthEvenUiter]; ring]
    rw [show orthEvenUiter (C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega))) (k + 1) =
      (orthEvenUiter (C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega))) k) ^ 2 +
        C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega)) from rfl]
    ring
  · rw [pow_one, ← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']

private lemma orthEvenFrobPow_mul {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (a b : ℕ) (v : Fin M.a0 → GaloisField M.p M.fDeg) :
    orthEvenFrobPow S a (orthEvenFrobPow S b v) = orthEvenFrobPow S (b + a) v := by
  induction a generalizing b with
  | zero => simp [orthEvenFrobPow_zero]
  | succ a ih => rw [← orthEvenFrobPow_succ S, ih b, orthEvenFrobPow_succ S, add_assoc]

private lemma orthEvenFrobPow_cyc {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (v : Fin M.a0 → GaloisField M.p M.fDeg) : orthEvenFrobPow S (2 * M.fDeg) v = v := by
  conv_rhs => rw [S.hv_hyp v]
  dsimp only [orthEvenFrobPow]; refine Finset.sum_congr rfl fun i _ => ?_
  have hp2f : ∀ x : GaloisField M.p M.fDeg, x ^ (2 ^ (2 * M.fDeg)) = x := fun x => by
    rw [two_mul, pow_add, pow_mul, show (2 : ℕ) ^ M.fDeg = M.p ^ M.fDeg by rw [S.hp2], sigmaP_pow_fDeg C.hfDeg, sigmaP_pow_fDeg C.hfDeg]
  rw [orthEvenUiter_cyc S, hp2f, hp2f, zero_mul, add_zero]

private lemma orthEvenFrobPow_Q1 {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (v : Fin M.a0 → GaloisField M.p M.fDeg) :
    quadFormOfMat C.ρ M.qMat (orthEvenFrobPow S 1 v) = (quadFormOfMat C.ρ M.qMat v) ^ 2 := by
  let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  have hsum_sq : ∀ (s : Finset (Fin ps.length)) (g : Fin ps.length → GaloisField M.p M.fDeg),
      (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, g i ^ 2 := fun s g => by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, S.hadd_sq, ih]
  dsimp only [orthEvenFrobPow]; rw [S.hQ_hyp]
  conv_rhs => rw [S.hv_hyp v, S.hQ_hyp]
  rw [hsum_sq]; refine Finset.sum_congr rfl fun i _ => ?_
  have hsi := S.hsh_at i
  simp only [show orthEvenUiter (C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega))) 1 =
    C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega)) from by dsimp [orthEvenUiter]; ring,
    pow_one, S.hadd_sq, mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide]
  have hQe2 : Q (vecOf C.ρ ps[i.1].1) ^ 2 = Q (vecOf C.ρ ps[i.1].1) := by
    dsimp only [Q]
    rcases (S.hpair_B i).2.1 with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  calc _ = (B (vecOf C.ρ ps[i.1].2) v) ^ 4 * Q (vecOf C.ρ ps[i.1].1) + (B (vecOf C.ρ ps[i.1].2) v) ^ 2 * (B (vecOf C.ρ ps[i.1].1) v) ^ 2 +
        (B (vecOf C.ρ ps[i.1].1) v) ^ 4 * ((C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega))) ^ 2 * Q (vecOf C.ρ ps[i.1].1) +
          C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega)) + Q (vecOf C.ρ ps[i.1].2)) := by ring
    _ = (B (vecOf C.ρ ps[i.1].2) v) ^ 4 * Q (vecOf C.ρ ps[i.1].1) + (B (vecOf C.ρ ps[i.1].2) v) ^ 2 * (B (vecOf C.ρ ps[i.1].1) v) ^ 2 +
        (B (vecOf C.ρ ps[i.1].1) v) ^ 4 * (Q (vecOf C.ρ ps[i.1].2)) ^ 2 := by rw [hsi]
    _ = (B (vecOf C.ρ ps[i.1].2) v) ^ 4 * Q (vecOf C.ρ ps[i.1].1) ^ 2 + (B (vecOf C.ρ ps[i.1].2) v) ^ 2 * (B (vecOf C.ρ ps[i.1].1) v) ^ 2 +
        (B (vecOf C.ρ ps[i.1].1) v) ^ 4 * (Q (vecOf C.ρ ps[i.1].2)) ^ 2 := by rw [hQe2]
    _ = _ := by ring

private lemma orthEvenFrobPow_Q {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (r : ℕ) (v : Fin M.a0 → GaloisField M.p M.fDeg) :
    quadFormOfMat C.ρ M.qMat (orthEvenFrobPow S r v) = (quadFormOfMat C.ρ M.qMat v) ^ (2 ^ r) := by
  induction r with
  | zero => simp [orthEvenFrobPow_zero]
  | succ r ih => rw [← orthEvenFrobPow_succ S r v, orthEvenFrobPow_Q1 S, ih, ← pow_mul, mul_comm (2 ^ r) 2, ← pow_succ']

private def orthEvenFrobPerm {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (r : ℕ) : Perm (Fin M.a0 → GaloisField M.p M.fDeg) :=
  have hcyc : ∀ k w, orthEvenFrobPow S (2 * M.fDeg * k) w = w := fun k => by
    induction k with | zero => exact orthEvenFrobPow_zero S | succ k ih => intro w; rw [Nat.mul_succ, add_comm, ← orthEvenFrobPow_mul S, orthEvenFrobPow_cyc S, ih]
  have hmod := Nat.mod_lt r (by have := C.hfDeg; omega : 0 < 2 * M.fDeg)
  have hdiv := Nat.div_add_mod r (2 * M.fDeg)
  ⟨orthEvenFrobPow S r, orthEvenFrobPow S (2 * M.fDeg - r % (2 * M.fDeg)),
    fun v => by rw [orthEvenFrobPow_mul S, show r + (2 * M.fDeg - r % (2 * M.fDeg)) = 2 * M.fDeg * (r / (2 * M.fDeg) + 1) by rw [Nat.mul_add, Nat.mul_one]; omega]; exact hcyc _ v,
    fun v => by rw [orthEvenFrobPow_mul S, show (2 * M.fDeg - r % (2 * M.fDeg)) + r = 2 * M.fDeg * (r / (2 * M.fDeg) + 1) by rw [Nat.mul_add, Nat.mul_one]; omega]; exact hcyc _ v⟩

private lemma orthEvenFrobPerm_pow {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (r : ℕ) : (orthEvenFrobPerm S 1) ^ r = orthEvenFrobPerm S r := by
  induction r with
  | zero => exact Equiv.ext fun v => (orthEvenFrobPow_zero S v).symm
  | succ r ih =>
      rw [pow_succ, ih]
      exact Equiv.ext fun v => by
        show orthEvenFrobPow S r (orthEvenFrobPow S 1 v) = orthEvenFrobPow S (r + 1) v
        rw [orthEvenFrobPow_mul S r 1 v, add_comm]

private lemma orthEvenFrobPerm_smul {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (r : ℕ) (a : GaloisField M.p M.fDeg) (x : Fin M.a0 → GaloisField M.p M.fDeg) :
    orthEvenFrobPerm S r (a • x) = a ^ (M.p ^ r) • orthEvenFrobPerm S r x := by
  change orthEvenFrobPow S r (a • x) = a ^ (M.p ^ r) • orthEvenFrobPow S r x
  dsimp only [orthEvenFrobPow]; rw [show M.p ^ r = 2 ^ r from congrArg (· ^ r) S.hp2, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, smul_eq_mul, mul_pow, smul_add, smul_smul]; congr 2; ring

private lemma orthEvenFrobPerm_add {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (r : ℕ) (x y : Fin M.a0 → GaloisField M.p M.fDeg) :
    orthEvenFrobPerm S r (x + y) = orthEvenFrobPerm S r x + orthEvenFrobPerm S r y := by
  change orthEvenFrobPow S r (x + y) = orthEvenFrobPow S r x + orthEvenFrobPow S r y
  dsimp only [orthEvenFrobPow]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  have hpow2 : ∀ u w : GaloisField M.p M.fDeg, (u + w) ^ (2 ^ r) = u ^ (2 ^ r) + w ^ (2 ^ r) := fun u w => by
    have hσ := (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r).map_add u w
    rw [show 2 ^ r = M.p ^ r from (congrArg (· ^ r) S.hp2).symm]
    simpa [sigmaP_pow_apply r] using hσ
  simp only [map_add, hpow2, mul_add, add_smul]; abel

private lemma orthEvenFrobPerm_mem {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (r : ℕ) :
    orthEvenFrobPerm S r ∈ GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat) := by
  refine ⟨⟨sigmaP ^ r, orthEvenFrobPerm_add S r, fun a x => ?_⟩,
    sigmaP ^ r, 1, one_ne_zero, fun a x => ?_, fun x => ?_⟩
  · rw [sigmaP_pow_apply r]; exact orthEvenFrobPerm_smul S r a x
  · rw [sigmaP_pow_apply r]; exact orthEvenFrobPerm_smul S r a x
  · rw [one_mul, sigmaP_pow_apply r, show M.p ^ r = 2 ^ r from congrArg (· ^ r) S.hp2]
    exact orthEvenFrobPow_Q S r x

private lemma orthEvenFrobPerm_B {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (r : ℕ) (u v : Fin M.a0 → GaloisField M.p M.fDeg) :
    let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
    B (orthEvenFrobPerm S r u) (orthEvenFrobPerm S r v) = (B u v) ^ (M.p ^ r) := by
  intro Q B; dsimp only [B]
  have hB_def : ∀ x y, QuadraticMap.polarBilin Q x y = Q (x + y) - Q x - Q y := fun x y => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  rw [hB_def, hB_def u v, ← orthEvenFrobPerm_add S r u v,
    show Q (orthEvenFrobPerm S r (u + v)) = Q (u + v) ^ (M.p ^ r) by
      rw [show M.p ^ r = 2 ^ r from congrArg (· ^ r) S.hp2]; exact orthEvenFrobPow_Q S r _,
    show Q (orthEvenFrobPerm S r u) = Q u ^ (M.p ^ r) by
      rw [show M.p ^ r = 2 ^ r from congrArg (· ^ r) S.hp2]; exact orthEvenFrobPow_Q S r _,
    show Q (orthEvenFrobPerm S r v) = Q v ^ (M.p ^ r) by
      rw [show M.p ^ r = 2 ^ r from congrArg (· ^ r) S.hp2]; exact orthEvenFrobPow_Q S r _,
    ← sigmaP_pow_apply r, ← sigmaP_pow_apply r, ← sigmaP_pow_apply r, ← RingEquiv.map_sub, ← RingEquiv.map_sub, sigmaP_pow_apply r]

private lemma orthEven_fwd_zip {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (v : Fin M.a0 → Fin M.q) :
    vecOf C.ρ (orthEvenFwd M ps S.shifts v) = orthEvenFrobPerm S 1 (vecOf C.ρ v) := by
  let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  have hzip : ∀ (k : ℕ) (hk : k ≤ ps.length),
      vecOf C.ρ (((ps.zip S.shifts).take k).foldl (fun acc ((e, f), u) =>
        let y := M.ops.pow (ffPolarBilin M.ops M.qMat e v) M.p
        let x' := M.ops.add (M.ops.pow (ffPolarBilin M.ops M.qMat f v) M.p) (M.ops.mul u y)
        vAdd M.ops acc (vAdd M.ops (vScale M.ops x' e) (vScale M.ops y f))) (vZero M.ops M.a0)) =
      ∑ i : Fin ps.length, if i.1 < k then
        (((B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ v)) ^ 2 + C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega)) *
            (B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ v)) ^ 2) • vecOf C.ρ ps[i.1].1 +
          (B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ v)) ^ 2 • vecOf C.ρ ps[i.1].2) else 0 := fun k => by
    induction k with
    | zero => intro _; simp [vecOf_vZero C.ρ C.h0]
    | succ k ih =>
        intro hk; rw [List.take_add_one, List.foldl_append]
        have hget? : (ps.zip S.shifts)[k]? = some (ps[k], S.shifts[k]'(by have := S.hsh_len; omega)) := by
          rw [List.getElem?_eq_getElem (by simp [S.hsh_len]; omega), List.getElem_zip]
        rw [hget?, Option.toList_some, List.foldl_cons, List.foldl_nil, vecOf_vAdd C.ρ C.hadd, vecOf_vAdd C.ρ C.hadd,
          vecOf_vScale C.ρ C.hmul, vecOf_vScale C.ρ C.hmul, ih (Nat.le_of_succ_le hk)]
        have hp2' : ∀ z : GaloisField M.p M.fDeg, z ^ M.p = z ^ 2 := fun z => congrArg (z ^ ·) S.hp2
        rw [C.hadd, C.hmul, ffPow_eq C.ρ C.h1 C.hmul, ffPow_eq C.ρ C.h1 C.hmul, S.hB_eq, S.hB_eq, hp2', hp2']
        let fn := fun i : Fin ps.length => (((B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ v)) ^ 2 +
            C.ρ (S.shifts[i.1]'(by have := S.hsh_len; omega)) * (B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ v)) ^ 2) • vecOf C.ρ ps[i.1].1 +
          (B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ v)) ^ 2 • vecOf C.ρ ps[i.1].2)
        have heq_ite : ∀ i : Fin ps.length, (if i.1 < k + 1 then fn i else 0) =
            (if i.1 < k then fn i else 0) + (if i = ⟨k, hk⟩ then fn i else 0) := fun i => by
          by_cases hlt : i.1 < k <;> by_cases heq : i = ⟨k, hk⟩
          · subst heq; exact absurd hlt (Nat.lt_irrefl _)
          · rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right heq, add_zero]
          · subst heq; rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right hlt, ite_eq_left rfl, zero_add]
          · have hnot : ¬ i.1 < k + 1 := fun h => heq (Fin.ext (by dsimp; omega))
            rw [ite_eq_right hnot, ite_eq_right hlt, ite_eq_right heq, add_zero]
        rw [Finset.sum_congr rfl fun i _ => heq_ite i, Finset.sum_add_distrib,
          Finset.sum_eq_single (a := (⟨k, hk⟩ : Fin ps.length)) (fun b _ hb => ite_eq_right hb) (fun h => absurd (Finset.mem_univ _) h),
          ite_eq_left rfl]
  have hfull := hzip ps.length le_rfl
  rw [List.take_of_length_le (by simp [S.hsh_len])] at hfull
  change vecOf C.ρ (orthEvenFwd M ps S.shifts v) = orthEvenFrobPow S 1 (vecOf C.ρ v)
  dsimp only [orthEvenFwd] at hfull ⊢; rw [hfull]
  simp only [orthEvenFrobPow, pow_one, show ∀ u : GaloisField M.p M.fDeg, orthEvenUiter u 1 = u from fun u => by dsimp [orthEvenUiter]; ring]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left i.2

private lemma orthEvenFrobPerm_affPerm {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) :
    let fwd := orthEvenFwd M ps S.shifts
    affPerm? M fwd (Nat.iterate fwd (2 * M.fDeg - 1)) = some (C.ι.symm.permCongr (orthEvenFrobPerm S 1)) := by
  let fwd := orthEvenFwd M ps S.shifts
  have hfwd_vec : ∀ v, vecOf C.ρ (fwd v) = orthEvenFrobPerm S 1 (vecOf C.ρ v) := orthEven_fwd_zip S
  have hfwd_it : ∀ k v, vecOf C.ρ (Nat.iterate fwd k v) = orthEvenFrobPerm S k (vecOf C.ρ v) := fun k => by
    induction k with
    | zero => intro v; simp [orthEvenFrobPerm, orthEvenFrobPow_zero S]
    | succ k ih => intro v; rw [Function.iterate_succ_apply', hfwd_vec, ih]; exact orthEvenFrobPow_mul S 1 k (vecOf C.ρ v)
  have hinv : (orthEvenFrobPerm S 1)⁻¹ = orthEvenFrobPerm S (2 * M.fDeg - 1) := by
    rw [inv_eq_iff_mul_eq_one]; refine Equiv.ext fun w => ?_
    change orthEvenFrobPow S 1 (orthEvenFrobPow S (2 * M.fDeg - 1) w) = w
    rw [orthEvenFrobPow_mul S, Nat.sub_add_cancel (by have := C.hfDeg; omega), orthEvenFrobPow_cyc S]
  exact affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn
    (T := fwd) (Tinv := Nat.iterate fwd (2 * M.fDeg - 1)) (orthEvenFrobPerm S 1)
    (fun v => (hfwd_vec v).symm)
    (fun v => by rw [hinv]; exact (hfwd_it (2 * M.fDeg - 1) v).symm)

private def orthEvenScL {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (c : Kˣ) : V ≃ₗ[K] V :=
  { toFun := fun v => (c : K) • v, invFun := fun v => (c⁻¹ : Kˣ) • v,
    left_inv := fun v => by show (c⁻¹ : Kˣ) • ((c : K) • v) = v; rw [Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul],
    right_inv := fun v => by show (c : K) • ((c⁻¹ : Kˣ) • v) = v; rw [Units.smul_def, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul],
    map_add' := fun _ _ => smul_add _ _ _, map_smul' := fun a v => by simp [smul_smul, mul_comm] }

private lemma orthEvenScL_Q {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (c : Kˣ) (v : V) : Q (orthEvenScL c v) = (c : K) ^ 2 * Q v := by
  simp [orthEvenScL, QuadraticMap.map_smul, smul_eq_mul, sq]

private lemma orthEven_t0_ex {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    ∃ (xw0 : Fin f.natDegree) (t0 : Perm V),
      (List.finRange f.natDegree).find? (fun x => evalQuadMat M.ops M.a0 M.qMat (M.coord x) == M.ops.one) = some xw0 ∧
      ((OmegaV K V Q).subgroupOf (GOV K V Q)).index = 2 ∧
      t0 ∈ GOV K V Q ∧ t0 ∉ OmegaV K V Q ∧
      affPerm? M (fun v => vAdd M.ops v (vScale M.ops (ffPolarBilin M.ops M.qMat v (M.coord xw0)) (M.coord xw0)))
        (fun v => vAdd M.ops v (vScale M.ops (ffPolarBilin M.ops M.qMat v (M.coord xw0)) (M.coord xw0))) = some (C.ι.symm.permCongr t0) := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  let e0 := vecOf C.ρ (ps[0]'S.hm_pos).1; let f0 := vecOf C.ρ (ps[0]'S.hm_pos).2
  have hB0 : B e0 f0 = 1 := (S.hpair_B ⟨0, S.hm_pos⟩).1
  have hxw0_ex : ∃ xw0 : Fin f.natDegree, evalQuadMat M.ops M.a0 M.qMat (M.coord xw0) == M.ops.one := by
    obtain ⟨_, hQe, _⟩ := S.hpair_B ⟨0, S.hm_pos⟩
    rcases hQe with hQe0 | hQe1
    · have hQf0 : Q f0 = 0 := (S.hpair_B ⟨0, S.hm_pos⟩).2.2 hQe0
      have hQef : Q (e0 + f0) = 1 := by rw [QuadraticMap.map_add Q, hQe0, hQf0, ← QuadraticMap.polarBilin_apply_apply, show QuadraticMap.polarBilin Q e0 f0 = B e0 f0 from rfl, hB0, zero_add, zero_add]
      refine ⟨C.ι.symm (e0 + f0), beq_iff_eq.2 (C.ρ.injective ?_)⟩
      rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat, C.h1,
        show (fun i => C.ρ (M.coord (C.ι.symm (e0 + f0)) i)) = e0 + f0 from funext fun j => by
          rw [← C.hι _ j]; simp, hQef]
    · refine ⟨C.ι.symm e0, beq_iff_eq.2 (C.ρ.injective ?_)⟩
      rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat, C.h1,
        show (fun i => C.ρ (M.coord (C.ι.symm e0) i)) = e0 from funext fun j => by
          rw [← C.hι _ j]; simp, hQe1]
  obtain ⟨xw0, hxw0, hxw0_eq⟩ := find?_finRange_some_of_ex hxw0_ex
  let w0 := vecOf C.ρ (M.coord xw0)
  have hQw0 : Q w0 = 1 := by
    have h1 := evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat (M.coord xw0)
    rw [beq_iff_eq.1 hxw0_eq, C.h1] at h1
    exact h1.symm
  obtain ⟨hidx_2, htv⟩ := (S.hLit.classicalPolarTrans.2 M.p M.fDeg M.a0 Q C.hfDeg (by have := C.ha15; omega) C.hQnd).2.2.2.2.1 S.hp2
  obtain ⟨t0, ht0G, ht0Om, ht0_fn⟩ := htv w0 (hQw0 ▸ one_ne_zero)
  refine ⟨xw0, t0, hxw0, hidx_2, ht0G, ht0Om, affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn
    (T := fun v => vAdd M.ops v (vScale M.ops (ffPolarBilin M.ops M.qMat v (M.coord xw0)) (M.coord xw0)))
    (Tinv := fun v => vAdd M.ops v (vScale M.ops (ffPolarBilin M.ops M.qMat v (M.coord xw0)) (M.coord xw0))) t0
    (fun v => by show t0 (vecOf C.ρ v) = vecOf C.ρ (vAdd M.ops v (vScale M.ops (ffPolarBilin M.ops M.qMat v (M.coord xw0)) (M.coord xw0))); rw [vecOf_vAdd C.ρ C.hadd, vecOf_vScale C.ρ C.hmul, S.hB_eq, ht0_fn, hQw0, div_one])
    (fun v => by
      have ht02 : t0 * t0 = 1 := Equiv.ext fun z => by
        rw [Perm.mul_apply, ht0_fn, ht0_fn, hQw0, div_one, div_one, map_add, LinearMap.add_apply, LinearMap.map_smul₂, smul_eq_mul,
          S.hB_self, mul_zero, add_zero, add_assoc, ← add_smul, S.hadd_self, zero_smul, add_zero]; rfl
      show t0⁻¹ (vecOf C.ρ v) = vecOf C.ρ (vAdd M.ops v (vScale M.ops (ffPolarBilin M.ops M.qMat v (M.coord xw0)) (M.coord xw0)))
      rw [inv_eq_of_mul_eq_one_right ht02, vecOf_vAdd C.ρ C.hadd, vecOf_vScale C.ρ C.hmul, S.hB_eq, ht0_fn, hQw0, div_one])⟩

private lemma orthEven_cos_match2 {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (gV : Perm (Fin M.a0 → GaloisField M.p M.fDeg)) (r0 r : ℕ)
    (c0 c : (GaloisField M.p M.fDeg)ˣ) (hr0 : r0 < M.fDeg) (hr : r < M.fDeg)
    (hB0 : ∀ u v, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (gV u) (gV v) =
      (c0 : GaloisField M.p M.fDeg) * (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) u v) ^ (M.p ^ r0))
    (hBc : ∀ u v, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (gV u) (gV v) =
      (c : GaloisField M.p M.fDeg) * (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) u v) ^ (M.p ^ r)) :
    r0 = r ∧ c0 = c := by
  let K := GaloisField M.p M.fDeg; let e0 := vecOf C.ρ (ps[0]'S.hm_pos).1; let f0 := vecOf C.ρ (ps[0]'S.hm_pos).2
  have hB0ef : QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) e0 f0 = 1 := (S.hpair_B ⟨0, S.hm_pos⟩).1
  have h1 : (c0 : K) = (c : K) := by
    have h0' := hB0 e0 f0; have hc' := hBc e0 f0; rw [hB0ef, one_pow, mul_one] at h0' hc'; exact h0'.symm.trans hc'
  refine ⟨sigmaP_pow_inj' (p := M.p) C.hfDeg hr0 hr fun a => ?_, Units.ext h1⟩
  have heq := (hB0 e0 (a • f0)).symm.trans (hBc e0 (a • f0))
  rw [map_smul, smul_eq_mul, hB0ef, mul_one, h1] at heq
  simpa [sigmaP_pow_apply] using mul_left_cancel₀ c.ne_zero heq

private lemma orthEven_rc_prop {C : OrthCtx ℓ M} {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (S : OrthEvenCtx C ps) (r : ℕ) (μ : Fin M.q) (h0 : C.ρ μ ≠ 0) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    let gV := orthEvenFrobPerm S r * (orthEvenScL (Units.mk0 (C.ρ μ) h0)).toEquiv
    gV ∈ GammaOV K V Q ∧ (∀ (a : K) (x : V), gV (a • x) = a ^ (M.p ^ r) • gV x) ∧
    (∀ v : V, Q (gV v) = (C.ρ μ ^ 2) ^ (M.p ^ r) * (Q v) ^ (M.p ^ r)) ∧
    (∀ u v : V, QuadraticMap.polarBilin Q (gV u) (gV v) = (C.ρ μ ^ 2) ^ (M.p ^ r) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ r)) := by
  intro K V Q gV
  have hgV : ∀ z : V, gV z = orthEvenFrobPerm S r (C.ρ μ • z) := fun _ => Perm.mul_apply _ _ _
  have hsc_G : (orthEvenScL (Units.mk0 (C.ρ μ) h0)).toEquiv ∈ GammaOV K V Q :=
    ⟨GLV_le_GammaL K V ⟨orthEvenScL _, rfl⟩, RingEquiv.refl K, C.ρ μ ^ 2, pow_ne_zero 2 h0,
      fun a x => by simp [orthEvenScL, smul_smul], fun v => by simp [orthEvenScL_Q]⟩
  have hG : gV ∈ GammaOV K V Q := (GammaOV K V Q).mul_mem (orthEvenFrobPerm_mem S r) hsc_G
  have hsm : ∀ (a : K) (x : V), gV (a • x) = a ^ (M.p ^ r) • gV x := fun a x => by
    rw [hgV (a • x), hgV x, show C.ρ μ • (a • x) = a • (C.ρ μ • x) from by
      ext j; exact mul_left_comm (C.ρ μ) a (x j), orthEvenFrobPerm_smul S]
  have hQ : ∀ v, Q (gV v) = (C.ρ μ ^ 2) ^ (M.p ^ r) * (Q v) ^ (M.p ^ r) := fun v => by
    rw [hgV v]; change Q (orthEvenFrobPow S r (C.ρ μ • v)) = _
    rw [show M.p ^ r = 2 ^ r from congrArg (· ^ r) S.hp2, orthEvenFrobPow_Q S,
      QuadraticMap.map_smul, smul_eq_mul, mul_pow]; ring
  have hB : ∀ u v, QuadraticMap.polarBilin Q (gV u) (gV v) = (C.ρ μ ^ 2) ^ (M.p ^ r) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ r) := fun u v => by
    rw [hgV u, hgV v, orthEvenFrobPerm_B S, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, mul_pow]
  exact ⟨hG, hsm, hQ, hB⟩

theorem orthEvenCosets?_spec {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : OrthCtx ℓ M) (hp2 : M.p = 2) (hLit : PrimitiveLiterature)
    (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)))
    (hps : orthEvenBasis? M = some ps) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    (∃ rc tw0 cosetsA0, orthEvenCosets? M ps = some (rc, tw0, cosetsA0)) ∧
    (∀ rc tw0 cosetsA0, orthEvenCosets? M ps = some (rc, tw0, cosetsA0) →
      tw0 ∈ Geometry.tr C.ι.symm (GOV K V Q) ∧ tw0 ∉ Geometry.tr C.ι.symm (OmegaV K V Q) ∧
      (∀ c ∈ cosetsA0, c ∈ Geometry.tr C.ι.symm (GammaOV K V Q)) ∧
      (1 : Perm (Fin f.natDegree)) ∈ rc ∧ (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 ∧
      (∀ g0 ∈ rc, g0 ∈ Geometry.tr C.ι.symm (GammaOV K V Q) ∧ g0 M.origin = M.origin ∧
        ∃ (r : ℕ) (c : Kˣ), r < M.fDeg ∧ ∀ u v : V,
          QuadraticMap.polarBilin Q (C.ι.permCongr g0 u) (C.ι.permCongr g0 v) = (c : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ r)) ∧
      (∀ g ∈ Geometry.tr C.ι.symm (GammaOV K V Q),
        ∃ c ∈ cosetsA0, ∃ s ∈ Geometry.tr C.ι.symm (OmegaV K V Q), g = c * s) ∧
      (∀ (i j : Fin cosetsA0.length) s, s ∈ Geometry.tr C.ι.symm (OmegaV K V Q) →
        cosetsA0.get i = cosetsA0.get j * s → i = j) ∧
      rc.length ≤ M.fDeg * M.q ∧ cosetsA0.length ≤ M.fDeg * M.q * 2 ∧
      cosetsA0 = rc.flatMap (fun g0 => [g0, g0 * tw0]) ∧
      (∀ g0 ∈ rc, ∀ g0' ∈ rc, g0 ≠ g0' →
        ∀ (r r' : ℕ) (c c' : Kˣ), r < M.fDeg → r' < M.fDeg →
          (∀ u v : V, QuadraticMap.polarBilin Q (C.ι.permCongr g0 u) (C.ι.permCongr g0 v) = (c : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ r)) →
          (∀ u v : V, QuadraticMap.polarBilin Q (C.ι.permCongr g0' u) (C.ι.permCongr g0' v) = (c' : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ r')) →
          r ≠ r' ∨ (c : K) ≠ (c' : K))) := by
  classical
  intro K V Q
  obtain ⟨S⟩ := orthEvenCtx_nonempty C hp2 hLit ps hps
  let B := QuadraticMap.polarBilin Q
  let nz := (List.finRange M.q).filter fun c => c != M.ops.zero
  have hnz_nd : nz.Nodup := (List.nodup_finRange M.q).filter _
  have hscP_spec := list_mapM_prop _ (fun μ p => ∃ h0 : C.ρ μ ≠ 0, p = C.ι.symm.permCongr (orthEvenScL (Units.mk0 (C.ρ μ) h0)).toEquiv) nz
    fun μ hμ => let h0 : C.ρ μ ≠ 0 := fun h => bne_iff_ne.1 (List.mem_filter.1 hμ).2 (C.ρ.injective (h.trans C.h0.symm))
      ⟨_, affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (orthEvenScL (Units.mk0 (C.ρ μ) h0)).toEquiv
        (T := vScale M.ops μ) (Tinv := vScale M.ops (ffInv M.ops μ))
        (fun v => (vecOf_vScale C.ρ C.hmul μ v).symm)
        (fun v => by show (orthEvenScL (Units.mk0 (C.ρ μ) h0)).toEquiv⁻¹ (vecOf C.ρ v) = vecOf C.ρ (vScale M.ops (ffInv M.ops μ) v); rw [vecOf_vScale C.ρ C.hmul, ffInv_eq C.ρ C.h1 C.hmul h0]; rfl), h0, rfl⟩
  obtain ⟨scalP0, hscalP0⟩ := hscP_spec.1; have hscalP0_m := hscP_spec.2 scalP0 hscalP0
  obtain ⟨xw0, t0, hxw0, hidx_2, ht0G, ht0Om, htw0_some⟩ := orthEven_t0_ex S
  let rcFn := (List.range M.fDeg).flatMap fun r => scalP0.map fun s => (C.ι.symm.permCongr (orthEvenFrobPerm S 1) ^ r) * s
  have hrc_mem : ∀ g0 ∈ rcFn, ∃ (r : ℕ) (μ : Fin M.q) (h0 : C.ρ μ ≠ 0), r < M.fDeg ∧ μ ∈ nz ∧
      g0 = C.ι.symm.permCongr (orthEvenFrobPerm S r * (orthEvenScL (Units.mk0 (C.ρ μ) h0)).toEquiv) := by
    intro g0 hg0; rcases List.mem_flatMap.1 hg0 with ⟨r, hr, hs⟩; rcases List.mem_map.1 hs with ⟨s, hsP, rfl⟩
    obtain ⟨μ, hμ, _, h0, rfl⟩ := hscalP0_m.1 s hsP
    exact ⟨r, μ, h0, List.mem_range.1 hr, hμ, by rw [← permCongr_pow_perm, orthEvenFrobPerm_pow S, ← Equiv.permCongr_mul]⟩
  have hsq_inj2 : ∀ μ1 μ2 : Fin M.q, C.ρ μ1 ^ 2 = C.ρ μ2 ^ 2 → μ1 = μ2 := fun μ1 μ2 h =>
    C.ρ.injective (by
      have : (C.ρ μ1 - C.ρ μ2) ^ 2 = 0 := by rw [sub_eq_add_neg, S.hadd_sq, S.hneg_eq, h, S.hadd_self]
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 this))
  have hcos_uniq : ∀ (r1 r2 : ℕ) (μ1 μ2 : Fin M.q) (h01 : C.ρ μ1 ≠ 0) (h02 : C.ρ μ2 ≠ 0) (g1 g2 : Bool),
      r1 < M.fDeg → r2 < M.fDeg →
      ((orthEvenFrobPerm S r1 * (orthEvenScL (Units.mk0 (C.ρ μ1) h01)).toEquiv * (if g1 then t0 else 1))⁻¹ *
        (orthEvenFrobPerm S r2 * (orthEvenScL (Units.mk0 (C.ρ μ2) h02)).toEquiv * (if g2 then t0 else 1))) ∈ OmegaV K V Q →
      r1 = r2 ∧ μ1 = μ2 ∧ g1 = g2 := fun r1 r2 μ1 μ2 h01 h02 g1 g2 hr1 hr2 hOm => by
    let d1 : Perm V := if g1 then t0 else 1; let d2 : Perm V := if g2 then t0 else 1
    have hd1G : d1 ∈ GOV K V Q := by cases g1; exact (GOV K V Q).one_mem; exact ht0G
    have hd2G : d2 ∈ GOV K V Q := by cases g2; exact (GOV K V Q).one_mem; exact ht0G
    let g0₁V := orthEvenFrobPerm S r1 * (orthEvenScL (Units.mk0 (C.ρ μ1) h01)).toEquiv
    let g0₂V := orthEvenFrobPerm S r2 * (orthEvenScL (Units.mk0 (C.ρ μ2) h02)).toEquiv
    have hG : g0₁V⁻¹ * g0₂V ∈ GOV K V Q := by
      rw [show g0₁V⁻¹ * g0₂V = d1 * ((g0₁V * d1)⁻¹ * (g0₂V * d2)) * d2⁻¹ by dsimp only [g0₁V, g0₂V, d1, d2]; group]
      exact (GOV K V Q).mul_mem ((GOV K V Q).mul_mem hd1G (OmegaV_le_GOV Q hOm)) ((GOV K V Q).inv_mem hd2G)
    obtain ⟨hL, hL_eq, hL_Q⟩ := hG
    have hhV : ∀ x, g0₂V x = g0₁V (hL x) := fun x => by
      have := congrArg g0₁V (congrArg (fun p : Perm V => p x) hL_eq)
      simp only [Perm.mul_apply, Equiv.apply_symm_apply, Equiv.Perm.inv_def] at this
      exact this
    have hB2' : ∀ u v, QuadraticMap.polarBilin Q (g0₂V u) (g0₂V v) =
        ((Units.mk0 (C.ρ μ1) h01 ^ (2 * M.p ^ r1) : Kˣ) : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ r1) := fun u v => by
      dsimp only [Units.val_pow_eq_pow_val, Units.val_mk0]; rw [pow_mul]
      rw [hhV u, hhV v, (orthEven_rc_prop S r1 μ1 h01).2.2.2, show QuadraticMap.polarBilin Q (hL u) (hL v) = QuadraticMap.polarBilin Q u v from by
        have hB_def : ∀ x y, QuadraticMap.polarBilin Q x y = Q (x + y) - Q x - Q y := fun x y => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
        rw [hB_def, hB_def u v, ← map_add, hL_Q, hL_Q, hL_Q]]
    obtain ⟨rfl, hc_eq⟩ := orthEven_cos_match2 S g0₂V r2 r1 (Units.mk0 (C.ρ μ2) h02 ^ (2 * M.p ^ r2)) (Units.mk0 (C.ρ μ1) h01 ^ (2 * M.p ^ r1)) hr2 hr1
      (fun u v => by dsimp only [Units.val_pow_eq_pow_val, Units.val_mk0]; rw [pow_mul]; exact (orthEven_rc_prop S r2 μ2 h02).2.2.2 u v) hB2'
    have hμ_eq : μ1 = μ2 := hsq_inj2 μ1 μ2 ((sigmaP (p := M.p) (fDeg := M.fDeg) ^ r2).injective (by
      have := congrArg Units.val hc_eq; simpa [Units.val_pow_eq_pow_val, pow_mul, sigmaP_pow_apply] using this.symm))
    subst hμ_eq
    have hg_eq : g1 = g2 := by
      have hd_om : d1⁻¹ * d2 ∈ OmegaV K V Q := by rw [show d1⁻¹ * d2 = (g0₁V * d1)⁻¹ * (g0₁V * d2) by dsimp only [g0₁V, d1, d2]; group]; exact hOm
      cases g1 <;> cases g2
      · rfl
      · exact absurd (by simpa [d1, d2] using hd_om) ht0Om
      · exact absurd (by simpa [d1, d2] using (OmegaV K V Q).inv_mem hd_om) ht0Om
      · rfl
    exact ⟨rfl, rfl, hg_eq⟩
  have hcos_some : orthEvenCosets? M ps = some (rcFn, C.ι.symm.permCongr t0, rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr t0]) := by
    rw [orthEvenCosets?_eq]; dsimp only
    have hsc' : ((List.finRange M.q).filter fun c => c != M.ops.zero).mapM
        (fun μ => affPerm? M (vScale M.ops μ) (vScale M.ops (ffInv M.ops μ))) = some scalP0 := hscalP0
    rw [S.hshifts, Option.bind_some, orthEvenFrobPerm_affPerm S, Option.bind_some, hsc', Option.bind_some, hxw0, Option.bind_some]
    rw [show affPerm? M _ _ = some (C.ι.symm.permCongr t0) from htw0_some]; rfl
  refine ⟨⟨_, _, _, hcos_some⟩, fun rc tw0 cosetsA0 hcos => ?_⟩
  rcases Prod.mk.inj (Option.some.inj (hcos.symm.trans hcos_some)) with ⟨rfl, heq2⟩
  rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
  have hrc_inj : ∀ r1 ∈ List.range M.fDeg, ∀ r2 ∈ List.range M.fDeg, ∀ s1 ∈ scalP0, ∀ s2 ∈ scalP0,
      (C.ι.symm.permCongr (orthEvenFrobPerm S 1) ^ r1) * s1 = (C.ι.symm.permCongr (orthEvenFrobPerm S 1) ^ r2) * s2 → r1 = r2 ∧ s1 = s2 := fun r1 hr1 r2 hr2 s1 hs1 s2 hs2 heq => by
    obtain ⟨μ1, _, _, h01, rfl⟩ := hscalP0_m.1 s1 hs1; obtain ⟨μ2, _, _, h02, rfl⟩ := hscalP0_m.1 s2 hs2
    have hV : orthEvenFrobPerm S r1 * (orthEvenScL (Units.mk0 (C.ρ μ1) h01)).toEquiv = orthEvenFrobPerm S r2 * (orthEvenScL (Units.mk0 (C.ρ μ2) h02)).toEquiv := by
      have h := congrArg C.ι.permCongr heq
      simpa [← permCongr_pow_perm, orthEvenFrobPerm_pow S, ← Equiv.permCongr_mul, permCongr_cancel] using h
    obtain ⟨rfl, rfl, _⟩ := hcos_uniq r1 r2 μ1 μ2 h01 h02 false false (List.mem_range.1 hr1) (List.mem_range.1 hr2)
      (by simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; rw [hV, inv_mul_cancel]; exact (OmegaV K V Q).one_mem)
    exact ⟨rfl, rfl⟩
  have hscalP_nd : scalP0.Nodup := list_mapM_nodup _ nz scalP0 hnz_nd hscalP0 fun a1 ha1 a2 ha2 b hb1 hb2 => by
    have h01 : C.ρ a1 ≠ 0 := fun h => bne_iff_ne.1 (List.mem_filter.1 ha1).2 (C.ρ.injective (h.trans C.h0.symm))
    have h02 : C.ρ a2 ≠ 0 := fun h => bne_iff_ne.1 (List.mem_filter.1 ha2).2 (C.ρ.injective (h.trans C.h0.symm))
    have heq := (hb1.symm.trans (affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (orthEvenScL (Units.mk0 (C.ρ a1) h01)).toEquiv
      (T := vScale M.ops a1) (Tinv := vScale M.ops (ffInv M.ops a1))
      (fun v => (vecOf_vScale C.ρ C.hmul a1 v).symm)
      (fun v => by show (orthEvenScL (Units.mk0 (C.ρ a1) h01)).toEquiv⁻¹ (vecOf C.ρ v) = vecOf C.ρ (vScale M.ops (ffInv M.ops a1) v); rw [vecOf_vScale C.ρ C.hmul, ffInv_eq C.ρ C.h1 C.hmul h01]; rfl))).symm.trans
      (hb2.symm.trans (affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (orthEvenScL (Units.mk0 (C.ρ a2) h02)).toEquiv
      (T := vScale M.ops a2) (Tinv := vScale M.ops (ffInv M.ops a2))
      (fun v => (vecOf_vScale C.ρ C.hmul a2 v).symm)
      (fun v => by show (orthEvenScL (Units.mk0 (C.ρ a2) h02)).toEquiv⁻¹ (vecOf C.ρ v) = vecOf C.ρ (vScale M.ops (ffInv M.ops a2) v); rw [vecOf_vScale C.ρ C.hmul, ffInv_eq C.ρ C.h1 C.hmul h02]; rfl)))
    have heq' := Option.some.inj heq
    have hv := congrArg (fun p : Perm (Fin f.natDegree) => C.ι.permCongr p (vecOf C.ρ (ps[0]'S.hm_pos).1)) heq'
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, orthEvenScL, LinearEquiv.coe_toEquiv, LinearEquiv.coe_mk, Units.val_mk0] at hv
    have hv' : C.ρ a1 • vecOf C.ρ (ps[0]'S.hm_pos).1 = C.ρ a2 • vecOf C.ρ (ps[0]'S.hm_pos).1 := by
      have h1 : ∀ z, C.ι (C.ι.symm z) = z := C.ι.apply_symm_apply
      simpa [h1] using hv
    exact C.ρ.injective (smul_left_injective K (fun h => one_ne_zero (by rw [← (S.hpair_B ⟨0, S.hm_pos⟩).1, h, map_zero, LinearMap.zero_apply])) hv')
  have hrc_nd : rcFn.Nodup := List.nodup_flatMap.2 ⟨fun r _ => List.Nodup.map (fun _ _ he => mul_left_cancel he) hscalP_nd, List.pairwise_iff_getElem.2 fun i j hi hj hij => by
    dsimp only [Function.onFun]; rw [List.disjoint_iff_ne]; intro x hx y hy hxy; subst hxy; rcases List.mem_map.1 hx with ⟨s1, hs1, rfl⟩; rcases List.mem_map.1 hy with ⟨s2, hs2, he⟩
    exact absurd (hrc_inj _ (List.getElem_mem (by simpa using hi)) _ (List.getElem_mem (by simpa using hj)) s1 hs1 s2 hs2 he.symm).1 (by simp [Nat.ne_of_lt hij])⟩
  have hrc1 : (1 : Perm (Fin f.natDegree)) ∈ rcFn := by
    have h1_nz : M.ops.one ∈ nz := List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 fun h => one_ne_zero (by rw [← C.h1, h, C.h0])⟩
    obtain ⟨s1, hs1P, _, h01, hs1_eq⟩ := hscalP0_m.2 M.ops.one h1_nz
    refine List.mem_flatMap.2 ⟨0, List.mem_range.2 C.hfDeg, List.mem_map.2 ⟨s1, hs1P, ?_⟩⟩
    have hu1 : Units.mk0 (C.ρ M.ops.one) h01 = 1 := Units.ext C.h1
    rw [pow_zero, one_mul, hs1_eq, hu1]; exact Equiv.ext fun x => by simp [orthEvenScL, Equiv.permCongr_apply]
  have hrc_len : rcFn.length ≤ M.fDeg * M.q := by
    rw [List.length_flatMap]; simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    have hnz_le : nz.length ≤ M.q := (List.toFinset_card_of_nodup hnz_nd).symm ▸ (Finset.card_le_univ nz.toFinset).trans (by simp)
    have hsc_len : scalP0.length ≤ M.q := (list_mapM_length _ _ _ hscalP0).symm ▸ hnz_le
    exact Nat.mul_le_mul_left M.fDeg hsc_len
  have hcos_disj : ∀ (i j : Fin (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr t0]).length) s,
      s ∈ Geometry.tr C.ι.symm (OmegaV K V Q) →
      (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr t0]).get i =
        (rcFn.flatMap fun g0 => [g0, g0 * C.ι.symm.permCongr t0]).get j * s → i = j := fun i j s hs heq =>
    Fin.ext (congrArg Fin.val (flatMap_map_coset_uniq rcFn (fun _ => [false, true]) (fun g0 g => if g then g0 * C.ι.symm.permCongr t0 else g0)
      hrc_nd (fun _ _ => by decide) (fun g0₁ hg1 g1 _ g0₂ hg2 g2 _ t ht he => by
        obtain ⟨r1, μ1, h01, hr1, _, rfl⟩ := hrc_mem g0₁ hg1; obtain ⟨r2, μ2, h02, hr2, _, rfl⟩ := hrc_mem g0₂ hg2
        rcases ht with ⟨tV, htV, rfl⟩; have hV := congrArg C.ι.permCongr he
        have he1 : orthEvenFrobPerm S r1 * (orthEvenScL (Units.mk0 (C.ρ μ1) h01)).toEquiv * (if g1 then t0 else 1) =
            orthEvenFrobPerm S r2 * (orthEvenScL (Units.mk0 (C.ρ μ2) h02)).toEquiv * (if g2 then t0 else 1) * tV := by
          cases g1 <;> cases g2 <;> simpa [Equiv.permCongr_mul, permCongr_cancel] using hV
        have hc_om : ((orthEvenFrobPerm S r1 * (orthEvenScL (Units.mk0 (C.ρ μ1) h01)).toEquiv * (if g1 then t0 else 1))⁻¹ *
            (orthEvenFrobPerm S r2 * (orthEvenScL (Units.mk0 (C.ρ μ2) h02)).toEquiv * (if g2 then t0 else 1))) ∈ OmegaV K V Q := by
          rw [he1, show ∀ a : Perm V, (a * tV)⁻¹ * a = tV⁻¹ from fun a => by group]; exact (OmegaV K V Q).inv_mem htV
        obtain ⟨rfl, rfl, rfl⟩ := hcos_uniq r1 r2 μ1 μ2 h01 h02 g1 g2 hr1 hr2 hc_om; exact ⟨rfl, rfl⟩)
      ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩ s hs (by simpa using heq)))
  have h0v : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig]; exact C.h0
  refine ⟨⟨t0, ht0G, rfl⟩, (fun ⟨gV, hgV, hg⟩ => ht0Om (by
    have := congrArg C.ι.permCongr hg
    change C.ι.permCongr (C.ι.symm.permCongr gV) = C.ι.permCongr (C.ι.symm.permCongr t0) at this
    rw [permCongr_cancel, permCongr_cancel] at this; exact this ▸ hgV)),
    ?_, hrc1, List.mem_flatMap.2 ⟨1, hrc1, List.mem_cons_self⟩, ?_, ?_, hcos_disj, hrc_len, ?_, rfl, ?_⟩
  · intro c hc; rcases List.mem_flatMap.1 hc with ⟨g0, hg0, hcm⟩; obtain ⟨r, μ, h0, _, _, rfl⟩ := hrc_mem g0 hg0
    rcases List.mem_cons.1 hcm with rfl | hcm'
    · exact ⟨_, (orthEven_rc_prop S r μ h0).1, rfl⟩
    · rcases List.mem_singleton.1 hcm' with rfl; rw [← Equiv.permCongr_mul]
      exact ⟨_, (GammaOV K V Q).mul_mem (orthEven_rc_prop S r μ h0).1 (GOV_le_GammaOV Q ht0G), rfl⟩
  · intro g0 hg0; obtain ⟨r, μ, h0, hr, _, rfl⟩ := hrc_mem g0 hg0; obtain ⟨hG, _, _, hB⟩ := orthEven_rc_prop S r μ h0
    refine ⟨⟨_, hG, rfl⟩, ?_, r, Units.mk0 (C.ρ μ) h0 ^ (2 * M.p ^ r), hr, fun u v => by simpa [Units.val_pow_eq_pow_val, pow_mul, permCongr_cancel] using hB u v⟩
    rw [Equiv.permCongr_apply, show C.ι.symm.symm M.origin = 0 from by rw [Equiv.symm_symm, h0v], GammaL_map_zero K V hG.1, ← h0v, C.ι.symm_apply_apply]
  · rintro _ ⟨gV, hgV, rfl⟩; obtain ⟨hgL, θ, c, hc0, hs, hQg⟩ := hgV; obtain ⟨r, hr, rfl⟩ := ringAut_eq_sigmaP_pow C.hfDeg θ
    let c' : K := c ^ (M.p ^ (M.fDeg - r)); have hc'0 : c' ≠ 0 := pow_ne_zero _ hc0
    have hc'_pow : c' ^ (M.p ^ r) = c := by dsimp [c']; rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hr)]; exact sigmaP_pow_fDeg C.hfDeg c
    let rt : K := c' ^ (2 ^ (M.fDeg - 1))
    have hrt2 : rt ^ 2 = c' := by dsimp [rt]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel C.hfDeg, show (2 : ℕ) ^ M.fDeg = M.p ^ M.fDeg from (congrArg (· ^ M.fDeg) S.hp2).symm]; exact sigmaP_pow_fDeg C.hfDeg c'
    have hrt0 : rt ≠ 0 := fun h => hc'0 (by rw [← hrt2, h, zero_pow (by decide)])
    let μ := C.ρ.symm rt
    have hμ_nz : μ ∈ nz := List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 fun h => hrt0 (by simpa [μ, C.h0] using congrArg C.ρ h)⟩
    obtain ⟨sP, hsP, _, h0μ, hsP_eq⟩ := hscalP0_m.2 μ hμ_nz
    have hμ_sq : C.ρ μ ^ 2 = c' := by simpa [μ] using hrt2
    let mV := orthEvenFrobPerm S r * (orthEvenScL (Units.mk0 (C.ρ μ) h0μ)).toEquiv; let hV := mV⁻¹ * gV
    have hhV_G : hV ∈ GOV K V Q := by
      have hgV_add : ∀ x y, gV (x + y) = gV x + gV y := by rcases hgL with ⟨_, ha, _⟩; exact ha
      have hmV_sm : ∀ a x, mV (a • x) = a ^ (M.p ^ r) • mV x := (orthEven_rc_prop S r μ h0μ).2.1
      have hmV_add : ∀ x y, mV (x + y) = mV x + mV y := by obtain ⟨⟨_, ha, _⟩, _⟩ := (orthEven_rc_prop S r μ h0μ).1; exact ha
      let hVL : V ≃ₗ[K] V :=
        { toEquiv := hV, map_add' := fun x y => mV.injective (by simp [hV, Perm.mul_apply, hgV_add, hmV_add]),
          map_smul' := fun a x => mV.injective (by
            change mV (mV.symm (gV (a • x))) = mV (a • mV.symm (gV x))
            rw [mV.apply_symm_apply, hs, hmV_sm, mV.apply_symm_apply, sigmaP_pow_apply]) }
      refine ⟨hVL, rfl, fun v => ?_⟩
      have hmQ := (orthEven_rc_prop S r μ h0μ).2.2.1 (hV v)
      have hmV : mV (hV v) = gV v := by simp [hV, Perm.mul_apply]
      rw [hmV, hQg v, hμ_sq, hc'_pow, ← sigmaP_pow_apply r (Q (hV v))] at hmQ
      exact (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r).injective (mul_left_cancel₀ hc0 hmQ.symm)
    rcases subgroup_index_two_cosets (OmegaV_le_GOV Q) hidx_2 ht0G ht0Om hV hhV_G with hOm | ⟨uV, huV, hu_eq⟩
    · refine ⟨_, List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨sP, hsP, rfl⟩⟩, List.mem_cons.2 (Or.inl rfl)⟩,
        C.ι.symm.permCongr hV, ⟨hV, hOm, rfl⟩, ?_⟩
      rw [hsP_eq, ← permCongr_pow_perm, orthEvenFrobPerm_pow S, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul]
      refine congrArg C.ι.symm.permCongr (Equiv.ext fun v => ?_); change gV v = (mV * hV) v; simp [hV]
    · refine ⟨_, List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨sP, hsP, rfl⟩⟩, List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))⟩,
        C.ι.symm.permCongr uV, ⟨uV, huV, rfl⟩, ?_⟩
      rw [hsP_eq, ← permCongr_pow_perm, orthEvenFrobPerm_pow S, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul]
      refine congrArg C.ι.symm.permCongr (Equiv.ext fun v => ?_)
      rw [show gV = mV * hV by simp [hV], hu_eq, mul_assoc]
      simp only [mul_assoc]
  · rw [List.length_flatMap]; simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]
    calc rcFn.length * (0 + 1 + 1) = rcFn.length * 2 := by ring
      _ ≤ M.fDeg * M.q * 2 := Nat.mul_le_mul_right 2 hrc_len
  · intro g0 hg0 g0' hg0' hne r r' c c' hr hr' hB1 hB2
    obtain ⟨r1, μ1, h01, hr1, _, rfl⟩ := hrc_mem g0 hg0; obtain ⟨r2, μ2, h02, hr2, _, rfl⟩ := hrc_mem g0' hg0'
    obtain ⟨rfl, h1⟩ := orthEven_cos_match2 S (orthEvenFrobPerm S r1 * (orthEvenScL (Units.mk0 (C.ρ μ1) h01)).toEquiv)
      r1 r (Units.mk0 (C.ρ μ1) h01 ^ (2 * M.p ^ r1)) c hr1 hr
      (fun u v => by simpa [Units.val_pow_eq_pow_val, pow_mul] using (orthEven_rc_prop S r1 μ1 h01).2.2.2 u v)
      (fun u v => by simpa [permCongr_cancel] using hB1 u v)
    obtain ⟨rfl, h2⟩ := orthEven_cos_match2 S (orthEvenFrobPerm S r2 * (orthEvenScL (Units.mk0 (C.ρ μ2) h02)).toEquiv)
      r2 r' (Units.mk0 (C.ρ μ2) h02 ^ (2 * M.p ^ r2)) c' hr2 hr'
      (fun u v => by simpa [Units.val_pow_eq_pow_val, pow_mul] using (orthEven_rc_prop S r2 μ2 h02).2.2.2 u v)
      (fun u v => by simpa [permCongr_cancel] using hB2 u v)
    by_cases hrr : r1 = r2
    · right; subst hrr; intro hcc; apply hne
      have hμ := hsq_inj2 μ1 μ2 ((sigmaP (p := M.p) (fDeg := M.fDeg) ^ r1).injective (by
        have := (congrArg Units.val h1).trans (hcc.trans (congrArg Units.val h2).symm)
        simpa [Units.val_pow_eq_pow_val, pow_mul, sigmaP_pow_apply] using this))
      subst hμ; rfl
    · exact Or.inl hrr

end Part1B_Cosets

section FormFamAndPairs

def formBucket {n : ℕ} (M : F3ClB1Model n) (o : Fin n) (c : Fin M.q) :
    List (Fin 2 → Fin n) :=
  let isSing (v : Fin M.a0 → Fin M.q) := match M.kind with
    | .unitary => evalHermMat M.ops M.frob M.a0 M.hMat v == M.ops.zero
    | .orth => evalQuadMat M.ops M.a0 M.qMat v == M.ops.zero
  let pairVal (u v : Fin M.a0 → Fin M.q) := match M.kind with
    | .unitary => ffHermBilin M.ops M.frob M.hMat u v | .orth => ffPolarBilin M.ops M.qMat u v
  let vo := M.coord o
  let sO := (List.finRange n).filter fun x => isSing (vSub M.ops (M.coord x) vo)
  sO.flatMap fun x => sO.filterMap fun y =>
    if pairVal (vSub M.ops (M.coord x) vo) (vSub M.ops (M.coord y) vo) == c then some ![x, y] else none

lemma formFamAndPairs_eq {n : ℕ} (M : F3ClB1Model n) :
    let nzs := (List.finRange M.q).filter fun c => c != M.ops.zero
    let fam0 := nzs.map (formBucket M M.origin)
    let fam := (List.finRange n).flatMap fun o => nzs.map (formBucket M o)
    formFamAndPairs M =
      (fam, fam0.flatMap fun A => fam0.filterMap fun B => if A != B then some (A, B) else none) :=
  rfl

lemma formBucket_nodup {n : ℕ} (M : F3ClB1Model n) (o : Fin n) (c : Fin M.q) :
    (formBucket M o c).Nodup := by
  dsimp only [formBucket]
  set vo := M.coord o
  set isSing : (Fin M.a0 → Fin M.q) → Bool := fun v => match M.kind with
    | .unitary => evalHermMat M.ops M.frob M.a0 M.hMat v == M.ops.zero
    | .orth => evalQuadMat M.ops M.a0 M.qMat v == M.ops.zero
  set pairVal : (Fin M.a0 → Fin M.q) → (Fin M.a0 → Fin M.q) → Fin M.q := fun u v => match M.kind with
    | .unitary => ffHermBilin M.ops M.frob M.hMat u v | .orth => ffPolarBilin M.ops M.qMat u v
  set sO := (List.finRange n).filter fun x => isSing (vSub M.ops (M.coord x) vo)
  have hsO_nd : sO.Nodup := (List.nodup_finRange n).filter _
  let row (x : Fin n) := sO.filterMap fun y =>
    if pairVal (vSub M.ops (M.coord x) vo) (vSub M.ops (M.coord y) vo) == c then some ![x, y] else none
  have hrow_nd : ∀ x, (row x).Nodup := fun x => by
    refine List.Nodup.filterMap (fun y₁ y₂ u h1 h2 => ?_) hsO_nd
    split_ifs at h1 <;> split_ifs at h2 <;> try contradiction
    have h12 : some ![x, y₁] = some ![x, y₂] := h1.trans h2.symm
    exact congrArg (fun v : Fin 2 → Fin n => v 1) (Option.some.inj h12)
  have hrow_mem : ∀ x u, u ∈ row x → u 0 = x := fun x u hu => by
    obtain ⟨y, _, hy⟩ := List.mem_filterMap.1 hu
    split_ifs at hy; cases hy; rfl
  refine (List.nodup_flatMap.2 ⟨fun x _ => hrow_nd x, ?_⟩)
  exact hsO_nd.pairwise_of_forall_ne fun x _ x' _ hne u hu1 hu2 =>
    hne ((hrow_mem x u hu1).symm.trans (hrow_mem x' u hu2))

lemma formBucket_length_le {n : ℕ} (M : F3ClB1Model n) (o : Fin n) (c : Fin M.q) :
    (formBucket M o c).length ≤ n ^ 2 := by
  dsimp only [formBucket]
  set sO := (List.finRange n).filter _
  have hsO_le : sO.length ≤ n := by
    simpa [List.length_finRange] using List.length_filter_le _ (List.finRange n)
  rw [List.length_flatMap]
  calc (sO.map fun x => (sO.filterMap _).length).sum
      ≤ (sO.map fun _ => n).sum := List.sum_le_sum fun x _ => (List.length_filterMap_le _ _).trans hsO_le
    _ = sO.length * n := by simp [List.map_const', List.sum_replicate, smul_eq_mul]
    _ ≤ n * n := Nat.mul_le_mul_right n hsO_le
    _ = n ^ 2 := by rw [sq]

lemma mem_formBucket_unitary {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : UnitaryCtx ℓ M) (hk : M.kind = .unitary)
    (o : Fin f.natDegree) (c : Fin M.q) (u : Fin 2 → Fin f.natDegree) :
    u ∈ formBucket M o c ↔
      let B := hermFormOfMat C.σ C.ρ M.hMat
      let u0 := C.ι (u 0) - C.ι o
      let u1 := C.ι (u 1) - C.ι o
      B u0 u0 = 0 ∧ B u1 u1 = 0 ∧ B u0 u1 = C.ρ c := by
  let B := hermFormOfMat C.σ C.ρ M.hMat
  have hv : ∀ z : Fin f.natDegree, (fun i => C.ρ (vSub M.ops (M.coord z) (M.coord o) i)) = C.ι z - C.ι o := fun z => by
    have h := vecOf_vSub C.ρ C.h0 C.hadd (M.coord z) (M.coord o)
    ext j; have hj := congrFun h j; simpa [vecOf, C.hι] using hj
  have hsing : ∀ x : Fin f.natDegree,
      (evalHermMat M.ops M.frob M.a0 M.hMat (vSub M.ops (M.coord x) (M.coord o)) == M.ops.zero) = true ↔
        B (C.ι x - C.ι o) (C.ι x - C.ι o) = 0 := fun x => by
    rw [beq_iff_eq]; constructor
    · intro h
      have h1 := congrArg C.ρ h
      rw [evalHermMat_eq_B C.h0 C.hadd C.hmul C.hσ M.hMat, hv x, C.h0] at h1
      exact h1
    · intro h; apply C.ρ.injective
      rw [evalHermMat_eq_B C.h0 C.hadd C.hmul C.hσ M.hMat, hv x, C.h0]
      exact h
  have hpair : ∀ x y : Fin f.natDegree,
      (ffHermBilin M.ops M.frob M.hMat (vSub M.ops (M.coord x) (M.coord o))
        (vSub M.ops (M.coord y) (M.coord o)) == c) = true ↔
        B (C.ι x - C.ι o) (C.ι y - C.ι o) = C.ρ c := fun x y => by
    rw [beq_iff_eq]; constructor
    · intro h
      have h1 := congrArg C.ρ h
      rw [ffHermBilin_eq C.h0 C.hadd C.hmul C.hσ M.hMat, hv x, hv y] at h1
      exact h1
    · intro h; apply C.ρ.injective
      rw [ffHermBilin_eq C.h0 C.hadd C.hmul C.hσ M.hMat, hv x, hv y]
      exact h
  dsimp only [formBucket]
  simp only [hk, List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    split_ifs at hxy with hc
    cases hxy
    exact ⟨(hsing x).1 hx, (hsing y).1 hy, (hpair x y).1 hc⟩
  · rintro ⟨hx, hy, hxy⟩
    refine ⟨u 0, (hsing (u 0)).2 hx, u 1, (hsing (u 1)).2 hy, ?_⟩
    rw [ite_eq_left ((hpair (u 0) (u 1)).2 hxy)]
    congr 1; funext j; fin_cases j <;> rfl

lemma mem_formBucket_orth {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : OrthCtx ℓ M) (hk : M.kind = .orth)
    (o : Fin f.natDegree) (c : Fin M.q) (u : Fin 2 → Fin f.natDegree) :
    u ∈ formBucket M o c ↔
      let Q := quadFormOfMat C.ρ M.qMat
      let B := QuadraticMap.polarBilin Q
      let u0 := C.ι (u 0) - C.ι o
      let u1 := C.ι (u 1) - C.ι o
      Q u0 = 0 ∧ Q u1 = 0 ∧ B u0 u1 = C.ρ c := by
  let Q := quadFormOfMat C.ρ M.qMat
  let B := QuadraticMap.polarBilin Q
  have hv : ∀ z : Fin f.natDegree, (fun i => C.ρ (vSub M.ops (M.coord z) (M.coord o) i)) = C.ι z - C.ι o := fun z => by
    have h := vecOf_vSub C.ρ C.h0 C.hadd (M.coord z) (M.coord o)
    ext j; have hj := congrFun h j; simpa [vecOf, C.hι] using hj
  have hsing : ∀ x : Fin f.natDegree,
      (evalQuadMat M.ops M.a0 M.qMat (vSub M.ops (M.coord x) (M.coord o)) == M.ops.zero) = true ↔
        Q (C.ι x - C.ι o) = 0 := fun x => by
    rw [beq_iff_eq]; constructor
    · intro h
      have h1 := congrArg C.ρ h
      rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat, hv x, C.h0] at h1
      exact h1
    · intro h; apply C.ρ.injective
      rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat, hv x, C.h0]
      exact h
  have hpair : ∀ x y : Fin f.natDegree,
      (ffPolarBilin M.ops M.qMat (vSub M.ops (M.coord x) (M.coord o))
        (vSub M.ops (M.coord y) (M.coord o)) == c) = true ↔
        B (C.ι x - C.ι o) (C.ι y - C.ι o) = C.ρ c := fun x y => by
    rw [beq_iff_eq]; constructor
    · intro h
      have h1 := congrArg C.ρ h
      rw [ffPolarBilin_eq C.h0 C.hadd C.hmul M.qMat, hv x, hv y] at h1
      exact h1
    · intro h; apply C.ρ.injective
      rw [ffPolarBilin_eq C.h0 C.hadd C.hmul M.qMat, hv x, hv y]
      exact h
  dsimp only [formBucket]
  simp only [hk, List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    split_ifs at hxy with hc
    cases hxy
    exact ⟨(hsing x).1 hx, (hsing y).1 hy, (hpair x y).1 hc⟩
  · rintro ⟨hx, hy, hxy⟩
    refine ⟨u 0, (hsing (u 0)).2 hx, u 1, (hsing (u 1)).2 hy, ?_⟩
    rw [ite_eq_left ((hpair (u 0) (u 1)).2 hxy)]
    congr 1; funext j; fin_cases j <;> rfl

lemma formBucket_length_eq_unitary {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : UnitaryCtx ℓ M) (hk : M.kind = .unitary)
    (o : Fin f.natDegree) (c : Fin M.q) :
    (formBucket M o c).length = (formBucket M M.origin c).length := by
  let τ : Fin f.natDegree ≃ Fin f.natDegree :=
    C.ι.trans ((Equiv.addRight (C.ι o)).trans C.ι.symm)
  have horig : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  have hmap : ∀ u : Fin 2 → Fin f.natDegree,
      u ∈ formBucket M M.origin c ↔ (fun j => τ (u j)) ∈ formBucket M o c := fun u => by
    rw [mem_formBucket_unitary C hk M.origin c u, mem_formBucket_unitary C hk o c]
    simp only [horig, sub_zero, τ, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.coe_addRight, add_sub_cancel_right]
  have h1 : (formBucket M M.origin c).length ≤ (formBucket M o c).length := by
    rw [← List.toFinset_card_of_nodup (formBucket_nodup M M.origin c),
      ← List.toFinset_card_of_nodup (formBucket_nodup M o c)]
    exact Finset.card_le_card_of_injOn (fun u j => τ (u j))
      (fun u hu => List.mem_toFinset.2 ((hmap u).1 (List.mem_toFinset.1 hu)))
      (fun u _ v _ huv => funext fun j => τ.injective (congrFun huv j))
  have h2 : (formBucket M o c).length ≤ (formBucket M M.origin c).length := by
    rw [← List.toFinset_card_of_nodup (formBucket_nodup M M.origin c),
      ← List.toFinset_card_of_nodup (formBucket_nodup M o c)]
    exact Finset.card_le_card_of_injOn (fun u j => τ.symm (u j))
      (fun u hu => List.mem_toFinset.2 ((hmap (fun j => τ.symm (u j))).2 (by
        simpa using List.mem_toFinset.1 hu)))
      (fun u _ v _ huv => funext fun j => τ.symm.injective (congrFun huv j))
  exact le_antisymm h2 h1

lemma formBucket_length_eq_orth {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : OrthCtx ℓ M) (hk : M.kind = .orth)
    (o : Fin f.natDegree) (c : Fin M.q) :
    (formBucket M o c).length = (formBucket M M.origin c).length := by
  let τ : Fin f.natDegree ≃ Fin f.natDegree :=
    C.ι.trans ((Equiv.addRight (C.ι o)).trans C.ι.symm)
  have horig : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  have hmap : ∀ u : Fin 2 → Fin f.natDegree,
      u ∈ formBucket M M.origin c ↔ (fun j => τ (u j)) ∈ formBucket M o c := fun u => by
    rw [mem_formBucket_orth C hk M.origin c u, mem_formBucket_orth C hk o c]
    simp only [horig, sub_zero, τ, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.coe_addRight, add_sub_cancel_right]
  have h1 : (formBucket M M.origin c).length ≤ (formBucket M o c).length := by
    rw [← List.toFinset_card_of_nodup (formBucket_nodup M M.origin c),
      ← List.toFinset_card_of_nodup (formBucket_nodup M o c)]
    exact Finset.card_le_card_of_injOn (fun u j => τ (u j))
      (fun u hu => List.mem_toFinset.2 ((hmap u).1 (List.mem_toFinset.1 hu)))
      (fun u _ v _ huv => funext fun j => τ.injective (congrFun huv j))
  have h2 : (formBucket M o c).length ≤ (formBucket M M.origin c).length := by
    rw [← List.toFinset_card_of_nodup (formBucket_nodup M M.origin c),
      ← List.toFinset_card_of_nodup (formBucket_nodup M o c)]
    exact Finset.card_le_card_of_injOn (fun u j => τ.symm (u j))
      (fun u hu => List.mem_toFinset.2 ((hmap (fun j => τ.symm (u j))).2 (by
        simpa using List.mem_toFinset.1 hu)))
      (fun u _ v _ huv => funext fun j => τ.symm.injective (congrFun huv j))
  exact le_antisymm h2 h1

lemma formBucket_nonempty_unitary {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : UnitaryCtx ℓ M) (hk : M.kind = .unitary)
    (c : Fin M.q) (_hc0 : C.ρ c ≠ 0) :
    ∃ u, u ∈ formBucket M M.origin c := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let B := hermFormOfMat C.σ C.ρ M.hMat
  obtain ⟨es, hes⟩ := (unitaryOrthoBasis?_spec C).1
  obtain ⟨he_len, horth⟩ := (unitaryOrthoBasis?_spec C).2 es hes
  have hn_ex := (unitary_norm_and_ker C.hf0 C.hf2 C.hq C.hq0 C.ρ C.h0 C.h1 C.hadd C.hmul
    C.hσ C.hσ2 C.hσne).1 (C.ρ.symm (-1)) (by simp [Equiv.apply_symm_apply])
    (by rw [Equiv.apply_symm_apply, map_neg, map_one])
  obtain ⟨α, _, hα⟩ := hn_ex
  rw [Equiv.apply_symm_apply] at hα
  let e1 := vecOf C.ρ (es[0]'(by rw [he_len]; have := C.ha14; omega))
  let e2 := vecOf C.ρ (es[1]'(by rw [he_len]; have := C.ha14; omega))
  let e3 := vecOf C.ρ (es[2]'(by rw [he_len]; have := C.ha14; omega))
  have hB : ∀ i j (hi : i < 3) (hj : j < 3),
      B (vecOf C.ρ (es[i]'(by rw [he_len]; have := C.ha14; omega)))
        (vecOf C.ρ (es[j]'(by rw [he_len]; have := C.ha14; omega))) = if i = j then 1 else 0 := by
    intro i j hi hj
    have h := horth ⟨i, by rw [he_len]; have := C.ha14; omega⟩ ⟨j, by rw [he_len]; have := C.ha14; omega⟩
    simpa [Fin.ext_iff] using h
  let u := e1 + C.ρ α • e2
  let v := C.ρ c • (e1 + C.ρ α • e3)
  have hu0 : B u u = 0 := by
    dsimp only [u, B]
    rw [herm_add_left C.hHerm, C.hHerm.1, C.hHerm.1, herm_smul_left C.hHerm, herm_smul_left C.hHerm,
      C.hHerm.2.1, C.hHerm.2.1]
    have h00 : hermFormOfMat C.σ C.ρ M.hMat e1 e1 = 1 := by simpa [e1, B] using hB 0 0 (by omega) (by omega)
    have h01 : hermFormOfMat C.σ C.ρ M.hMat e1 e2 = 0 := by simpa [e1, e2, B] using hB 0 1 (by omega) (by omega)
    have h10 : hermFormOfMat C.σ C.ρ M.hMat e2 e1 = 0 := by simpa [e1, e2, B] using hB 1 0 (by omega) (by omega)
    have h11 : hermFormOfMat C.σ C.ρ M.hMat e2 e2 = 1 := by simpa [e2, B] using hB 1 1 (by omega) (by omega)
    rw [h00, h01, h10, h11]; linear_combination hα
  have hv0 : B v v = 0 := by
    dsimp only [v, B]
    rw [herm_smul_left C.hHerm, C.hHerm.2.1, herm_add_left C.hHerm, C.hHerm.1, C.hHerm.1,
      herm_smul_left C.hHerm, herm_smul_left C.hHerm, C.hHerm.2.1, C.hHerm.2.1]
    have h00 : hermFormOfMat C.σ C.ρ M.hMat e1 e1 = 1 := by simpa [e1, B] using hB 0 0 (by omega) (by omega)
    have h02 : hermFormOfMat C.σ C.ρ M.hMat e1 e3 = 0 := by simpa [e1, e3, B] using hB 0 2 (by omega) (by omega)
    have h20 : hermFormOfMat C.σ C.ρ M.hMat e3 e1 = 0 := by simpa [e1, e3, B] using hB 2 0 (by omega) (by omega)
    have h22 : hermFormOfMat C.σ C.ρ M.hMat e3 e3 = 1 := by simpa [e3, B] using hB 2 2 (by omega) (by omega)
    rw [h00, h02, h20, h22]
    linear_combination C.σ (C.ρ c) * C.ρ c * hα
  have huv : B u v = C.ρ c := by
    dsimp only [u, v, B]
    rw [C.hHerm.2.1, herm_add_left C.hHerm, C.hHerm.1, C.hHerm.1, herm_smul_left C.hHerm,
      herm_smul_left C.hHerm, C.hHerm.2.1, C.hHerm.2.1]
    have h00 : hermFormOfMat C.σ C.ρ M.hMat e1 e1 = 1 := by simpa [e1, B] using hB 0 0 (by omega) (by omega)
    have h02 : hermFormOfMat C.σ C.ρ M.hMat e1 e3 = 0 := by simpa [e1, e3, B] using hB 0 2 (by omega) (by omega)
    have h10 : hermFormOfMat C.σ C.ρ M.hMat e2 e1 = 0 := by simpa [e1, e2, B] using hB 1 0 (by omega) (by omega)
    have h12 : hermFormOfMat C.σ C.ρ M.hMat e2 e3 = 0 := by simpa [e2, e3, B] using hB 1 2 (by omega) (by omega)
    rw [h00, h02, h10, h12]; simp
  have horig : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  refine ⟨![C.ι.symm u, C.ι.symm v], (mem_formBucket_unitary C hk M.origin c _).2 ?_⟩
  simpa [horig, sub_zero] using And.intro hu0 (And.intro hv0 huv)

lemma formBucket_nonempty_orthOdd {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : OrthCtx ℓ M) (hk : M.kind = .orth) (hp2 : M.p ≠ 2)
    (c : Fin M.q) :
    ∃ u, u ∈ formBucket M M.origin c := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K
  let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  obtain ⟨δ₀, _, hδ₀0, hδ₀ns⟩ := ffNonSq?_exists C.hfDeg C.hq hp2 C.ρ C.h0 C.hmul
  obtain ⟨⟨es, d⟩, hes⟩ := (orthOddOrthoBasis?_spec C hp2 ⟨hδ₀0, hδ₀ns⟩).1
  obtain ⟨he_len, _, horth, hQ_all⟩ := (orthOddOrthoBasis?_spec C hp2 ⟨hδ₀0, hδ₀ns⟩).2 es d hes
  have htwoNe : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2)
    (Fact.out : M.p.Prime).ne_one).1 ((CharP.cast_eq_zero_iff K M.p 2).1 h)).symm
  have hfourNe : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero htwoNe htwoNe
  obtain ⟨a, b, _, hab⟩ := ffSumSqRep?_exists C.hfDeg C.hq hp2 C.ρ C.hadd C.hmul
    (a := M.ops.one) (b := M.ops.one) (by rw [C.h1]; exact one_ne_zero)
    (by rw [C.h1]; exact one_ne_zero) (C.ρ.symm (-1))
  rw [C.h1, Equiv.apply_symm_apply, one_mul, one_mul] at hab
  let e0 := vecOf C.ρ (es[0]'(by rw [he_len]; have := C.ha15; omega))
  let e1 := vecOf C.ρ (es[1]'(by rw [he_len]; have := C.ha15; omega))
  let e2 := vecOf C.ρ (es[2]'(by rw [he_len]; have := C.ha15; omega))
  have hQ012 : Q e0 = 1 ∧ Q e1 = 1 ∧ Q e2 = 1 :=
    ⟨by simpa [show 0 + 1 ≠ M.a0 by have := C.ha15; omega] using hQ_all ⟨0, by rw [he_len]; have := C.ha15; omega⟩,
     by simpa [show 1 + 1 ≠ M.a0 by have := C.ha15; omega] using hQ_all ⟨1, by rw [he_len]; have := C.ha15; omega⟩,
     by simpa [show 2 + 1 ≠ M.a0 by have := C.ha15; omega] using hQ_all ⟨2, by rw [he_len]; have := C.ha15; omega⟩⟩
  have hB : ∀ i j (hi : i < 3) (hj : j < 3), i ≠ j →
      B (vecOf C.ρ (es[i]'(by rw [he_len]; have := C.ha15; omega)))
        (vecOf C.ρ (es[j]'(by rw [he_len]; have := C.ha15; omega))) = 0 := fun i j hi hj hij => by
    have h := horth ⟨i, by rw [he_len]; have := C.ha15; omega⟩ ⟨j, by rw [he_len]; have := C.ha15; omega⟩
    simpa [B, show (⟨i, by rw [he_len]; have := C.ha15; omega⟩ : Fin es.length) ≠ ⟨j, _⟩ from
      fun he => hij (congrArg Fin.val he)] using h
  let u := e0 + C.ρ a • e1 + C.ρ b • e2
  let v := (C.ρ c / 4) • (e0 - C.ρ a • e1 - C.ρ b • e2)
  have hB01 := hB 0 1 (by omega) (by omega) (by omega)
  have hB02 := hB 0 2 (by omega) (by omega) (by omega)
  have hB12 := hB 1 2 (by omega) (by omega) (by omega)
  have hB10 := hB 1 0 (by omega) (by omega) (by omega)
  have hB20 := hB 2 0 (by omega) (by omega) (by omega)
  have hB21 := hB 2 1 (by omega) (by omega) (by omega)
  dsimp only [e0, e1, e2, B] at hB01 hB02 hB12 hB10 hB20 hB21
  have hu0 : Q u = 0 := by
    dsimp only [u]
    simp only [QuadraticMap.map_add Q, QuadraticMap.map_smul, smul_eq_mul,
      ← QuadraticMap.polarBilin_apply_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    change Q e0 + C.ρ a * C.ρ a * Q e1 + C.ρ a * B e0 e1 + C.ρ b * C.ρ b * Q e2 +
      C.ρ b * (B e0 e2 + C.ρ a * B e1 e2) = 0
    rw [hB01, hB02, hB12, hQ012.1, hQ012.2.1, hQ012.2.2]; linear_combination hab
  have hv0 : Q v = 0 := by
    dsimp only [v]; rw [QuadraticMap.map_smul, smul_eq_mul]
    have hq' : Q (e0 - C.ρ a • e1 - C.ρ b • e2) = 0 := by
      simp only [sub_eq_add_neg, QuadraticMap.map_add Q, ← neg_smul, QuadraticMap.map_smul, smul_eq_mul,
        ← QuadraticMap.polarBilin_apply_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      change Q e0 + (-C.ρ a) * (-C.ρ a) * Q e1 + (-C.ρ a) * B e0 e1 + (-C.ρ b) * (-C.ρ b) * Q e2 +
        (-C.ρ b) * (B e0 e2 + (-C.ρ a) * B e1 e2) = 0
      rw [hB01, hB02, hB12, hQ012.1, hQ012.2.1, hQ012.2.2]; linear_combination hab
    rw [hq', mul_zero]
  have huv : B u v = C.ρ c := by
    dsimp only [u, v]
    simp only [sub_eq_add_neg, ← neg_smul, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [polar_self_eq Q e0, polar_self_eq Q e1, polar_self_eq Q e2, hQ012.1, hQ012.2.1, hQ012.2.2,
      hB01, hB02, hB10, hB12, hB20, hB21]
    have h2' : 2 * 1 + C.ρ a * 0 + C.ρ b * 0 + -C.ρ a * (0 + C.ρ a * (2 * 1) + C.ρ b * 0) +
        -C.ρ b * (0 + C.ρ a * 0 + C.ρ b * (2 * 1)) = 4 := by
      linear_combination -2 * hab
    rw [h2']; exact div_mul_cancel₀ _ hfourNe
  have horig : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  refine ⟨![C.ι.symm u, C.ι.symm v], (mem_formBucket_orth C hk M.origin c _).2 ?_⟩
  have heq0 : C.ι (![C.ι.symm u, C.ι.symm v] 0) = u := by simp
  have heq1 : C.ι (![C.ι.symm u, C.ι.symm v] 1) = v := by simp
  dsimp only; rw [heq0, heq1, horig, sub_zero, sub_zero]
  exact ⟨hu0, hv0, huv⟩

private lemma gf2_binary_surj {K : Type*} [Field K] [Fintype K] (hchar2 : CharP K 2)
    (a b c : K) : ∃ x y : K, x ^ 2 * a + x * y + y ^ 2 * b = c := by
  have hsq_inj : Function.Injective (fun z : K => z ^ 2) := fun z₁ z₂ hz => by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have h0 : (z₁ - z₂) ^ 2 = 0 := by
      have hhz : z₁ ^ 2 = z₂ ^ 2 := hz
      rw [sub_sq, h2, zero_mul, zero_mul, sub_zero, hhz]; exact CharTwo.add_self_eq_zero _
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h0)
  have hsq_surj : Function.Surjective (fun z : K => z ^ 2) :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hsq_inj, rfl⟩).2
  by_cases ha : a = 0
  · subst ha; by_cases hb : b = 0
    · subst hb; exact ⟨1, c, by ring⟩
    · obtain ⟨y, hy⟩ := hsq_surj (c / b)
      dsimp only at hy
      exact ⟨0, y, by rw [zero_pow (by norm_num), zero_mul, zero_mul, zero_add, zero_add, hy, div_mul_cancel₀ _ hb]⟩
  · obtain ⟨x, hx⟩ := hsq_surj (c / a)
    dsimp only at hx
    exact ⟨x, 0, by rw [hx, mul_zero, zero_pow (by norm_num), zero_mul, add_zero, add_zero, div_mul_cancel₀ _ ha]⟩

lemma formBucket_nonempty_orthEven {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : OrthCtx ℓ M) (hk : M.kind = .orth) (hp2 : M.p = 2)
    (c : Fin M.q) :
    ∃ u, u ∈ formBucket M M.origin c := by
  let K := GaloisField M.p M.fDeg; let _ : Fintype K := Fintype.ofFinite K
  have hchar2 : CharP K 2 := by rw [← hp2]; infer_instance
  let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  obtain ⟨_, ⟨ps, hps⟩, hps_spec⟩ := orthEvenBasis?_spec C hp2
  obtain ⟨hps_len, hpair_B, hpair_orth⟩ := hps_spec ps hps
  have hps_ge : 3 ≤ ps.length := by have := C.ha15; omega
  let e1 := vecOf C.ρ ps[0].1; let f1 := vecOf C.ρ ps[0].2
  let e2 := vecOf C.ρ ps[1].1; let f2 := vecOf C.ρ ps[1].2
  let e3 := vecOf C.ρ ps[2].1; let f3 := vecOf C.ρ ps[2].2
  obtain ⟨x2, y2, hxy2⟩ := gf2_binary_surj hchar2 (Q e2) (Q f2) (Q e1)
  obtain ⟨x3, y3, hxy3⟩ := gf2_binary_surj hchar2 (Q e3) (Q f3) (Q f1)
  let u := e1 + (x2 • e2 + y2 • f2)
  let v := C.ρ c • (f1 + (x3 • e3 + y3 • f3))
  have h01 := hpair_orth ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  have h02 := hpair_orth ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
  have h10 := hpair_orth ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
  have h12 := hpair_orth ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
  have h20 := hpair_orth ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
  have h21 := hpair_orth ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  dsimp only [e1, f1, e2, f2, e3, f3, Q, B] at h01 h02 h10 h12 h20 h21
  have hB12 : B e1 (x2 • e2 + y2 • f2) = 0 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h01.1, h01.2.1, mul_zero, mul_zero, add_zero]
  have hB13 : B f1 (x3 • e3 + y3 • f3) = 0 := by
    have hfe : B f1 e3 = 0 := (QuadraticMap.polarBilin_apply_apply Q _ _).trans
      ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans h20.2.1))
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfe, h02.2.2, mul_zero, mul_zero, add_zero]
  have hu0 : Q u = 0 := by
    dsimp only [u]; rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply,
      show QuadraticMap.polarBilin Q e1 _ = B e1 _ from rfl, hB12, add_zero, QuadraticMap.map_add Q,
      ← QuadraticMap.polarBilin_apply_apply, QuadraticMap.map_smul, QuadraticMap.map_smul,
      LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show QuadraticMap.polarBilin Q e2 f2 = B e2 f2 from rfl, (hpair_B ⟨1, by omega⟩).1, mul_one]
    have hsum : Q e1 + (x2 * x2 * Q e2 + y2 * y2 * Q f2 + x2 * y2) = Q e1 + Q e1 := by
      rw [show x2 * x2 * Q e2 + y2 * y2 * Q f2 + x2 * y2 = x2 ^ 2 * Q e2 + x2 * y2 + y2 ^ 2 * Q f2 by ring, hxy2]
    rw [hsum]; exact CharTwo.add_self_eq_zero _
  have hv0 : Q v = 0 := by
    dsimp only [v]; rw [QuadraticMap.map_smul, smul_eq_mul, QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply,
      show QuadraticMap.polarBilin Q f1 _ = B f1 _ from rfl, hB13, add_zero, QuadraticMap.map_add Q,
      ← QuadraticMap.polarBilin_apply_apply, QuadraticMap.map_smul, QuadraticMap.map_smul,
      LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show QuadraticMap.polarBilin Q e3 f3 = B e3 f3 from rfl, (hpair_B ⟨2, by omega⟩).1, mul_one]
    have hsum : Q f1 + (x3 * x3 * Q e3 + y3 * y3 * Q f3 + x3 * y3) = Q f1 + Q f1 := by
      rw [show x3 * x3 * Q e3 + y3 * y3 * Q f3 + x3 * y3 = x3 ^ 2 * Q e3 + x3 * y3 + y3 ^ 2 * Q f3 by ring, hxy3]
    rw [hsum, CharTwo.add_self_eq_zero _, mul_zero]
  have hB_orth : B e1 (x3 • e3 + y3 • f3) = 0 ∧ B (x2 • e2 + y2 • f2) f1 = 0 ∧
      B (x2 • e2 + y2 • f2) (x3 • e3 + y3 • f3) = 0 := by
    have hf21 : B f2 f1 = 0 := (QuadraticMap.polarBilin_apply_apply Q _ _).trans
      ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans h01.2.2))
    have he2f1 : B e2 f1 = 0 := h10.2.1
    have hf2e3 : B f2 e3 = 0 := (QuadraticMap.polarBilin_apply_apply Q _ _).trans
      ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans h21.2.1))
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h02.1, h02.2.1, mul_zero, mul_zero, add_zero]
    · simp only [LinearMap.map_add₂, LinearMap.map_smul₂, smul_eq_mul, he2f1, hf21, mul_zero, add_zero]
    · have h12' : B e2 e3 = 0 ∧ B e2 f3 = 0 ∧ B f2 f3 = 0 := h12
      rw [LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂, map_add, map_add,
        map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        h12'.1, h12'.2.1, hf2e3, h12'.2.2]
      ring
  have huv : B u v = C.ρ c := by
    dsimp only [u, v]
    have h00B := (hpair_B ⟨0, by omega⟩).1; dsimp only at h00B
    rw [map_smul, smul_eq_mul, LinearMap.map_add₂, map_add, hB_orth.1, add_zero, map_add,
      h00B, hB_orth.2.1, hB_orth.2.2]
    ring
  have horig : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  refine ⟨![C.ι.symm u, C.ι.symm v], (mem_formBucket_orth C hk M.origin c _).2 ?_⟩
  have heq0 : C.ι (![C.ι.symm u, C.ι.symm v] 0) = u := by simp
  have heq1 : C.ι (![C.ι.symm u, C.ι.symm v] 1) = v := by simp
  dsimp only; rw [heq0, heq1, horig, sub_zero, sub_zero]
  exact ⟨hu0, hv0, huv⟩

lemma comboMultilinearSLP_eval_inv {n d : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    {S : List (Fin d → Fin n)} (hnd : S.Nodup) (s : Perm (Fin n)) (hstab : TupleSetStable S s)
    (x : Fin n → ℂ) :
    (comboMultilinearSLP n d ws S).eval (x ∘ ⇑s) = (comboMultilinearSLP n d ws S).eval x := by
  rw [eval_comboMultilinearSLP_nodup ws hnd, eval_comboMultilinearSLP_nodup ws hnd]
  congr 1; refine List.map_congr_left fun p _ => congrArg ((p.1 : ℂ) * ·) ?_
  refine Finset.sum_bij (fun u _ j => s (u j))
    (fun u hu => List.mem_toFinset.2 ((hstab u).1 (List.mem_toFinset.1 hu)))
    (fun u _ v _ huv => funext fun j => s.injective (congrFun huv j))
    (fun u' hu' => ⟨fun j => s.symm (u' j),
      List.mem_toFinset.2 ((hstab _).2 (by simpa using List.mem_toFinset.1 hu')),
      funext fun j => by simp⟩)
    (fun _ _ => rfl)

lemma ctx_of_valid_unitary {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .unitary) :
    ∃ hFact : Fact M.p.Prime, ∃ C : @UnitaryCtx f ℓ M hFact,
      VTrans (GaloisField M.p M.fDeg) M.a0 ≤ Geometry.tr C.ι (GalLab f ℓ) := by
  rcases hV with ⟨_, hfDeg, hq, hn, _, hFact, ρ, h0, h1, hadd, hmul, ι, hι, hUn, hOrig, hGV, hVT, _, hBr⟩
  rw [hk] at hBr
  rcases hBr with ⟨ha14, f0, hf0, hf2, hq0, σ, hσ2, hσne, hσ, hHerm, hSU, _, hGam⟩
  exact ⟨hFact, ⟨hfDeg, hq, hn, ha14, f0, hf0, hf2, hq0, ρ, h0, h1, hadd, hmul, ι, hι, hUn, hOrig, hGV,
    σ, hσ2, hσne, hσ, hHerm, hSU, hGam⟩, hVT⟩

lemma ctx_of_valid_orth {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .orth) :
    ∃ hFact : Fact M.p.Prime, ∃ C : @OrthCtx f ℓ M hFact,
      VTrans (GaloisField M.p M.fDeg) M.a0 ≤ Geometry.tr C.ι (GalLab f ℓ) := by
  rcases hV with ⟨_, hfDeg, hq, hn, _, hFact, ρ, h0, h1, hadd, hmul, ι, hι, hUn, hOrig, hGV, hVT, _, hBr⟩
  rw [hk] at hBr
  rcases hBr with ⟨ha15, hQnd, hOm, _, hGam⟩
  exact ⟨hFact, ⟨hfDeg, hq, hn, ha15, ρ, h0, h1, hadd, hmul, ι, hι, hUn, hOrig, hGV, hQnd, hOm, hGam⟩, hVT⟩

lemma unitary_gal_decomp {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : UnitaryCtx ℓ M)
    (hVT : VTrans (GaloisField M.p M.fDeg) M.a0 ≤ Geometry.tr C.ι (GalLab f ℓ))
    {π : Perm (Fin f.natDegree)} (hπ : π ∈ GalLab f ℓ) :
    ∃ (w : Fin M.a0 → GaloisField M.p M.fDeg) (gV : Perm (Fin M.a0 → GaloisField M.p M.fDeg)),
      gV ∈ GammaUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (hermFormOfMat C.σ C.ρ M.hMat) ∧
      C.ι.permCongr π = Equiv.addRight w * gV := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let B := hermFormOfMat C.σ C.ρ M.hMat
  let w : V := C.ι (π M.origin)
  have horig : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  let gV : Perm V := (Equiv.addRight w)⁻¹ * C.ι.permCongr π
  have hgV_mem : gV ∈ Geometry.tr C.ι (GalLab f ℓ) ⊓ stabilizer (Perm V) (0 : V) := by
    refine ⟨(Geometry.tr C.ι (GalLab f ℓ)).mul_mem ((Geometry.tr C.ι (GalLab f ℓ)).inv_mem (hVT ⟨w, rfl⟩))
      ⟨π, hπ, rfl⟩, ?_⟩
    change gV 0 = 0
    simp only [gV, Perm.mul_apply, Equiv.permCongr_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    have h0' : C.ι.symm 0 = M.origin := C.ι.symm_apply_eq.2 horig.symm
    rw [h0']; exact (zero_add w).symm
  exact ⟨w, gV, C.hGam hgV_mem, Equiv.ext fun v => by simp [gV, Equiv.addRight]⟩

lemma orth_gal_decomp {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : OrthCtx ℓ M)
    (hVT : VTrans (GaloisField M.p M.fDeg) M.a0 ≤ Geometry.tr C.ι (GalLab f ℓ))
    {π : Perm (Fin f.natDegree)} (hπ : π ∈ GalLab f ℓ) :
    ∃ (w : Fin M.a0 → GaloisField M.p M.fDeg) (gV : Perm (Fin M.a0 → GaloisField M.p M.fDeg)),
      gV ∈ GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat) ∧
      C.ι.permCongr π = Equiv.addRight w * gV := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  let w : V := C.ι (π M.origin)
  have horig : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  let gV : Perm V := (Equiv.addRight w)⁻¹ * C.ι.permCongr π
  have hgV_mem : gV ∈ Geometry.tr C.ι (GalLab f ℓ) ⊓ stabilizer (Perm V) (0 : V) := by
    refine ⟨(Geometry.tr C.ι (GalLab f ℓ)).mul_mem ((Geometry.tr C.ι (GalLab f ℓ)).inv_mem (hVT ⟨w, rfl⟩))
      ⟨π, hπ, rfl⟩, ?_⟩
    change gV 0 = 0
    simp only [gV, Perm.mul_apply, Equiv.permCongr_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    have h0' : C.ι.symm 0 = M.origin := C.ι.symm_apply_eq.2 horig.symm
    rw [h0']; exact (zero_add w).symm
  exact ⟨w, gV, C.hGam hgV_mem, Equiv.ext fun v => by simp [gV, Equiv.addRight]⟩

lemma formBucket_unitary_map {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : UnitaryCtx ℓ M) (hk : M.kind = .unitary)
    (w : Fin M.a0 → GaloisField M.p M.fDeg)
    {gV : Perm (Fin M.a0 → GaloisField M.p M.fDeg)}
    (hgV : gV ∈ GammaUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (hermFormOfMat C.σ C.ρ M.hMat))
    {π : Perm (Fin f.natDegree)} (hπ : C.ι.permCongr π = Equiv.addRight w * gV) :
    ∃ (σ' : GaloisField M.p M.fDeg ≃+* GaloisField M.p M.fDeg) (sc : GaloisField M.p M.fDeg),
      sc ≠ 0 ∧
      (∀ (o : Fin f.natDegree) (c : Fin M.q) (c' : Fin M.q),
        C.ρ c' = sc * σ' (C.ρ c) →
        ∀ u : Fin 2 → Fin f.natDegree,
          u ∈ formBucket M o c ↔ (fun j => π (u j)) ∈ formBucket M (π o) c') := by
  let B := hermFormOfMat C.σ C.ρ M.hMat
  obtain ⟨⟨_, hgadd, _⟩, σ', sc, hsc0, _, hBf⟩ := hgV
  have hdiff : ∀ x y : Fin f.natDegree, C.ι (π x) - C.ι (π y) = gV (C.ι x - C.ι y) := fun x y => by
    have hact : ∀ z : Fin f.natDegree, C.ι (π z) = gV (C.ι z) + w := fun z => by
      have hz := congrArg (fun p : Perm _ => p (C.ι z)) hπ
      simpa [Equiv.permCongr_apply, Perm.mul_apply, Equiv.coe_addRight] using hz
    have hadd_inv : ∀ a b, gV (a - b) = gV a - gV b := fun a b => by
      have h := hgadd (a - b) b; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
    rw [hact x, hact y, add_sub_add_right_eq_sub, hadd_inv]
  refine ⟨σ', sc, hsc0, fun o c c' hc' u => ?_⟩
  rw [mem_formBucket_unitary C hk o c u, mem_formBucket_unitary C hk (π o) c' (fun j => π (u j))]
  dsimp only; rw [hdiff (u 0) o, hdiff (u 1) o, hBf, hBf, hBf, hc']
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by rw [h1, map_zero, mul_zero], by rw [h2, map_zero, mul_zero], by rw [h3]⟩,
    fun ⟨h1, h2, h3⟩ => ⟨σ'.injective (by simpa using mul_left_cancel₀ hsc0 (h1.trans (mul_zero sc).symm)),
      σ'.injective (by simpa using mul_left_cancel₀ hsc0 (h2.trans (mul_zero sc).symm)),
      σ'.injective (mul_left_cancel₀ hsc0 h3)⟩⟩

lemma formBucket_orth_map {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : OrthCtx ℓ M) (hk : M.kind = .orth)
    (w : Fin M.a0 → GaloisField M.p M.fDeg)
    {gV : Perm (Fin M.a0 → GaloisField M.p M.fDeg)}
    (hgV : gV ∈ GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))
    {π : Perm (Fin f.natDegree)} (hπ : C.ι.permCongr π = Equiv.addRight w * gV) :
    ∃ (σ' : GaloisField M.p M.fDeg ≃+* GaloisField M.p M.fDeg) (sc : GaloisField M.p M.fDeg),
      sc ≠ 0 ∧
      (∀ (o : Fin f.natDegree) (c : Fin M.q) (c' : Fin M.q),
        C.ρ c' = sc * σ' (C.ρ c) →
        ∀ u : Fin 2 → Fin f.natDegree,
          u ∈ formBucket M o c ↔ (fun j => π (u j)) ∈ formBucket M (π o) c') := by
  let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  obtain ⟨⟨_, hgadd, _⟩, σ', sc, hsc0, _, hQf⟩ := hgV
  have hdiff : ∀ x y : Fin f.natDegree, C.ι (π x) - C.ι (π y) = gV (C.ι x - C.ι y) := fun x y => by
    have hact : ∀ z : Fin f.natDegree, C.ι (π z) = gV (C.ι z) + w := fun z => by
      have hz := congrArg (fun p : Perm _ => p (C.ι z)) hπ
      simpa [Equiv.permCongr_apply, Perm.mul_apply, Equiv.coe_addRight] using hz
    have hadd_inv : ∀ a b, gV (a - b) = gV a - gV b := fun a b => by
      have h := hgadd (a - b) b; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
    rw [hact x, hact y, add_sub_add_right_eq_sub, hadd_inv]
  have hB_def : ∀ a b, B a b = Q (a + b) - Q a - Q b := fun a b => by
    have h := QuadraticMap.map_add Q a b; rw [← QuadraticMap.polarBilin_apply_apply] at h; linear_combination h.symm
  have hBf : ∀ a b, B (gV a) (gV b) = sc * σ' (B a b) := fun a b => by
    dsimp only [Q] at hB_def
    rw [hB_def, hB_def a b, ← hgadd, hQf, hQf, hQf]
    simp only [map_sub, mul_sub]
  refine ⟨σ', sc, hsc0, fun o c c' hc' u => ?_⟩
  rw [mem_formBucket_orth C hk o c u, mem_formBucket_orth C hk (π o) c' (fun j => π (u j))]
  dsimp only; rw [hdiff (u 0) o, hdiff (u 1) o, hQf, hQf, hBf, hc']
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by rw [h1, map_zero, mul_zero], by rw [h2, map_zero, mul_zero], by rw [h3]⟩,
    fun ⟨h1, h2, h3⟩ => ⟨σ'.injective (by simpa using mul_left_cancel₀ hsc0 (h1.trans (mul_zero sc).symm)),
      σ'.injective (by simpa using mul_left_cancel₀ hsc0 (h2.trans (mul_zero sc).symm)),
      σ'.injective (mul_left_cancel₀ hsc0 h3)⟩⟩


end FormFamAndPairs


end

end GaloisGroups.E2E.Primitive.PhaseC_HA
