import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.FieldOps
import GaloisGroups.E2E.Primitive.ClassicalCert

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Classical
open GaloisGroups.E2E.Primitive

/-!
# Orthogonal Quadratic Form Solver

Computable linear solver `solveOrthForm?` over `FFOps q` for recovering a unique nondegenerate
quadratic form vanishing on a singular orbit, together with geometric uniqueness
`quadForm_unique_of_vanish_singular` and soundness/completeness theorems.
-/

/-! ### 1. Computable orthogonal form solver -/

/-- Canonical list of upper-triangular coordinate pairs `(i, j)` with `0 ≤ i ≤ j < a0`. -/
def pairsOrth (a0 : ℕ) : List (Fin a0 × Fin a0) :=
  (List.finRange a0).flatMap fun i =>
    ((List.finRange a0).filter fun j => decide (i.1 ≤ j.1)).map fun j => (i, j)

/-- Row of coefficients for `Q(v) = 0` in the `M = |pairsOrth a0|` upper-triangular unknowns. -/
def orthRow {q : ℕ} (ops : FFOps q) (a0 : ℕ)
    (pairs : List (Fin a0 × Fin a0)) (v : Fin a0 → Fin q) : Array (Fin q) :=
  (pairs.map fun (i, j) => ops.mul (v i) (v j)).toArray

/-- Upper-triangular quadratic-form matrix from nullspace vector `cVec`. -/
def qMatOfVec {q : ℕ} (ops : FFOps q) (a0 : ℕ)
    (pairs : List (Fin a0 × Fin a0)) (cVec : Array (Fin q)) : Fin a0 → Fin a0 → Fin q :=
  fun i j =>
    let idx := pairs.findIdx (fun p => p.1 == i && p.2 == j)
    if idx < pairs.length then cVec.getD idx ops.zero else ops.zero

/-- Evaluate upper-triangular quadratic form `qMat` at `v`. -/
def evalQuadMat {q : ℕ} (ops : FFOps q) (a0 : ℕ)
    (qMat : Fin a0 → Fin a0 → Fin q) (v : Fin a0 → Fin q) : Fin q :=
  (List.finRange a0).foldl (fun acc i =>
    (List.finRange a0).foldl (fun acc2 j =>
      if i.1 ≤ j.1 then ops.add acc2 (ops.mul (qMat i j) (ops.mul (v i) (v j)))
      else acc2) acc) ops.zero

/-- Polar bilinear matrix rows for `qMat`. -/
def polarRows {q : ℕ} (ops : FFOps q) (a0 : ℕ)
    (qMat : Fin a0 → Fin a0 → Fin q) : List (Array (Fin q)) :=
  (List.finRange a0).map fun i =>
    Array.ofFn fun j : Fin a0 =>
      if i == j then ops.add (qMat i i) (qMat i i)
      else if i.1 < j.1 then qMat i j else qMat j i

/-- Solve for a unique 1-D nondegenerate quadratic form vanishing on `Z`. -/
def solveOrthForm? {n q : ℕ} (ops : FFOps q) (a0 : ℕ)
    (coord : Fin n → Fin a0 → Fin q) (Z : List (Fin n)) :
    Option (Fin a0 → Fin a0 → Fin q) :=
  let pairs := pairsOrth a0
  let M := pairs.length
  if M == 0 then none
  else
    let pivs := Z.foldl (fun acc z => insertRREF ops M acc (orthRow ops a0 pairs (coord z))) []
    if pivs.length != M - 1 then none
    else
      match extractNullVec ops M pivs with
      | none => none
      | some cVec =>
        if !(List.range M).any (fun k => cVec.getD k ops.zero != ops.zero) then none
        else
          let qMat := qMatOfVec ops a0 pairs cVec
          if Z.any (fun z => evalQuadMat ops a0 qMat (coord z) != ops.zero) then none
          else if matRank ops a0 (polarRows ops a0 qMat) != a0 then none
          else some qMat

#assert_computable pairsOrth orthRow qMatOfVec evalQuadMat polarRows solveOrthForm?

noncomputable section

/-! ### 2. Transported quadratic form and geometric uniqueness -/

/-- Transport upper-triangular `qMat` via `ρ : Fin q → GaloisField p fDeg` to a
`QuadraticForm` on `Fin a0 → GaloisField p fDeg`. -/
def quadFormOfMat {p fDeg a0 q : ℕ} [Fact p.Prime]
    (ρ : Fin q → GaloisField p fDeg) (qMat : Fin a0 → Fin a0 → Fin q) :
    QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) where
  toFun v := ∑ i : Fin a0, ∑ j : Fin a0,
    if i.1 ≤ j.1 then ρ (qMat i j) * (v i * v j) else 0
  toFun_smul c v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  exists_companion' :=
    ⟨{ toFun := fun u =>
         { toFun := fun v => ∑ i : Fin a0, ∑ j : Fin a0,
             if i.1 ≤ j.1 then ρ (qMat i j) * (u i * v j + v i * u j) else 0
           map_add' := fun v w => by
             simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
             refine Finset.sum_congr rfl fun i _ => by
               rw [← Finset.sum_add_distrib]
               refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
           map_smul' := fun c v => by
             simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
             refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring }
       map_add' := fun u w => LinearMap.ext fun v => by
         simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
         rw [← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun i _ => by
           rw [← Finset.sum_add_distrib]
           refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
       map_smul' := fun c u => LinearMap.ext fun v => by
         simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
           smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring },
     fun x y => by
       simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
       have expand : ∀ i j : Fin a0,
           (if i.1 ≤ j.1 then ρ (qMat i j) * ((x i + y i) * (x j + y j)) else 0) =
           (if i.1 ≤ j.1 then ρ (qMat i j) * (x i * x j) else 0) +
           (if i.1 ≤ j.1 then ρ (qMat i j) * (y i * y j) else 0) +
           (if i.1 ≤ j.1 then ρ (qMat i j) * (x i * y j + y i * x j) else 0) := fun i j => by
         split_ifs <;> ring
       simp_rw [expand, Finset.sum_add_distrib]⟩

private theorem quad_span_singular_eq_top {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (h3 : 3 ≤ Module.finrank K V) :
    Submodule.span K {v : V | Q v = 0} = ⊤ := by
  obtain ⟨e, f, -, hee, hff, hef⟩ := exists_hyperbolic_pair_quadratic Q hQ h3
  rw [eq_top_iff]; intro v _
  let c₁ := QuadraticMap.polarBilin Q v f
  let c₂ := QuadraticMap.polarBilin Q v e
  let z := v - c₁ • e - c₂ • f
  have he_self : QuadraticMap.polarBilin Q e e = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hee, smul_zero]
  have hf_self : QuadraticMap.polarBilin Q f f = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hff, smul_zero]
  have hfe : QuadraticMap.polarBilin Q f e = 1 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact hef
  have hze : QuadraticMap.polarBilin Q z e = 0 := by
    simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      he_self, hfe, mul_zero, mul_one, sub_zero, c₂]; ring
  have hzf : QuadraticMap.polarBilin Q z f = 0 := by
    simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hf_self, hef, mul_zero, mul_one, sub_zero, c₁]; ring
  have hez : QuadraticMap.polarBilin Q e z = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hze
  have hfz : QuadraticMap.polarBilin Q f z = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hzf
  have hqz : Q (e + (-Q z) • f + z) = 0 := by
    rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hee, hff, smul_zero,
      zero_add, zero_add, ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hef, hez, hfz]
    ring
  have hv_eq : v = (e + (-Q z) • f + z) + (c₁ - 1) • e + (c₂ + Q z) • f := by
    simp only [z, sub_smul, add_smul, one_smul, neg_smul]; abel
  rw [hv_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span hqz)
    (Submodule.smul_mem _ _ (Submodule.subset_span hee)))
    (Submodule.smul_mem _ _ (Submodule.subset_span hff))

/-- **Quadratic form uniqueness**: for `dim V ≥ 5` and nondegenerate `polarBilin Q`, any quadratic
form `Q'` vanishing on all singular vectors of `Q` is a scalar multiple of `Q` (all `q ≥ 2`). -/
theorem quadForm_unique_of_vanish_singular {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (h5 : 5 ≤ Module.finrank K V) (Q' : QuadraticForm K V)
    (hvan : ∀ v : V, Q v = 0 → Q' v = 0) :
    ∃ c : K, ∀ v : V, Q' v = c * Q v := by
  obtain ⟨e, f, -, hee, hff, hef⟩ := exists_hyperbolic_pair_quadratic Q hQ (by omega)
  let c : K := QuadraticMap.polarBilin Q' e f
  let R : QuadraticForm K V := Q' - c • Q
  have hRvan : ∀ v : V, Q v = 0 → R v = 0 := fun v hv => by
    change Q' v - c * Q v = 0; rw [hvan v hv, hv, mul_zero, sub_self]
  have hRe : R e = 0 := hRvan e hee
  have hRf : R f = 0 := hRvan f hff
  have hRef : QuadraticMap.polarBilin R e f = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    change (Q' (e + f) - c * Q (e + f)) - (Q' e - c * Q e) - (Q' f - c * Q f) = 0
    have hQef : Q (e + f) = 1 := by
      rw [QuadraticMap.map_add Q, hee, hff, ← QuadraticMap.polarBilin_apply_apply, hef]; ring
    have hQ'ef : Q' (e + f) = c := by
      have h1 := QuadraticMap.polarBilin_apply_apply Q' e f
      rw [QuadraticMap.polar, hvan e hee, hvan f hff, sub_zero, sub_zero] at h1
      exact h1.symm
    rw [hQef, hQ'ef, hee, hff, hvan e hee, hvan f hff]; ring
  let W : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q e) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q f)
  have he_self : QuadraticMap.polarBilin Q e e = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hee, smul_zero]
  have hf_self : QuadraticMap.polarBilin Q f f = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hff, smul_zero]
  have hfe : QuadraticMap.polarBilin Q f e = 1 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact hef
  have hWdim : 3 ≤ Module.finrank K W := by
    let φ : V →ₗ[K] (K × K) :=
      { toFun := fun v => (QuadraticMap.polarBilin Q e v, QuadraticMap.polarBilin Q f v)
        map_add' := fun x y => by simp
        map_smul' := fun a x => by simp }
    have hker : LinearMap.ker φ = W := by ext v; simp [φ, W, LinearMap.mem_ker]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker] at hrn
    have hrg : Module.finrank K (LinearMap.range φ) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa [Module.finrank_prod, Module.finrank_self] using this
    omega
  have hprojW : ∀ x : V, x - QuadraticMap.polarBilin Q f x • e - QuadraticMap.polarBilin Q e x • f ∈ W := fun x => by
    refine ⟨?_, ?_⟩
    · change QuadraticMap.polarBilin Q e (x - QuadraticMap.polarBilin Q f x • e - QuadraticMap.polarBilin Q e x • f) = 0
      rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he_self, hef]; ring
    · change QuadraticMap.polarBilin Q f (x - QuadraticMap.polarBilin Q f x • e - QuadraticMap.polarBilin Q e x • f) = 0
      rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf_self, hfe]; ring
  have hQW_nd : (QuadraticMap.polarBilin (Q.comp W.subtype)).Nondegenerate := by
    have hsep : ∀ u : W, (∀ v : W, QuadraticMap.polarBilin (Q.comp W.subtype) u v = 0) → u = 0 := fun u hu => by
      apply Subtype.ext; apply hQ.1 u.1; intro x
      let w : W := ⟨_, hprojW x⟩
      have hx : x = w.1 + QuadraticMap.polarBilin Q f x • e + QuadraticMap.polarBilin Q e x • f := by
        simp only [w]; abel
      have hue : QuadraticMap.polarBilin Q u.1 e = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact u.2.1
      have huf : QuadraticMap.polarBilin Q u.1 f = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact u.2.2
      rw [hx, map_add, map_add, map_smul, map_smul, hue, huf, smul_zero, smul_zero, add_zero, add_zero]
      exact hu w
    exact ⟨hsep, fun u hu => hsep u fun v => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hu v⟩
  have hspanW := quad_span_singular_eq_top (Q.comp W.subtype) hQW_nd hWdim
  have hReW : ∀ w : W, QuadraticMap.polarBilin R e w.1 = 0 := by
    intro w
    have hmem : w ∈ Submodule.span K {u : W | Q u.1 = 0} := hspanW ▸ Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem u hu =>
      have hQeu : Q (e + u.1) = 0 := by
        rw [QuadraticMap.map_add Q, hee, hu, ← QuadraticMap.polarBilin_apply_apply, u.2.1]; ring
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hRvan _ hQeu, hRe, hRvan _ hu]; ring
    | zero => simp
    | add x y _ _ hx hy => simp [map_add, hx, hy]
    | smul a x _ hx => simp [map_smul, hx]
  have hRfW : ∀ w : W, QuadraticMap.polarBilin R f w.1 = 0 := by
    intro w
    have hmem : w ∈ Submodule.span K {u : W | Q u.1 = 0} := hspanW ▸ Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem u hu =>
      have hQfu : Q (f + u.1) = 0 := by
        rw [QuadraticMap.map_add Q, hff, hu, ← QuadraticMap.polarBilin_apply_apply, u.2.2]; ring
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hRvan _ hQfu, hRf, hRvan _ hu]; ring
    | zero => simp
    | add x y _ _ hx hy => simp [map_add, hx, hy]
    | smul a x _ hx => simp [map_smul, hx]
  have hRW : ∀ w : W, R w.1 = 0 := by
    intro w
    have hwe : QuadraticMap.polarBilin Q e w.1 = 0 := w.2.1
    have hwf : QuadraticMap.polarBilin Q f w.1 = 0 := w.2.2
    have hQv : Q (e + (-Q w.1) • f + w.1) = 0 := by
      rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hee, hff, smul_zero,
        ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hef,
        hwe, hwf]; ring
    have hRv := hRvan _ hQv
    rw [QuadraticMap.map_add R, QuadraticMap.map_add R, QuadraticMap.map_smul R, hRe, hRf, smul_zero,
      ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply] at hRv
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hRef, hReW w, hRfW w] at hRv
    linear_combination hRv
  refine ⟨c, fun v => ?_⟩
  let a := QuadraticMap.polarBilin Q f v
  let b := QuadraticMap.polarBilin Q e v
  let w : W := ⟨_, hprojW v⟩
  have hv : v = a • e + b • f + w.1 := by simp only [w, a, b]; abel
  have hRv : R v = 0 := by
    rw [hv, QuadraticMap.map_add R, QuadraticMap.map_add R, QuadraticMap.map_smul R,
      QuadraticMap.map_smul R, hRe, hRf, hRW w, smul_zero, smul_zero,
      ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hRef, hReW w, hRfW w]; ring
  exact sub_eq_zero.1 hRv

/-! ### 3. Soundness and completeness of `solveOrthForm?` -/

private theorem pairsOrth_mem (a0 : ℕ) (i j : Fin a0) : (i, j) ∈ pairsOrth a0 ↔ i.1 ≤ j.1 := by
  simp [pairsOrth]

private theorem pairsOrth_nodup (a0 : ℕ) : (pairsOrth a0).Nodup := by
  unfold pairsOrth
  refine List.nodup_flatMap.2 ⟨fun i _ =>
    (List.Nodup.filter _ (List.nodup_finRange a0)).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange a0).imp fun {i₁ i₂} hi x hx hy => ?_
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx hy
  obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, hEq⟩ := hy; exact hi (Prod.mk.inj hEq).1.symm

private theorem pairsOrth_pos {a0 : ℕ} (ha : 1 ≤ a0) : 0 < (pairsOrth a0).length :=
  List.length_pos_of_mem ((pairsOrth_mem a0 ⟨0, ha⟩ ⟨0, ha⟩).2 le_rfl)

private theorem quadForm_expand {K : Type*} [Field K] {a0 : ℕ} (Q : QuadraticForm K (Fin a0 → K)) :
    ∀ (s : Finset (Fin a0)) (v : Fin a0 → K),
      Q (∑ i ∈ s, v i • (Pi.single i 1 : Fin a0 → K)) =
        ∑ i ∈ s, Q (Pi.single i 1) * (v i * v i) +
        ∑ i ∈ s, ∑ j ∈ s,
          if i.1 < j.1 then QuadraticMap.polarBilin Q (Pi.single i 1) (Pi.single j 1) * (v i * v j) else 0 := by
  intro s v; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, QuadraticMap.map_add Q, ih, QuadraticMap.map_smul, smul_eq_mul,
      ← QuadraticMap.polarBilin_apply_apply]
    simp only [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.sum_insert ha,
      ite_eq_right (fun h => absurd h (Nat.lt_irrefl a.1)), zero_add, Finset.sum_add_distrib]
    have hs1 : (∑ x ∈ s, if a.1 < x.1 then QuadraticMap.polarBilin Q (Pi.single a 1) (Pi.single x 1) * (v a * v x) else 0) +
        (∑ i ∈ s, if i.1 < a.1 then QuadraticMap.polarBilin Q (Pi.single i 1) (Pi.single a 1) * (v i * v a) else 0) =
        ∑ x ∈ s, v x * (v a * QuadraticMap.polarBilin Q (Pi.single a 1) (Pi.single x 1)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne.symm) with hlt | hgt
      · simp only [hlt, ↓reduceIte, show ¬ x.1 < a.1 by omega, add_zero]; ring
      · simp only [hgt, ↓reduceIte, show ¬ a.1 < x.1 by omega, zero_add]
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; ring
    rw [← hs1]; ring

private theorem evalQuadMat_eq {K : Type*} [Field K] {q a0 : ℕ} (ops : FFOps q) [Field (FFCarrier q ops)]
    (e : FFCarrier q ops →+* K) (he0 : e ⟨ops.zero⟩ = 0)
    (heAdd : ∀ a b, e ⟨ops.add a b⟩ = e ⟨a⟩ + e ⟨b⟩) (heMul : ∀ a b, e ⟨ops.mul a b⟩ = e ⟨a⟩ * e ⟨b⟩)
    (qMat : Fin a0 → Fin a0 → Fin q) (v : Fin a0 → Fin q) :
    e ⟨evalQuadMat ops a0 qMat v⟩ =
      ∑ i : Fin a0, ∑ j : Fin a0, if i.1 ≤ j.1 then e ⟨qMat i j⟩ * (e ⟨v i⟩ * e ⟨v j⟩) else 0 := by
  have hrow : ∀ i : Fin a0, ∀ (l : List (Fin a0)) (init : Fin q),
      e ⟨l.foldl (fun acc2 j =>
        if i.1 ≤ j.1 then ops.add acc2 (ops.mul (qMat i j) (ops.mul (v i) (v j))) else acc2) init⟩ =
      e ⟨init⟩ + (l.map fun j =>
        if i.1 ≤ j.1 then e ⟨qMat i j⟩ * (e ⟨v i⟩ * e ⟨v j⟩) else 0).sum := by
    intro i l; induction l with
    | nil => intro init; simp
    | cons j t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs with hij
      · rw [ih, heAdd, heMul, heMul, add_assoc]
      · rw [ih, zero_add]
  have houter : ∀ (l : List (Fin a0)) (init : Fin q),
      e ⟨l.foldl (fun acc i => (List.finRange a0).foldl (fun acc2 j =>
        if i.1 ≤ j.1 then ops.add acc2 (ops.mul (qMat i j) (ops.mul (v i) (v j))) else acc2) acc) init⟩ =
      e ⟨init⟩ + (l.map fun i => ∑ j : Fin a0,
        if i.1 ≤ j.1 then e ⟨qMat i j⟩ * (e ⟨v i⟩ * e ⟨v j⟩) else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, hrow i (List.finRange a0) init,
        Fin.sum_univ_def, add_assoc]
  rw [evalQuadMat, houter (List.finRange a0) ops.zero, he0, zero_add, Fin.sum_univ_def]

private theorem polarBilin_quadFormOfMat_apply {p fDeg a0 q : ℕ} [Fact p.Prime]
    (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (e : let _ : Field (FFCarrier q ops) := ops.toField hOps; FFCarrier q ops ≃+* GaloisField p fDeg)
    (qMat : Fin a0 → Fin a0 → Fin q) (i : Fin a0) (u : Fin a0 → GaloisField p fDeg) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    QuadraticMap.polarBilin (quadFormOfMat (fun x => e ⟨x⟩) qMat) (Pi.single i 1) u =
      ∑ j : Fin a0, e ⟨if i == j then ops.add (qMat i i) (qMat i i)
        else if i.1 < j.1 then qMat i j else qMat j i⟩ * u j := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let ρ : Fin q → GaloisField p fDeg := fun x => e ⟨x⟩
  let Q := quadFormOfMat ρ qMat
  have heAdd : ∀ a b, e ⟨ops.add a b⟩ = e ⟨a⟩ + e ⟨b⟩ := fun a b => map_add e ⟨a⟩ ⟨b⟩
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  have hpol_eq : ∀ x y : Fin a0 → GaloisField p fDeg,
      Q (x + y) - Q x - Q y = ∑ a : Fin a0, ∑ b : Fin a0,
        if a.1 ≤ b.1 then ρ (qMat a b) * (x a * y b + y a * x b) else 0 := fun x y => by
    change (∑ a : Fin a0, ∑ b : Fin a0, if a.1 ≤ b.1 then ρ (qMat a b) * ((x a + y a) * (x b + y b)) else 0) -
      (∑ a : Fin a0, ∑ b : Fin a0, if a.1 ≤ b.1 then ρ (qMat a b) * (x a * x b) else 0) -
      (∑ a : Fin a0, ∑ b : Fin a0, if a.1 ≤ b.1 then ρ (qMat a b) * (y a * y b) else 0) = _
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  rw [hpol_eq]
  have hsplit : ∀ a b : Fin a0,
      (if a.1 ≤ b.1 then ρ (qMat a b) * (((Pi.single i (1 : GaloisField p fDeg) : Fin a0 → GaloisField p fDeg) a) * u b +
        u a * ((Pi.single i (1 : GaloisField p fDeg) : Fin a0 → GaloisField p fDeg) b)) else 0) =
      (if a.1 ≤ b.1 then ρ (qMat a b) * (((Pi.single i (1 : GaloisField p fDeg) : Fin a0 → GaloisField p fDeg) a) * u b) else 0) +
      (if a.1 ≤ b.1 then ρ (qMat a b) * (u a * ((Pi.single i (1 : GaloisField p fDeg) : Fin a0 → GaloisField p fDeg) b)) else 0) :=
    fun a b => by split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hS1 : (∑ a : Fin a0, ∑ b : Fin a0,
      if a.1 ≤ b.1 then ρ (qMat a b) * (((Pi.single i (1 : GaloisField p fDeg) : Fin a0 → GaloisField p fDeg) a) * u b) else 0) =
      ∑ j : Fin a0, if i.1 ≤ j.1 then ρ (qMat i j) * u j else 0 := by
    rw [Finset.sum_eq_single i (fun a _ hai => Finset.sum_eq_zero fun j _ => by simp [hai])
      (fun h => absurd (Finset.mem_univ i) h)]
    exact Finset.sum_congr rfl fun j _ => by simp
  have hS2 : (∑ a : Fin a0, ∑ b : Fin a0,
      if a.1 ≤ b.1 then ρ (qMat a b) * (u a * ((Pi.single i (1 : GaloisField p fDeg) : Fin a0 → GaloisField p fDeg) b)) else 0) =
      ∑ j : Fin a0, if j.1 ≤ i.1 then ρ (qMat j i) * u j else 0 := by
    rw [Finset.sum_comm, Finset.sum_eq_single i (fun b _ hbi => Finset.sum_eq_zero fun j _ => by simp [hbi])
      (fun h => absurd (Finset.mem_univ i) h)]
    exact Finset.sum_congr rfl fun j _ => by simp
  rw [hS1, hS2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [heAdd, add_mul, ρ]
  · simp only [beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · simp only [hlt, le_of_lt hlt, show ¬ j.1 ≤ i.1 by omega, ↓reduceIte, add_zero, ρ]
    · simp only [le_of_lt hgt, show ¬ i.1 < j.1 by omega, show ¬ i.1 ≤ j.1 by omega, ↓reduceIte, zero_add, ρ]

private theorem orthRow_dot_eq_quad {p fDeg a0 q : ℕ} [Fact p.Prime]
    (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (e : let _ : Field (FFCarrier q ops) := ops.toField hOps; FFCarrier q ops ≃+* GaloisField p fDeg)
    (Q' : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg))
    (v_c : Fin a0 → Fin q) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let pairs := pairsOrth a0
    let wFun : Fin pairs.length → FFCarrier q ops := fun k =>
      let pr := pairs[k.1]'k.2
      if pr.1 = pr.2 then e.symm (Q' (Pi.single pr.1 1))
      else e.symm (QuadraticMap.polarBilin Q' (Pi.single pr.1 1) (Pi.single pr.2 1))
    e (∑ k : Fin pairs.length, (⟨(orthRow ops a0 pairs v_c).getD k.1 ops.zero⟩ : FFCarrier q ops) * wFun k) =
      Q' (fun j => e ⟨v_c j⟩) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  dsimp only
  set pairs := pairsOrth a0
  have hnd := pairsOrth_nodup a0
  let v : Fin a0 → GaloisField p fDeg := fun j => e ⟨v_c j⟩
  have hv_sum : ∑ i : Fin a0, v i • (Pi.single i 1 : Fin a0 → GaloisField p fDeg) = v := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hexp := quadForm_expand Q' Finset.univ v
  rw [hv_sum] at hexp; rw [hexp, map_sum]
  have hsumM : (∑ k : Fin pairs.length, e ((⟨(orthRow ops a0 pairs v_c).getD k.1 ops.zero⟩ : FFCarrier q ops) *
        (if pairs[k.1].1 = pairs[k.1].2 then e.symm (Q' (Pi.single pairs[k.1].1 1))
         else e.symm (QuadraticMap.polarBilin Q' (Pi.single pairs[k.1].1 1) (Pi.single pairs[k.1].2 1))))) =
      ∑ k : Fin pairs.length, (if pairs[k.1].1 = pairs[k.1].2 then Q' (Pi.single pairs[k.1].1 1)
        else QuadraticMap.polarBilin Q' (Pi.single pairs[k.1].1 1) (Pi.single pairs[k.1].2 1)) *
        (v pairs[k.1].1 * v pairs[k.1].2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, show (orthRow ops a0 pairs v_c).getD k.1 ops.zero = ops.mul (v_c pairs[k.1].1) (v_c pairs[k.1].2) by
      rw [orthRow, Array.getD]; simp [k.2],
      show e ⟨ops.mul _ _⟩ = v pairs[k.1].1 * v pairs[k.1].2 from map_mul e _ _]
    split_ifs <;> (rw [e.apply_symm_apply]; ring)
  rw [hsumM]
  have hbij : (∑ k : Fin pairs.length,
        (if pairs[k.1].1 = pairs[k.1].2 then Q' (Pi.single pairs[k.1].1 1)
         else QuadraticMap.polarBilin Q' (Pi.single pairs[k.1].1 1) (Pi.single pairs[k.1].2 1)) *
        (v pairs[k.1].1 * v pairs[k.1].2)) =
      ∑ p ∈ pairs.toFinset,
        (if p.1 = p.2 then Q' (Pi.single p.1 1)
         else QuadraticMap.polarBilin Q' (Pi.single p.1 1) (Pi.single p.2 1)) * (v p.1 * v p.2) :=
    Finset.sum_bij (fun k _ => pairs[k.1]) (fun k _ => List.mem_toFinset.2 (List.getElem_mem k.2))
      (fun a _ b _ h => Fin.ext (hnd.getElem_inj_iff.1 h))
      (fun p hp => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hp); exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij, show pairs.toFinset = Finset.univ.filter (fun p : Fin a0 × Fin a0 => p.1.1 ≤ p.2.1) by
    ext ⟨i, j⟩; simp [pairs, pairsOrth_mem], Finset.sum_filter]
  have hdiag : (∑ i : Fin a0, Q' (Pi.single i 1) * (v i * v i)) =
      ∑ i : Fin a0, ∑ j : Fin a0, if i = j then Q' (Pi.single i 1) * (v i * v j) else 0 :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [hdiag]; simp_rw [← Finset.sum_add_distrib]; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hle : i.1 ≤ j.1
  · by_cases heq : i = j
    · subst heq; simp
    · simp only [hle, heq, lt_of_le_of_ne hle (Fin.val_ne_of_ne heq), ↓reduceIte, zero_add]
  · simp only [hle, show i ≠ j from fun h => hle (by rw [h]), show ¬ i.1 < j.1 by omega, ↓reduceIte, add_zero]

/-- Soundness of `solveOrthForm?`: yields a nondegenerate quadratic form vanishing on `Z` that is
unique up to scalar multiple among all quadratic forms vanishing on `Z`. -/
theorem solveOrthForm?_sound {n q p fDeg a0 : ℕ} [Fact p.Prime] (_hf : 1 ≤ fDeg)
    (_hq : q = p ^ fDeg) (ha0 : 1 ≤ a0) (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (coord : Fin n → Fin a0 → Fin q) (Z : List (Fin n)) (qMat : Fin a0 → Fin a0 → Fin q)
    (hS : solveOrthForm? ops a0 coord Z = some qMat)
    (e : let _ : Field (FFCarrier q ops) := ops.toField hOps; FFCarrier q ops ≃+* GaloisField p fDeg) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let ρ : Fin q → GaloisField p fDeg := fun x => e ⟨x⟩
    let Q := quadFormOfMat ρ qMat
    (QuadraticMap.polarBilin Q).Nondegenerate ∧
    (∀ z ∈ Z, Q (fun j => ρ (coord z j)) = 0) ∧
    (∀ Q' : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg),
      (∀ z ∈ Z, Q' (fun j => ρ (coord z j)) = 0) → ∃ c : GaloisField p fDeg, ∀ v, Q' v = c * Q v) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let ρ : Fin q → GaloisField p fDeg := fun x => e ⟨x⟩
  let Q := quadFormOfMat ρ qMat
  set pairs := pairsOrth a0; set M := pairs.length
  have hMpos : 0 < M := pairsOrth_pos ha0
  unfold solveOrthForm? at hS; dsimp only at hS
  rw [ite_eq_right (fun h => absurd (beq_iff_eq.1 h) hMpos.ne')] at hS
  set pivs := Z.foldl (fun acc z => insertRREF ops M acc (orthRow ops a0 pairs (coord z))) []
  split_ifs at hS with hpiv
  cases hex : extractNullVec ops M pivs with
  | none => rw [hex] at hS; simp at hS
  | some cVec =>
    rw [hex] at hS; dsimp only at hS
    split_ifs at hS with hnz hzero hrank
    have hqMat : qMat = qMatOfVec ops a0 pairs cVec := (Option.some.inj hS).symm
    rw [← hqMat] at hzero hrank
    have hZ0 : ∀ z ∈ Z, Q (fun j => ρ (coord z j)) = 0 := fun z hz => by
      have hb : evalQuadMat ops a0 qMat (coord z) = ops.zero := by
        simp only [List.any_eq_true, bne_iff_ne, not_exists, not_and, not_not] at hzero; exact hzero z hz
      have h1 := congrArg (fun x => e ⟨x⟩) hb
      rw [show e ⟨evalQuadMat ops a0 qMat (coord z)⟩ = e.toRingHom ⟨evalQuadMat ops a0 qMat (coord z)⟩ from rfl,
        evalQuadMat_eq ops e.toRingHom (map_zero e) (fun a b => map_add e ⟨a⟩ ⟨b⟩)
          (fun a b => map_mul e ⟨a⟩ ⟨b⟩),
        show e ⟨ops.zero⟩ = 0 from map_zero e] at h1
      exact h1
    have hNdeg : (QuadraticMap.polarBilin Q).Nondegenerate := by
      have hrk : matRank ops a0 (polarRows ops a0 qMat) = a0 := by
        simp only [bne_iff_ne, not_not] at hrank; exact hrank
      have hsep : ∀ u : Fin a0 → GaloisField p fDeg, (∀ v, QuadraticMap.polarBilin Q v u = 0) → u = 0 := fun u hu => by
        have hw : ∀ r ∈ polarRows ops a0 qMat,
            ∑ j : Fin a0, (⟨r.getD j.1 ops.zero⟩ : FFCarrier q ops) * (e.symm (u j)) = 0 := by
          rintro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
          apply e.injective; rw [map_zero, map_sum]
          have hpol := hu (Pi.single i 1)
          rw [polarBilin_quadFormOfMat_apply ops hOps e qMat i u] at hpol
          rw [← hpol]; exact Finset.sum_congr rfl fun j _ => by rw [getD_ofFn, map_mul, e.apply_symm_apply]
        have hu_ff := (matRank_full_iff ops hOps (polarRows ops a0 qMat)).1 hrk (fun j => e.symm (u j)) hw
        funext j; exact e.symm.injective (by simpa using congrFun hu_ff j)
      exact ⟨fun u hu => hsep u fun v => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hu v, hsep⟩
    refine ⟨hNdeg, hZ0, fun Q' hQ' => ?_⟩
    let rowsList : List (Array (Fin q)) := Z.map fun z => orthRow ops a0 pairs (coord z)
    have hpivEq : pivs = rowsList.foldl (insertRREF ops M) [] := by simp [pivs, rowsList, List.foldl_map]
    let wFun : Fin M → FFCarrier q ops := fun k =>
      let pr := pairs[k.1]'k.2
      if pr.1 = pr.2 then e.symm (Q' (Pi.single pr.1 1))
      else e.symm (QuadraticMap.polarBilin Q' (Pi.single pr.1 1) (Pi.single pr.2 1))
    obtain ⟨_, huniq⟩ := extractNullVec_spec ops hOps (hpivEq ▸ rrefState_foldl ops hOps M rowsList) hex
    obtain ⟨c, hc⟩ := huniq wFun (fun r hr => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
      exact e.injective ((orthRow_dot_eq_quad ops hOps e Q' (coord z)).trans ((hQ' z hz).trans (map_zero e).symm)))
    have hidx : ∀ (i j : Fin a0), i.1 ≤ j.1 →
        (if i = j then Q' (Pi.single i 1) else QuadraticMap.polarBilin Q' (Pi.single i 1) (Pi.single j 1)) =
        e c * ρ (qMat i j) := fun i j hij => by
      obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem ((pairsOrth_mem a0 i j).2 hij)
      have hwk := congrArg (fun x => e x) (hc ⟨k, hk⟩)
      dsimp only [wFun] at hwk; rw [hpk, map_mul] at hwk
      have hq : qMat i j = cVec.getD k ops.zero := by
        rw [hqMat]; dsimp only [qMatOfVec]
        have hf := findIdx_eq_of_nodup (fun x y : Fin a0 × Fin a0 => x.1 == y.1 && x.2 == y.2)
          (fun x y => by simp [Prod.ext_iff]) pairs (pairsOrth_nodup a0) k hk
        rw [show (fun q : Fin a0 × Fin a0 => q.1 == i && q.2 == j) =
          (fun q => q.1 == pairs[k].1 && q.2 == pairs[k].2) from funext fun q => by rw [hpk], hf]
        exact ite_eq_left hk
      rw [hq]; split_ifs at hwk ⊢ <;> (rw [e.apply_symm_apply] at hwk; exact hwk)
    refine ⟨e c, fun v => ?_⟩
    have hv_sum : ∑ i : Fin a0, v i • (Pi.single i 1 : Fin a0 → GaloisField p fDeg) = v := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hexp := quadForm_expand Q' Finset.univ v
    rw [hv_sum] at hexp; rw [hexp]
    change _ = e c * ∑ i : Fin a0, ∑ j : Fin a0, if i.1 ≤ j.1 then ρ (qMat i j) * (v i * v j) else 0
    have hdiag : (∑ i : Fin a0, Q' (Pi.single i 1) * (v i * v i)) =
        ∑ i : Fin a0, ∑ j : Fin a0, if i = j then e c * ρ (qMat i j) * (v i * v j) else 0 :=
      Finset.sum_congr rfl fun i _ => by have hii := hidx i i le_rfl; simp only [↓reduceIte] at hii; simp [hii]
    rw [hdiag, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hle : i.1 ≤ j.1
      · by_cases heq : i = j
        · subst heq; simp; ring
        · have h1 := hidx i j hle; simp only [heq, ↓reduceIte] at h1
          simp only [hle, heq, lt_of_le_of_ne hle (Fin.val_ne_of_ne heq), ↓reduceIte, zero_add, h1]; ring
      · simp only [hle, show i ≠ j from fun h => hle (by rw [h]), show ¬ i.1 < j.1 by omega,
          ↓reduceIte, mul_zero, add_zero]

/-- Completeness of `solveOrthForm?`: if `Q` is a nondegenerate quadratic form vanishing on `Z` and
every quadratic form vanishing on `Z` is a scalar multiple of `Q`, then `solveOrthForm?` returns `some`. -/
theorem solveOrthForm?_complete {n q p fDeg a0 : ℕ} [Fact p.Prime] (ha0 : 1 ≤ a0)
    (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (coord : Fin n → Fin a0 → Fin q) (Z : List (Fin n))
    (e : let _ : Field (FFCarrier q ops) := ops.toField hOps; FFCarrier q ops ≃+* GaloisField p fDeg)
    (Q : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hQZ : ∀ z ∈ Z, Q (fun j => e ⟨coord z j⟩) = 0)
    (hQuniq : ∀ Q' : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg),
      (∀ z ∈ Z, Q' (fun j => e ⟨coord z j⟩) = 0) → ∃ c : GaloisField p fDeg, ∀ v, Q' v = c * Q v) :
    ∃ qMat, solveOrthForm? ops a0 coord Z = some qMat := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let ρ : Fin q → GaloisField p fDeg := fun x => e ⟨x⟩
  set pairs := pairsOrth a0; set M := pairs.length
  have hMpos : 0 < M := pairsOrth_pos ha0
  let rowsList : List (Array (Fin q)) := Z.map fun z => orthRow ops a0 pairs (coord z)
  have hnd := pairsOrth_nodup a0
  let wQ : Fin M → FFCarrier q ops := fun k =>
    let pr := pairs[k.1]'k.2
    if pr.1 = pr.2 then e.symm (Q (Pi.single pr.1 1))
    else e.symm (QuadraticMap.polarBilin Q (Pi.single pr.1 1) (Pi.single pr.2 1))
  have hwQ_null : ∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * wQ k = 0 := by
    intro r hr; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact e.injective ((orthRow_dot_eq_quad ops hOps e Q (coord z)).trans ((hQZ z hz).trans (map_zero e).symm))
  have hwQ_ne : wQ ≠ 0 := by
    intro h0
    have hQ0 : ∀ v : Fin a0 → GaloisField p fDeg, Q v = 0 := fun v => by
      have hv_sum : ∑ i : Fin a0, v i • (Pi.single i 1 : Fin a0 → GaloisField p fDeg) = v := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [← hv_sum, quadForm_expand Q Finset.univ v]
      have h1 : ∀ i : Fin a0, Q (Pi.single i 1) = 0 := fun i => by
        obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem ((pairsOrth_mem a0 i i).2 le_rfl)
        have hwk := congrArg e (congrFun h0 ⟨k, hk⟩)
        dsimp only [wQ] at hwk; rw [hpk, Pi.zero_apply, map_zero] at hwk
        simpa using hwk
      have h2 : ∀ i j : Fin a0, i.1 < j.1 → QuadraticMap.polarBilin Q (Pi.single i 1) (Pi.single j 1) = 0 := fun i j hij => by
        obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem ((pairsOrth_mem a0 i j).2 (le_of_lt hij))
        have hwk := congrArg e (congrFun h0 ⟨k, hk⟩)
        dsimp only [wQ] at hwk; rw [hpk, Pi.zero_apply, map_zero] at hwk
        simp only [Fin.ne_of_val_ne (ne_of_lt hij), ↓reduceIte, e.apply_symm_apply] at hwk
        exact hwk
      have hs1 : (∑ i : Fin a0, Q (Pi.single i 1) * (v i * v i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [h1 i, zero_mul]
      have hs2 : (∑ i : Fin a0, ∑ j : Fin a0, if i.1 < j.1 then
          QuadraticMap.polarBilin Q (Pi.single i 1) (Pi.single j 1) * (v i * v j) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          split_ifs with hij
          · rw [h2 i j hij, zero_mul]
          · rfl
      rw [hs1, hs2, add_zero]
    have hpol0 : ∀ v, QuadraticMap.polarBilin Q (Pi.single ⟨0, ha0⟩ 1) v = 0 := fun v => by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQ0, hQ0, hQ0]; ring
    have he0 := hQnd.1 (Pi.single ⟨0, ha0⟩ 1) hpol0
    exact one_ne_zero (α := GaloisField p fDeg) (by simpa using congrFun he0 ⟨0, ha0⟩)
  have hQuadOfW : ∀ w : Fin M → FFCarrier q ops,
      let qMat := qMatOfVec ops a0 pairs (Array.ofFn fun k : Fin M => (w k).val)
      (∀ z ∈ Z, (quadFormOfMat ρ qMat) (fun j => ρ (coord z j)) =
        e (∑ k : Fin M, (⟨(orthRow ops a0 pairs (coord z)).getD k.1 ops.zero⟩ : FFCarrier q ops) * w k)) ∧
      (∀ (i j : Fin a0) (hij : i.1 ≤ j.1),
        (if i = j then quadFormOfMat ρ qMat (Pi.single i 1)
         else QuadraticMap.polarBilin (quadFormOfMat ρ qMat) (Pi.single i 1) (Pi.single j 1)) =
        e (w ⟨pairs.findIdx (fun p => p.1 == i && p.2 == j),
          List.findIdx_lt_length.2 ⟨(i, j), (pairsOrth_mem a0 i j).2 hij, by simp⟩⟩)) := by
    intro w; set arr := Array.ofFn fun k : Fin M => (w k).val
    set qMat := qMatOfVec ops a0 pairs arr
    have hqm : ∀ (i j : Fin a0) (hij : i.1 ≤ j.1),
        qMat i j = (w ⟨pairs.findIdx (fun p => p.1 == i && p.2 == j),
          List.findIdx_lt_length.2 ⟨(i, j), (pairsOrth_mem a0 i j).2 hij, by simp⟩⟩).val := fun i j hij => by
      have hlt : pairs.findIdx (fun p => p.1 == i && p.2 == j) < pairs.length :=
        List.findIdx_lt_length.2 ⟨(i, j), (pairsOrth_mem a0 i j).2 hij, by simp⟩
      simp only [qMat, qMatOfVec, hlt, ↓reduceIte, arr]
      exact getD_ofFn (fun k : Fin M => (w k).val) ⟨_, hlt⟩ ops.zero
    have hbasis : ∀ (i j : Fin a0) (hij : i.1 ≤ j.1),
        (if i = j then quadFormOfMat ρ qMat (Pi.single i 1)
         else QuadraticMap.polarBilin (quadFormOfMat ρ qMat) (Pi.single i 1) (Pi.single j 1)) =
        ρ (qMat i j) := fun i j hij => by
      by_cases heq : i = j
      · subst heq; simp only [↓reduceIte]
        change (∑ a : Fin a0, ∑ b : Fin a0, if a.1 ≤ b.1 then ρ (qMat a b) * ((Pi.single i 1 : Fin a0 → _) a * (Pi.single i 1 : Fin a0 → _) b) else 0) = _
        rw [Finset.sum_eq_single i (fun a _ hai => Finset.sum_eq_zero fun b _ => by simp [Pi.single_apply, hai])
          (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single i (fun b _ hbi => by simp [hbi]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      · simp only [heq, ↓reduceIte]
        rw [polarBilin_quadFormOfMat_apply ops hOps e qMat i (Pi.single j 1),
          Finset.sum_eq_single j (fun b _ hbj => by simp [hbj]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [beq_false_of_ne heq, lt_of_le_of_ne hij (Fin.val_ne_of_ne heq), ρ]
    refine ⟨fun z _ => ?_, fun i j hij => (hbasis i j hij).trans (congrArg ρ (hqm i j hij))⟩
    rw [← orthRow_dot_eq_quad ops hOps e (quadFormOfMat ρ qMat) (coord z)]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_; congr 1
    have hpk_le : pairs[k.1].1.1 ≤ pairs[k.1].2.1 := (pairsOrth_mem a0 _ _).1 (List.getElem_mem k.2)
    have hfi := findIdx_eq_of_nodup (fun x y : Fin a0 × Fin a0 => x.1 == y.1 && x.2 == y.2)
      (fun x y => by simp [Prod.ext_iff]) pairs hnd k.1 k.2
    have h1 := hbasis pairs[k.1].1 pairs[k.1].2 hpk_le
    rw [hqm _ _ hpk_le] at h1
    apply e.injective
    dsimp only
    split_ifs with heq
    · have heq' : pairs[k.1].1 = pairs[k.1].2 := heq
      rw [e.apply_symm_apply]; rw [ite_eq_left heq'] at h1; rw [h1]; exact congrArg e (congrArg w (Fin.ext hfi))
    · have heq' : pairs[k.1].1 ≠ pairs[k.1].2 := heq
      rw [e.apply_symm_apply]; rw [ite_eq_right heq'] at h1; rw [h1]; exact congrArg e (congrArg w (Fin.ext hfi))
  have hUniq : ∀ w₁ w₂ : Fin M → FFCarrier q ops,
      (∀ _ : Fin M, True) → (∀ _ : Fin M, True) →
      (∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w₁ k = 0) →
      (∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w₂ k = 0) →
      w₂ ≠ 0 → ∃ c : FFCarrier q ops, ∀ k, w₁ k = c * w₂ k := by
    intro w₁ w₂ _ _ hw1 hw2 hw2ne
    have h1 := hQuadOfW w₁; have h2 := hQuadOfW w₂
    obtain ⟨c₁, hc₁⟩ := hQuniq _ fun z hz => by
      rw [h1.1 z hz, hw1 _ (List.mem_map_of_mem hz), map_zero]
    obtain ⟨c₂, hc₂⟩ := hQuniq _ fun z hz => by
      rw [h2.1 z hz, hw2 _ (List.mem_map_of_mem hz), map_zero]
    have hc2ne : c₂ ≠ 0 := by
      intro hc20; apply hw2ne; funext k
      have hpk_le : pairs[k.1].1.1 ≤ pairs[k.1].2.1 := (pairsOrth_mem a0 _ _).1 (List.getElem_mem k.2)
      have hfi := findIdx_eq_of_nodup (fun x y : Fin a0 × Fin a0 => x.1 == y.1 && x.2 == y.2)
        (fun x y => by simp [Prod.ext_iff]) pairs hnd k.1 k.2
      have hq2 := h2.2 pairs[k.1].1 pairs[k.1].2 hpk_le
      have hzeroQ2 : ∀ v, quadFormOfMat ρ (qMatOfVec ops a0 pairs (Array.ofFn fun k : Fin M => (w₂ k).val)) v = 0 :=
        fun v => by rw [hc₂ v, hc20, zero_mul]
      have hek : e (w₂ k) = 0 := by
        have hkEq : (⟨pairs.findIdx (fun p => p.1 == pairs[k.1].1 && p.2 == pairs[k.1].2),
            List.findIdx_lt_length.2 ⟨(pairs[k.1].1, pairs[k.1].2), (pairsOrth_mem a0 _ _).2 hpk_le, by simp⟩⟩ : Fin M) = k :=
          Fin.ext hfi
        rw [hkEq] at hq2; rw [← hq2]
        split_ifs
        · exact hzeroQ2 _
        · rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hzeroQ2, hzeroQ2, hzeroQ2]; ring
      exact e.injective (hek.trans (map_zero e).symm)
    refine ⟨e.symm (c₁ / c₂), fun k => ?_⟩
    have hpk_le : pairs[k.1].1.1 ≤ pairs[k.1].2.1 := (pairsOrth_mem a0 _ _).1 (List.getElem_mem k.2)
    have hfi := findIdx_eq_of_nodup (fun x y : Fin a0 × Fin a0 => x.1 == y.1 && x.2 == y.2)
      (fun x y => by simp [Prod.ext_iff]) pairs hnd k.1 k.2
    have hq1 := h1.2 pairs[k.1].1 pairs[k.1].2 hpk_le
    have hq2 := h2.2 pairs[k.1].1 pairs[k.1].2 hpk_le
    have hkEq : (⟨pairs.findIdx (fun p => p.1 == pairs[k.1].1 && p.2 == pairs[k.1].2),
        List.findIdx_lt_length.2 ⟨(pairs[k.1].1, pairs[k.1].2), (pairsOrth_mem a0 _ _).2 hpk_le, by simp⟩⟩ : Fin M) = k :=
      Fin.ext hfi
    rw [hkEq] at hq1 hq2
    apply e.injective; rw [map_mul, e.apply_symm_apply, ← hq1, ← hq2]
    split_ifs
    · rw [hc₁, hc₂]; field_simp [hc2ne]
    · simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hc₁, hc₂]; field_simp [hc2ne]
  obtain ⟨hpLen, cVec, hcVec, ⟨k0, hk0, hck0⟩, _, hcNull⟩ :=
    rref_complete_dim_one ops hOps hMpos (fun _ => True) trivial trivial (fun _ _ _ _ => trivial)
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
      rowsList (fun _ _ _ => trivial) ⟨wQ, hwQ_ne, hwQ_null⟩ hUniq
  have hpivEq : Z.foldl (fun acc z => insertRREF ops M acc (orthRow ops a0 pairs (coord z))) [] =
      rowsList.foldl (insertRREF ops M) [] := by simp [rowsList, List.foldl_map]
  set qMat := qMatOfVec ops a0 pairs cVec
  have hqMat_eq : qMat = qMatOfVec ops a0 pairs (Array.ofFn fun k : Fin M => cVec.getD k.1 ops.zero) := by
    funext i j; simp only [qMat, qMatOfVec]; split_ifs with hlt
    · exact (getD_ofFn (fun k : Fin M => cVec.getD k.1 ops.zero) ⟨_, hlt⟩ ops.zero).symm
    · rfl
  have hQ_eq := hQuadOfW (fun k : Fin M => ⟨cVec.getD k.1 ops.zero⟩)
  rw [← hqMat_eq] at hQ_eq
  have hZ0 : ∀ z ∈ Z, evalQuadMat ops a0 qMat (coord z) = ops.zero := fun z hz => by
    have h1 : quadFormOfMat ρ qMat (fun j => ρ (coord z j)) = 0 := by
      rw [hQ_eq.1 z hz, hcNull _ (List.mem_map_of_mem hz), map_zero]
    exact congrArg FFCarrier.val (e.injective (by
      conv_lhs =>
        rw [show e ⟨evalQuadMat ops a0 qMat (coord z)⟩ = e.toRingHom ⟨evalQuadMat ops a0 qMat (coord z)⟩ from rfl,
          evalQuadMat_eq ops e.toRingHom (map_zero e) (fun a b => map_add e ⟨a⟩ ⟨b⟩)
            (fun a b => map_mul e ⟨a⟩ ⟨b⟩)]
      rw [show e ⟨ops.zero⟩ = 0 from map_zero e]
      exact h1))
  obtain ⟨c, hc⟩ := hQuniq (quadFormOfMat ρ qMat) fun z hz => by
    rw [hQ_eq.1 z hz, hcNull _ (List.mem_map_of_mem hz), map_zero]
  have hcne : c ≠ 0 := fun hc0 => by
    have hpk_le : pairs[k0].1.1 ≤ pairs[k0].2.1 := (pairsOrth_mem a0 _ _).1 (List.getElem_mem hk0)
    have hfi := findIdx_eq_of_nodup (fun x y : Fin a0 × Fin a0 => x.1 == y.1 && x.2 == y.2)
      (fun x y => by simp [Prod.ext_iff]) pairs hnd k0 hk0
    have hq := hQ_eq.2 pairs[k0].1 pairs[k0].2 hpk_le
    have h0v : ∀ v, quadFormOfMat ρ qMat v = 0 := fun v => by rw [hc v, hc0, zero_mul]
    have hkEq : (⟨pairs.findIdx (fun p => p.1 == pairs[k0].1 && p.2 == pairs[k0].2),
        List.findIdx_lt_length.2 ⟨(pairs[k0].1, pairs[k0].2), (pairsOrth_mem a0 _ _).2 hpk_le, by simp⟩⟩ : Fin M) = ⟨k0, hk0⟩ :=
      Fin.ext hfi
    rw [hkEq] at hq
    have he0 : e ⟨cVec.getD k0 ops.zero⟩ = 0 := by
      rw [← hq]; split_ifs
      · exact h0v _
      · rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, h0v, h0v, h0v]; ring
    exact hck0 (congrArg FFCarrier.val (e.injective (he0.trans (map_zero e).symm)))
  have hrank : matRank ops a0 (polarRows ops a0 qMat) = a0 := (matRank_full_iff ops hOps _).2 fun w hw => by
    have hpol0 : ∀ i : Fin a0, QuadraticMap.polarBilin Q (Pi.single i 1) (fun j => e (w j)) = 0 := fun i => by
      have hrow := congrArg e (hw _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))
      rw [map_zero, map_sum] at hrow
      have hQpol : QuadraticMap.polarBilin (quadFormOfMat ρ qMat) (Pi.single i 1) (fun j => e (w j)) = 0 := by
        rw [polarBilin_quadFormOfMat_apply ops hOps e qMat i (fun j => e (w j)), ← hrow]
        exact Finset.sum_congr rfl fun j _ => by rw [getD_ofFn, map_mul]
      have hsc : QuadraticMap.polarBilin (quadFormOfMat ρ qMat) (Pi.single i 1) (fun j => e (w j)) =
          c * QuadraticMap.polarBilin Q (Pi.single i 1) (fun j => e (w j)) := by
        simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hc]; ring
      rw [hsc] at hQpol; exact (mul_eq_zero.1 hQpol).resolve_left hcne
    have hall : ∀ v, QuadraticMap.polarBilin Q v (fun j => e (w j)) = 0 := fun v => by
      have hv : ∑ i : Fin a0, v i • (Pi.single i 1 : Fin a0 → GaloisField p fDeg) = v := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [← hv, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, LinearMap.smul_apply, hpol0 i, smul_zero]
    have hw0 := hQnd.2 _ hall
    funext j; exact e.injective ((congrFun hw0 j).trans (map_zero e).symm)
  refine ⟨qMat, ?_⟩
  unfold solveOrthForm?; dsimp only
  have hlen_ne : ¬((List.foldl (insertRREF ops M) [] rowsList).length != M - 1) = true := by
    simp only [bne_iff_ne, not_not]; exact hpLen
  have hnz_ok : ¬(!(List.range M).any fun k => cVec.getD k ops.zero != ops.zero) = true := by
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, bne_iff_ne, not_not, not_forall]
    exact ⟨k0, hk0, hck0⟩
  have hz_ok : ¬(Z.any fun z => evalQuadMat ops a0 qMat (coord z) != ops.zero) = true := by
    simp only [List.any_eq_true, bne_iff_ne, not_exists, not_and, not_not]
    exact hZ0
  have hrk_ok : ¬(matRank ops a0 (polarRows ops a0 qMat) != a0) = true := by
    simp only [bne_iff_ne, not_not]; exact hrank
  rw [ite_eq_right (fun h => absurd (beq_iff_eq.1 h) hMpos.ne'), hpivEq,
    ite_eq_right hlen_ne, hcVec]
  dsimp only
  rw [ite_eq_right hnz_ok, ite_eq_right hz_ok, ite_eq_right hrk_ok]

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
