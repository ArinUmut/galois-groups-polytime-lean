import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundTensor
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundSlice

/-!
# Soundness of `c2RecoverPolarForm` and `c2CheckPolarInN1`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

private def c2CheckPolar_vecAOf {p f₀ dQ a₀ b : ℕ} (F : C2FQFieldData p dQ)
    (u : Fin a₀ → Fin b → Fin dQ → ZMod p) : Option (Fin a₀ → Fin dQ → ZMod p) :=
  let fqBasis := c2FQSubBasis p dQ f₀ F
  let inSmallSub (x : Fin dQ → ZMod p) : Bool := (c2CoordsInBasisZMod p dQ fqBasis x).isSome
  let isRank1 : Bool :=
    match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (u i m)) with
    | none => false
    | some m0 => (List.finRange b).all fun m =>
        if (List.finRange a₀).all fun i => c2IsZeroQ (u i m) then true
        else match (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i m0)) with
          | none => false
          | some i0 =>
            let ratio := c2FQMul F (u i0 m) (c2FQInv F (u i0 m0))
            inSmallSub ratio && (List.finRange a₀).all fun i =>
              let prod := c2FQMul F ratio (u i m0); (List.finRange dQ).all fun k => prod k == u i m k
  if !isRank1 then none
  else ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (u i m))).map fun m0 i => u i m0

private def c2CheckPolar_isPerpSp {n p e f₀ dQ a₀ b : ℕ} (F : C2FQFieldData p dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (Bmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p) (t : Fin 3 ↪ Fin n) : Bool :=
  let u := toTensor (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k))
  let v := toTensor (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k))
  match c2CheckPolar_vecAOf (f₀ := f₀) F u, c2CheckPolar_vecAOf (f₀ := f₀) F v with
  | some ua, some va =>
    let val : Fin dQ → ZMod p :=
      ∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (ua i) (Bmat i j)) (va j)
    c2IsZeroQ val
  | _, _ => false

private lemma c2CheckPolarInN1_sp_eq {n p e f₀ dQ a₀ b : ℕ} (F : C2FQFieldData p dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n)))
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (Bmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p) :
    c2CheckPolarInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor
      { xType := .sp, spB := some Bmat, suH := none, omegaQ := none } =
    orb3.all (fun B => match B with
      | [] => true
      | t0 :: _ =>
        B.all fun t => c2CheckPolar_isPerpSp (f₀ := f₀) F vecIdx idxVec toTensor Bmat t ==
          c2CheckPolar_isPerpSp (f₀ := f₀) F vecIdx idxVec toTensor Bmat t0) := rfl

private def c2CheckPolar_isSingOrth {n p e f₀ dQ a₀ b : ℕ} (F : C2FQFieldData p dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (Qmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p) (t : Fin 3 ↪ Fin n) : Bool :=
  let qPairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)
  let u := toTensor (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k))
  match c2CheckPolar_vecAOf (f₀ := f₀) F u with
  | some ua =>
    let val : Fin dQ → ZMod p :=
      qPairs.foldl (fun acc ⟨j, k⟩ =>
        let term := c2FQMul F (Qmat j k) (c2FQMul F (ua j) (ua k))
        fun m => acc m + term m) (fun _ => 0)
    c2IsZeroQ val
  | none => false

private lemma c2CheckPolarInN1_orth_eq {n p e f₀ dQ a₀ b : ℕ} (F : C2FQFieldData p dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n)))
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (Qmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p) :
    c2CheckPolarInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor
      { xType := .orth, spB := none, suH := none, omegaQ := some Qmat } =
    orb3.all (fun B => match B with
      | [] => true
      | t0 :: _ =>
        B.all fun t => c2CheckPolar_isSingOrth (f₀ := f₀) F vecIdx idxVec toTensor Qmat t ==
          c2CheckPolar_isSingOrth (f₀ := f₀) F vecIdx idxVec toTensor Qmat t0) := rfl

open scoped Polynomial LinearAlgebra.Projectivization
open IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

private lemma c2RecoverPolar_orth_sound
    {f : ℤ[X]} {ℓ : Labelling f}
    {p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime] (ha0 : 3 ≤ a₀) (hb : 2 ≤ b)
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heSmul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {vecIdx : Fin f.natDegree → Fin e → ZMod p}
    {idxVec : (Fin e → ZMod p) → Fin f.natDegree}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    {orb3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    (horb3_spec : ∀ t₁ t₂ : Fin 3 ↪ Fin f.natDegree,
      (∃ B ∈ orb3, t₁ ∈ B ∧ t₂ ∈ B) ↔ ∃ g ∈ GalLab f ℓ, t₁.trans g.toEmbedding = t₂)
    {src0 : Fin f.natDegree}
    {r0 a0 : List (Fin f.natDegree)} {saBig : List (List (Fin f.natDegree))}
    (hr0_sub : ∀ x ∈ r0, x ∈ a0 ∧ x ≠ src0)
    (hsaBig_sub : ∀ C ∈ saBig, ∀ v ∈ C, v ∈ r0)
    {coordsA : Fin f.natDegree → Fin a₀ → Fin dQ → ZMod p}
    {toTensor : Fin f.natDegree → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    (hι_mat : letI := alg; ∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
      (c2MatTensorEquiv a₀ b).symm (ι v) i m = eF (toTensor (idxVec v) i m))
    (hWsplit : letI := alg; ∀ g : GalLab f ℓ,
      let L : Perm (TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)) :=
        ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ)
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
        (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
        (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, L (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    (hvecAOf_tmul : letI := alg; ∀ (u : Fin a₀ → GaloisField p dQ) (w : Fin b → GaloisField p f₀),
      u ≠ 0 → w ≠ 0 →
      ∃ (m0 : Fin b) (ua : Fin a₀ → Fin dQ → ZMod p),
        w m0 ≠ 0 ∧
        c2CheckPolar_vecAOf (f₀ := f₀) F (toTensor (idxVec (ι.symm (u ⊗ₜ[GaloisField p f₀] w)))) = some ua ∧
        ∀ i : Fin a₀, eF (ua i) = algebraMap (GaloisField p f₀) (GaloisField p dQ) (w m0) * u i)
    {solQ : Fin (a₀ * (a₀ + 1) / 2) → Fin dQ → ZMod p}
    (hqlen : ((List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)).length =
      a₀ * (a₀ + 1) / 2)
    (hqPairs_spec : ∀ (j k : Fin a₀), j.1 ≤ k.1 →
      j.1 * (2 * a₀ - j.1 + 1) / 2 + (k.1 - j.1) < a₀ * (a₀ + 1) / 2 ∧
      ((List.finRange a₀).flatMap fun r => ((List.finRange a₀).filter (r.1 ≤ ·.1)).map (r, ·))[
        j.1 * (2 * a₀ - j.1 + 1) / 2 + (k.1 - j.1)]? = some (j, k))
    (hnsQ : c2FQNullspace F (a₀ * (a₀ + 1) / 2)
      ((saBig.filterMap List.head?).map fun v (varCol : Fin (a₀ * (a₀ + 1) / 2)) =>
        match ((List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·))[varCol.1]? with
        | none => fun _ => 0
        | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)) = [solQ])
    (Qmat : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p))
    (hQmat_def : Qmat = fun j k =>
      if j.1 ≤ k.1 then
        let idx := j.1 * (2 * a₀ - j.1 + 1) / 2 + (k.1 - j.1)
        if h : idx < a₀ * (a₀ + 1) / 2 then solQ ⟨idx, h⟩ else fun _ => 0
      else fun _ => 0)
    (hdetQ_nz : ¬ c2IsZeroQ (c2FQDet F a₀ (fun j k =>
      if j == k then fun m => (2 : ZMod p) * Qmat j j m
      else if j.1 < k.1 then Qmat j k else Qmat k j)) = true)
    (hokSing : (a0.all fun v => v == src0 ||
      (c2IsZeroQ (((List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)).foldl
        (fun acc ⟨j, k⟩ =>
          let term := c2FQMul F (Qmat j k) (c2FQMul F (coordsA v j) (coordsA v k))
          fun m => acc m + term m) (fun _ => 0)) == r0.any (· == v))) = true)
    (hchk : c2CheckPolarInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor
      { xType := .orth, spB := none, suH := none, omegaQ := some Qmat } = true) :
    letI := alg
    let K_q := GaloisField p f₀
    let K_Q := GaloisField p dQ
    let A := Fin a₀ → K_Q
    let B := Fin b → K_q
    let vecA : Fin f.natDegree → A := fun x i => eF (coordsA x i)
    ∃ Q : QuadraticForm K_Q A,
      (QuadraticMap.polarBilin Q).Nondegenerate ∧
      (∀ u, Q u = ∑ i : Fin a₀, ∑ j : Fin a₀, if i.1 ≤ j.1 then eF (Qmat i j) * u i * u j else 0) ∧
      (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0 ∧ Q (vecA x) = 0) ∧
      ∀ g : GalLab f ℓ,
        let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
        ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaOV K_Q A Q ∧
          ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := by
  classical
  letI := alg
  let K_q := GaloisField p f₀
  let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q
  let B := Fin b → K_q
  let vecA : Fin f.natDegree → A := fun x i => eF (coordsA x i)
  let w0 : B := Pi.single ⟨0, by omega⟩ 1
  have hinj_idx : Function.Injective idxVec := fun u v h => by simpa [hiv] using congrArg vecIdx h
  let reps := saBig.filterMap List.head?
  let nQVars := a₀ * (a₀ + 1) / 2
  let qVarIdx : ℕ → ℕ → ℕ := fun j k => j * (2 * a₀ - j + 1) / 2 + (k - j)
  let qPairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)
  let polarB : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
    if j == k then fun m => (2 : ZMod p) * Qmat j j m
    else if j.1 < k.1 then Qmat j k else Qmat k j
  have hqnd : qPairs.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun r _ => ((List.nodup_finRange a₀).filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
    exact (List.nodup_finRange a₀).pairwise_of_forall_ne fun r₁ _ r₂ _ hne =>
      List.disjoint_iff_ne.2 fun _ h1 _ h2 => by
        rcases List.mem_map.1 h1 with ⟨_, _, rfl⟩; rcases List.mem_map.1 h2 with ⟨_, _, rfl⟩
        exact fun heq => hne (Prod.mk.inj heq).1
  let B_up : LinearMap.BilinForm K_Q A :=
    LinearMap.mk₂ K_Q (fun u v => ∑ i : Fin a₀, ∑ j : Fin a₀,
        (if i.1 ≤ j.1 then eF (Qmat i j) else 0) * u i * v j)
      (fun u₁ u₂ v => by simp [A, mul_add, add_mul, Finset.sum_add_distrib])
      (fun c u v => by simp only [A, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
      (fun u v₁ v₂ => by simp [A, mul_add, Finset.sum_add_distrib])
      (fun c u v => by simp only [A, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  let Q : QuadraticForm K_Q A := B_up.toQuadraticMap
  have hQ_eq : ∀ u : A, Q u = ∑ i : Fin a₀, ∑ j : Fin a₀, if i.1 ≤ j.1 then eF (Qmat i j) * u i * u j else 0 := fun u => by
    change ∑ i : Fin a₀, ∑ j : Fin a₀, (if i.1 ≤ j.1 then eF (Qmat i j) else 0) * u i * u j = _
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hpolB_eq : ∀ u v : A, QuadraticMap.polarBilin Q u v =
      ∑ i : Fin a₀, ∑ j : Fin a₀, eF (polarB i j) * u i * v j := fun u v => by
    have h1 : QuadraticMap.polarBilin Q u v = B_up u v + B_up v u := by
      change Q (u + v) - Q u - Q v = B_up u v + B_up v u
      change B_up (u + v) (u + v) - B_up u u - B_up v v = B_up u v + B_up v u
      simp only [map_add, LinearMap.add_apply]; ring
    rw [h1]
    change (∑ i : Fin a₀, ∑ j : Fin a₀, (if i.1 ≤ j.1 then eF (Qmat i j) else 0) * u i * v j) +
        (∑ i : Fin a₀, ∑ j : Fin a₀, (if i.1 ≤ j.1 then eF (Qmat i j) else 0) * v i * u j) = _
    rw [Finset.sum_comm (f := fun i j => (if i.1 ≤ j.1 then eF (Qmat i j) else 0) * v i * u j),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [polarB, beq_self_eq_true, ↓reduceIte, le_refl]
      rw [heSmul 2 (Qmat i i)]; simp only [map_ofNat]; ring
    · rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · simp only [polarB, beq_iff_eq, hij, ↓reduceIte, hlt, le_of_lt hlt, not_le.2 hlt]; ring
      · simp only [polarB, beq_iff_eq, hij, ↓reduceIte, not_lt.2 (le_of_lt hgt),
          not_le.2 hgt, le_of_lt hgt]; ring
  have hpol_symm : ∀ u v : A, QuadraticMap.polarBilin Q u v = QuadraticMap.polarBilin Q v u := fun u v => by
    simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  have hQ_sepL : ∀ u : A, (∀ v : A, QuadraticMap.polarBilin Q u v = 0) → u = 0 := fun u hu => by
    by_contra hu0
    have horth : ∀ i : Fin a₀, ∑ j : Fin a₀, eF (polarB i j) * u j = 0 := fun i => by
      have hi := hu (Pi.single i 1)
      rw [hpol_symm, hpolB_eq] at hi
      rw [Finset.sum_eq_single i (fun r _ hr => Finset.sum_eq_zero fun j _ => by
        have h0 : (Pi.single i (1 : K_Q) : A) r = 0 := Pi.single_eq_of_ne hr 1
        rw [h0, mul_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)] at hi
      have h1 : (Pi.single i (1 : K_Q) : A) i = 1 := Pi.single_eq_same i 1
      simpa [h1] using hi
    exact hdetQ_nz (c2FQDet_zero_of_orth he0 he1 heAdd heMul heInv hu0 horth)
  have hQ_nd : (QuadraticMap.polarBilin Q).Nondegenerate :=
    ⟨hQ_sepL, fun v hv => hQ_sepL v fun u => by rw [hpol_symm]; exact hv u⟩
  have hevalQ_eq : ∀ v : Fin a₀ → Fin dQ → ZMod p,
      eF (qPairs.foldl (fun acc pr =>
        let term := c2FQMul F (Qmat pr.1 pr.2) (c2FQMul F (v pr.1) (v pr.2))
        fun m => acc m + term m) (fun _ => 0)) = Q (fun i => eF (v i)) := by
    intro v
    have hfold_sum : ∀ (l : List (Fin a₀ × Fin a₀)) (init : Fin dQ → ZMod p),
        eF (l.foldl (fun acc pr =>
          let term := c2FQMul F (Qmat pr.1 pr.2) (c2FQMul F (v pr.1) (v pr.2))
          fun m => acc m + term m) init) =
        eF init + (l.map fun pr => eF (Qmat pr.1 pr.2) * eF (v pr.1) * eF (v pr.2)).sum := by
      intro l; induction l with
      | nil => intro init; simp
      | cons pr tl ih =>
        intro init; rw [List.foldl_cons, ih, heAdd, heMul, heMul, List.map_cons, List.sum_cons]; ring
    rw [hfold_sum, he0, zero_add, hQ_eq]
    rw [← List.sum_toFinset _ hqnd]
    have hdom : qPairs.toFinset = (Finset.univ.sigma fun i : Fin a₀ => Finset.univ.filter fun j : Fin a₀ => i.1 ≤ j.1).image
        (fun p => (p.1, p.2)) := by
      ext ⟨i, j⟩; simp [qPairs]
    rw [hdom, Finset.sum_image (fun p₁ _ p₂ _ h => by rcases p₁ with ⟨a1, b1⟩; rcases p₂ with ⟨a2, b2⟩; cases h; rfl)]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  have hr0_sing : ∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0 ∧ Q (vecA x) = 0 := by
    intro x hx
    have h1 := List.all_eq_true.1 hokSing x hx
    by_cases hxs : x = src0
    · rw [hxs]; exact ⟨fun hr => absurd rfl (hr0_sub src0 hr).2, fun h => absurd rfl h.1⟩
    · simp only [Bool.or_eq_true, beq_iff_eq, hxs, false_or] at h1
      have h2 := hevalQ_eq (coordsA x)
      constructor
      · intro hr
        have hmem_any : r0.any (· == x) = true := List.any_eq_true.2 ⟨x, hr, beq_self_eq_true x⟩
        rw [hmem_any] at h1
        exact ⟨hxs, h2.symm.trans ((c2IsZeroQ_iff he0 _).1 h1)⟩
      · rintro ⟨_, hQx⟩
        have hzeroQ : c2IsZeroQ _ = true := (c2IsZeroQ_iff he0 _).2 (h2.trans hQx)
        rw [hzeroQ] at h1
        obtain ⟨y, hy, hyx⟩ := List.any_eq_true.1 h1.symm
        exact (beq_iff_eq.1 hyx) ▸ hy
  let isSingOrth : (Fin 3 ↪ Fin f.natDegree) → Bool :=
    c2CheckPolar_isSingOrth (f₀ := f₀) F vecIdx idxVec toTensor Qmat
  have hchk_orth : ∀ B ∈ orb3, ∀ hd tl, B = hd :: tl → ∀ t ∈ B, isSingOrth t = isSingOrth hd := by
    rw [c2CheckPolarInN1_orth_eq] at hchk
    intro B hB hd tl hBeq t ht
    have h1 := List.all_eq_true.1 hchk B hB; rw [hBeq] at h1
    exact beq_iff_eq.1 (List.all_eq_true.1 h1 t (hBeq ▸ ht))
  refine ⟨Q, hQ_nd, hQ_eq, hr0_sing, fun g => ?_⟩
  obtain ⟨σ, σB, gA, gB, hσc, hgA_add, hgA_smul, hgB_add, hgB_smul, hL_tmul⟩ := hWsplit g
  have hgA0 : gA 0 = 0 := by
    have h0 := hgA_add 0 0; rw [add_zero] at h0
    exact (add_left_cancel (a := gA 0) (by rw [add_zero]; exact h0)).symm
  have hgB0 : gB 0 = 0 := by
    have h0 := hgB_add 0 0; rw [add_zero] at h0
    exact (add_left_cancel (a := gB 0) (by rw [add_zero]; exact h0)).symm
  have hw0_nz : w0 ≠ 0 := fun h => (one_ne_zero (α := K_q)) (by have h0 := congrFun h ⟨0, by omega⟩; simpa [B, w0] using h0)
  have hgw0_nz : gB w0 ≠ 0 := fun h => hw0_nz (gB.injective (h.trans hgB0.symm))
  have hpres_sing : ∀ u : A, Q u = 0 → Q (gA u) = 0 := by
    intro u hQu
    by_cases hu : u = 0
    · subst hu; rw [hgA0, map_zero]
    · obtain ⟨v, hv, huv⟩ : ∃ v : A, v ≠ 0 ∧ u ≠ v := by
        by_cases hu0 : u = Pi.single ⟨0, by omega⟩ 1
        · exact ⟨Pi.single ⟨1, by omega⟩ 1,
            fun h => (one_ne_zero (α := K_Q)) (by have h0 := congrFun h ⟨1, by omega⟩; simpa [A] using h0),
            fun h => (one_ne_zero (α := K_Q)) (by rw [hu0] at h; have h0 := congrFun h ⟨0, by omega⟩; simpa [A] using h0)⟩
        · exact ⟨Pi.single ⟨0, by omega⟩ 1,
            fun h => (one_ne_zero (α := K_Q)) (by have h0 := congrFun h ⟨0, by omega⟩; simpa [A] using h0), hu0⟩
      let xu := idxVec (ι.symm (u ⊗ₜ[K_q] w0))
      let xv := idxVec (ι.symm (v ⊗ₜ[K_q] w0))
      have ht_inj : Function.Injective ![idxVec 0, xu, xv] := fun i j hij => by
        have hne_u : u ⊗ₜ[K_q] w0 ≠ 0 := fun h => by
          obtain ⟨r, hr⟩ : ∃ r, u r ≠ 0 := by by_contra hh; push Not at hh; exact hu (funext hh)
          have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) r) ⟨0, by omega⟩
          rw [c2MatTensorEquiv_symm_tmul, map_zero] at this; simp [w0] at this; exact hr this
        have hne_v : v ⊗ₜ[K_q] w0 ≠ 0 := fun h => by
          obtain ⟨r, hr⟩ : ∃ r, v r ≠ 0 := by by_contra hh; push Not at hh; exact hv (funext hh)
          have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) r) ⟨0, by omega⟩
          rw [c2MatTensorEquiv_symm_tmul, map_zero] at this; simp [w0] at this; exact hr this
        have hne_uv : u ⊗ₜ[K_q] w0 ≠ v ⊗ₜ[K_q] w0 := fun h => huv (funext fun r => by
          have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) r) ⟨0, by omega⟩
          rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at this; simpa [w0] using this)
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hij
        · rfl
        · exfalso; exact hne_u (ι.symm.injective ((hinj_idx hij).symm.trans (map_zero _).symm))
        · exfalso; exact hne_v (ι.symm.injective ((hinj_idx hij).symm.trans (map_zero _).symm))
        · exfalso; exact hne_u (ι.symm.injective ((hinj_idx hij).trans (map_zero _).symm))
        · rfl
        · exfalso; exact hne_uv (ι.symm.injective (hinj_idx hij))
        · exfalso; exact hne_v (ι.symm.injective ((hinj_idx hij).trans (map_zero _).symm))
        · exfalso; exact hne_uv (ι.symm.injective (hinj_idx hij).symm)
        · rfl
      let tr0 : Fin 3 ↪ Fin f.natDegree := ⟨![idxVec 0, xu, xv], ht_inj⟩
      obtain ⟨B_orb, hB_orb, htr0, htr1⟩ := (horb3_spec tr0 (tr0.trans g.1.toEmbedding)).2 ⟨g.1, g.2, rfl⟩
      obtain ⟨m1, ua1, hm1_nz, hua1_eq, hua1_eF⟩ := hvecAOf_tmul u w0 hu hw0_nz
      have hp0 : isSingOrth tr0 = true := by
        dsimp only [isSingOrth, c2CheckPolar_isSingOrth]
        have hd1 : idxVec (fun k => vecIdx (tr0 1) k - vecIdx (tr0 0) k) = xu := by simp [tr0, xu, hiv]
        rw [hd1, hua1_eq]
        refine (c2IsZeroQ_iff he0 _).2 ?_
        rw [hevalQ_eq]
        have hsm : (fun i => eF (ua1 i)) = algebraMap K_q K_Q (w0 m1) • u := funext fun i => hua1_eF i
        rw [hsm, QuadraticMap.map_smul, hQu, smul_zero]
      have hp1 := c2OrbConstancy _ hchk_orth hB_orb htr0 htr1 hp0
      dsimp only [isSingOrth, c2CheckPolar_isSingOrth] at hp1
      have hgAu_nz : gA u ≠ 0 := fun h => hu (gA.injective (h.trans hgA0.symm))
      obtain ⟨m1', ua2, hm1'_nz, hua2_eq, hua2_eF⟩ := hvecAOf_tmul (gA u) (gB w0) hgAu_nz hgw0_nz
      have hgd1 : idxVec (fun k => vecIdx ((tr0.trans g.1.toEmbedding) 1) k - vecIdx ((tr0.trans g.1.toEmbedding) 0) k) =
          idxVec (ι.symm (gA u ⊗ₜ[K_q] gB w0)) := by
        congr 1; change c2LinPartHom hvi hiv hAGL g (ι.symm (u ⊗ₜ[K_q] w0)) = ι.symm (gA u ⊗ₜ[K_q] gB w0)
        exact ι.injective (by simpa [AddEquiv.apply_symm_apply] using hL_tmul u w0)
      rw [hgd1, hua2_eq] at hp1
      have hz1 := (c2IsZeroQ_iff he0 _).1 hp1
      rw [hevalQ_eq] at hz1
      have hsm : (fun i => eF (ua2 i)) = algebraMap K_q K_Q (gB w0 m1') • gA u := funext fun i => hua2_eF i
      rw [hsm, QuadraticMap.map_smul, smul_eq_mul] at hz1
      exact (mul_eq_zero.1 hz1).resolve_left (mul_ne_zero ((map_ne_zero _).2 hm1'_nz) ((map_ne_zero _).2 hm1'_nz))
  have hbij_surj : ∀ varCol : Fin nQVars,
      ∃ p, ∃ hp : p ∈ (Finset.univ.sigma fun i : Fin a₀ => Finset.univ.filter fun j : Fin a₀ => i.1 ≤ j.1),
        (⟨qVarIdx p.1.1 p.2.1, (hqPairs_spec p.1 p.2 (by simpa [Finset.mem_sigma] using hp)).1⟩ : Fin nQVars) = varCol := fun varCol => by
    have hlt : varCol.1 < qPairs.length := hqlen.symm ▸ varCol.2
    let pr := qPairs[varCol.1]'hlt
    have hmem : pr ∈ qPairs := List.getElem_mem hlt
    have hle : pr.1.1 ≤ pr.2.1 := by
      simp [qPairs] at hmem; rcases hmem with ⟨a, b, hab, heq⟩; rw [← heq]; exact hab
    refine ⟨⟨pr.1, pr.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩⟩, Fin.ext ?_⟩
    have h2 := (hqPairs_spec pr.1 pr.2 hle).2
    rw [List.getElem?_eq_getElem (hqlen.symm ▸ (hqPairs_spec pr.1 pr.2 hle).1)] at h2
    exact hqnd.getElem_inj_iff.1 (Option.some.inj h2)
  let qCoeff : Fin nQVars → K_Q := fun varCol =>
    match qPairs[varCol.1]? with
    | none => 0
    | some (j, k) =>
      if j = k then σ.symm (Q (gA (Pi.single j 1)))
      else σ.symm (QuadraticMap.polarBilin Q (gA (Pi.single j 1)) (gA (Pi.single k 1)))
  have hQ'_eval : ∀ u : A,
      σ.symm (Q (gA u)) = ∑ varCol : Fin nQVars,
        (match qPairs[varCol.1]? with | none => 0 | some (j, k) => u j * u k) * qCoeff varCol := by
    intro u
    have hu_sum : gA u = ∑ i : Fin a₀, σ (u i) • gA (Pi.single i 1) := by
      have hdecomp : u = ∑ i : Fin a₀, u i • Pi.single i (1 : K_Q) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hadd_sum : ∀ s : Finset (Fin a₀), gA (∑ i ∈ s, u i • Pi.single i 1) =
          ∑ i ∈ s, σ (u i) • gA (Pi.single i 1) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [hgA0]
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hgA_add, hgA_smul, ih]
      conv_lhs => rw [hdecomp]
      exact hadd_sum Finset.univ
    rw [hu_sum, c2Quad_sum_finset, map_add, map_sum, map_sum]
    simp_rw [map_sum, map_mul, RingEquiv.symm_apply_apply]
    have hpair_sum : (∑ varCol : Fin nQVars,
        (match qPairs[varCol.1]? with | none => 0 | some (j, k) => u j * u k) * qCoeff varCol) =
        ∑ i : Fin a₀, ∑ j ∈ Finset.univ.filter (fun j : Fin a₀ => i.1 ≤ j.1),
          u i * u j * (if i = j then σ.symm (Q (gA (Pi.single i 1)))
            else σ.symm (QuadraticMap.polarBilin Q (gA (Pi.single i 1)) (gA (Pi.single j 1)))) := by
      rw [Finset.sum_sigma']
      symm
      refine Finset.sum_bij (fun p hp => ⟨qVarIdx p.1.1 p.2.1,
          (hqPairs_spec p.1 p.2 (by simpa [Finset.mem_sigma] using hp)).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h => by
          have h1 := (hqPairs_spec p₁.1 p₁.2 (by simpa [Finset.mem_sigma] using hp₁)).2
          have h2 := (hqPairs_spec p₂.1 p₂.2 (by simpa [Finset.mem_sigma] using hp₂)).2
          have hidx : p₁.1.1 * (2 * a₀ - p₁.1.1 + 1) / 2 + (p₁.2.1 - p₁.1.1) =
              p₂.1.1 * (2 * a₀ - p₂.1.1 + 1) / 2 + (p₂.2.1 - p₂.1.1) := congrArg Fin.val h
          rw [hidx] at h1
          have hpeq := Option.some.inj (h1.symm.trans h2)
          cases p₁; cases p₂; cases hpeq; rfl)
        (fun varCol _ => hbij_surj varCol)
        (fun p hp => by
          have hle : p.1.1 ≤ p.2.1 := by simpa [Finset.mem_sigma] using hp
          dsimp only [qCoeff, qVarIdx, qPairs]; rw [(hqPairs_spec p.1 p.2 hle).2])
    rw [hpair_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit_i : Finset.univ.filter (fun j : Fin a₀ => i.1 ≤ j.1) =
        insert i (Finset.univ.filter (fun j : Fin a₀ => i.1 < j.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; rcases eq_or_lt_of_le h with h1 | h2
        · exact Or.inl (Fin.ext h1.symm)
        · exact Or.inr h2
      · rintro (rfl | h)
        · exact le_rfl
        · exact le_of_lt h
    rw [hsplit_i, Finset.sum_insert (by simp), if_pos rfl]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [if_neg (fun h => by subst h; exact lt_irrefl _ hj)]
  have hqCoeff_orth : ∀ row ∈ (reps.map fun v (varCol : Fin nQVars) =>
      match qPairs[varCol.1]? with | none => fun _ => 0 | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)),
      ∑ varCol : Fin nQVars, eF (row varCol) * qCoeff varCol = 0 := by
    intro row hrow
    rcases List.mem_map.1 hrow with ⟨v, hv_rep, rfl⟩
    obtain ⟨C, hC_sa, hC_hd⟩ := List.mem_filterMap.1 hv_rep
    have hv_r0 : v ∈ r0 := hsaBig_sub C hC_sa v (List.mem_of_head? hC_hd)
    have hQv : Q (vecA v) = 0 := ((hr0_sing v (hr0_sub v hv_r0).1).1 hv_r0).2
    have hQgAv : Q (gA (vecA v)) = 0 := hpres_sing (vecA v) hQv
    have heval := hQ'_eval (vecA v)
    rw [hQgAv, map_zero] at heval
    rw [heval]
    refine Finset.sum_congr rfl fun varCol _ => ?_
    cases hq : qPairs[varCol.1]? with
    | none => simp [hq, he0]
    | some pr => simp [hq, heMul, vecA]
  obtain ⟨_, _, hspanQ⟩ := c2FQNullspace_singleton_spec he0 he1 heAdd heMul heInv _ hnsQ
  obtain ⟨c, hc_eq⟩ := hspanQ qCoeff hqCoeff_orth
  have hQ'_c : ∀ u : A, σ.symm (Q (gA u)) = c * Q u := fun u => by
    rw [hQ'_eval u, hQ_eq u]
    have hsum_eq : ∑ varCol : Fin nQVars,
        (match qPairs[varCol.1]? with | none => 0 | some (j, k) => u j * u k) * qCoeff varCol =
        c * ∑ varCol : Fin nQVars,
          (match qPairs[varCol.1]? with | none => 0 | some (j, k) => u j * u k) * eF (solQ varCol) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun varCol _ => by rw [hc_eq varCol]; ring
    rw [hsum_eq]; congr 1
    rw [show ∑ i : Fin a₀, ∑ j : Fin a₀, (if i.1 ≤ j.1 then eF (Qmat i j) * u i * u j else 0) =
        ∑ i : Fin a₀, ∑ j ∈ Finset.univ.filter (fun j : Fin a₀ => i.1 ≤ j.1), eF (Qmat i j) * u i * u j from
      Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm, Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p hp => ⟨qVarIdx p.1.1 p.2.1,
        (hqPairs_spec p.1 p.2 (by simpa [Finset.mem_sigma] using hp)).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h => by
        have h1 := (hqPairs_spec p₁.1 p₁.2 (by simpa [Finset.mem_sigma] using hp₁)).2
        have h2 := (hqPairs_spec p₂.1 p₂.2 (by simpa [Finset.mem_sigma] using hp₂)).2
        have hidx : p₁.1.1 * (2 * a₀ - p₁.1.1 + 1) / 2 + (p₁.2.1 - p₁.1.1) =
            p₂.1.1 * (2 * a₀ - p₂.1.1 + 1) / 2 + (p₂.2.1 - p₂.1.1) := congrArg Fin.val h
        rw [hidx] at h1
        have hpeq := Option.some.inj (h1.symm.trans h2)
        cases p₁; cases p₂; cases hpeq; rfl)
      (fun varCol _ => hbij_surj varCol)
      (fun p hp => by
        have hle : p.1.1 ≤ p.2.1 := by simpa [Finset.mem_sigma] using hp
        have hlt := (hqPairs_spec p.1 p.2 hle).1
        have hq := (hqPairs_spec p.1 p.2 hle).2
        have hmatch : (match qPairs[qVarIdx p.1.1 p.2.1]? with | none => (0 : K_Q) | some (j, k) => u j * u k) = u p.1 * u p.2 := by
          dsimp only [qVarIdx, qPairs]; rw [hq]
        dsimp only [qVarIdx, qPairs] at hmatch ⊢
        rw [hQmat_def]; dsimp only
        rw [if_pos hle, dif_pos hlt, hmatch]; ring)
  have hc_nz : c ≠ 0 := fun h0 => by
    have hQ0 : ∀ u : A, Q u = 0 := fun u => by
      have h1 := hQ'_c (gA.symm u); rw [h0, zero_mul, Equiv.apply_symm_apply] at h1
      exact σ.symm.injective (h1.trans (map_zero _).symm)
    have hpol0 : ∀ u v : A, QuadraticMap.polarBilin Q u v = 0 := fun u v => by
      change Q (u + v) - Q u - Q v = 0; simp [hQ0]
    exact (one_ne_zero (α := K_Q)) (by
      have h1 := hQ_nd.2 (Pi.single ⟨0, by omega⟩ 1) (fun v => hpol0 v _)
      have h0 := congrFun h1 ⟨0, by omega⟩
      simpa [A] using h0)
  refine ⟨gA, gB, ⟨⟨σ, hgA_add, hgA_smul⟩, σ, σ c, (map_ne_zero σ).2 hc_nz, hgA_smul, fun u => ?_⟩, hL_tmul⟩
  have h1 := congrArg σ (hQ'_c u); simpa [map_mul] using h1

/-- Soundness of `c2RecoverPolarForm` + `c2CheckPolarInN1` across all 4 types (`.sl`, `.sp`, `.su`, `.orth`). -/
lemma c2RecoverPolar_and_check_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime] (hdQ : 1 ≤ dQ) (ha0 : 3 ≤ a₀) (hb : 2 ≤ b)
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heSmul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x)
    (heFrob : ∀ x k, eF (c2FQFrob F x k) = (eF x) ^ (p ^ k))
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (hSub : letI := alg; ∀ v : Fin dQ → ZMod p,
      (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) v).isSome = true ↔
        eF v ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ)))
    {vecIdx : Fin f.natDegree → Fin e → ZMod p}
    {idxVec : (Fin e → ZMod p) → Fin f.natDegree}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    {orb3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    (horb3 : orb3 = (tupleOrbBoundedP f a 3 (by decide)).run O)
    {src0 : Fin f.natDegree} (hsrc0_zero : vecIdx src0 = 0)
    {r0 a0 : List (Fin f.natDegree)} {saBig : List (List (Fin f.natDegree))}
    (ha0_nd : a0.Nodup) (hr0_nd : r0.Nodup) (hr0_sub : ∀ x ∈ r0, x ∈ a0 ∧ x ≠ src0)
    (hsaBig_sub : ∀ C ∈ saBig, ∀ v ∈ C, v ∈ r0)
    {coordsA : Fin f.natDegree → Fin a₀ → Fin dQ → ZMod p}
    {toTensor : Fin f.natDegree → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    (hι_mat : letI := alg; ∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
      (c2MatTensorEquiv a₀ b).symm (ι v) i m = eF (toTensor (idxVec v) i m))
    (ha0_coords : ∀ x ∈ a0, ∀ i : Fin a₀, eF (coordsA x i) = eF (toTensor x i ⟨0, by omega⟩))
    (ha0_full : ∀ x : Fin f.natDegree, x ∈ a0 ↔ ∀ (m : Fin b), m.1 ≠ 0 → ∀ i : Fin a₀, eF (toTensor x i m) = 0)
    (hWsplit : letI := alg; ∀ g : GalLab f ℓ,
      let L : Perm (TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)) :=
        ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ)
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
        (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
        (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, L (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    {polar : C2PolarData p dQ a₀}
    (hpol : c2RecoverPolarForm F vecIdx idxVec r0 a0 saBig coordsA orb3 src0 = some polar)
    (hchk : c2CheckPolarInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor polar = true) :
    letI := alg
    let K_q := GaloisField p f₀
    let K_Q := GaloisField p dQ
    let A := Fin a₀ → K_Q
    let B := Fin b → K_q
    let vecA : Fin f.natDegree → A := fun x i => eF (coordsA x i)
    match polar.xType with
    | .sl =>
      (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0) ∧
      (∀ ui ∈ r0, ¬ ∃ B_orb ∈ orb3,
        (B_orb.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)).length =
          (p ^ dQ) ^ (a₀ - 1) - p ^ dQ ∧
        ∃ i : Fin a₀, vecA ui = Pi.single i 1)
    | .sp =>
      (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0) ∧
      ∃ Bmat, polar.spB = some Bmat ∧
        ∃ Bform : LinearMap.BilinForm K_Q A,
          Bform.IsAlt ∧ Bform.Nondegenerate ∧
          (∀ u v, Bform u v = ∑ i : Fin a₀, ∑ j : Fin a₀, u i * eF (Bmat i j) * v j) ∧
          ∀ g : GalLab f ℓ,
            let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
            ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaSp K_Q A Bform ∧
              ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w
    | .su =>
      ∃ Hmat, polar.suH = some Hmat ∧
        ∃ (f_u : ℕ) (σ₀ : K_Q ≃+* K_Q),
          dQ = 2 * f_u ∧ 1 ≤ f_u ∧ σ₀.symm = σ₀ ∧ σ₀ ≠ RingEquiv.refl _ ∧
          (∀ x, σ₀ x = x ^ (p ^ f_u)) ∧
          let H : A → A → K_Q := fun u v => ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * eF (Hmat i j) * v j
          IsHermitianForm σ₀ H ∧
          (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0 ∧ H (vecA x) (vecA x) = 0) ∧
          ∀ g : GalLab f ℓ,
            let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
            ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaUV K_Q A H ∧
              ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w
    | .orth =>
      ∃ Qmat, polar.omegaQ = some Qmat ∧
        ∃ Q : QuadraticForm K_Q A,
          (QuadraticMap.polarBilin Q).Nondegenerate ∧
          (∀ u, Q u = ∑ i : Fin a₀, ∑ j : Fin a₀, if i.1 ≤ j.1 then eF (Qmat i j) * u i * u j else 0) ∧
          (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0 ∧ Q (vecA x) = 0) ∧
          ∀ g : GalLab f ℓ,
            let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
            ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaOV K_Q A Q ∧
              ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := by
  classical
  letI := alg
  let K_q := GaloisField p f₀
  let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q
  let B := Fin b → K_q
  haveI : Fintype K_q := Fintype.ofFinite K_q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  let vecA : Fin f.natDegree → A := fun x i => eF (coordsA x i)
  have hinj_idx : Function.Injective idxVec := fun u v h => by simpa [hiv] using congrArg vecIdx h
  obtain ⟨_, horb3_spec⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
  rw [← horb3] at horb3_spec
  -- Helper: `a0` contains `src0`, and `vecA x = 0 ↔ x = src0` for `x ∈ a0`
  have hsrc0_in_a0 : src0 ∈ a0 := (ha0_full src0).2 fun m _ i => by
    have h := hι_mat 0 i m
    rw [map_zero, map_zero, ← hsrc0_zero, hvi] at h
    exact h.symm
  have hvecA_zero_iff : ∀ x ∈ a0, vecA x = 0 ↔ x = src0 := fun x hx => by
    constructor
    · intro hz
      apply (Equiv.mk vecIdx idxVec hvi hiv).injective
      change vecIdx x = vecIdx src0; rw [hsrc0_zero]
      apply ι.injective; rw [map_zero]
      apply (c2MatTensorEquiv a₀ b).symm.injective; rw [map_zero]
      ext i m
      have h := hι_mat (vecIdx x) i m; rw [hvi] at h; rw [h]
      by_cases hm0 : m.1 = 0
      · have hm' : m = ⟨0, by omega⟩ := Fin.ext hm0; rw [hm']
        rw [← ha0_coords x hx i]; exact congrFun hz i
      · exact (ha0_full x).1 hx m hm0 i
    · intro hx0; rw [hx0]; ext i
      rw [show vecA src0 i = eF (coordsA src0 i) from rfl, ha0_coords src0 hsrc0_in_a0 i]
      have h := hι_mat 0 i ⟨0, by omega⟩
      rw [map_zero, map_zero, ← hsrc0_zero, hvi] at h; exact h.symm
  -- Helper: `vecA` on `a0` surjects onto `A`, and `x ↦ u ⊗ w0` lands in `a0` with `vecA = u`
  let w0 : B := Pi.single ⟨0, by omega⟩ 1
  have hptOfA : ∀ u : A, ∃ x ∈ a0, vecA x = u ∧ ι (vecIdx x) = u ⊗ₜ[K_q] w0 := by
    intro u
    let x := idxVec (ι.symm (u ⊗ₜ[K_q] w0))
    have hιx : ι (vecIdx x) = u ⊗ₜ[K_q] w0 := by rw [hiv, AddEquiv.apply_symm_apply]
    have hx_a0 : x ∈ a0 := (ha0_full x).2 fun m hm i => by
      have h := hι_mat (vecIdx x) i m; rw [hvi, hιx, c2MatTensorEquiv_symm_tmul] at h
      have hwm : w0 m = 0 := Pi.single_eq_of_ne (M := fun _ => K_q) (fun he => hm (congrArg Fin.val he)) 1
      rw [hwm, map_zero, zero_mul] at h; exact h.symm
    refine ⟨x, hx_a0, funext fun i => ?_, hιx⟩
    rw [show vecA x i = eF (coordsA x i) from rfl, ha0_coords x hx_a0 i]
    have h := hι_mat (vecIdx x) i ⟨0, by omega⟩
    rw [hvi, hιx, c2MatTensorEquiv_symm_tmul] at h
    simpa [w0] using h.symm
  -- Helper: `vecAOf` inside `c2CheckPolarInN1` on any pure tensor `u ⊗ w` (`u ≠ 0, w ≠ 0`) yields `c • u` (`c ∈ K_q^×`)
  have hvecAOf_tmul : ∀ (u : A) (w : B), u ≠ 0 → w ≠ 0 →
      let x := idxVec (ι.symm (u ⊗ₜ[K_q] w))
      let t := toTensor x
      let fqBasis := c2FQSubBasis p dQ f₀ F
      let inSmallSub (v : Fin dQ → ZMod p) : Bool := (c2CoordsInBasisZMod p dQ fqBasis v).isSome
      let isRank1 (uM : Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
        match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (uM i m)) with
        | none => false
        | some m0 => (List.finRange b).all fun m =>
            if (List.finRange a₀).all fun i => c2IsZeroQ (uM i m) then true
            else match (List.finRange a₀).find? fun i => !(c2IsZeroQ (uM i m0)) with
              | none => false
              | some i0 =>
                let ratio := c2FQMul F (uM i0 m) (c2FQInv F (uM i0 m0))
                inSmallSub ratio && (List.finRange a₀).all fun i =>
                  let prod := c2FQMul F ratio (uM i m0); (List.finRange dQ).all fun k => prod k == uM i m k
      ∃ (m0 : Fin b) (ua : Fin a₀ → Fin dQ → ZMod p),
        w m0 ≠ 0 ∧
        (if !isRank1 t then none
         else ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (t i m))).map fun m0 i => t i m0) =
          some ua ∧
        ∀ i : Fin a₀, eF (ua i) = algebraMap K_q K_Q (w m0) * u i := by
    intro u w hu hw
    let x := idxVec (ι.symm (u ⊗ₜ[K_q] w))
    let t := toTensor x
    have ht_eF : ∀ i m, eF (t i m) = algebraMap K_q K_Q (w m) * u i := fun i m => by
      have h := hι_mat (ι.symm (u ⊗ₜ[K_q] w)) i m
      rw [AddEquiv.apply_symm_apply, c2MatTensorEquiv_symm_tmul] at h; exact h.symm
    obtain ⟨i1, hi1⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨m1, hm1⟩ : ∃ m, w m ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
    cases hm0 : (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (t i m)) with
    | none =>
      exfalso
      have hn := List.find?_eq_none.1 hm0 m1 (List.mem_finRange m1)
      have hnz : eF (t i1 m1) ≠ 0 := by rw [ht_eF]; exact mul_ne_zero ((map_ne_zero _).2 hm1) hi1
      have hzf : c2IsZeroQ (t i1 m1) = false := Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)
      have hany : ((List.finRange a₀).any fun i => !(c2IsZeroQ (t i m1))) = true :=
        List.any_eq_true.2 ⟨i1, List.mem_finRange i1, by simp [hzf]⟩
      simp [hany] at hn
    | some m0 =>
      have hm0_spec := List.find?_some hm0
      obtain ⟨i2, _, hi2⟩ := List.any_eq_true.1 hm0_spec
      have hi2_nz : eF (t i2 m0) ≠ 0 := fun h0 => by rw [(c2IsZeroQ_iff he0 _).2 h0] at hi2; simp at hi2
      have hwm0_nz : w m0 ≠ 0 := fun h0 => hi2_nz (by rw [ht_eF, h0, map_zero, zero_mul])
      cases hi0 : (List.finRange a₀).find? fun i => !(c2IsZeroQ (t i m0)) with
      | none =>
        exfalso; have := List.find?_eq_none.1 hi0 i2 (List.mem_finRange i2); simp [hi2] at this
      | some i0 =>
        have hi0_nz : eF (t i0 m0) ≠ 0 := fun h0 => by
          have := List.find?_some hi0; rw [(c2IsZeroQ_iff he0 _).2 h0] at this; simp at this
        have hui0_nz : u i0 ≠ 0 := fun h0 => hi0_nz (by rw [ht_eF, h0, mul_zero])
        have hrk : (match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (t i m)) with
            | none => false
            | some m0 => (List.finRange b).all fun m =>
                if (List.finRange a₀).all fun i => c2IsZeroQ (t i m) then true
                else match (List.finRange a₀).find? fun i => !(c2IsZeroQ (t i m0)) with
                  | none => false
                  | some i0 =>
                    let ratio := c2FQMul F (t i0 m) (c2FQInv F (t i0 m0))
                    (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) ratio).isSome && (List.finRange a₀).all fun i =>
                      let prod := c2FQMul F ratio (t i m0); (List.finRange dQ).all fun k => prod k == t i m k) = true := by
          rw [hm0]; refine List.all_eq_true.2 fun m _ => ?_
          split_ifs with hcol0
          · rfl
          · rw [hi0]; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
            have hrat : eF (c2FQMul F (t i0 m) (c2FQInv F (t i0 m0))) = algebraMap K_q K_Q (w m * (w m0)⁻¹) := by
              rw [heMul, heInv _ hi0_nz, ht_eF, ht_eF, map_mul, map_inv₀]
              field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwm0_nz, hui0_nz]
            refine ⟨(hSub _).2 ⟨w m * (w m0)⁻¹, hrat.symm⟩, fun i k => ?_⟩
            have hfeq : c2FQMul F (c2FQMul F (t i0 m) (c2FQInv F (t i0 m0))) (t i m0) = t i m :=
              eF.injective (by
                rw [heMul, hrat, ht_eF, ht_eF, map_mul, map_inv₀]
                field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwm0_nz])
            exact congrFun hfeq k
        refine ⟨m0, fun i => t i m0, hwm0_nz, ?_, fun i => ht_eF i m0⟩
        change (if !(match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (t i m)) with
            | none => false
            | some m0 => (List.finRange b).all fun m =>
                if (List.finRange a₀).all fun i => c2IsZeroQ (t i m) then true
                else match (List.finRange a₀).find? fun i => !(c2IsZeroQ (t i m0)) with
                  | none => false
                  | some i0 =>
                    let ratio := c2FQMul F (t i0 m) (c2FQInv F (t i0 m0))
                    (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) ratio).isSome && (List.finRange a₀).all fun i =>
                      let prod := c2FQMul F ratio (t i m0); (List.finRange dQ).all fun k => prod k == t i m k) then none
          else ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (t i m))).map fun m0 i => t i m0) =
          some (fun i => t i m0)
        rw [hrk, hm0]; rfl
  -- Split on `r0.length == a0.length - 1` inside `c2RecoverPolarForm`
  unfold c2RecoverPolarForm at hpol
  by_cases hfull : (r0.length == a0.length - 1) = true
  · rw [if_pos hfull] at hpol
    have hr0_len : r0.length = a0.length - 1 := beq_iff_eq.1 hfull
    -- Since `r0.Nodup`, `r0 ⊆ a0 \ {src0}`, `r0.length = a0.length - 1`, `r0` = all of `a0 \ {src0}`!
    have hr0_full : ∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0 := by
      have hsub_fin : r0.toFinset ⊆ a0.toFinset.erase src0 := fun x hx =>
        Finset.mem_erase.2 ⟨(hr0_sub x (List.mem_toFinset.1 hx)).2,
          List.mem_toFinset.2 (hr0_sub x (List.mem_toFinset.1 hx)).1⟩
      have hcard_eq : (a0.toFinset.erase src0).card ≤ r0.toFinset.card := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.2 hsrc0_in_a0),
          List.toFinset_card_of_nodup ha0_nd, List.toFinset_card_of_nodup hr0_nd, hr0_len]
      have heq_f : r0.toFinset = a0.toFinset.erase src0 := Finset.eq_of_subset_of_card_le hsub_fin hcard_eq
      intro x hx; rw [← List.mem_toFinset, heq_f, Finset.mem_erase, List.mem_toFinset]; simp [hx]
    let targetSz := (p ^ dQ) ^ (a₀ - 1) - p ^ dQ
    let basisU := (List.finRange a₀).filterMap fun i => r0.find? fun u =>
      (List.finRange a₀).all fun j =>
        if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k else c2IsZeroQ (coordsA u j)
    let u0 := basisU.getD 0 src0
    let sumU := ((List.finRange a₀).filter (·.1 != 0)).map fun i =>
      idxVec (fun k => vecIdx u0 k + vecIdx (basisU.getD i.1 src0) k)
    let probeU := basisU ++ sumU
    let perpLists := probeU.map fun ui =>
      (orb3.filterMap fun B =>
        let hits := B.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)
        if hits.length == targetSz then some (hits.map (· 2)) else none).flatten.eraseDups
    let nVars0 := a₀ * (a₀ - 1) / 2
    let varIdx0 (j k : ℕ) : ℕ := if j < k then j * (2 * a₀ - j - 1) / 2 + (k - j - 1) else 0
    let pairs0 := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 < ·.1)).map (j, ·)
    let eqRows0 : List (Fin nVars0 → Fin dQ → ZMod p) :=
      (probeU.zip perpLists).flatMap fun (ui, perps) =>
        let cui := coordsA ui
        (ui :: perps).map fun v varCol =>
          let cv := coordsA v
          match pairs0.find? fun pr => varIdx0 pr.1.1 pr.2.1 == varCol.1 with
          | none => fun _ => 0
          | some (j, k) =>
            let t1 := c2FQMul F (cui j) (cv k)
            let t2 := c2FQMul F (cui k) (cv j)
            fun m => t1 m - t2 m
    change (if basisU.length != a₀ then none
      else if perpLists.all (·.isEmpty) then
        some { xType := .sl, spB := none, suH := none, omegaQ := none }
      else if perpLists.all (·.length == targetSz) then
        match c2FQNullspace F nVars0 eqRows0 with
        | [sol] =>
          let getSol (idx : ℕ) : Fin dQ → ZMod p := if h : idx < nVars0 then sol ⟨idx, h⟩ else fun _ => 0
          let B : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
            if j.1 == k.1 then fun _ => 0
            else if j.1 < k.1 then getSol (varIdx0 j.1 k.1)
            else fun m => -(getSol (varIdx0 k.1 j.1) m)
          if c2IsZeroQ (c2FQDet F a₀ B) then none
          else some { xType := .sp, spB := some B, suH := none, omegaQ := none }
        | _ => none
      else none) = some polar at hpol
    by_cases hbu_ne : (basisU.length != a₀) = true
    · rw [if_pos hbu_ne] at hpol; cases hpol
    rw [if_neg hbu_ne] at hpol
    by_cases hsl : perpLists.all (·.isEmpty) = true
    · rw [if_pos hsl] at hpol
      -- Case `.sl`
      obtain rfl := Option.some.inj hpol
      refine ⟨hr0_full, fun ui hui ⟨B_orb, hB_orb, hlen_orb, i, hvec_ui⟩ => ?_⟩
      -- `ui` is the unique element of `r0` with `vecA ui = Pi.single i 1`, so `ui ∈ basisU ⊆ probeU`
      have hfind : r0.find? (fun u => (List.finRange a₀).all fun j =>
          if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k
          else c2IsZeroQ (coordsA u j)) = some ui := by
        -- Prove uniqueness of `u ∈ r0` with `vecA u = Pi.single i 1`
        have hpred_iff : ∀ u ∈ r0, ((List.finRange a₀).all fun j =>
            if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k
            else c2IsZeroQ (coordsA u j)) = true ↔ u = ui := by
          intro u hu
          have hveq : ((List.finRange a₀).all fun j =>
              if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k
              else c2IsZeroQ (coordsA u j)) = true ↔ vecA u = Pi.single i 1 := by
            simp only [List.all_eq_true, List.mem_finRange, true_implies]
            constructor
            · intro h; ext j; have hj := h j
              by_cases hji : j = i
              · subst hji; simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true,
                  List.mem_finRange, true_implies, beq_iff_eq] at hj
                rw [Pi.single_eq_same, show vecA u j = eF (coordsA u j) from rfl, funext hj, he1]
              · simp only [beq_iff_eq, hji, ↓reduceIte] at hj
                rw [Pi.single_eq_of_ne hji]; exact (c2IsZeroQ_iff he0 _).1 hj
            · intro h j
              by_cases hji : j = i
              · subst hji; simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true,
                  List.mem_finRange, true_implies, beq_iff_eq]
                have h1 : coordsA u j = F.oneVec := eF.injective (by
                  rw [he1]; simpa [vecA] using congrFun h j)
                intro k; exact congrFun h1 k
              · simp only [beq_iff_eq, hji, ↓reduceIte]
                exact (c2IsZeroQ_iff he0 _).2 (by simpa [vecA, Pi.single_eq_of_ne hji] using congrFun h j)
          rw [hveq, ← hvec_ui]
          constructor
          · intro hv
            have hu_a0 := (hr0_sub u hu).1; have hui_a0 := (hr0_sub ui hui).1
            apply (Equiv.mk vecIdx idxVec hvi hiv).injective
            change vecIdx u = vecIdx ui; apply ι.injective; apply (c2MatTensorEquiv a₀ b).symm.injective
            ext j m
            rw [hι_mat, hι_mat, hvi, hvi]
            by_cases hm0 : m.1 = 0
            · have hm' : m = ⟨0, by omega⟩ := Fin.ext hm0; rw [hm']
              rw [← ha0_coords u hu_a0 j, ← ha0_coords ui hui_a0 j]; exact congrFun hv j
            · rw [(ha0_full u).1 hu_a0 m hm0 j, (ha0_full ui).1 hui_a0 m hm0 j]
          · rintro rfl; rfl
        cases hf : r0.find? (fun u => (List.finRange a₀).all fun j =>
            if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k
            else c2IsZeroQ (coordsA u j)) with
        | none =>
          exfalso
          have := List.find?_eq_none.1 hf ui hui
          rw [(hpred_iff ui hui).2 rfl] at this; exact this rfl
        | some u =>
          have hmem := List.mem_of_find?_eq_some hf
          have hok := List.find?_some hf
          rw [(hpred_iff u hmem).1 hok]
      have hui_mem : ui ∈ (List.finRange a₀).filterMap (fun i => r0.find? fun u =>
          (List.finRange a₀).all fun j =>
            if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k
            else c2IsZeroQ (coordsA u j)) :=
        List.mem_filterMap.2 ⟨i, List.mem_finRange i, hfind⟩
      have hsl_ui := List.all_eq_true.1 hsl _ (List.mem_map.2 ⟨ui, List.mem_append_left _ hui_mem, rfl⟩)
      -- `B_orb` has `hits.length = targetSz > 0`, so `perpLists` at `ui` is nonempty!
      have htarget_pos : 0 < (p ^ dQ) ^ (a₀ - 1) - p ^ dQ := by
        have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
        have hlt : p ^ dQ < (p ^ dQ) ^ (a₀ - 1) := by
          calc p ^ dQ = (p ^ dQ) ^ 1 := (pow_one _).symm
            _ < (p ^ dQ) ^ (a₀ - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      set hits := B_orb.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)
      obtain ⟨t0, ht0⟩ := List.exists_mem_of_ne_nil hits (List.ne_nil_of_length_pos (hlen_orb ▸ htarget_pos))
      have hmem_flat : t0 2 ∈ (orb3.filterMap fun B =>
          let hitsB := B.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)
          if hitsB.length == (p ^ dQ) ^ (a₀ - 1) - p ^ dQ then some (hitsB.map (· 2)) else none).flatten := by
        refine List.mem_flatten.2 ⟨hits.map (· 2), List.mem_filterMap.2 ⟨B_orb, hB_orb, ?_⟩,
          List.mem_map.2 ⟨t0, ht0, rfl⟩⟩
        dsimp only
        rw [show (B_orb.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)) = hits from rfl, hlen_orb]
        simp
      have hne_nil : ((orb3.filterMap fun B =>
          let hitsB := B.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)
          if hitsB.length == (p ^ dQ) ^ (a₀ - 1) - p ^ dQ then some (hitsB.map (· 2)) else none).flatten.eraseDups) ≠ [] :=
        List.ne_nil_of_mem (List.mem_eraseDups.2 hmem_flat)
      rw [List.isEmpty_iff] at hsl_ui
      exact hne_nil hsl_ui
    · rw [if_neg hsl] at hpol
      by_cases hsp : perpLists.all (·.length == targetSz) = true
      swap
      · rw [if_neg hsp] at hpol; cases hpol
      rw [if_pos hsp] at hpol
      -- Case `.sp`
      cases hns : c2FQNullspace F nVars0 eqRows0 with
      | nil => rw [hns] at hpol; cases hpol
      | cons sol tl =>
        cases tl with
        | cons _ _ => rw [hns] at hpol; cases hpol
        | nil =>
          rw [hns] at hpol
          set nVars := a₀ * (a₀ - 1) / 2
          set varIdx : ℕ → ℕ → ℕ := fun j k => if j < k then j * (2 * a₀ - j - 1) / 2 + (k - j - 1) else 0
          set getSol : ℕ → Fin dQ → ZMod p := fun idx => if h : idx < nVars then sol ⟨idx, h⟩ else fun _ => 0
          set Bmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p := fun j k =>
            if j.1 == k.1 then fun _ => 0
            else if j.1 < k.1 then getSol (varIdx j.1 k.1)
            else fun m => -(getSol (varIdx k.1 j.1) m)
          change (if c2IsZeroQ (c2FQDet F a₀ Bmat) then none
            else some { xType := .sp, spB := some Bmat, suH := none, omegaQ := none }) = some polar at hpol
          by_cases hdet0 : c2IsZeroQ (c2FQDet F a₀ Bmat) = true
          · rw [if_pos hdet0] at hpol; cases hpol
          rw [if_neg hdet0] at hpol
          obtain rfl := Option.some.inj hpol
          let Bform : LinearMap.BilinForm K_Q A :=
            LinearMap.mk₂ K_Q (fun u v => ∑ i : Fin a₀, ∑ j : Fin a₀, u i * eF (Bmat i j) * v j)
              (fun u₁ u₂ v => by simp [A, add_mul, Finset.sum_add_distrib])
              (fun c u v => by simp [A, Finset.mul_sum, mul_assoc])
              (fun u v₁ v₂ => by simp [A, mul_add, Finset.sum_add_distrib])
              (fun c u v => by simp only [A, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
          have hB_diag : ∀ i : Fin a₀, eF (Bmat i i) = 0 := fun i => by simp [Bmat, he0]
          have hB_skew : ∀ i j : Fin a₀, eF (Bmat j i) = -(eF (Bmat i j)) := fun i j => by
            by_cases hij : i.1 = j.1
            · have : i = j := Fin.ext hij; subst this; simp [hB_diag]
            · by_cases hlt : i.1 < j.1
              · have hgt : ¬ j.1 < i.1 := by omega
                have hne : j.1 ≠ i.1 := by omega
                simp only [Bmat, beq_iff_eq, hij, hne, ↓reduceIte, hlt, hgt]
                exact c2FQ_map_neg he0 heAdd _
              · have hgt : j.1 < i.1 := by omega
                have hne : j.1 ≠ i.1 := by omega
                simp only [Bmat, beq_iff_eq, hij, hne, ↓reduceIte, hlt, hgt]
                rw [c2FQ_map_neg he0 heAdd, neg_neg]
          have hB_alt : Bform.IsAlt := fun u => by
            change ∑ i : Fin a₀, ∑ j : Fin a₀, u i * eF (Bmat i j) * u j = 0
            -- Pair `(i, j)` with `(j, i)` using `eF (Bmat j i) = -eF (Bmat i j)` and diagonal `= 0`
            have hlt_eq : ∀ i j : Fin a₀, i.1 < j.1 →
                u i * eF (Bmat i j) * u j + u j * eF (Bmat j i) * u i = 0 := fun i j _ => by
              rw [hB_skew]; ring
            have hsum_split : (∑ i : Fin a₀, ∑ j : Fin a₀, u i * eF (Bmat i j) * u j) =
                (∑ i : Fin a₀, u i * eF (Bmat i i) * u i) +
                (∑ i : Fin a₀, ∑ j ∈ Finset.univ.filter (fun j : Fin a₀ => i.1 < j.1), u i * eF (Bmat i j) * u j) +
                (∑ i : Fin a₀, ∑ j ∈ Finset.univ.filter (fun j : Fin a₀ => j.1 < i.1), u i * eF (Bmat i j) * u j) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hpart : (Finset.univ : Finset (Fin a₀)) =
                  insert i (Finset.univ.filter (fun j : Fin a₀ => i.1 < j.1) ∪
                    Finset.univ.filter (fun j : Fin a₀ => j.1 < i.1)) := by
                ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
                  Finset.mem_filter, true_and, true_iff]
                rcases lt_trichotomy j.1 i.1 with h1 | h2 | h3
                · exact Or.inr (Or.inr h1)
                · exact Or.inl (Fin.ext h2)
                · exact Or.inr (Or.inl h3)
              conv_lhs => rw [hpart]
              rw [Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega)]
              ring
            rw [hsum_split]
            have hdiag0 : (∑ i : Fin a₀, u i * eF (Bmat i i) * u i) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [hB_diag, mul_zero, zero_mul]
            have hswap : (∑ i : Fin a₀, ∑ j ∈ Finset.univ.filter (fun j : Fin a₀ => j.1 < i.1), u i * eF (Bmat i j) * u j) =
                -(∑ i : Fin a₀, ∑ j ∈ Finset.univ.filter (fun j : Fin a₀ => i.1 < j.1), u i * eF (Bmat i j) * u j) := by
              rw [Finset.sum_sigma', Finset.sum_sigma', ← Finset.sum_neg_distrib]
              refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
                (fun p hp => by simpa [Finset.mem_sigma] using hp)
                (fun p₁ _ p₂ _ h => by rcases p₁ with ⟨a1, b1⟩; rcases p₂ with ⟨a2, b2⟩; cases h; rfl)
                (fun q hq => ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_sigma] using hq, rfl⟩)
                (fun p _ => by simp only [hB_skew p.2 p.1]; ring)
            rw [hdiag0, zero_add, hswap, add_neg_cancel]
          have hB_skew_form : ∀ x y : A, Bform x y = -Bform y x := fun x y => by
            have h := hB_alt (x + y)
            rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hB_alt x, hB_alt y, zero_add, add_zero] at h
            exact eq_neg_of_add_eq_zero_right h
          have hB_sepL : ∀ u : A, (∀ v : A, Bform u v = 0) → u = 0 := fun u hu => by
            by_contra hu0
            have horth : ∀ i : Fin a₀, ∑ j : Fin a₀, eF (Bmat i j) * u j = 0 := fun i => by
              have hi := hu (Pi.single i 1)
              have hev : Bform (Pi.single i 1) u = ∑ j : Fin a₀, eF (Bmat i j) * u j := by
                dsimp only [Bform]
                rw [LinearMap.mk₂_apply, Finset.sum_eq_single i (fun r _ hr => Finset.sum_eq_zero fun j _ => by
                  rw [Pi.single_eq_of_ne hr, zero_mul, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
                refine Finset.sum_congr rfl fun j _ => by rw [Pi.single_eq_same, one_mul]
              have hsym := hB_skew_form (Pi.single i 1) u
              rw [hev, hi, neg_zero] at hsym; exact hsym
            have hdet := c2FQDet_zero_of_orth he0 he1 heAdd heMul heInv hu0 horth
            exact hdet0 hdet
          have hB_nd : Bform.Nondegenerate :=
            ⟨hB_sepL, fun v hv => hB_sepL v fun u => by rw [hB_skew_form, hv u, neg_zero]⟩
          let isPerpSp : (Fin 3 ↪ Fin f.natDegree) → Bool :=
            c2CheckPolar_isPerpSp (f₀ := f₀) F vecIdx idxVec toTensor Bmat
          have hchk_sp : ∀ B ∈ orb3, ∀ hd tl, B = hd :: tl → ∀ t ∈ B, isPerpSp t = isPerpSp hd := by
            rw [c2CheckPolarInN1_sp_eq] at hchk
            intro B hB hd tl hBeq t ht
            have h1 := List.all_eq_true.1 hchk B hB; rw [hBeq] at h1
            exact beq_iff_eq.1 (List.all_eq_true.1 h1 t (hBeq ▸ ht))
          refine ⟨hr0_full, Bmat, rfl, Bform, hB_alt, hB_nd, fun _ _ => rfl, fun g => ?_⟩
          obtain ⟨σ, σB, gA, gB, hσc, hgA_add, hgA_smul, hgB_add, hgB_smul, hL_tmul⟩ := hWsplit g
          have hgA0 : gA 0 = 0 := by
            have h0 := hgA_add 0 0; rw [add_zero] at h0
            exact (add_left_cancel (a := gA 0) (by rw [add_zero]; exact h0)).symm
          have hgB0 : gB 0 = 0 := by
            have h0 := hgB_add 0 0; rw [add_zero] at h0
            exact (add_left_cancel (a := gB 0) (by rw [add_zero]; exact h0)).symm
          have hw0_nz : w0 ≠ 0 := fun h => (one_ne_zero (α := K_q)) (by have h0 := congrFun h ⟨0, by omega⟩; simpa [B, w0] using h0)
          have hgw0_nz : gB w0 ≠ 0 := fun h => hw0_nz (gB.injective (h.trans hgB0.symm))
          -- Prove `∀ u v : A, Bform u v = 0 → Bform (gA u) (gA v) = 0`
          have hpres_orth : ∀ u v : A, Bform u v = 0 → Bform (gA u) (gA v) = 0 := by
            intro u v huv
            by_cases hu : u = 0
            · subst hu; rw [hgA0]; simp
            by_cases hv : v = 0
            · subst hv; rw [hgA0]; simp
            by_cases huv_eq : u = v
            · subst huv_eq; exact hB_alt (gA u)
            · have hsum_eF : ∀ (s : Finset (Fin a₀)) (fn : Fin a₀ → Fin dQ → ZMod p),
                  eF (∑ i ∈ s, fn i) = ∑ i ∈ s, eF (fn i) := fun s fn => by
                induction s using Finset.induction_on with
                | empty => exact he0
                | insert x s hx ih =>
                  rw [Finset.sum_insert hx, Finset.sum_insert hx]
                  exact (heAdd (fn x) (∑ i ∈ s, fn i)).trans (by rw [ih])
              let xu := idxVec (ι.symm (u ⊗ₜ[K_q] w0))
              let xv := idxVec (ι.symm (v ⊗ₜ[K_q] w0))
              have ht_inj : Function.Injective ![idxVec 0, xu, xv] := fun i j hij => by
                have hne_u : u ⊗ₜ[K_q] w0 ≠ 0 := fun h => by
                  obtain ⟨r, hr⟩ : ∃ r, u r ≠ 0 := by by_contra hh; push Not at hh; exact hu (funext hh)
                  have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) r) ⟨0, by omega⟩
                  rw [c2MatTensorEquiv_symm_tmul, map_zero] at this; simp [w0] at this; exact hr this
                have hne_v : v ⊗ₜ[K_q] w0 ≠ 0 := fun h => by
                  obtain ⟨r, hr⟩ : ∃ r, v r ≠ 0 := by by_contra hh; push Not at hh; exact hv (funext hh)
                  have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) r) ⟨0, by omega⟩
                  rw [c2MatTensorEquiv_symm_tmul, map_zero] at this; simp [w0] at this; exact hr this
                have hne_uv : u ⊗ₜ[K_q] w0 ≠ v ⊗ₜ[K_q] w0 := fun h => huv_eq (funext fun r => by
                  have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) r) ⟨0, by omega⟩
                  rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at this; simpa [w0] using this)
                fin_cases i <;> fin_cases j <;>
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hij
                · rfl
                · exfalso; exact hne_u (ι.symm.injective ((hinj_idx hij).symm.trans (map_zero _).symm))
                · exfalso; exact hne_v (ι.symm.injective ((hinj_idx hij).symm.trans (map_zero _).symm))
                · exfalso; exact hne_u (ι.symm.injective ((hinj_idx hij).trans (map_zero _).symm))
                · rfl
                · exfalso; exact hne_uv (ι.symm.injective (hinj_idx hij))
                · exfalso; exact hne_v (ι.symm.injective ((hinj_idx hij).trans (map_zero _).symm))
                · exfalso; exact hne_uv (ι.symm.injective (hinj_idx hij).symm)
                · rfl
              let tr0 : Fin 3 ↪ Fin f.natDegree := ⟨![idxVec 0, xu, xv], ht_inj⟩
              obtain ⟨B_orb, hB_orb, htr0, htr1⟩ := (horb3_spec tr0 (tr0.trans g.1.toEmbedding)).2 ⟨g.1, g.2, rfl⟩
              obtain ⟨m1, ua1, hm1_nz, hua1_eq, hua1_eF⟩ := hvecAOf_tmul u w0 hu hw0_nz
              obtain ⟨m2, va1, hm2_nz, hva1_eq, hva1_eF⟩ := hvecAOf_tmul v w0 hv hw0_nz
              have hp0 : isPerpSp tr0 = true := by
                dsimp only [isPerpSp, c2CheckPolar_isPerpSp, c2CheckPolar_vecAOf]
                have hd1 : idxVec (fun k => vecIdx (tr0 1) k - vecIdx (tr0 0) k) = xu := by
                  simp [tr0, xu, hiv]
                have hd2 : idxVec (fun k => vecIdx (tr0 2) k - vecIdx (tr0 0) k) = xv := by
                  simp [tr0, xv, hiv]
                rw [hd1, hd2, hua1_eq, hva1_eq]
                refine (c2IsZeroQ_iff he0 _).2 ?_
                rw [hsum_eF]; simp_rw [hsum_eF, heMul, hua1_eF, hva1_eF]
                have hfac : (∑ i : Fin a₀, ∑ j : Fin a₀, algebraMap K_q K_Q (w0 m1) * u i * eF (Bmat i j) * (algebraMap K_q K_Q (w0 m2) * v j)) =
                    algebraMap K_q K_Q (w0 m1) * algebraMap K_q K_Q (w0 m2) * Bform u v := by
                  change _ = algebraMap K_q K_Q (w0 m1) * algebraMap K_q K_Q (w0 m2) *
                    ∑ i : Fin a₀, ∑ j : Fin a₀, u i * eF (Bmat i j) * v j
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
                rw [hfac, huv, mul_zero]
              have hp1 := c2OrbConstancy _ hchk_sp hB_orb htr0 htr1 hp0
              dsimp only [isPerpSp, c2CheckPolar_isPerpSp, c2CheckPolar_vecAOf] at hp1
              have hgAu_nz : gA u ≠ 0 := fun h => hu (gA.injective (h.trans hgA0.symm))
              have hgAv_nz : gA v ≠ 0 := fun h => hv (gA.injective (h.trans hgA0.symm))
              obtain ⟨m1', ua2, hm1'_nz, hua2_eq, hua2_eF⟩ := hvecAOf_tmul (gA u) (gB w0) hgAu_nz hgw0_nz
              obtain ⟨m2', va2, hm2'_nz, hva2_eq, hva2_eF⟩ := hvecAOf_tmul (gA v) (gB w0) hgAv_nz hgw0_nz
              have hgd1 : idxVec (fun k => vecIdx ((tr0.trans g.1.toEmbedding) 1) k - vecIdx ((tr0.trans g.1.toEmbedding) 0) k) =
                  idxVec (ι.symm (gA u ⊗ₜ[K_q] gB w0)) := by
                congr 1; change c2LinPartHom hvi hiv hAGL g (ι.symm (u ⊗ₜ[K_q] w0)) = ι.symm (gA u ⊗ₜ[K_q] gB w0)
                have h := hL_tmul u w0
                exact ι.injective (by simpa [AddEquiv.apply_symm_apply] using h)
              have hgd2 : idxVec (fun k => vecIdx ((tr0.trans g.1.toEmbedding) 2) k - vecIdx ((tr0.trans g.1.toEmbedding) 0) k) =
                  idxVec (ι.symm (gA v ⊗ₜ[K_q] gB w0)) := by
                congr 1; change c2LinPartHom hvi hiv hAGL g (ι.symm (v ⊗ₜ[K_q] w0)) = ι.symm (gA v ⊗ₜ[K_q] gB w0)
                have h := hL_tmul v w0
                exact ι.injective (by simpa [AddEquiv.apply_symm_apply] using h)
              rw [hgd1, hgd2, hua2_eq, hva2_eq] at hp1
              have hz1 := (c2IsZeroQ_iff he0 _).1 hp1
              rw [hsum_eF] at hz1; simp_rw [hsum_eF, heMul, hua2_eF, hva2_eF] at hz1
              have hfac2 : (∑ i : Fin a₀, ∑ j : Fin a₀,
                    algebraMap K_q K_Q (gB w0 m1') * gA u i * eF (Bmat i j) * (algebraMap K_q K_Q (gB w0 m2') * gA v j)) =
                  (algebraMap K_q K_Q (gB w0 m1') * algebraMap K_q K_Q (gB w0 m2')) * Bform (gA u) (gA v) := by
                change _ = _ * ∑ i : Fin a₀, ∑ j : Fin a₀, gA u i * eF (Bmat i j) * gA v j
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
              rw [hfac2] at hz1
              exact (mul_eq_zero.1 hz1).resolve_left
                (mul_ne_zero ((map_ne_zero _).2 hm1'_nz) ((map_ne_zero _).2 hm2'_nz))
          -- From `hpres_orth`, deduce `∃ c ≠ 0, ∀ u v, Bform (gA u) (gA v) = c * σ (Bform u v)`!
          let B' : LinearMap.BilinForm K_Q A :=
            LinearMap.mk₂ K_Q (fun u v => σ.symm (Bform (gA u) (gA v)))
              (fun u₁ u₂ v => by simp [hgA_add, map_add])
              (fun c u v => by simp [hgA_smul, map_mul])
              (fun u v₁ v₂ => by simp [hgA_add, map_add])
              (fun c u v => by simp [hgA_smul, map_mul])
          have hker_sub : ∀ u v : A, Bform u v = 0 → B' u v = 0 := fun u v h => by
            change σ.symm (Bform (gA u) (gA v)) = 0; rw [hpres_orth u v h, map_zero]
          -- For every `u ≠ 0`, `∃ c(u), ∀ v, B' u v = c(u) * Bform u v`
          have hscale_u : ∀ u : A, u ≠ 0 → ∃ c : K_Q, ∀ v : A, B' u v = c * Bform u v := by
            intro u hu
            obtain ⟨v0, hv0⟩ : ∃ v0 : A, Bform u v0 ≠ 0 := by
              by_contra hall; push Not at hall; exact hu (hB_nd.1 u hall)
            refine ⟨B' u v0 * (Bform u v0)⁻¹, fun v => ?_⟩
            let w := v - (Bform u v * (Bform u v0)⁻¹) • v0
            have hw0 : Bform u w = 0 := by
              simp only [w, map_sub, map_smul, smul_eq_mul]
              field_simp [hv0]; ring
            have hB'w := hker_sub u w hw0
            simp only [w, map_sub, map_smul, smul_eq_mul] at hB'w
            have h1 := sub_eq_zero.1 hB'w
            rw [h1]; ring
          -- Pick two `K_Q`-independent vectors `e0, e1` (`Bform e0, Bform e1` are independent in `A*`)
          let e0 : A := Pi.single ⟨0, by omega⟩ 1
          let e1 : A := Pi.single ⟨1, by omega⟩ 1
          have he0_nz : e0 ≠ 0 := fun h => (one_ne_zero (α := K_Q)) (by have h0 := congrFun h ⟨0, by omega⟩; simpa [A, e0] using h0)
          have he1_nz : e1 ≠ 0 := fun h => (one_ne_zero (α := K_Q)) (by have h0 := congrFun h ⟨1, by omega⟩; simpa [A, e1] using h0)
          obtain ⟨c0, hc0⟩ := hscale_u e0 he0_nz
          have hB'_const : ∀ u v : A, B' u v = c0 * Bform u v := by
            have hsame_c : ∀ u₁ u₂ : A, (∀ x y : K_Q, x • u₁ + y • u₂ = 0 → x = 0 ∧ y = 0) →
                ∀ c₁ c₂ : K_Q, (∀ v, B' u₁ v = c₁ * Bform u₁ v) → (∀ v, B' u₂ v = c₂ * Bform u₂ v) → c₁ = c₂ := by
              intro u₁ u₂ hind c₁ c₂ h₁ h₂
              have hsum_nz : u₁ + u₂ ≠ 0 := fun h => one_ne_zero (hind 1 1 (by simpa using h)).1
              obtain ⟨c₃, hc₃⟩ := hscale_u (u₁ + u₂) hsum_nz
              have hlin : ∀ v : A, Bform ((c₁ - c₃) • u₁ + (c₂ - c₃) • u₂) v = 0 := fun v => by
                simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
                have h3 := hc₃ v
                have hadd' : B' (u₁ + u₂) v = B' u₁ v + B' u₂ v := by simp
                have haddB : Bform (u₁ + u₂) v = Bform u₁ v + Bform u₂ v := by simp
                rw [hadd', h₁ v, h₂ v, haddB] at h3; linear_combination h3
              have h0 := hB_nd.1 _ hlin
              have hd := hind (c₁ - c₃) (c₂ - c₃) h0
              exact (sub_eq_zero.1 hd.1).trans (sub_eq_zero.1 hd.2).symm
            intro u v
            by_cases hu : u = 0
            · subst hu; simp
            obtain ⟨cu, hcu⟩ := hscale_u u hu
            have hcu_eq : cu = c0 := by
              by_cases hdep : ∃ r : K_Q, u = r • e0
              · rcases hdep with ⟨r, rfl⟩
                have hr : r ≠ 0 := fun h => hu (by simp [h])
                obtain ⟨c1, hc1⟩ := hscale_u e1 he1_nz
                have hind01 : ∀ x y : K_Q, x • e0 + y • e1 = 0 → x = 0 ∧ y = 0 := fun x y h => by
                  exact ⟨by have h0 := congrFun h ⟨0, by omega⟩; simpa [A, e0, e1] using h0,
                    by have h1 := congrFun h ⟨1, by omega⟩; simpa [A, e0, e1] using h1⟩
                have hind_r1 : ∀ x y : K_Q, x • (r • e0) + y • e1 = 0 → x = 0 ∧ y = 0 := fun x y h => by
                  have := hind01 (x * r) y (by simpa [mul_smul] using h)
                  exact ⟨(mul_eq_zero.1 this.1).resolve_right hr, this.2⟩
                exact (hsame_c _ _ hind_r1 cu c1 hcu hc1).trans (hsame_c _ _ hind01 c0 c1 hc0 hc1).symm
              · have hind_u0 : ∀ x y : K_Q, x • u + y • e0 = 0 → x = 0 ∧ y = 0 := fun x y h => by
                  by_cases hx : x = 0
                  · rw [hx, zero_smul, zero_add] at h
                    exact ⟨hx, (smul_eq_zero.1 h).resolve_right he0_nz⟩
                  · exfalso; refine hdep ⟨-x⁻¹ * y, ?_⟩
                    have h1 : x • u = -(y • e0) := eq_neg_of_add_eq_zero_left h
                    have h2 := congrArg (x⁻¹ • ·) h1
                    rw [smul_smul, inv_mul_cancel₀ hx, one_smul, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
                    exact h2
                exact hsame_c _ _ hind_u0 cu c0 hcu hc0
            rw [hcu v, hcu_eq]
          have hc0_nz : c0 ≠ 0 := fun h0 => by
            obtain ⟨v0, hv0⟩ : ∃ v0 : A, Bform e0 v0 ≠ 0 := by
              by_contra hall; push Not at hall; exact he0_nz (hB_nd.1 e0 hall)
            -- `Bform (gA e0) (gA v) = 0` for all `v`, so `gA e0 = 0` since `gA` is surjective!
            have hzero_all : ∀ w : A, Bform (gA e0) w = 0 := fun w => by
              have h1 := hB'_const e0 (gA.symm w)
              rw [h0, zero_mul] at h1
              change σ.symm (Bform (gA e0) (gA (gA.symm w))) = 0 at h1
              rw [Equiv.apply_symm_apply] at h1
              exact σ.symm.injective (h1.trans (map_zero _).symm)
            exact he0_nz (gA.injective ((hB_nd.1 (gA e0) hzero_all).trans hgA0.symm))
          refine ⟨gA, gB, ⟨σ, σ c0, (map_ne_zero σ).2 hc0_nz, hgA_add, hgA_smul, fun u v => ?_⟩, hL_tmul⟩
          have h1 := congrArg σ (hB'_const u v)
          simpa [B', map_mul] using h1
  · -- Non-full case: `.orth` or `.su`
    rw [if_neg hfull] at hpol
    set reps := saBig.filterMap List.head?
    set nQVars := a₀ * (a₀ + 1) / 2
    set qVarIdx : ℕ → ℕ → ℕ := fun j k => j * (2 * a₀ - j + 1) / 2 + (k - j)
    set qPairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)
    -- Helper: `qPairs` length and indexing lemma (`qPairs[qVarIdx j k]? = some (j, k)` for `j.1 ≤ k.1`)
    have hqPairs_all : qPairs.length = nQVars ∧ ∀ (j k : Fin a₀), j.1 ≤ k.1 →
        qVarIdx j.1 k.1 < nQVars ∧ qPairs[qVarIdx j.1 k.1]? = some (j, k) := by
      have hrow_len : ∀ (r : ℕ) (hr : r < a₀),
          (((List.finRange a₀).filter (r ≤ ·.1)).map fun k => ((⟨r, hr⟩ : Fin a₀), k)).length = a₀ - r := fun r hr => by
        rw [List.length_map]
        have hnod : ((List.finRange a₀).filter (r ≤ ·.1)).Nodup := (List.nodup_finRange a₀).filter _
        rw [← List.toFinset_card_of_nodup hnod]
        have heq : ((List.finRange a₀).filter (r ≤ ·.1)).toFinset =
            Finset.univ.filter (fun x : Fin a₀ => r ≤ x.1) := by ext x; simp
        rw [heq]
        have hbij : (Finset.univ.filter (fun x : Fin a₀ => r ≤ x.1)).card = (Finset.range (a₀ - r)).card := by
          refine Finset.card_bij (fun x _ => x.1 - r) (fun x hx => by simp at hx ⊢; omega)
            (fun x₁ hx₁ x₂ hx₂ h => by simp at hx₁ hx₂; exact Fin.ext (by omega))
            (fun m hm => by simp at hm; exact ⟨⟨r + m, by omega⟩, by simp, Nat.add_sub_cancel_left r m⟩)
        rw [hbij, Finset.card_range]
      have hprefix : ∀ m : ℕ, m ≤ a₀ →
          (((List.finRange a₀).take m).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)).length =
            m * (2 * a₀ - m + 1) / 2 := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have htake : (List.finRange a₀).take (m + 1) = (List.finRange a₀).take m ++ [⟨m, hm⟩] := by
            rw [List.take_succ, List.getElem?_eq_getElem (by simp; omega)]
            simp [List.getElem_finRange]
          rw [htake, List.flatMap_append, List.length_append, ih (by omega), List.flatMap_singleton, hrow_len m hm]
          have heven1 : 2 ∣ m * (2 * a₀ - m + 1) := by
            rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * a₀ - (t + t) + 1), by ring⟩
            · exact ⟨(2 * t + 1) * (a₀ - t), by
                have hle : 2 * t + 1 ≤ a₀ := by omega
                zify [show 2 * t + 1 ≤ 2 * a₀ by omega, show t ≤ a₀ by omega]; ring⟩
          have heven2 : 2 ∣ (m + 1) * (2 * a₀ - (m + 1) + 1) := by
            rcases Nat.even_or_odd (m + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨t * (2 * a₀ - (m + 1) + 1), by rw [ht]; ring⟩
            · exact ⟨(m + 1) * (a₀ - t), by
                have hle : 2 * t + 1 ≤ a₀ := by omega
                have h2 : 2 * a₀ - (m + 1) + 1 = 2 * (a₀ - t) := by omega
                rw [h2]; ring⟩
          obtain ⟨k1, hk1⟩ := heven1
          obtain ⟨k2, hk2⟩ := heven2
          have h2eq : 2 * k1 + 2 * (a₀ - m) = 2 * k2 := by
            rw [← hk1, ← hk2]
            zify [show m ≤ a₀ by omega, show m ≤ 2 * a₀ by omega, show m + 1 ≤ 2 * a₀ by omega]; ring
          rw [hk1, hk2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]; omega
      have hlen_tot := hprefix a₀ le_rfl
      have hqlen : qPairs.length = nQVars := by
        have htake_all : (List.finRange a₀).take a₀ = List.finRange a₀ := List.take_of_length_le (by simp)
        rw [htake_all] at hlen_tot
        simpa [qPairs, nQVars, show 2 * a₀ - a₀ + 1 = a₀ + 1 by omega] using hlen_tot
      refine ⟨hqlen, fun j k hjk => ?_⟩
      have hsplit : List.finRange a₀ =
          (List.finRange a₀).take j.1 ++ [j] ++ (List.finRange a₀).drop (j.1 + 1) := by
        have h1 := List.take_append_drop j.1 (List.finRange a₀)
        have h2 : (List.finRange a₀).drop j.1 = j :: (List.finRange a₀).drop (j.1 + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [j.2])]; simp
        rw [List.append_assoc, List.singleton_append, ← h2, h1]
      have hlen_pre := hprefix j.1 j.2.le
      have hrow_get : (((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·))[k.1 - j.1]? = some (j, k) := by
        have hfilt_eq : (List.finRange a₀).filter (j.1 ≤ ·.1) = (List.finRange a₀).drop j.1 := by
          have htd := (List.take_append_drop j.1 (List.finRange a₀)).symm
          conv_lhs => rw [htd]
          rw [List.filter_append]
          have htk : ((List.finRange a₀).take j.1).filter (j.1 ≤ ·.1) = [] :=
            List.filter_eq_nil_iff.2 fun x hx => by
              obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hx
              simp [List.getElem_finRange]; omega
          have hdr : ((List.finRange a₀).drop j.1).filter (j.1 ≤ ·.1) = (List.finRange a₀).drop j.1 :=
            List.filter_eq_self.2 fun x hx => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
              simp [List.getElem_drop, List.getElem_finRange]
          rw [htk, hdr, List.nil_append]
        rw [hfilt_eq, List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega)]
        simp [Nat.add_sub_of_le hjk]
      have hqp_eq : qPairs = ((List.finRange a₀).take j.1).flatMap (fun r => ((List.finRange a₀).filter (r.1 ≤ ·.1)).map (r, ·)) ++
          (((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)) ++
          ((List.finRange a₀).drop (j.1 + 1)).flatMap (fun r => ((List.finRange a₀).filter (r.1 ≤ ·.1)).map (r, ·)) := by
        have h1 := congrArg (List.flatMap fun r => ((List.finRange a₀).filter (r.1 ≤ ·.1)).map (r, ·)) hsplit
        simpa only [List.flatMap_append, List.flatMap_singleton] using h1
      have hidx_lt : qVarIdx j.1 k.1 < qPairs.length := by
        have hrow_j : (((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)).length = a₀ - j.1 := hrow_len j.1 j.2
        rw [hqp_eq, List.length_append, List.length_append, hlen_pre, hrow_j]
        simp only [qVarIdx]; omega
      refine ⟨hqlen ▸ hidx_lt, ?_⟩
      conv_lhs => rw [hqp_eq]
      rw [List.append_assoc, List.getElem?_append_right (by rw [hlen_pre]; exact Nat.le_add_right _ _),
        hlen_pre, show qVarIdx j.1 k.1 - j.1 * (2 * a₀ - j.1 + 1) / 2 = k.1 - j.1 from by simp [qVarIdx],
        List.getElem?_append_left (by rw [hrow_len j.1 j.2]; omega), hrow_get]
    let qRows : List (Fin nQVars → Fin dQ → ZMod p) := reps.map fun v varCol =>
      match qPairs[varCol.1]? with
      | none => fun _ => 0
      | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)
    let suBranch : Option (C2PolarData p dQ a₀) :=
      if dQ % 2 != 0 then none
      else
        let d0 := dQ / 2
        let sigma0 (x : Fin dQ → ZMod p) : Fin dQ → ZMod p := c2FQFrob F x d0
        let nHVars := a₀ * a₀ * dQ
        let symRows : List (Fin nHVars → ZMod p) := (List.finRange a₀).flatMap fun i =>
          ((List.finRange a₀).filter (i.1 ≤ ·.1)).flatMap fun j => (List.finRange dQ).map fun m col =>
            let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
            (if i' == j.1 && j' == i.1 && k' == m.1 then (1 : ZMod p) else 0) -
              (if i' == i.1 && j' == j.1 then sigma0 (fun t => if t.1 == k' then 1 else 0) m else 0)
        let evalRows : List (Fin nHVars → ZMod p) := reps.flatMap fun v => (List.finRange dQ).map fun m col =>
          let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
          if hi : i' < a₀ then if hj : j' < a₀ then
            (c2FQMul F (c2FQMul F (sigma0 (coordsA v ⟨i', hi⟩)) (fun t => if t.1 == k' then 1 else 0))
              (coordsA v ⟨j', hj⟩)) m
          else 0 else 0
        let nsH := c2NullspaceZMod p nHVars (symRows ++ evalRows)
        if nsH.length != d0 then none
        else nsH.head?.bind fun solH =>
          let Hmat : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun i j k =>
            let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < nHVars then solH ⟨idx, h⟩ else 0
          let evalH (v : Fin a₀ → Fin dQ → ZMod p) : Fin dQ → ZMod p :=
            ∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (sigma0 (v i)) (Hmat i j)) (v j)
          let okAllIso := a0.all fun v => v == src0 || (c2IsZeroQ (evalH (coordsA v)) == r0.any (· == v))
          if c2IsZeroQ (c2FQDet F a₀ Hmat) || !okAllIso then none
          else some { xType := .su, spB := none, suH := some Hmat, omegaQ := none }
    let orthBranch (solQ : Fin nQVars → Fin dQ → ZMod p) : Option (C2PolarData p dQ a₀) :=
      let Qmat : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
        if j.1 ≤ k.1 then
          let idx := qVarIdx j.1 k.1
          if h : idx < nQVars then solQ ⟨idx, h⟩ else fun _ => 0
        else fun _ => 0
      let polarB : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
        if j == k then fun m => (2 : ZMod p) * Qmat j j m
        else if j.1 < k.1 then Qmat j k else Qmat k j
      let evalQ (v : Fin a₀ → Fin dQ → ZMod p) : Fin dQ → ZMod p :=
        qPairs.foldl (fun acc ⟨j, k⟩ =>
          let term := c2FQMul F (Qmat j k) (c2FQMul F (v j) (v k))
          fun m => acc m + term m) (fun _ => 0)
      let okAllSing := a0.all fun v => v == src0 || (c2IsZeroQ (evalQ (coordsA v)) == r0.any (· == v))
      if c2IsZeroQ (c2FQDet F a₀ polarB) || !okAllSing then none
      else some { xType := .orth, spB := none, suH := none, omegaQ := some Qmat }
    change (match c2FQNullspace F nQVars qRows with
      | [solQ] => orthBranch solQ
      | _ => suBranch) = some polar at hpol
    have hmatch_nil : ∀ (fn : (Fin nQVars → Fin dQ → ZMod p) → Option (C2PolarData p dQ a₀))
        (s : Option (C2PolarData p dQ a₀)),
        (match ([] : List (Fin nQVars → Fin dQ → ZMod p)) with | [solQ] => fn solQ | _ => s) = s := fun _ _ => rfl
    have hmatch_cons2 : ∀ (fn : (Fin nQVars → Fin dQ → ZMod p) → Option (C2PolarData p dQ a₀))
        (s : Option (C2PolarData p dQ a₀)) a b l,
        (match (a :: b :: l) with | [solQ] => fn solQ | _ => s) = s := fun _ _ _ _ _ => rfl
    have hmatch_sing : ∀ (fn : (Fin nQVars → Fin dQ → ZMod p) → Option (C2PolarData p dQ a₀))
        (s : Option (C2PolarData p dQ a₀)) a,
        (match [a] with | [solQ] => fn solQ | _ => s) = fn a := fun _ _ _ => rfl
    have hsu_done : suBranch = some polar →
        ∃ Hmat, polar = { xType := .su, spB := none, suH := some Hmat, omegaQ := none } ∧
          ∃ (f_u : ℕ) (σ₀ : K_Q ≃+* K_Q),
            dQ = 2 * f_u ∧ 1 ≤ f_u ∧ σ₀.symm = σ₀ ∧ σ₀ ≠ RingEquiv.refl _ ∧
            (∀ x, σ₀ x = x ^ (p ^ f_u)) ∧
            let H : A → A → K_Q := fun u v => ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * eF (Hmat i j) * v j
            IsHermitianForm σ₀ H ∧
            (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0 ∧ H (vecA x) (vecA x) = 0) ∧
            ∀ g : GalLab f ℓ,
              let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
              ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaUV K_Q A H ∧
                ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := by
      intro hsu
      dsimp only [suBranch] at hsu
      by_cases hmod2 : (dQ % 2 != 0) = true
      · rw [if_pos hmod2] at hsu; cases hsu
      rw [if_neg hmod2] at hsu
      let d0 := dQ / 2
      let sigma0 (x : Fin dQ → ZMod p) : Fin dQ → ZMod p := c2FQFrob F x d0
      let nHVars := a₀ * a₀ * dQ
      let symRows : List (Fin nHVars → ZMod p) := (List.finRange a₀).flatMap fun i =>
        ((List.finRange a₀).filter (i.1 ≤ ·.1)).flatMap fun j => (List.finRange dQ).map fun m col =>
          let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
          (if i' == j.1 && j' == i.1 && k' == m.1 then (1 : ZMod p) else 0) -
            (if i' == i.1 && j' == j.1 then sigma0 (fun t => if t.1 == k' then 1 else 0) m else 0)
      let evalRows : List (Fin nHVars → ZMod p) := reps.flatMap fun v => (List.finRange dQ).map fun m col =>
        let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
        if hi : i' < a₀ then if hj : j' < a₀ then
          (c2FQMul F (c2FQMul F (sigma0 (coordsA v ⟨i', hi⟩)) (fun t => if t.1 == k' then 1 else 0))
            (coordsA v ⟨j', hj⟩)) m
        else 0 else 0
      let nsH := c2NullspaceZMod p nHVars (symRows ++ evalRows)
      change (if nsH.length != d0 then none else nsH.head?.bind fun solH =>
        let Hmat : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun i j k =>
          let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < nHVars then solH ⟨idx, h⟩ else 0
        let evalH (v : Fin a₀ → Fin dQ → ZMod p) : Fin dQ → ZMod p :=
          ∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (sigma0 (v i)) (Hmat i j)) (v j)
        let okAllIso := a0.all fun v => v == src0 || (c2IsZeroQ (evalH (coordsA v)) == r0.any (· == v))
        if c2IsZeroQ (c2FQDet F a₀ Hmat) || !okAllIso then none
        else some { xType := .su, spB := none, suH := some Hmat, omegaQ := none }) = some polar at hsu
      by_cases hns_len : (nsH.length != d0) = true
      · rw [if_pos hns_len] at hsu; cases hsu
      rw [if_neg hns_len] at hsu
      cases hhd : nsH.head? with
      | none => rw [hhd] at hsu; cases hsu
      | some solH =>
        rw [hhd] at hsu
        let Hmat : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun i j k =>
          let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < nHVars then solH ⟨idx, h⟩ else 0
        let evalH (v : Fin a₀ → Fin dQ → ZMod p) : Fin dQ → ZMod p :=
          ∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (sigma0 (v i)) (Hmat i j)) (v j)
        let okAllIso := a0.all fun v => v == src0 || (c2IsZeroQ (evalH (coordsA v)) == r0.any (· == v))
        change (if c2IsZeroQ (c2FQDet F a₀ Hmat) || !okAllIso then none
          else some { xType := .su, spB := none, suH := some Hmat, omegaQ := none }) = some polar at hsu
        by_cases hbadH : (c2IsZeroQ (c2FQDet F a₀ Hmat) || !okAllIso) = true
        · rw [if_pos hbadH] at hsu; cases hsu
        rw [if_neg hbadH] at hsu
        obtain rfl := Option.some.inj hsu
        have hmod2' : dQ % 2 = 0 := by simpa [bne_iff_ne] using hmod2
        have hns_len' : nsH.length = d0 := by simpa [bne_iff_ne] using hns_len
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbadH
        refine ⟨Hmat, rfl, c2RecoverPolarSU_sound hO hg hdQ ha0 hb F eF he0 he1 heAdd heMul heSmul heFrob heInv
          alg hSub hvi hiv hAGL horb3 hr0_sub hsaBig_sub ι hι_mat hWsplit hmod2' hns_len'
          (List.mem_of_head? hhd) (Bool.eq_false_iff.2 hbadH.1) hbadH.2 hchk⟩
    cases hnsQ : c2FQNullspace F nQVars qRows with
    | cons solQ tlQ =>
      cases tlQ with
      | nil =>
        -- Case `.orth`!
        rw [hnsQ, hmatch_sing orthBranch suBranch solQ] at hpol
        dsimp only [orthBranch] at hpol
        set Qmat : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
          if j.1 ≤ k.1 then
            let idx := qVarIdx j.1 k.1
            if h : idx < nQVars then solQ ⟨idx, h⟩ else fun _ => 0
          else fun _ => 0
        set polarB : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
          if j == k then fun m => (2 : ZMod p) * Qmat j j m
          else if j.1 < k.1 then Qmat j k else Qmat k j
        let evalQ0 (v : Fin a₀ → Fin dQ → ZMod p) : Fin dQ → ZMod p :=
          qPairs.foldl (fun acc ⟨j, k⟩ =>
            let term := c2FQMul F (Qmat j k) (c2FQMul F (v j) (v k))
            fun m => acc m + term m) (fun _ => 0)
        let okAllSing0 := a0.all fun v => v == src0 || (c2IsZeroQ (evalQ0 (coordsA v)) == r0.any (· == v))
        change (if c2IsZeroQ (c2FQDet F a₀ polarB) || !okAllSing0 then none
          else some { xType := .orth, spB := none, suH := none, omegaQ := some Qmat }) = some polar at hpol
        by_cases hbadQ : (c2IsZeroQ (c2FQDet F a₀ polarB) || !okAllSing0) = true
        · rw [if_pos hbadQ] at hpol; cases hpol
        rw [if_neg hbadQ] at hpol
        obtain rfl := Option.some.inj hpol
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbadQ
        rcases hbadQ with ⟨hdetQ_nz, hokSing⟩
        exact ⟨Qmat, rfl, c2RecoverPolar_orth_sound ha0 hb F eF he0 he1 heAdd heMul heSmul heInv
          alg hvi hiv hAGL horb3_spec hr0_sub hsaBig_sub ι hι_mat hWsplit
          (fun u w hu hw => hvecAOf_tmul u w hu hw) hqPairs_all.1 hqPairs_all.2 hnsQ Qmat rfl
          hdetQ_nz hokSing hchk⟩
      | cons s2 tl2 =>
        rw [hnsQ, hmatch_cons2 orthBranch suBranch solQ s2 tl2] at hpol
        obtain ⟨Hmat, hpeq, hrest⟩ := hsu_done hpol
        rw [hpeq]; exact ⟨Hmat, rfl, hrest⟩
    | nil =>
      rw [hnsQ, hmatch_nil orthBranch suBranch] at hpol
      obtain ⟨Hmat, hpeq, hrest⟩ := hsu_done hpol
      rw [hpeq]; exact ⟨Hmat, rfl, hrest⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
