import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreA

/-!
# `F3.cl b = 1` affine outer solver core, part B

Unitary coset coverage (`unitaryCosets?_spec`), `flatMap_map_coset_uniq`, `orthoCoords_sum_eq`,
`ortho_coords_lin_basis`, `det_GUV_norm`, and the small permutation/reflection helpers.
-/
set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP

open scoped Pointwise commutatorElement Matrix

noncomputable section
section Part1B_Cosets

theorem flatMap_pair_nodup {α : Type*} {n : ℕ} (l : List α) (f1 f2 : α → Perm (Fin n))
    (hl : l.Nodup) (h12 : ∀ a₁ ∈ l, ∀ a₂ ∈ l, f1 a₁ ≠ f2 a₂)
    (h1 : ∀ a₁ ∈ l, ∀ a₂ ∈ l, f1 a₁ = f1 a₂ → a₁ = a₂)
    (h2 : ∀ a₁ ∈ l, ∀ a₂ ∈ l, f2 a₁ = f2 a₂ → a₁ = a₂) :
    (l.flatMap fun a => [f1 a, f2 a]).Nodup := by
  have heq : l.flatMap (fun a => [f1 a, f2 a]) = l.flatMap fun a => ([false, true].map fun b => if b then f2 a else f1 a) := by congr 1
  rw [heq]; refine List.nodup_iff_injective_getElem.2 fun i j he => ?_
  exact flatMap_map_coset_uniq (S₀ := ⊥) l (fun _ => [false, true])
    (fun a b => if b then f2 a else f1 a) hl (fun _ _ => by decide)
    (fun a1 ha1 b1 _ a2 ha2 b2 _ t ht h => by
      rw [Subgroup.mem_bot] at ht; subst ht; rw [mul_one] at h
      cases b1 <;> cases b2
      · exact ⟨h1 a1 ha1 a2 ha2 h, rfl⟩
      · exact absurd h (h12 a1 ha1 a2 ha2)
      · exact absurd h.symm (h12 a2 ha2 a1 ha1)
      · exact ⟨h2 a1 ha1 a2 ha2 h, rfl⟩)
    i j 1 rfl (by simpa using he)

theorem orthoCoords_sum_eq {q a0 : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    (Bff : (Fin a0 → Fin q) → (Fin a0 → Fin q) → Fin q) (BK : (Fin a0 → K) → (Fin a0 → K) → K)
    (hBK_add : ∀ u v w, BK u (v + w) = BK u v + BK u w) (hBK_smul : ∀ u (c : K) v, BK u (c • v) = c * BK u v)
    (hBK_la : ∀ u v w, BK (u + v) w = BK u w + BK v w) (hBK_ls : ∀ (c : K) u w, BK u w = 0 → BK (c • u) w = 0)
    (hBK_eq : ∀ u v, ρ (Bff u v) = BK (vecOf ρ u) (vecOf ρ v)) (hBK_nd : ∀ w, (∀ u, BK u w = 0) → w = 0)
    (denoms : List (Fin q)) (es : List (Fin a0 → Fin q)) (he_len : es.length = a0) (hd_len : denoms.length = a0)
    (horth : ∀ i j : Fin a0, BK (vecOf ρ (es[i.1]'(by omega))) (vecOf ρ (es[j.1]'(by omega))) = if i = j then ρ (denoms[i.1]'(by omega)) else 0)
    (hdne : ∀ i : Fin a0, ρ (denoms[i.1]'(by omega)) ≠ 0) (v : Fin a0 → Fin q) :
    vecOf ρ v = ∑ i : Fin es.length, (BK (vecOf ρ es[i.1]) (vecOf ρ v) / ρ (denoms[i.1]'(by omega))) • vecOf ρ es[i.1] := by
  have hid := orthoCoords_recon_id ρ h0 h1 hadd hmul Bff BK hBK_add hBK_smul hBK_la hBK_ls hBK_eq hBK_nd denoms es he_len hd_len horth hdne v
  have hclen : (orthoCoords ops Bff denoms es v).length = es.length := by simp [orthoCoords, he_len, hd_len]
  conv_lhs => rw [← hid, orthoRecon_eq ρ h0 hadd hmul es _ hclen]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [orthoCoords, List.getElem_map, List.getElem_zip]
  rw [ffDiv_eq ρ h1 hmul (hdne ⟨i.1, by omega⟩), hBK_eq]

theorem basisFrobPow_vecOf {q a0 : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    (Bff : (Fin a0 → Fin q) → (Fin a0 → Fin q) → Fin q) (BK : (Fin a0 → K) → (Fin a0 → K) → K)
    (hBK_eq : ∀ u v, ρ (Bff u v) = BK (vecOf ρ u) (vecOf ρ v))
    (denoms : List (Fin q)) (es : List (Fin a0 → Fin q)) (he_len : es.length = a0) (hd_len : denoms.length = a0)
    (hdne : ∀ i : Fin a0, ρ (denoms[i.1]'(by omega)) ≠ 0) (lastScale : Fin q) (ePow : ℕ) (v : Fin a0 → Fin q) :
    vecOf ρ (basisFrobPow ops Bff denoms es lastScale ePow v) =
      ∑ i : Fin es.length, ((if i.1 + 1 = es.length then ρ lastScale else 1) *
        (BK (vecOf ρ es[i.1]) (vecOf ρ v) / ρ (denoms[i.1]'(by omega))) ^ ePow) • vecOf ρ es[i.1] := by
  have hclen : ((orthoCoords ops Bff denoms es v).zipIdx.map fun (c, idx) =>
      let cp := ops.pow c ePow; if idx + 1 == es.length then ops.mul lastScale cp else cp).length = es.length := by
    simp [orthoCoords, he_len, hd_len]
  rw [basisFrobPow, orthoRecon_eq ρ h0 hadd hmul es _ hclen]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add, orthoCoords, List.getElem_zip, apply_ite]
  rw [ffPow_eq ρ h1 hmul, ffDiv_eq ρ h1 hmul (hdne ⟨i.1, by omega⟩), hBK_eq]
  set_option maxRecDepth 10000 in
  split_ifs with heq <;> simp_all [hmul, ffPow_eq ρ h1 hmul, ffDiv_eq ρ h1 hmul (hdne ⟨i.1, by omega⟩), hBK_eq]

theorem ortho_coords_lin_basis {a0 : ℕ} {K : Type*} [Field K]
    (BK : (Fin a0 → K) → (Fin a0 → K) → K)
    (hBK_add : ∀ u v w, BK u (v + w) = BK u v + BK u w) (hBK_smul : ∀ u (c : K) v, BK u (c • v) = c * BK u v)
    (denoms : List K) (es : List (Fin a0 → K)) (he_len : es.length = a0) (hd_len : denoms.length = a0)
    (horth : ∀ i j : Fin es.length, BK es[i.1] es[j.1] = if i = j then denoms[i.1]'(by omega) else 0)
    (hdne : ∀ i : Fin es.length, denoms[i.1]'(by omega) ≠ 0) :
    LinearIndependent K (fun i : Fin es.length => es[i.1]) ∧
    Submodule.span K (Set.range fun i : Fin es.length => es[i.1]) = ⊤ := by
  have hlin : ∀ (s : Finset (Fin es.length)) (u : Fin a0 → K) (g : Fin es.length → Fin a0 → K), BK u (∑ i ∈ s, g i) = ∑ i ∈ s, BK u (g i) := fun s u g => by
    classical
    induction s using Finset.induction with
    | empty => simpa using (hBK_smul u 0 0).trans (zero_mul _)
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hBK_add, ih]
  have hli : LinearIndependent K (fun i : Fin es.length => es[i.1]) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have := hlin Finset.univ es[i.1] (fun j => g j • es[j.1])
    rw [hg, show BK es[i.1] 0 = 0 from by simpa using (hBK_smul _ 0 0).trans (zero_mul _)] at this
    have h0j : ∀ j : Fin es.length, BK es[i.1] (g j • es[j.1]) = if j = i then g i * denoms[i.1]'(by omega) else 0 := fun j => by
      rw [hBK_smul]; have hij := horth i j
      split_ifs with heq
      · subst heq; rw [ite_eq_left rfl] at hij; simp [hij]
      · rw [ite_eq_right (Ne.symm heq)] at hij; simp [hij]
    simp_rw [h0j] at this; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
    exact mul_right_cancel₀ (hdne i) (by simpa using this.symm)
  exact ⟨hli, Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun, he_len])⟩

theorem det_GUV_norm {p fDeg a0 : ℕ} [Fact p.Prime] {σ : GaloisField p fDeg ≃+* GaloisField p fDeg}
    {B : (Fin a0 → GaloisField p fDeg) → (Fin a0 → GaloisField p fDeg) → GaloisField p fDeg}
    (hB : IsHermitianForm σ B) (es : List (Fin a0 → GaloisField p fDeg)) (he_len : es.length = a0)
    (horth : ∀ i j : Fin es.length, B es[i.1] es[j.1] = if i = j then 1 else 0)
    {L : (Fin a0 → GaloisField p fDeg) ≃ₗ[GaloisField p fDeg] (Fin a0 → GaloisField p fDeg)}
    (hLB : ∀ u v, B (L u) (L v) = B u v) :
    LinearMap.det L.toLinearMap * σ (LinearMap.det L.toLinearMap) = 1 := by
  let K := GaloisField p fDeg
  have ⟨hli, htop⟩ := ortho_coords_lin_basis B hB.1 (fun u c v => hB.2.1 c u v) (List.replicate a0 (1 : K)) es he_len (by simp)
    (fun i j => by simpa using horth i j) (fun _ => by simp)
  let b : Module.Basis (Fin es.length) K (Fin a0 → K) := Module.Basis.mk hli (le_of_eq htop.symm)
  have hbe : ∀ i, b i = es[i.1] := fun i => Module.Basis.mk_apply hli _ i
  let A : Matrix (Fin es.length) (Fin es.length) K := LinearMap.toMatrix b b L.toLinearMap
  have hLb : ∀ j : Fin es.length, L (es[j.1]) = ∑ k : Fin es.length, A k j • es[k.1] := fun j => by
    have hsum := (b.sum_repr (L (b j))).symm
    rw [hbe j] at hsum; simpa [A, hbe, LinearMap.toMatrix_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hsum
  have hmat : (A.map σ).transpose * A = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply]
    have hij := (hLB es[i.1] es[j.1]).trans (horth i j)
    rw [hLb i, hLb j] at hij
    have hsumL : ∀ (u : Fin a0 → K) (f : Fin es.length → K),
        B (∑ k : Fin es.length, f k • es[k.1]) u = ∑ k : Fin es.length, σ (f k) * B es[k.1] u := fun u f => by
      classical
      rw [hB.2.2.1]; have : ∀ (s : Finset (Fin es.length)),
          B u (∑ k ∈ s, f k • es[k.1]) = ∑ k ∈ s, f k * B u es[k.1] := fun s => by
        induction s using Finset.induction with
        | empty => simpa using (hB.2.1 0 u 0).trans (zero_mul _)
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, hB.2.1, ih]
      rw [this Finset.univ, map_sum]; refine Finset.sum_congr rfl fun k _ => by rw [map_mul, ← hB.2.2.1]
    have hsumR : ∀ (u : Fin a0 → K) (f : Fin es.length → K),
        B u (∑ k : Fin es.length, f k • es[k.1]) = ∑ k : Fin es.length, f k * B u es[k.1] := fun u f => by
      classical
      have : ∀ (s : Finset (Fin es.length)),
          B u (∑ k ∈ s, f k • es[k.1]) = ∑ k ∈ s, f k * B u es[k.1] := fun s => by
        induction s using Finset.induction with
        | empty => simpa using (hB.2.1 0 u 0).trans (zero_mul _)
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, hB.2.1, ih]
      exact this Finset.univ
    rw [hsumL] at hij
    have hev : ∑ k : Fin es.length, σ (A k i) * B es[k.1] (∑ l : Fin es.length, A l j • es[l.1]) =
        ∑ k : Fin es.length, σ (A k i) * A k j := Finset.sum_congr rfl fun k _ => by
      rw [hsumR, Finset.sum_congr rfl fun l _ => by rw [horth k l, mul_ite, mul_one, mul_zero]]
      simp [Finset.sum_ite_eq']
    rw [hev] at hij; exact hij
  have hdet_eq : LinearMap.det L.toLinearMap = A.det := (LinearMap.det_toMatrix b L.toLinearMap).symm
  have hdet_mul := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet_mul
  rw [show (A.map ⇑σ).det = σ A.det from by
    show ((RingHom.mapMatrix σ.toRingHom) A).det = σ A.det
    exact (RingHom.map_det σ.toRingHom A).symm] at hdet_mul
  rw [hdet_eq, mul_comm]; exact hdet_mul

/-- `sigma_eq_pow_q0` for `GaloisField p fDeg` with `fDeg = 2 * f0` (transported by `subst`). -/
theorem sigma_eq_pow_q0_of_hf2 {q q0 p fDeg f0 : ℕ} [Fact p.Prime] (hf0 : 1 ≤ f0) (hf2 : fDeg = 2 * f0)
    (hq : q = p ^ fDeg) (hq0 : q0 = p ^ f0) {ops : FFOps q} (ρ : Fin q ≃ GaloisField p fDeg)
    (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1)
    (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    {σ : GaloisField p fDeg ≃+* GaloisField p fDeg} (hσ2 : σ.symm = σ) (hσne : σ ≠ RingEquiv.refl _) :
    ∀ y : GaloisField p fDeg, σ y = y ^ q0 := by
  subst hf2
  exact sigma_eq_pow_q0 hf0 hq hq0 ρ h0 h1 hadd hmul hσ2 hσne

theorem permCongr_symm_cancel {α β : Type*} (e : α ≃ β) (p : Perm α) :
    e.symm.permCongr (e.permCongr p) = p := by
  ext x; simp [Equiv.permCongr_apply]

theorem permCongr_cancel {α β : Type*} (e : α ≃ β) (p : Perm β) :
    e.permCongr (e.symm.permCongr p) = p := by
  ext x; simp [Equiv.permCongr_apply]

theorem permCongr_inv_perm {α β : Type*} (e : α ≃ β) (p : Perm α) :
    e.permCongr p⁻¹ = (e.permCongr p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Equiv.permCongr_mul, inv_mul_cancel, permCongr_one_perm])

theorem permCongr_pow_perm {α β : Type*} (e : α ≃ β) (p : Perm α) (r : ℕ) :
    e.permCongr (p ^ r) = (e.permCongr p) ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero, permCongr_one_perm]
  | succ r ih => rw [pow_succ, pow_succ, Equiv.permCongr_mul, ih]

theorem mem_SLV_iff_det {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (L : V ≃ₗ[K] V) :
    L.toEquiv ∈ SLV K V ↔ LinearMap.det L.toLinearMap = 1 := by
  constructor
  · rintro ⟨L', hL', he⟩
    have hLL : L' = L := linearToPerm_injective K V he
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hLL] at hL'
    rw [← LinearEquiv.coe_det, hL', Units.val_one]
  · intro h
    exact ⟨L, by rw [SetLike.mem_coe, MonoidHom.mem_ker, ← Units.val_inj, LinearEquiv.coe_det, Units.val_one]; exact h, rfl⟩

theorem exists_primGen_GF {p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) :
    ∃ ζ : GaloisField p fDeg, ζ ≠ 0 ∧ ∀ x : GaloisField p fDeg, x ≠ 0 → ∃ k < p ^ fDeg - 1, ζ ^ k = x := by
  classical
  let _ : Fintype (GaloisField p fDeg) := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField p fDeg)ˣ)
  have hcard : Fintype.card (GaloisField p fDeg)ˣ = p ^ fDeg - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega)]
  have hord : orderOf u = p ^ fDeg - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, hcard]
  refine ⟨u, u.ne_zero, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 (hu (Units.mk0 x hx))
  have h1 : u ^ (k % orderOf u) = Units.mk0 x hx := by rw [pow_mod_orderOf]; exact hk
  exact ⟨k % orderOf u, lt_of_lt_of_eq (Nat.mod_lt k (orderOf_pos u)) hord, by
    have := congrArg Units.val h1; rwa [Units.val_pow_eq_pow_val, Units.val_mk0] at this⟩

theorem sigmaP_pow_inj' {p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) {r₁ r₂ : ℕ} (hr₁ : r₁ < fDeg) (hr₂ : r₂ < fDeg)
    (heq : ∀ x : GaloisField p fDeg, x ^ (p ^ r₁) = x ^ (p ^ r₂)) : r₁ = r₂ := by
  obtain ⟨ζ, hζ0, hζ⟩ := exists_primGen_GF (p := p) hf
  exact sigmaP_pow_inj hf (q := p ^ fDeg) rfl hζ0 hζ hr₁ hr₂ heq

set_option maxHeartbeats 1000000 in
theorem unitaryCosets?_spec {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : UnitaryCtx ℓ M) {es : List (Fin M.a0 → Fin M.q)}
    (hes : unitaryOrthoBasis? M = some es) {u0 : Fin M.q}
    (hu0_norm : C.ρ u0 * C.σ (C.ρ u0) = 1)
    (hu0_gen : ∀ y : GaloisField M.p M.fDeg, y * C.σ y = 1 → ∃ k < M.q0 + 1, (C.ρ u0) ^ k = y) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let B := hermFormOfMat C.σ C.ρ M.hMat
    (∃ res, unitaryCosets? M es u0 = some res) ∧
    (∀ rc cosetsA0, unitaryCosets? M es u0 = some (rc, cosetsA0) →
      (∀ c ∈ cosetsA0, c ∈ Geometry.tr C.ι.symm (GammaUV K V B)) ∧
      (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 ∧
      (1 : Perm (Fin f.natDegree)) ∈ rc ∧
      (∀ g0 ∈ rc, g0 ∈ Geometry.tr C.ι.symm (GammaUV K V B) ∧ g0 M.origin = M.origin ∧
        ∃ (r : ℕ) (lam : Fin M.q), r < M.fDeg ∧ C.ρ lam ≠ 0 ∧
          ∀ u v : V, B (C.ι.permCongr g0 u) (C.ι.permCongr g0 v) = (C.ρ lam * C.σ (C.ρ lam)) ^ (M.p ^ r) * (B u v) ^ (M.p ^ r)) ∧
      (∀ g ∈ Geometry.tr C.ι.symm (GammaUV K V B),
        ∃ c ∈ cosetsA0, ∃ s ∈ Geometry.tr C.ι.symm (SUV K V B), g = c * s) ∧
      (∀ (i j : Fin cosetsA0.length) s, s ∈ Geometry.tr C.ι.symm (SUV K V B) →
        cosetsA0.get i = cosetsA0.get j * s → i = j) ∧
      rc.length ≤ M.fDeg * M.q ∧ cosetsA0.length ≤ M.fDeg * M.q * (M.q0 + 1) ∧
      (∀ g0 ∈ rc, ∀ g0' ∈ rc, g0 ≠ g0' →
        ∀ (r r' : ℕ) (lam lam' : Fin M.q), r < M.fDeg → r' < M.fDeg → C.ρ lam ≠ 0 → C.ρ lam' ≠ 0 →
          (∀ u v : V, B (C.ι.permCongr g0 u) (C.ι.permCongr g0 v) = (C.ρ lam * C.σ (C.ρ lam)) ^ (M.p ^ r) * (B u v) ^ (M.p ^ r)) →
          (∀ u v : V, B (C.ι.permCongr g0' u) (C.ι.permCongr g0' v) = (C.ρ lam' * C.σ (C.ρ lam')) ^ (M.p ^ r') * (B u v) ^ (M.p ^ r')) →
          r ≠ r' ∨ (C.ρ lam * C.σ (C.ρ lam)) ^ (M.p ^ r) ≠ (C.ρ lam' * C.σ (C.ρ lam')) ^ (M.p ^ r')) ∧
      (∀ i : Fin cosetsA0.length, ∃ g0 ∈ rc, ∃ (j : ℕ) (djL : V ≃ₗ[K] V), j < M.q0 + 1 ∧
        djL.toEquiv ∈ GUV K V B ∧ LinearMap.det djL.toLinearMap = (C.ρ u0) ^ j ∧
        cosetsA0.get i = g0 * C.ι.symm.permCongr djL.toEquiv ∧
        ∀ i' : Fin cosetsA0.length, i ≠ i' →
          ∀ g0' ∈ rc, ∀ (j' : ℕ) (djL' : V ≃ₗ[K] V), j' < M.q0 + 1 →
            djL'.toEquiv ∈ GUV K V B → LinearMap.det djL'.toLinearMap = (C.ρ u0) ^ j' →
            cosetsA0.get i' = g0' * C.ι.symm.permCongr djL'.toEquiv →
            g0 ≠ g0' ∨ (g0 = g0' ∧ j ≠ j'))) := by
  classical
  intro K V B
  have hba := (unitaryOrthoBasis?_spec C).2 es hes
  have he_len : es.length = M.a0 := hba.1
  have horth : ∀ i j : Fin es.length, B (vecOf C.ρ es[i.1]) (vecOf C.ρ es[j.1]) = if i = j then 1 else 0 := hba.2
  let denoms := List.replicate M.a0 M.ops.one
  have hd_len : denoms.length = M.a0 := by simp [denoms]
  have hdne : ∀ i : Fin M.a0, C.ρ (denoms[i.1]'(by omega)) ≠ 0 := fun i => by simp [denoms, C.h1]
  have hB_lin : ∀ u (c : K) v, B u (c • v) = c * B u v := fun u c v => C.hHerm.2.1 c u v
  have hB_add : ∀ u v w, B u (v + w) = B u v + B u w := C.hHerm.1
  have hB_la : ∀ u v w, B (u + v) w = B u w + B v w := fun u v w => herm_add_left C.hHerm u v w
  have hB_ls : ∀ (c : K) u w, B u w = 0 → B (c • u) w = 0 := fun c u w h => by
    rw [show B (c • u) w = C.σ c * B u w from herm_smul_left C.hHerm c u w, h, mul_zero]
  have hB_sl : ∀ (c : K) u w, B (c • u) w = C.σ c * B u w := fun c u w => herm_smul_left C.hHerm c u w
  have hB_sum : ∀ {ι : Type} (s : Finset ι) (u : V) (f : ι → V), B u (∑ i ∈ s, f i) = ∑ i ∈ s, B u (f i) :=
    fun s u f => herm_sum C.hHerm s u f
  have hB_eq : ∀ u v, C.ρ (ffHermBilin M.ops M.frob M.hMat u v) = B (vecOf C.ρ u) (vecOf C.ρ v) :=
    fun u v => ffHermBilin_eq C.h0 C.hadd C.hmul C.hσ M.hMat u v
  have hB_nd : ∀ w, (∀ u, B u w = 0) → w = 0 := fun w h =>
    C.hHerm.2.2.2 w (fun y => by
      rw [show hermFormOfMat C.σ C.ρ M.hMat w y = C.σ (hermFormOfMat C.σ C.ρ M.hMat y w) from C.hHerm.2.2.1 w y,
        show hermFormOfMat C.σ C.ρ M.hMat y w = 0 from h y, map_zero])
  have horth_d : ∀ i j : Fin M.a0, B (vecOf C.ρ (es[i.1]'(by omega))) (vecOf C.ρ (es[j.1]'(by omega))) =
      if i = j then C.ρ (denoms[i.1]'(by omega)) else 0 := fun i j => by
    simpa [denoms, C.h1, Fin.ext_iff] using horth ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have ⟨hli, htop⟩ := ortho_coords_lin_basis B hB_add hB_lin (List.replicate M.a0 (1 : K)) (es.map (vecOf C.ρ))
    (by simp [he_len]) (by simp) (fun i j => by simpa [Fin.ext_iff] using horth ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩) (fun _ => by simp)
  let b0 : Module.Basis (Fin (es.map (vecOf C.ρ)).length) K V := Module.Basis.mk hli (le_of_eq htop.symm)
  let b : Module.Basis (Fin es.length) K V := b0.reindex (finCongr (show (es.map (vecOf C.ρ)).length = es.length by simp))
  have hbe : ∀ i : Fin es.length, b i = vecOf C.ρ es[i.1] := fun i => by
    simp [b, b0, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  have hb_sum : ∀ v : V, v = ∑ i : Fin es.length, (B (vecOf C.ρ es[i.1]) v) • vecOf C.ρ es[i.1] := fun v => by
    have hsum := orthoCoords_sum_eq C.ρ C.h0 C.h1 C.hadd C.hmul (ffHermBilin M.ops M.frob M.hMat) B
      hB_add hB_lin hB_la hB_ls hB_eq hB_nd denoms es he_len hd_len horth_d hdne (fun j => C.ρ.symm (v j))
    have hve : vecOf C.ρ (fun j => C.ρ.symm (v j)) = v := funext fun j => by simp [vecOf]
    rw [hve] at hsum; simpa [denoms, C.h1] using hsum
  have hB_coords : ∀ u v : V, B u v = ∑ i : Fin es.length, C.σ (B (vecOf C.ρ es[i.1]) u) * B (vecOf C.ρ es[i.1]) v := fun u v => by
    conv_lhs => rw [hb_sum u]
    have hsumL : ∀ (s : Finset (Fin es.length)) (f : Fin es.length → K),
        B (∑ k ∈ s, f k • vecOf C.ρ es[k.1]) v = ∑ k ∈ s, C.σ (f k) * B (vecOf C.ρ es[k.1]) v := fun s f => by
      induction s using Finset.induction with
      | empty => simpa using (herm_smul_left C.hHerm 0 0 v).trans (by simp)
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB_la, hB_sl, ih]
    exact hsumL Finset.univ _
  let frobPow (r : ℕ) (v : V) : V := ∑ i : Fin es.length, (B (vecOf C.ρ es[i.1]) v) ^ (M.p ^ r) • vecOf C.ρ es[i.1]
  have hfrob_c : ∀ r v (i : Fin es.length), B (vecOf C.ρ es[i.1]) (frobPow r v) = (B (vecOf C.ρ es[i.1]) v) ^ (M.p ^ r) := fun r v i => by
    dsimp only [frobPow]; rw [hB_sum]
    have hterm : ∀ j : Fin es.length, B (vecOf C.ρ es[i.1]) ((B (vecOf C.ρ es[j.1]) v) ^ (M.p ^ r) • vecOf C.ρ es[j.1]) =
        if j = i then (B (vecOf C.ρ es[i.1]) v) ^ (M.p ^ r) else 0 := fun j => by
      rw [hB_lin, horth i j]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : ¬ i = j := fun h => hji h.symm
        rw [if_neg hij, if_neg hji, mul_zero]
    simp_rw [hterm]; simp [Finset.sum_ite_eq']
  have hfrob_mul : ∀ r s v, frobPow r (frobPow s v) = frobPow (r + s) v := fun r s v => by
    dsimp only [frobPow]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfrob_c s v i, ← pow_mul, add_comm r s, pow_add]
  have hfrob_fDeg : ∀ v, frobPow M.fDeg v = v := fun v => by
    dsimp only [frobPow]; conv_rhs => rw [hb_sum v]
    exact Finset.sum_congr rfl fun i _ => by rw [sigmaP_pow_fDeg C.hfDeg]
  have hfrob_zero : ∀ v, frobPow 0 v = v := fun v => by dsimp only [frobPow]; simp [← hb_sum v]
  have hfrob_per : ∀ n v, frobPow (n + M.fDeg) v = frobPow n v := fun n v => by
    rw [← hfrob_mul, hfrob_fDeg]
  have hfrob_blk : ∀ (k n : ℕ) v, frobPow (M.fDeg * k + n) v = frobPow n v := fun k n v => by
    induction k with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ k ih => rw [show M.fDeg * (k + 1) + n = (M.fDeg * k + n) + M.fDeg by ring, hfrob_per, ih]
  have hfrob_sum_eq : ∀ r : ℕ, M.fDeg - r % M.fDeg + r = M.fDeg * (r / M.fDeg + 1) := fun r => by
    have hm := Nat.mod_lt r C.hfDeg; have hd := Nat.div_add_mod r M.fDeg
    rw [Nat.mul_add, Nat.mul_one]
    generalize r % M.fDeg = m at *
    generalize M.fDeg * (r / M.fDeg) = t at *
    omega
  let frobPerm (r : ℕ) : Perm V :=
    ⟨frobPow r, frobPow (M.fDeg - r % M.fDeg),
      fun v => by
        rw [hfrob_mul, hfrob_sum_eq r]
        have := hfrob_blk (r / M.fDeg + 1) 0 v; rwa [add_zero, hfrob_zero] at this,
      fun v => by
        rw [hfrob_mul, add_comm, hfrob_sum_eq r]
        have := hfrob_blk (r / M.fDeg + 1) 0 v; rwa [add_zero, hfrob_zero] at this⟩
  have hfrobPerm_pow : ∀ r, (frobPerm 1) ^ r = frobPerm r := fun r => by
    induction r with
    | zero => exact Equiv.ext fun v => by rw [pow_zero]; exact (hfrob_zero v).symm
    | succ r ih => rw [pow_succ, ih]; exact Equiv.ext fun v => hfrob_mul r 1 v
  have hfrob_eq' : ∀ r v, frobPerm r v = ∑ i : Fin es.length,
      ((sigmaP (p := M.p) (fDeg := M.fDeg) ^ r : K ≃+* K)) (B (vecOf C.ρ es[i.1]) v) • vecOf C.ρ es[i.1] := fun r v => by
    show frobPow r v = _
    dsimp only [frobPow]; simp only [sigmaP_pow_apply]
  have hfrobPerm_add : ∀ r x y, frobPerm r (x + y) = frobPerm r x + frobPerm r y := fun r x y => by
    rw [hfrob_eq', hfrob_eq', hfrob_eq', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hB_add, map_add, add_smul]
  have hfrobPerm_smul' : ∀ r (a : K) x, frobPerm r (a • x) = (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r : K ≃+* K) a • frobPerm r x := fun r a x => by
    rw [hfrob_eq', hfrob_eq', Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hB_lin, map_mul, smul_smul]
  have hfrobPerm_mem : ∀ r, frobPerm r ∈ GammaUV K V B := fun r => by
    let θ : K ≃+* K := sigmaP (p := M.p) (fDeg := M.fDeg) ^ r
    have hθ : ∀ x : K, θ x = x ^ (M.p ^ r) := fun x => sigmaP_pow_apply r x
    have hFeq : ∀ v, frobPerm r v = ∑ i : Fin es.length, θ (B (vecOf C.ρ es[i.1]) v) • vecOf C.ρ es[i.1] := fun v => by
      show frobPow r v = _
      dsimp only [frobPow]; simp only [hθ]
    have hFadd : ∀ x y, frobPerm r (x + y) = frobPerm r x + frobPerm r y := fun x y => by
      rw [hFeq, hFeq, hFeq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hB_add, map_add, add_smul]
    have hFsmul : ∀ (a : K) x, frobPerm r (a • x) = θ a • frobPerm r x := fun a x => by
      rw [hFeq, hFeq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hB_lin, map_mul, smul_smul]
    refine ⟨⟨θ, hFadd, hFsmul⟩, θ, 1, one_ne_zero, hFsmul, fun x y => ?_⟩
    rw [one_mul, hB_coords (frobPerm r x) (frobPerm r y), hB_coords x y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ∀ v, B (vecOf C.ρ es[i.1]) (frobPerm r v) = θ (B (vecOf C.ρ es[i.1]) v) := fun v => by
      rw [hθ]; exact hfrob_c r v i
    rw [hc x, hc y, map_mul]
    congr 1
    rw [hθ, hθ, map_pow]
  let fwd := basisFrobPow M.ops (ffHermBilin M.ops M.frob M.hMat) denoms es M.ops.one M.p
  have hfwd_vec : ∀ v, vecOf C.ρ (fwd v) = frobPerm 1 (vecOf C.ρ v) := fun v => by
    have hv := basisFrobPow_vecOf C.ρ C.h0 C.h1 C.hadd C.hmul (ffHermBilin M.ops M.frob M.hMat) B hB_eq denoms es he_len hd_len hdne M.ops.one M.p v
    simpa [fwd, denoms, C.h1, frobPerm, frobPow, pow_one] using hv
  have hfrob_inv : (frobPerm 1)⁻¹ = frobPerm (M.fDeg - 1) := by
    rw [inv_eq_iff_mul_eq_one, show frobPerm 1 * frobPerm (M.fDeg - 1) = frobPerm M.fDeg from Equiv.ext fun w =>
      (hfrob_mul 1 (M.fDeg - 1) w).trans (congrArg (fun n => frobPow n w) (Nat.add_sub_cancel' C.hfDeg))]
    exact Equiv.ext hfrob_fDeg
  have hfwd_it : ∀ k v, vecOf C.ρ (Nat.iterate fwd k v) = frobPerm k (vecOf C.ρ v) := fun k => by
    induction k with
    | zero => intro v; exact (hfrob_zero _).symm
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', hfwd_vec, ih]
      exact (hfrob_mul 1 k (vecOf C.ρ v)).trans (congrArg (fun n => frobPow n (vecOf C.ρ v)) (add_comm 1 k))
  have hφp_some : affPerm? M fwd (Nat.iterate fwd (M.fDeg - 1)) = some (C.ι.symm.permCongr (frobPerm 1)) :=
    affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (frobPerm 1) (fun v => (hfwd_vec v).symm) fun v => by
      change (frobPerm 1)⁻¹ (vecOf C.ρ v) = vecOf C.ρ (Nat.iterate fwd (M.fDeg - 1) v)
      rw [hfwd_it, hfrob_inv]
  -- lamReps & dP
  let nzFix := (List.finRange M.q).filter fun c => c != M.ops.zero && M.frob c == c
  have hnz_nd : nzFix.Nodup := (List.nodup_finRange M.q).filter _
  have hlamR_ex : ∀ c ∈ nzFix, ∃ lam, (if c == M.ops.one then some M.ops.one else ffNormRep? M.q M.ops M.frob c) = some lam ∧
      C.ρ lam * C.σ (C.ρ lam) = C.ρ c ∧ C.ρ lam ≠ 0 := fun c hc => by
    simp only [nzFix, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
    have hc0 : C.ρ c ≠ 0 := fun h => hc.1 (C.ρ.injective (h.trans C.h0.symm))
    have hcfix : C.σ (C.ρ c) = C.ρ c := by rw [C.hσ, hc.2]
    by_cases hc1 : c = M.ops.one
    · subst hc1; exact ⟨M.ops.one, by simp, by simp [C.h1], by simp [C.h1]⟩
    · obtain ⟨α, hα, hnorm⟩ := (unitary_norm_and_ker C.hf0 C.hf2 C.hq C.hq0 C.ρ C.h0 C.h1 C.hadd C.hmul
        C.hσ C.hσ2 C.hσne).1 c hc0 hcfix
      have hα0 : C.ρ α ≠ 0 := fun h => hc0 (by rw [← hnorm, h, zero_mul])
      exact ⟨α, by simp [hc1, hα], hnorm, hα0⟩
  have hlamM := list_mapM_prop _ _ nzFix hlamR_ex
  let scL (c : Kˣ) : V ≃ₗ[K] V :=
    { toFun := fun v => (c : K) • v, invFun := fun v => (c⁻¹ : Kˣ) • v,
      left_inv := fun v => by show (c⁻¹ : Kˣ) • ((c : K) • v) = v; rw [Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul],
      right_inv := fun v => by show (c : K) • ((c⁻¹ : Kˣ) • v) = v; rw [Units.smul_def, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul],
      map_add' := fun _ _ => smul_add _ _ _, map_smul' := fun a v => by simp [smul_smul, mul_comm] }
  have hscL_mem : ∀ lam : Fin M.q, ∀ hlam0 : C.ρ lam ≠ 0,
      (scL (Units.mk0 (C.ρ lam) hlam0)).toEquiv ∈ GammaUV K V B := fun lam hlam0 =>
    ⟨GLV_le_GammaL K V ⟨scL _, rfl⟩, RingEquiv.refl K, C.ρ lam * C.σ (C.ρ lam),
      mul_ne_zero hlam0 (fun h => hlam0 (by simpa [RingEquiv.ext_iff.1 C.hσ2] using congrArg C.σ h)),
      fun a x => by simp [scL, smul_smul, mul_comm],
      fun x y => by
        show B (C.ρ lam • x) (C.ρ lam • y) = C.ρ lam * C.σ (C.ρ lam) * B x y
        rw [hB_sl, hB_lin]; ring⟩
  have hu0_ne : C.ρ u0 ≠ 0 := fun h => one_ne_zero (by rw [← hu0_norm, h, zero_mul])
  have hsp := sigma_eq_pow_q0_of_hf2 C.hf0 C.hf2 C.hq C.hq0 C.ρ C.h0 C.h1 C.hadd C.hmul C.hσ2 C.hσne
  have hu0_pow : (C.ρ u0) ^ (M.q0 + 1) = 1 := by rw [pow_succ', ← hsp]; exact hu0_norm
  have hpow_cyc : ∀ k, (C.ρ u0) ^ ((M.q0 + 1) * k) = 1 := fun k => by rw [pow_mul, hu0_pow, one_pow]
  have hu0_inv : ∀ j, (C.ρ u0) ^ (M.q0 + 1 - j % (M.q0 + 1)) * (C.ρ u0) ^ j = 1 := fun j => by
    have hm := Nat.mod_lt j (Nat.succ_pos M.q0); have hd := Nat.div_add_mod j (M.q0 + 1)
    have hsum : M.q0 + 1 - j % (M.q0 + 1) + j = (M.q0 + 1) * (j / (M.q0 + 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      generalize j % (M.q0 + 1) = m at *
      generalize (M.q0 + 1) * (j / (M.q0 + 1)) = t at *
      omega
    rw [← pow_add, hsum, hpow_cyc]
  have hdiag_c : ∀ (c : K) (v : V) (i : Fin es.length),
      B (vecOf C.ρ es[i.1]) (∑ k : Fin es.length, ((if k.1 = 0 then c else 1) * B (vecOf C.ρ es[k.1]) v) • vecOf C.ρ es[k.1]) =
        (if i.1 = 0 then c else 1) * B (vecOf C.ρ es[i.1]) v := fun c v i => by
    rw [hB_sum]
    have ht : ∀ k : Fin es.length, B (vecOf C.ρ es[i.1]) (((if k.1 = 0 then c else 1) * B (vecOf C.ρ es[k.1]) v) • vecOf C.ρ es[k.1]) =
        if k = i then (if i.1 = 0 then c else 1) * B (vecOf C.ρ es[i.1]) v else 0 := fun k => by
      rw [hB_lin, horth i k]
      by_cases hki : k = i
      · subst hki; rw [if_pos rfl, if_pos rfl, mul_one]
      · have hik : ¬ i = k := fun h => hki h.symm
        rw [if_neg hik, if_neg hki, mul_zero]
    simp_rw [ht]; simp [Finset.sum_ite_eq']
  let diagU0L (j : ℕ) : V ≃ₗ[K] V :=
    { toFun := fun v => ∑ i : Fin es.length, ((if i.1 = 0 then (C.ρ u0) ^ j else 1) * B (vecOf C.ρ es[i.1]) v) • vecOf C.ρ es[i.1],
      invFun := fun v => ∑ i : Fin es.length, ((if i.1 = 0 then (C.ρ u0) ^ (M.q0 + 1 - j % (M.q0 + 1)) else 1) * B (vecOf C.ρ es[i.1]) v) • vecOf C.ρ es[i.1],
      map_add' := fun x y => by simp only [hB_add, mul_add, add_smul, ← Finset.sum_add_distrib],
      map_smul' := fun a x => by
        simp only [hB_lin, RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]; congr 1; ring,
      left_inv := fun v => by
        conv_rhs => rw [hb_sum v]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiag_c]; split_ifs with hi
        · simp only [← mul_assoc, hu0_inv, one_mul]
        · simp,
      right_inv := fun v => by
        conv_rhs => rw [hb_sum v]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiag_c]; split_ifs with hi
        · rw [← mul_assoc, mul_comm ((C.ρ u0) ^ j) _, hu0_inv, one_mul]
        · simp }
  have hdiagB : ∀ (j : ℕ) (x : V) (i : Fin es.length), B (vecOf C.ρ es[i.1]) (diagU0L j x) =
      (if i.1 = 0 then (C.ρ u0) ^ j else 1) * B (vecOf C.ρ es[i.1]) x := fun j x i => hdiag_c ((C.ρ u0) ^ j) x i
  have hdiag_B : ∀ j (x y : V), B (diagU0L j x) (diagU0L j y) = B x y := fun j x y => by
      rw [hB_coords (diagU0L j x) (diagU0L j y), hB_coords x y]
      refine Finset.sum_congr rfl fun i _ => ?_
      change C.σ (B (vecOf C.ρ es[i.1]) (diagU0L j x)) * B (vecOf C.ρ es[i.1]) (diagU0L j y) = _
      rw [hdiagB, hdiagB]; split_ifs with hi
      · have hn : C.σ (C.ρ u0) ^ j * C.ρ u0 ^ j = 1 := by rw [← mul_pow, mul_comm, hu0_norm, one_pow]
        rw [map_mul, map_pow]
        linear_combination (C.σ (B (vecOf C.ρ es[i.1]) x) * B (vecOf C.ρ es[i.1]) y) * hn
      · simp
  have hdiag_GUV : ∀ j, (diagU0L j).toEquiv ∈ GUV K V B := fun j => ⟨diagU0L j, rfl, hdiag_B j⟩
  have hdiag_det : ∀ j, LinearMap.det (diagU0L j).toLinearMap = (C.ρ u0) ^ j := fun j => by
    rw [← LinearMap.det_toMatrix b]
    have hmat : LinearMap.toMatrix b b (diagU0L j).toLinearMap =
        Matrix.diagonal fun i : Fin es.length => if i.1 = 0 then (C.ρ u0) ^ j else 1 := by
      ext i k; rw [LinearMap.toMatrix_apply, hbe k, Matrix.diagonal_apply]
      have hd : (diagU0L j) (vecOf C.ρ es[k.1]) = (if k.1 = 0 then (C.ρ u0) ^ j else 1) • vecOf C.ρ es[k.1] := by
        dsimp [diagU0L]; rw [Finset.sum_eq_single k (fun m _ hm => by rw [horth m k, if_neg hm, mul_zero, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h)]; rw [horth k k, if_pos rfl, mul_one]
      have hd' : (diagU0L j).toLinearMap (vecOf C.ρ es[k.1]) = (if k.1 = 0 then (C.ρ u0) ^ j else 1) • vecOf C.ρ es[k.1] := hd
      rw [hd', map_smul, ← hbe k, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, eq_comm]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
    rw [hmat, Matrix.det_diagonal, Finset.prod_eq_single (⟨0, by have := C.ha14; omega⟩ : Fin es.length)
      (fun m _ hm => by simp [Fin.ext_iff.not.1 hm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hdsymm_det : ∀ j, LinearMap.det (diagU0L j).symm.toLinearMap * (C.ρ u0) ^ j = 1 := fun j => by
    have hcomp : (diagU0L j).symm.toLinearMap ∘ₗ (diagU0L j).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => (diagU0L j).symm_apply_apply v
    rw [← hdiag_det j, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hdsymm_B : ∀ j (z w : V), B ((diagU0L j).symm z) ((diagU0L j).symm w) = B z w := fun j z w => by
    have h := hdiag_B j ((diagU0L j).symm z) ((diagU0L j).symm w)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hdiag_vec : ∀ j v, vecOf C.ρ (let cs := orthoCoords M.ops (ffHermBilin M.ops M.frob M.hMat) denoms es v
      orthoRecon M.ops es (M.ops.mul (M.ops.pow u0 j) (cs.headD M.ops.zero) :: cs.tail)) = diagU0L j (vecOf C.ρ v) := fun j v => by
    have hheadD : ∀ {α : Type} (l : List α) (d : α) (h : 0 < l.length), l.headD d = l[0] := by
      intro α l d h; cases l with
      | nil => simp at h
      | cons a l => rfl
    have htailGet : ∀ {α : Type} (l : List α) (k : ℕ) (h : k < l.tail.length) (h' : k + 1 < l.length), l.tail[k] = l[k + 1] := by
      intro α l k h h'; cases l with
      | nil => simp at h'
      | cons a l => rfl
    set cs := orthoCoords M.ops (ffHermBilin M.ops M.frob M.hMat) denoms es v
    have hclen : cs.length = es.length := by simp [cs, orthoCoords, he_len, hd_len]
    have hpos : 0 < cs.length := by have := C.ha14; omega
    have htl : (M.ops.mul (M.ops.pow u0 j) (cs.headD M.ops.zero) :: cs.tail).length = es.length := by
      rw [List.length_cons, List.length_tail, hclen, Nat.sub_add_cancel (by omega)]
    rw [orthoRecon_eq C.ρ C.h0 C.hadd C.hmul es _ htl]; dsimp only [diagU0L, LinearEquiv.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos i.1 with hi | hi
    · simp only [hi, List.getElem_cons_zero, ↓reduceIte, C.hmul, ffPow_eq C.ρ C.h1 C.hmul]
      rw [hheadD cs M.ops.zero hpos]
      simp only [cs, orthoCoords, List.getElem_map, List.getElem_zip, ffDiv_eq C.ρ C.h1 C.hmul (hdne ⟨0, by omega⟩), hB_eq, denoms, C.h1]
      simp [C.h1]
    · have hgt : ∃ k, i.1 = k + 1 := ⟨i.1 - 1, by omega⟩
      rcases hgt with ⟨k, hik⟩
      simp only [hik, List.getElem_cons_succ, show k + 1 ≠ 0 by omega, ↓reduceIte, one_mul]
      have hk1 : k + 1 < cs.length := by omega
      rw [htailGet cs k (by rw [List.length_tail]; omega) hk1]
      simp only [cs, orthoCoords, List.getElem_map, List.getElem_zip, ffDiv_eq C.ρ C.h1 C.hmul (hdne ⟨k + 1, by omega⟩), hB_eq, denoms, C.h1]
      simp [C.h1]
  have hu0_inj : ∀ j₁ j₂ : ℕ, j₁ < M.q0 + 1 → j₂ < M.q0 + 1 → (C.ρ u0) ^ j₁ = (C.ρ u0) ^ j₂ → j₁ = j₂ := by
    let _ : Fintype K := Fintype.ofFinite K
    let kerU : Finset Kˣ := Finset.univ.filter fun u : Kˣ => (u : K) ^ (M.q0 + 1) = 1
    let uK : Kˣ := Units.mk0 (C.ρ u0) hu0_ne
    have himg : (Finset.range (M.q0 + 1)).image (fun k => uK ^ k) = kerU := Finset.eq_of_subset_of_card_le
      (fun y hy => by rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        show (((uK ^ k : Kˣ) : K)) ^ (M.q0 + 1) = 1
        rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, show (uK : K) ^ (M.q0 + 1) = 1 from hu0_pow, one_pow]⟩)
      (Finset.card_le_card fun y hy => by
        obtain ⟨k, hk, hky⟩ := hu0_gen y.1 (by rw [hsp, ← pow_succ']; exact (Finset.mem_filter.1 hy).2)
        exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, Units.ext (by simpa [uK] using hky)⟩)
    have hcard_ker : kerU.card = M.q0 + 1 := by
      refine le_antisymm (himg ▸ (Finset.card_image_le.trans (by simp))) ?_
      have hcardK : Fintype.card Kˣ = (M.q0 - 1) * (M.q0 + 1) := by
        rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card M.p M.fDeg (by have := C.hfDeg; omega),
          show M.p ^ M.fDeg = M.q0 * M.q0 by rw [C.hf2, C.hq0, ← pow_add, two_mul]]
        have hq01 : 1 ≤ M.q0 := by rw [C.hq0]; exact Nat.one_le_pow _ _ (Fact.out : M.p.Prime).pos
        zify [hq01, Nat.mul_pos hq01 hq01]; ring
      have hq0_ge : 2 ≤ M.q0 := by rw [C.hq0]; exact Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : M.p.Prime).one_lt (by have := C.hf0; omega))
      have hpow_ker : ∀ u : Kˣ, u ^ (M.q0 - 1) ∈ kerU := fun u => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have h1 : (M.q0 - 1) * (M.q0 + 1) = Fintype.card Kˣ := hcardK.symm
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, h1, pow_card_eq_one, Units.val_one]⟩
      have hfib : ∀ w ∈ kerU, (Finset.univ.filter fun u : Kˣ => u ^ (M.q0 - 1) = w).card ≤ M.q0 - 1 := fun w _ => by
        let Pw : Polynomial K := Polynomial.X ^ (M.q0 - 1) - Polynomial.C (w : K)
        have hPw_ne : Pw ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) (w : K)
        have hsubf : (Finset.univ.filter fun u : Kˣ => u ^ (M.q0 - 1) = w).image (Units.val : Kˣ → K) ⊆ Pw.roots.toFinset := fun x hx => by
          rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPw_ne, Polynomial.IsRoot.def]
          simp [Pw, ← Units.val_pow_eq_pow_val, (Finset.mem_filter.1 hu).2]
        calc _ = ((Finset.univ.filter fun u : Kˣ => u ^ (M.q0 - 1) = w).image (Units.val : Kˣ → K)).card :=
              (Finset.card_image_of_injective _ Units.val_injective).symm
          _ ≤ Pw.roots.toFinset.card := Finset.card_le_card hsubf
          _ ≤ M.q0 - 1 := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Pw).trans
              ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp))))
      have hsum := Finset.card_eq_sum_card_fiberwise (f := fun u : Kˣ => u ^ (M.q0 - 1)) (s := Finset.univ) (t := kerU) (fun u _ => hpow_ker u)
      have hle_sum : Fintype.card Kˣ ≤ kerU.card * (M.q0 - 1) := by
        rw [← Finset.card_univ, hsum]; exact (Finset.sum_le_sum hfib).trans (by simp)
      rw [hcardK] at hle_sum
      exact Nat.le_of_mul_le_mul_right (by rw [mul_comm (M.q0 + 1) (M.q0 - 1)]; exact hle_sum) (by omega)
    have hinj := (Finset.card_image_iff (s := Finset.range (M.q0 + 1)) (f := fun k => uK ^ k)).1 (by rw [himg, hcard_ker, Finset.card_range])
    intro j₁ j₂ hj1 hj2 heq
    exact hinj (Finset.mem_coe.2 (Finset.mem_range.2 hj1)) (Finset.mem_coe.2 (Finset.mem_range.2 hj2)) (Units.ext (by simpa [uK] using heq))
  have hlamP_ex : ∀ lams : List (Fin M.q), (∀ lam ∈ lams, C.ρ lam ≠ 0) →
      ∃ lamP, (lams.mapM fun lam => affPerm? M (vScale M.ops lam) (vScale M.ops (ffInv M.ops lam))) = some lamP := fun lams hl =>
    (list_mapM_prop _ (fun lam p => ∃ h0 : C.ρ lam ≠ 0, p = C.ι.symm.permCongr (scL (Units.mk0 (C.ρ lam) h0)).toEquiv) lams
      fun lam hlam => let h0 := hl lam hlam; ⟨_, affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (scL (Units.mk0 (C.ρ lam) h0)).toEquiv
        (fun v => (vecOf_vScale C.ρ C.hmul lam v).symm) (fun v => by
          change ((scL (Units.mk0 (C.ρ lam) h0)).toEquiv)⁻¹ (vecOf C.ρ v) = vecOf C.ρ (vScale M.ops (ffInv M.ops lam) v)
          rw [vecOf_vScale C.ρ C.hmul, ffInv_eq C.ρ C.h1 C.hmul h0]; rfl), h0, rfl⟩).1
  have hdP_ex : ∃ dP, ((List.range (M.q0 + 1)).mapM fun j => affPerm? M
      (fun v => let cs := orthoCoords M.ops (ffHermBilin M.ops M.frob M.hMat) denoms es v
        orthoRecon M.ops es (M.ops.mul (M.ops.pow u0 j) (cs.headD M.ops.zero) :: cs.tail))
      (fun v => let cs := orthoCoords M.ops (ffHermBilin M.ops M.frob M.hMat) denoms es v
        orthoRecon M.ops es (M.ops.mul (M.ops.pow u0 (M.q0 + 1 - j % (M.q0 + 1))) (cs.headD M.ops.zero) :: cs.tail))) = some dP :=
    (list_mapM_prop _ (fun j p => p = C.ι.symm.permCongr (diagU0L j).toEquiv) (List.range (M.q0 + 1)) fun j _ =>
      ⟨_, affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (diagU0L j).toEquiv (fun v => (hdiag_vec j v).symm)
        (fun v => (hdiag_vec (M.q0 + 1 - j % (M.q0 + 1)) v).symm), rfl⟩).1
  obtain ⟨lams0, hlams0⟩ := hlamM.1; obtain ⟨hmem_lams0, hcov_lams0⟩ := hlamM.2 lams0 hlams0
  have hmemne : ∀ lam ∈ lams0, C.ρ lam ≠ 0 := fun lam h => by
    obtain ⟨_, _, _, _, hne⟩ := hmem_lams0 lam h; exact hne
  obtain ⟨lamP0, hlamP0⟩ := hlamP_ex lams0 hmemne; obtain ⟨dP0, hdP0⟩ := hdP_ex
  constructor
  · exact ⟨_, by
    unfold unitaryCosets?; dsimp only; rw [hφp_some, hlams0]; simp only [Option.bind_some]; rw [hlamP0]
    simp only [Option.bind_some]; rw [hdP0]; rfl⟩
  · intro rc cosetsA0 hcos; unfold unitaryCosets? at hcos; dsimp only at hcos; rw [hφp_some] at hcos
    simp only [Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hcos
    rcases hcos with ⟨lams, hlams, lamP, hlamP, dP, hdP, hrc_eq⟩
    have : lams = lams0 := Option.some.inj (hlams.symm.trans hlams0); subst this
    have : lamP = lamP0 := Option.some.inj (hlamP.symm.trans hlamP0); subst this
    have : dP = dP0 := Option.some.inj (hdP.symm.trans hdP0); subst this
    rcases Prod.mk.inj hrc_eq with ⟨rfl, rfl⟩
    have hlamP_spec := (list_mapM_prop _ (fun lam p => ∃ h0 : C.ρ lam ≠ 0, p = C.ι.symm.permCongr (scL (Units.mk0 (C.ρ lam) h0)).toEquiv) lams
      fun lam hlam => let h0 := hmemne lam hlam; ⟨_, affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn _
        (fun v => (vecOf_vScale C.ρ C.hmul lam v).symm) (fun v => by
          change ((scL (Units.mk0 (C.ρ lam) h0)).toEquiv)⁻¹ (vecOf C.ρ v) = vecOf C.ρ (vScale M.ops (ffInv M.ops lam) v)
          rw [vecOf_vScale C.ρ C.hmul, ffInv_eq C.ρ C.h1 C.hmul h0]; rfl), h0, rfl⟩).2 lamP hlamP
    have hdP_spec := (list_mapM_prop _ (fun j p => p = C.ι.symm.permCongr (diagU0L j).toEquiv) (List.range (M.q0 + 1)) fun j _ =>
      ⟨_, affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (diagU0L j).toEquiv (fun v => (hdiag_vec j v).symm)
        (fun v => (hdiag_vec (M.q0 + 1 - j % (M.q0 + 1)) v).symm), rfl⟩).2 dP hdP
    have hfrob_B : ∀ r x y, B (frobPerm r x) (frobPerm r y) = (B x y) ^ (M.p ^ r) := fun r x y => by
      rw [hB_coords (frobPerm r x) (frobPerm r y), hB_coords x y,
        show (∑ i : Fin es.length, C.σ (B (vecOf C.ρ es[i.1]) x) * B (vecOf C.ρ es[i.1]) y) ^ (M.p ^ r) =
          (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r) (∑ i : Fin es.length, C.σ (B (vecOf C.ρ es[i.1]) x) * B (vecOf C.ρ es[i.1]) y) from
          (sigmaP_pow_apply r _).symm, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change C.σ (B (vecOf C.ρ es[i.1]) (frobPerm r x)) * B (vecOf C.ρ es[i.1]) (frobPerm r y) = _
      simp only [frobPerm, Equiv.coe_fn_mk, hfrob_c, sigmaP_pow_apply, map_mul, map_pow, mul_pow]
    have hrc_eq_fn : ∀ (r : ℕ) (lam : Fin M.q) (h0 : C.ρ lam ≠ 0),
        (C.ι.symm.permCongr (frobPerm 1) ^ r) * C.ι.symm.permCongr (scL (Units.mk0 (C.ρ lam) h0)).toEquiv =
          C.ι.symm.permCongr (frobPerm r * (scL (Units.mk0 (C.ρ lam) h0)).toEquiv) := fun r lam h0 => by
      rw [← permCongr_pow_perm, hfrobPerm_pow, ← Equiv.permCongr_mul]
    have hrc_B : ∀ (r : ℕ) (lam : Fin M.q) (h0 : C.ρ lam ≠ 0) (u v : V),
        B ((frobPerm r * (scL (Units.mk0 (C.ρ lam) h0)).toEquiv) u) ((frobPerm r * (scL (Units.mk0 (C.ρ lam) h0)).toEquiv) v) =
          (C.ρ lam * C.σ (C.ρ lam)) ^ (M.p ^ r) * (B u v) ^ (M.p ^ r) := fun r lam h0 u v => by
      change B (frobPerm r ((scL _).toEquiv u)) (frobPerm r ((scL _).toEquiv v)) = _
      rw [hfrob_B, show B ((scL (Units.mk0 (C.ρ lam) h0)).toEquiv u) ((scL (Units.mk0 (C.ρ lam) h0)).toEquiv v) =
        (C.ρ lam * C.σ (C.ρ lam)) * B u v from by
          show B (C.ρ lam • u) (C.ρ lam • v) = _
          rw [hB_sl, hB_lin]; ring, mul_pow]
    have hrc_mem : ∀ g0 ∈ (List.range M.fDeg).flatMap fun r => lamP.map fun s => (C.ι.symm.permCongr (frobPerm 1) ^ r) * s,
        g0 ∈ Geometry.tr C.ι.symm (GammaUV K V B) ∧ g0 M.origin = M.origin ∧
        ∃ (r : ℕ) (lam : Fin M.q), r < M.fDeg ∧ C.ρ lam ≠ 0 ∧
          ∀ u v : V, B (C.ι.permCongr g0 u) (C.ι.permCongr g0 v) = (C.ρ lam * C.σ (C.ρ lam)) ^ (M.p ^ r) * (B u v) ^ (M.p ^ r) := by
      intro g0 hg0; rcases List.mem_flatMap.1 hg0 with ⟨r, hr, hs⟩; rcases List.mem_map.1 hs with ⟨s, hsP, rfl⟩
      obtain ⟨lam, _, _, h0, rfl⟩ := hlamP_spec.1 s hsP; rw [hrc_eq_fn r lam h0]
      have hmul_mem := (GammaUV K V B).mul_mem (hfrobPerm_mem r) (hscL_mem lam h0)
      have h0v : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig]; exact C.h0
      have horig : C.ι.symm.permCongr (frobPerm r * (scL (Units.mk0 (C.ρ lam) h0)).toEquiv) M.origin = M.origin := by
        change C.ι.symm ((frobPerm r * (scL _).toEquiv) (C.ι M.origin)) = M.origin
        rw [h0v, GammaL_map_zero K V hmul_mem.1, ← h0v, C.ι.symm_apply_apply]
      exact ⟨⟨_, hmul_mem, rfl⟩, horig, r, lam, List.mem_range.1 hr, h0, fun u v => by simpa using hrc_B r lam h0 u v⟩
    have hcos_mem : ∀ c ∈ ((List.range M.fDeg).flatMap fun r => lamP.map fun s => (C.ι.symm.permCongr (frobPerm 1) ^ r) * s).flatMap
        fun g0 => dP.map fun dj => g0 * dj, c ∈ Geometry.tr C.ι.symm (GammaUV K V B) := by
      intro c hc; rcases List.mem_flatMap.1 hc with ⟨g0, hg0, hdj⟩; rcases List.mem_map.1 hdj with ⟨dj, hdjP, rfl⟩
      obtain ⟨g0V, hg0V, rfl⟩ := (hrc_mem g0 hg0).1; obtain ⟨j, _, _, rfl⟩ := hdP_spec.1 dj hdjP
      exact ⟨g0V * (diagU0L j).toEquiv, (GammaUV K V B).mul_mem hg0V (GUV_le_GammaUV B (hdiag_GUV j)), map_mul _ _ _⟩
    have hlam1 : M.ops.one ∈ lams := by
      have hone_ne : M.ops.one ≠ M.ops.zero := fun h => one_ne_zero (C.h1.symm.trans ((congrArg C.ρ h).trans C.h0))
      have hfrob1 : M.frob M.ops.one = M.ops.one := C.ρ.injective (by rw [← C.hσ, C.h1, map_one])
      obtain ⟨lam1, hlam1, heq1, _⟩ := hcov_lams0 M.ops.one (List.mem_filter.2 ⟨List.mem_finRange _, by simp [hone_ne, hfrob1]⟩)
      simp at heq1; subst heq1; exact hlam1
    have hrc_one : (1 : Perm (Fin f.natDegree)) ∈ (List.range M.fDeg).flatMap fun r => lamP.map fun s => (C.ι.symm.permCongr (frobPerm 1) ^ r) * s := by
      obtain ⟨s1, hs1P, _, h01, rfl⟩ := hlamP_spec.2 M.ops.one hlam1
      refine List.mem_flatMap.2 ⟨0, List.mem_range.2 C.hfDeg, List.mem_map.2 ⟨_, hs1P, ?_⟩⟩
      have hsc1 : (scL (Units.mk0 (C.ρ M.ops.one) h01)).toEquiv = 1 := Equiv.ext fun x => by
        show C.ρ M.ops.one • x = x
        rw [C.h1, one_smul]
      rw [pow_zero, one_mul, hsc1, permCongr_one_perm]
    have hcos_one : (1 : Perm (Fin f.natDegree)) ∈ ((List.range M.fDeg).flatMap fun r => lamP.map fun s => (C.ι.symm.permCongr (frobPerm 1) ^ r) * s).flatMap
        fun g0 => dP.map fun dj => g0 * dj := by
      obtain ⟨dj0, hdj0, _, hd0⟩ := hdP_spec.2 0 (List.mem_range.2 (Nat.succ_pos M.q0))
      refine List.mem_flatMap.2 ⟨1, hrc_one, List.mem_map.2 ⟨dj0, hdj0, ?_⟩⟩
      have hd1 : (diagU0L 0).toEquiv = 1 := Equiv.ext fun v => by
        show diagU0L 0 v = v
        dsimp [diagU0L]; simp only [pow_zero, ite_self, one_mul]; exact (hb_sum v).symm
      rw [one_mul, hd0, hd1, permCongr_one_perm]
    have hcos_cover : ∀ g ∈ Geometry.tr C.ι.symm (GammaUV K V B),
        ∃ c ∈ ((List.range M.fDeg).flatMap fun r => lamP.map fun s => (C.ι.symm.permCongr (frobPerm 1) ^ r) * s).flatMap
          fun g0 => dP.map fun dj => g0 * dj, ∃ s ∈ Geometry.tr C.ι.symm (SUV K V B), g = c * s := by
      rintro _ ⟨gV, ⟨hgL, θ, c, hc0, hs, hb⟩, rfl⟩
      obtain ⟨r, hr, rfl⟩ := ringAut_eq_sigmaP_pow C.hfDeg θ
      have hσc : C.σ c = c := by
        have he0 := hb (vecOf C.ρ (es[0]'(by have := C.ha14; omega))) (vecOf C.ρ (es[0]'(by have := C.ha14; omega)))
        have h1 : B (vecOf C.ρ (es[0]'(by have := C.ha14; omega))) (vecOf C.ρ (es[0]'(by have := C.ha14; omega))) = 1 := by
          simpa using horth ⟨0, by have := C.ha14; omega⟩ ⟨0, by have := C.ha14; omega⟩
        rw [h1, map_one, mul_one] at he0; rw [← he0]; exact (C.hHerm.2.2.1 _ _).symm
      let c' : K := c ^ (M.p ^ (M.fDeg - r))
      have hσc' : C.σ c' = c' := by dsimp [c']; rw [map_pow, hσc]
      have hc'0 : c' ≠ 0 := pow_ne_zero _ hc0
      have hc'_pow : c' ^ (M.p ^ r) = c := by
        dsimp [c']; rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hr)]; exact sigmaP_pow_fDeg C.hfDeg c
      have hc'_nz : C.ρ.symm c' ∈ nzFix := List.mem_filter.2 ⟨List.mem_finRange _, by
        have h1 : C.ρ.symm c' ≠ M.ops.zero := fun h => hc'0 (by simpa [C.h0] using congrArg C.ρ h)
        have h2 : M.frob (C.ρ.symm c') = C.ρ.symm c' := C.ρ.injective (by rw [← C.hσ, Equiv.apply_symm_apply, hσc'])
        simp [h1, h2]⟩
      obtain ⟨lam, hlam, _, hlam_n, _⟩ := hcov_lams0 _ hc'_nz
      obtain ⟨sP, hsP, _, h0, rfl⟩ := hlamP_spec.2 lam hlam
      have hc_eq_lam : C.ρ lam * C.σ (C.ρ lam) = c' := by
        rw [hlam_n, Equiv.apply_symm_apply]
      let g0V : Perm V := frobPerm r * (scL (Units.mk0 (C.ρ lam) h0)).toEquiv
      have hg0V_B : ∀ x y, B (g0V x) (g0V y) = c * (sigmaP ^ r) (B x y) := fun x y => by
        rw [hrc_B r lam h0 x y, hc_eq_lam, hc'_pow, sigmaP_pow_apply]
      have hg0V_add : ∀ x y, g0V (x + y) = g0V x + g0V y := fun x y => by
        show frobPerm r ((scL (Units.mk0 (C.ρ lam) h0)) (x + y)) =
          frobPerm r ((scL (Units.mk0 (C.ρ lam) h0)) x) + frobPerm r ((scL (Units.mk0 (C.ρ lam) h0)) y)
        rw [map_add, hfrobPerm_add]
      have hg0V_smul : ∀ (a : K) x, g0V (a • x) = (sigmaP ^ r) a • g0V x := fun a x => by
        show frobPerm r ((scL (Units.mk0 (C.ρ lam) h0)) (a • x)) =
          (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r : K ≃+* K) a • frobPerm r ((scL (Units.mk0 (C.ρ lam) h0)) x)
        rw [LinearEquiv.map_smul, hfrobPerm_smul']
      let hV : Perm V := g0V⁻¹ * gV
      have hgV_add : ∀ x y, gV (x + y) = gV x + gV y := by
        obtain ⟨_, hadd, _⟩ := hgL; exact hadd
      have hV_add : ∀ x y, hV (x + y) = hV x + hV y := fun x y => g0V.injective <| by
        simp [hV, Perm.mul_apply, hgV_add, hg0V_add]
      have hV_smul : ∀ (a : K) x, hV (a • x) = a • hV x := fun a x => g0V.injective <| by
        simp [hV, Perm.mul_apply, hs, hg0V_smul]
      let hVL : V ≃ₗ[K] V := { toEquiv := hV, map_add' := hV_add, map_smul' := hV_smul }
      have hV_B : ∀ x y, B (hVL x) (hVL y) = B x y := fun x y => by
        have h1 := hg0V_B (hV x) (hV y)
        have h2 : g0V (hV x) = gV x := by
          show (g0V * (g0V⁻¹ * gV)) x = gV x; rw [← mul_assoc, mul_inv_cancel, one_mul]
        have h3 : g0V (hV y) = gV y := by
          show (g0V * (g0V⁻¹ * gV)) y = gV y; rw [← mul_assoc, mul_inv_cancel, one_mul]
        rw [h2, h3, hb x y] at h1
        exact (sigmaP ^ r).injective (mul_left_cancel₀ hc0 h1.symm)
      have hdet_norm : LinearMap.det hVL.toLinearMap * C.σ (LinearMap.det hVL.toLinearMap) = 1 :=
        det_GUV_norm C.hHerm (es.map (vecOf C.ρ)) (by simp [he_len])
          (fun i j => by simpa [Fin.ext_iff] using horth ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩) hV_B
      obtain ⟨j, hj, hj_eq⟩ := hu0_gen (LinearMap.det hVL.toLinearMap) hdet_norm
      obtain ⟨dj, hdjP, _, rfl⟩ := hdP_spec.2 j (List.mem_range.2 hj)
      have hg0_mem : (C.ι.symm.permCongr (frobPerm 1) ^ r) * C.ι.symm.permCongr (scL (Units.mk0 (C.ρ lam) h0)).toEquiv ∈
          (List.range M.fDeg).flatMap fun r => lamP.map fun s => (C.ι.symm.permCongr (frobPerm 1) ^ r) * s :=
        List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨_, hsP, rfl⟩⟩
      let sVL : V ≃ₗ[K] V := hVL.trans (diagU0L j).symm
      have hsVL_GUV : sVL.toEquiv ∈ GUV K V B := ⟨sVL, rfl, fun x y => by
        exact (hdsymm_B j (hVL x) (hVL y)).trans (hV_B x y)⟩
      have hsVL_SLV : sVL.toEquiv ∈ SLV K V := (mem_SLV_iff_det sVL).2 (by
        show LinearMap.det ((diagU0L j).symm.toLinearMap ∘ₗ hVL.toLinearMap) = 1
        rw [LinearMap.det_comp, ← hj_eq]; exact hdsymm_det j)
      refine ⟨(C.ι.symm.permCongr (frobPerm 1) ^ r) * C.ι.symm.permCongr (scL (Units.mk0 (C.ρ lam) h0)).toEquiv *
          C.ι.symm.permCongr (diagU0L j).toEquiv,
        List.mem_flatMap.2 ⟨_, hg0_mem, List.mem_map.2 ⟨_, hdjP, rfl⟩⟩,
        C.ι.symm.permCongr sVL.toEquiv, ⟨sVL.toEquiv, ⟨hsVL_GUV, hsVL_SLV⟩, rfl⟩, ?_⟩
      show C.ι.symm.permCongr gV = ((C.ι.symm.permCongr (frobPerm 1) ^ r) * C.ι.symm.permCongr (scL (Units.mk0 (C.ρ lam) h0)).toEquiv *
          C.ι.symm.permCongr (diagU0L j).toEquiv) * C.ι.symm.permCongr sVL.toEquiv
      rw [hrc_eq_fn r lam h0, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul]
      congr 1; refine Equiv.ext fun v => ?_
      have hg : g0V (hVL v) = gV v := by
        show (g0V * (g0V⁻¹ * gV)) v = gV v; rw [← mul_assoc, mul_inv_cancel, one_mul]
      show gV v = frobPerm r ((scL (Units.mk0 (C.ρ lam) h0)) ((diagU0L j) ((diagU0L j).symm (hVL v))))
      rw [LinearEquiv.apply_symm_apply]; exact hg.symm
    have hrc_smul : ∀ (r : ℕ) (lam : Fin M.q) (h0 : C.ρ lam ≠ 0) (a : K) (v : V),
        (frobPerm r * (scL (Units.mk0 (C.ρ lam) h0)).toEquiv) (a • v) =
          a ^ (M.p ^ r) • (frobPerm r * (scL (Units.mk0 (C.ρ lam) h0)).toEquiv) v := fun r lam h0 a v => by
      show frobPerm r ((scL (Units.mk0 (C.ρ lam) h0)) (a • v)) = a ^ (M.p ^ r) • frobPerm r ((scL (Units.mk0 (C.ρ lam) h0)) v)
      rw [LinearEquiv.map_smul, hfrobPerm_smul', sigmaP_pow_apply]
    have hlams_map : lams.map (fun y => M.ops.mul y (M.frob y)) = nzFix :=
      list_mapM_map_eq _ _ nzFix lams hlams fun c _ y hy => by
        by_cases hc1 : c = M.ops.one
        · subst hc1
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy; subst hy
          exact C.ρ.injective (by rw [C.hmul, ← C.hσ, C.h1, map_one, mul_one])
        · have hc1' : (c == M.ops.one) = false := beq_eq_false_iff_ne.2 hc1
          simp only [hc1', Bool.false_eq_true, ↓reduceIte] at hy
          unfold ffNormRep? at hy; have h := List.find?_some hy; simpa using h
    have hlams_nd_inj : lams.Nodup ∧ ∀ y₁ ∈ lams, ∀ y₂ ∈ lams, M.ops.mul y₁ (M.frob y₁) = M.ops.mul y₂ (M.frob y₂) → y₁ = y₂ := by
      have hnd : (lams.map (fun y => M.ops.mul y (M.frob y))).Nodup := hlams_map ▸ hnz_nd
      exact ⟨List.Nodup.of_map _ hnd, fun y₁ h₁ y₂ h₂ h => List.inj_on_of_nodup_map hnd h₁ h₂ h⟩
    have hlamP_nd : lamP.Nodup := list_mapM_nodup _ lams lamP hlams_nd_inj.1 hlamP fun a1 ha1 a2 ha2 b hb1 hb2 => by
      have f_eq : ∀ a ∈ lams, affPerm? M (vScale M.ops a) (vScale M.ops (ffInv M.ops a)) = some b →
          ∀ h0 : C.ρ a ≠ 0, b = C.ι.symm.permCongr (scL (Units.mk0 (C.ρ a) h0)).toEquiv := fun a _ hb h0 =>
        Option.some.inj (hb.symm.trans (affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn (scL (Units.mk0 (C.ρ a) h0)).toEquiv
          (fun v => (vecOf_vScale C.ρ C.hmul a v).symm) (fun v => by
            change ((scL (Units.mk0 (C.ρ a) h0)).toEquiv)⁻¹ (vecOf C.ρ v) = vecOf C.ρ (vScale M.ops (ffInv M.ops a) v)
            rw [vecOf_vScale C.ρ C.hmul, ffInv_eq C.ρ C.h1 C.hmul h0]; rfl)))
      have h01 := hmemne a1 ha1; have h02 := hmemne a2 ha2
      have hbe := (f_eq a1 ha1 hb1 h01).symm.trans (f_eq a2 ha2 hb2 h02)
      let e0 := vecOf C.ρ (es[0]'(by have := C.ha14; omega))
      have he0_ne : e0 ≠ 0 := fun h => one_ne_zero (by
        have he0_B : B e0 e0 = 1 := by simpa [e0] using horth ⟨0, by have := C.ha14; omega⟩ ⟨0, by have := C.ha14; omega⟩
        rw [← he0_B, h]; simpa using (C.hHerm.2.1 0 0 0).trans (zero_mul _))
      have hbe' : (scL (Units.mk0 (C.ρ a1) h01)).toEquiv = (scL (Units.mk0 (C.ρ a2) h02)).toEquiv := by
        have h := congrArg C.ι.permCongr hbe
        rwa [permCongr_cancel, permCongr_cancel] at h
      have hv : C.ρ a1 • e0 = C.ρ a2 • e0 := congrArg (fun p : Perm V => p e0) hbe'
      exact C.ρ.injective (smul_left_injective K he0_ne hv)
    have hrc_disj : ∀ r1 ∈ List.range M.fDeg, ∀ r2 ∈ List.range M.fDeg,
        ∀ s1 ∈ lamP, ∀ s2 ∈ lamP,
        ((C.ι.symm.permCongr (frobPerm 1) ^ r1) * s1)⁻¹ * ((C.ι.symm.permCongr (frobPerm 1) ^ r2) * s2) ∈
          Geometry.tr C.ι.symm (GUV K V B) → r1 = r2 ∧ s1 = s2 := by
      intro r1 hr1 r2 hr2 s1 hs1 s2 hs2 hdiff
      obtain ⟨lam1, hlam1, _, h01, rfl⟩ := hlamP_spec.1 s1 hs1
      obtain ⟨lam2, hlam2, _, h02, rfl⟩ := hlamP_spec.1 s2 hs2
      rw [hrc_eq_fn r1 lam1 h01, hrc_eq_fn r2 lam2 h02] at hdiff
      have hdiff'' : (frobPerm r1 * (scL (Units.mk0 (C.ρ lam1) h01)).toEquiv)⁻¹ *
          (frobPerm r2 * (scL (Units.mk0 (C.ρ lam2) h02)).toEquiv) ∈ GUV K V B := by
        have hd1 := Geometry.mem_tr.1 hdiff
        have e : C.ι.symm.symm.permCongr ((C.ι.symm.permCongr (frobPerm r1 * (scL (Units.mk0 (C.ρ lam1) h01)).toEquiv))⁻¹ *
            C.ι.symm.permCongr (frobPerm r2 * (scL (Units.mk0 (C.ρ lam2) h02)).toEquiv)) =
            (frobPerm r1 * (scL (Units.mk0 (C.ρ lam1) h01)).toEquiv)⁻¹ *
              (frobPerm r2 * (scL (Units.mk0 (C.ρ lam2) h02)).toEquiv) := by
          rw [← permCongr_inv_perm, ← Equiv.permCongr_mul, permCongr_symm_cancel]
        rwa [e] at hd1
      obtain ⟨hVL, hVLeq, hVB⟩ := hdiff''
      let g0₁V := frobPerm r1 * (scL (Units.mk0 (C.ρ lam1) h01)).toEquiv
      let g0₂V := frobPerm r2 * (scL (Units.mk0 (C.ρ lam2) h02)).toEquiv
      have hhV : ∀ x, g0₂V x = g0₁V (hVL x) := fun x => by
        have h := congrArg (fun p : Perm V => g0₁V (p x)) hVLeq
        have e : g0₁V ((g0₁V⁻¹ * g0₂V) x) = g0₂V x := by
          show (g0₁V * (g0₁V⁻¹ * g0₂V)) x = g0₂V x; rw [← mul_assoc, mul_inv_cancel, one_mul]
        exact e.symm.trans h
      let e0 := vecOf C.ρ (es[0]'(by have := C.ha14; omega))
      have he0_B : B e0 e0 = 1 := by simpa [e0] using horth ⟨0, by have := C.ha14; omega⟩ ⟨0, by have := C.ha14; omega⟩
      have hB_g2 : B (g0₂V e0) (g0₂V e0) = (C.ρ lam2 * C.σ (C.ρ lam2)) ^ (M.p ^ r2) :=
        (hrc_B r2 lam2 h02 e0 e0).trans (by rw [he0_B, one_pow, mul_one])
      have hB_g1 : B (g0₁V (hVL e0)) (g0₁V (hVL e0)) = (C.ρ lam1 * C.σ (C.ρ lam1)) ^ (M.p ^ r1) := by
        rw [hrc_B r1 lam1 h01 (hVL e0) (hVL e0), hVB e0 e0, he0_B, one_pow, mul_one]
      have hσ02 : C.σ (C.ρ lam2) ≠ 0 := fun h => h02 (by simpa [RingEquiv.ext_iff.1 C.hσ2] using congrArg C.σ h)
      have he0_ne : g0₂V e0 ≠ 0 := fun h => by
        rw [h, show B 0 0 = 0 from by simpa using (C.hHerm.2.1 0 0 0).trans (zero_mul _)] at hB_g2
        exact pow_ne_zero _ (mul_ne_zero h02 hσ02) hB_g2.symm
      have hr_eq : r1 = r2 := sigmaP_pow_inj' (p := M.p) C.hfDeg (List.mem_range.1 hr1) (List.mem_range.1 hr2) (fun a => by
        have h1 := hhV (a • e0)
        have e2 : g0₂V (a • e0) = a ^ (M.p ^ r2) • g0₂V e0 := hrc_smul r2 lam2 h02 a e0
        have e1 : g0₁V (hVL (a • e0)) = a ^ (M.p ^ r1) • g0₁V (hVL e0) := by
          rw [LinearEquiv.map_smul]; exact hrc_smul r1 lam1 h01 a (hVL e0)
        rw [e2, e1, hhV e0] at h1
        have hw_ne : g0₁V (hVL e0) ≠ 0 := (hhV e0) ▸ he0_ne
        exact (smul_left_injective K hw_ne h1).symm)
      subst hr_eq
      have hc_eq : (C.ρ lam2 * C.σ (C.ρ lam2)) ^ (M.p ^ r1) = (C.ρ lam1 * C.σ (C.ρ lam1)) ^ (M.p ^ r1) := by
        rw [← hB_g2, hhV e0, hB_g1]
      have hc_eq' : C.ρ lam1 * C.σ (C.ρ lam1) = C.ρ lam2 * C.σ (C.ρ lam2) := (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r1).injective (by
        simpa [sigmaP_pow_apply] using hc_eq.symm)
      have hlam_eq : lam1 = lam2 := hlams_nd_inj.2 lam1 hlam1 lam2 hlam2 (C.ρ.injective (by
        rw [C.hmul, C.hmul, ← C.hσ, ← C.hσ]; exact hc_eq'))
      subst hlam_eq
      exact ⟨rfl, rfl⟩
    have hdP_nd : dP.Nodup := list_mapM_nodup _ (List.range (M.q0 + 1)) dP List.nodup_range hdP fun j1 hj1 j2 hj2 b hb1 hb2 => by
      obtain ⟨b1, _, hf1, hP1⟩ := hdP_spec.2 j1 hj1
      obtain ⟨b2, _, hf2, hP2⟩ := hdP_spec.2 j2 hj2
      have e1 : b1 = b := Option.some.inj (hf1.symm.trans hb1)
      have e2 : b2 = b := Option.some.inj (hf2.symm.trans hb2)
      have hbe : C.ι.symm.permCongr (diagU0L j1).toEquiv = C.ι.symm.permCongr (diagU0L j2).toEquiv :=
        hP1.symm.trans (e1.trans (e2.symm.trans hP2))
      have hDeq : (diagU0L j1).toEquiv = (diagU0L j2).toEquiv := by
        have h := congrArg C.ι.permCongr hbe
        rwa [permCongr_cancel, permCongr_cancel] at h
      have hdet := congrArg (fun p : Perm V =>
          let e0 := vecOf C.ρ (es[0]'(by have := C.ha14; omega))
          B e0 (p e0)) hDeq
      have hde : ∀ j, B (vecOf C.ρ (es[0]'(by have := C.ha14; omega))) ((diagU0L j).toEquiv (vecOf C.ρ (es[0]'(by have := C.ha14; omega)))) = (C.ρ u0) ^ j := fun j => by
        have h0' : 0 < es.length := by have := C.ha14; omega
        have h := hdiagB j (vecOf C.ρ (es[0]'h0')) ⟨0, h0'⟩
        have hn : B (vecOf C.ρ (es[0]'h0')) (vecOf C.ρ (es[0]'h0')) = 1 := by
          simpa using horth ⟨0, h0'⟩ ⟨0, h0'⟩
        change B (vecOf C.ρ (es[0]'h0')) (diagU0L j (vecOf C.ρ (es[0]'h0'))) = _
        refine h.trans ?_
        show (if (0 : ℕ) = 0 then (C.ρ u0) ^ j else 1) * B (vecOf C.ρ (es[0]'h0')) (vecOf C.ρ (es[0]'h0')) = _
        rw [hn, if_pos rfl, mul_one]
      simp only at hdet
      rw [hde j1, hde j2] at hdet
      exact hu0_inj j1 j2 (List.mem_range.1 hj1) (List.mem_range.1 hj2) hdet
    let rc0 := (List.range M.fDeg).flatMap fun r => lamP.map fun s => (C.ι.symm.permCongr (frobPerm 1) ^ r) * s
    have hrc_nd : rc0.Nodup := by
      refine List.nodup_iff_injective_getElem.2 fun i j hij => ?_
      exact flatMap_map_coset_uniq (S₀ := Geometry.tr C.ι.symm (GUV K V B)) (List.range M.fDeg) (fun _ => lamP)
        (fun r s => (C.ι.symm.permCongr (frobPerm 1) ^ r) * s) List.nodup_range (fun _ _ => hlamP_nd)
        (fun r1 hr1 s1 hs1 r2 hr2 s2 hs2 t ht he => hrc_disj r1 hr1 r2 hr2 s1 hs1 s2 hs2 (by
          have he' : (C.ι.symm.permCongr (frobPerm 1) ^ r1) * s1 = ((C.ι.symm.permCongr (frobPerm 1) ^ r2) * s2) * t := he
          have ht' : ((C.ι.symm.permCongr (frobPerm 1) ^ r1) * s1)⁻¹ * ((C.ι.symm.permCongr (frobPerm 1) ^ r2) * s2) = t⁻¹ := by
            rw [he']; group
          rw [ht']; exact (Geometry.tr C.ι.symm (GUV K V B)).inv_mem ht))
        i j 1 ((Geometry.tr C.ι.symm (GUV K V B)).one_mem) (by simpa using hij)
    have hcos_uniq : ∀ (i j : Fin (rc0.flatMap fun g0 => dP.map fun dj => g0 * dj).length) s,
        s ∈ Geometry.tr C.ι.symm (SUV K V B) →
        (rc0.flatMap fun g0 => dP.map fun dj => g0 * dj).get i = (rc0.flatMap fun g0 => dP.map fun dj => g0 * dj).get j * s → i = j := by
      intro i j s hs heq
      refine flatMap_map_coset_uniq rc0 (fun _ => dP) (fun g0 dj => g0 * dj) hrc_nd (fun _ _ => hdP_nd) ?_ i j s hs (by simpa using heq)
      intro g0₁ hg0₁ dj1 hdj1 g0₂ hg0₂ dj2 hdj2 t ht he
      obtain ⟨j1, hj1, _, rfl⟩ := hdP_spec.1 dj1 hdj1; obtain ⟨j2, hj2, _, rfl⟩ := hdP_spec.1 dj2 hdj2
      have he : g0₁ * C.ι.symm.permCongr (diagU0L j1).toEquiv = g0₂ * C.ι.symm.permCongr (diagU0L j2).toEquiv * t := he
      have ht_guv : t ∈ Geometry.tr C.ι.symm (GUV K V B) := by
        rcases ht with ⟨sV, hsV, rfl⟩; exact ⟨sV, hsV.1, rfl⟩
      have h_guv : g0₁⁻¹ * g0₂ ∈ Geometry.tr C.ι.symm (GUV K V B) := by
        have ht1 : g0₁⁻¹ * g0₂ = C.ι.symm.permCongr (diagU0L j1).toEquiv * t⁻¹ * (C.ι.symm.permCongr (diagU0L j2).toEquiv)⁻¹ := by
          have h2 : g0₂ = g0₁ * C.ι.symm.permCongr (diagU0L j1).toEquiv * t⁻¹ * (C.ι.symm.permCongr (diagU0L j2).toEquiv)⁻¹ := by
            calc g0₂ = (g0₂ * C.ι.symm.permCongr (diagU0L j2).toEquiv * t) * t⁻¹ * (C.ι.symm.permCongr (diagU0L j2).toEquiv)⁻¹ := by group
              _ = _ := by rw [← he]
          rw [h2]; group
        rw [ht1]
        exact (Geometry.tr C.ι.symm (GUV K V B)).mul_mem ((Geometry.tr C.ι.symm (GUV K V B)).mul_mem
          ⟨_, hdiag_GUV j1, rfl⟩ ((Geometry.tr C.ι.symm (GUV K V B)).inv_mem ht_guv))
          ((Geometry.tr C.ι.symm (GUV K V B)).inv_mem ⟨_, hdiag_GUV j2, rfl⟩)
      have hg_eq : g0₁ = g0₂ := by
        rcases List.mem_flatMap.1 hg0₁ with ⟨r1, hr1, hs1m⟩; rcases List.mem_map.1 hs1m with ⟨s1, hs1, rfl⟩
        rcases List.mem_flatMap.1 hg0₂ with ⟨r2, hr2, hs2m⟩; rcases List.mem_map.1 hs2m with ⟨s2, hs2, rfl⟩
        obtain ⟨rfl, rfl⟩ := hrc_disj r1 hr1 r2 hr2 s1 hs1 s2 hs2 h_guv; rfl
      subst hg_eq
      have hdj_sl : C.ι.symm.permCongr (diagU0L j1).toEquiv = C.ι.symm.permCongr (diagU0L j2).toEquiv * t :=
        mul_left_cancel (a := g0₁) (he.trans (mul_assoc _ _ _))
      obtain ⟨tV, ⟨⟨htVL, htVL_eq, htVB⟩, htSL⟩, htV_t⟩ := ht
      have ht_eq : t = C.ι.symm.permCongr tV := htV_t.symm
      subst htVL_eq
      have htV_det := (mem_SLV_iff_det htVL).1 htSL
      rw [ht_eq] at hdj_sl
      have hj_eq : j1 = j2 := hu0_inj j1 j2 (List.mem_range.1 hj1) (List.mem_range.1 hj2) (by
        have hev : (diagU0L j1).toEquiv = (diagU0L j2).toEquiv * htVL.toEquiv := by
          have hL := congrArg C.ι.permCongr hdj_sl
          rwa [Equiv.permCongr_mul, permCongr_cancel, permCongr_cancel, permCongr_cancel] at hL
        have hlin : (diagU0L j1).toLinearMap = (diagU0L j2).toLinearMap ∘ₗ htVL.toLinearMap :=
          LinearMap.ext fun v => congrArg (fun p : Perm V => p v) hev
        have hd := hdiag_det j1
        rw [hlin, LinearMap.det_comp, hdiag_det j2, htV_det, mul_one] at hd
        exact hd.symm)
      subst hj_eq; exact ⟨rfl, rfl⟩
    have hrc_len : rc0.length ≤ M.fDeg * M.q := by
      have hlamP_le : lamP.length ≤ M.q := by
        rw [list_mapM_length _ _ _ hlamP, list_mapM_length _ _ _ hlams]
        exact (List.length_filter_le _ _).trans (by simp)
      simp only [rc0, List.length_flatMap, List.map_map, Function.comp_def, List.length_map]
      calc (List.map (fun _ => lamP.length) (List.range M.fDeg)).sum
          = M.fDeg * lamP.length := by simp [List.map_const', List.sum_replicate, smul_eq_mul]
        _ ≤ M.fDeg * M.q := Nat.mul_le_mul_left _ hlamP_le
    refine ⟨hcos_mem, hcos_one, hrc_one, hrc_mem, hcos_cover, hcos_uniq, hrc_len, ?_, ?_, ?_⟩
    · have hdP_len : dP.length = M.q0 + 1 := (list_mapM_length _ _ _ hdP).trans (List.length_range)
      simp only [List.length_flatMap, List.map_map, Function.comp_def, List.length_map, hdP_len]
      calc (List.map (fun _ => M.q0 + 1) rc0).sum
          = rc0.length * (M.q0 + 1) := by simp [List.map_const', List.sum_replicate, smul_eq_mul]
        _ ≤ M.fDeg * M.q * (M.q0 + 1) := Nat.mul_le_mul_right _ hrc_len
    · intro g0 hg0 g0' hg0' hne r r' lam lam' hr hr' h0 h0' hB hB'
      rcases List.mem_flatMap.1 hg0 with ⟨r0, hr0, hs0m⟩; rcases List.mem_map.1 hs0m with ⟨s0, hs0, rfl⟩
      rcases List.mem_flatMap.1 hg0' with ⟨r0', hr0', hs0'm⟩; rcases List.mem_map.1 hs0'm with ⟨s0', hs0', rfl⟩
      obtain ⟨lam0, hlam0, _, h00, rfl⟩ := hlamP_spec.1 s0 hs0
      obtain ⟨lam0', hlam0', _, h00', rfl⟩ := hlamP_spec.1 s0' hs0'
      by_contra hcon; push Not at hcon; obtain ⟨rfl, hc_eq⟩ := hcon
      let e0 := vecOf C.ρ (es[0]'(by have := C.ha14; omega))
      have he0_B : B e0 e0 = 1 := by simpa [e0] using horth ⟨0, by have := C.ha14; omega⟩ ⟨0, by have := C.ha14; omega⟩
      have hmatch : ∀ (r0 : ℕ) (lam0 : Fin M.q) (h00 : C.ρ lam0 ≠ 0) (r : ℕ) (lam : Fin M.q) (h0 : C.ρ lam ≠ 0),
          r0 < M.fDeg → r < M.fDeg →
          (∀ u v : V, B (C.ι.permCongr ((C.ι.symm.permCongr (frobPerm 1) ^ r0) * C.ι.symm.permCongr (scL (Units.mk0 (C.ρ lam0) h00)).toEquiv) u)
            (C.ι.permCongr ((C.ι.symm.permCongr (frobPerm 1) ^ r0) * C.ι.symm.permCongr (scL (Units.mk0 (C.ρ lam0) h00)).toEquiv) v) =
            (C.ρ lam * C.σ (C.ρ lam)) ^ (M.p ^ r) * (B u v) ^ (M.p ^ r)) →
          r0 = r ∧ (C.ρ lam0 * C.σ (C.ρ lam0)) ^ (M.p ^ r0) = (C.ρ lam * C.σ (C.ρ lam)) ^ (M.p ^ r) := by
        intro r0 lam0 h00 r lam h0 hr0 hr hBm
        simp only [hrc_eq_fn r0 lam0 h00, permCongr_cancel] at hBm
        have h1 : (C.ρ lam0 * C.σ (C.ρ lam0)) ^ (M.p ^ r0) = (C.ρ lam * C.σ (C.ρ lam)) ^ (M.p ^ r) := by
          have hb := hBm e0 e0
          rw [hrc_B r0 lam0 h00 e0 e0] at hb
          simp only [he0_B, one_pow, mul_one] at hb; exact hb
        have hσ00 : C.σ (C.ρ lam0) ≠ 0 := fun h => h00 (by simpa [RingEquiv.ext_iff.1 C.hσ2] using congrArg C.σ h)
        have hnz : (C.ρ lam0 * C.σ (C.ρ lam0)) ^ (M.p ^ r0) ≠ 0 := pow_ne_zero _ (mul_ne_zero h00 hσ00)
        have hnz' : (C.ρ lam * C.σ (C.ρ lam)) ^ (M.p ^ r) ≠ 0 := h1 ▸ hnz
        refine ⟨sigmaP_pow_inj' (p := M.p) C.hfDeg hr0 hr (fun a => ?_), h1⟩
        have hb := hBm e0 (a • e0)
        rw [hrc_B r0 lam0 h00 e0 (a • e0)] at hb
        simp only [hB_lin, he0_B, mul_one] at hb
        rw [h1] at hb
        exact mul_left_cancel₀ hnz' hb
      obtain ⟨hr1, h1⟩ := hmatch r0 lam0 h00 r lam h0 (List.mem_range.1 hr0) hr hB
      obtain ⟨hr2, h2⟩ := hmatch r0' lam0' h00' r lam' h0' (List.mem_range.1 hr0') hr hB'
      have hlam_eq : lam0 = lam0' := hlams_nd_inj.2 lam0 hlam0 lam0' hlam0' (C.ρ.injective (by
        rw [C.hmul, C.hmul, ← C.hσ, ← C.hσ]
        refine (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r).injective ?_
        simp only [sigmaP_pow_apply]
        rw [hr1] at h1; rw [hr2] at h2
        exact h1.trans (hc_eq.trans h2.symm)))
      have hrr : r0 = r0' := hr1.trans hr2.symm
      subst hrr; subst hlam_eq; exact hne rfl
    · intro i
      rcases List.mem_flatMap.1 (List.getElem_mem i.2) with ⟨g0, hg0, hdj⟩
      rcases List.mem_map.1 hdj with ⟨dj, hdjP, heq_c⟩
      obtain ⟨j, hj, _, rfl⟩ := hdP_spec.1 dj hdjP
      refine ⟨g0, hg0, j, diagU0L j, List.mem_range.1 hj, hdiag_GUV j, hdiag_det j, (by rw [List.get_eq_getElem]; exact heq_c.symm),
        fun i' hii' g0' hg0' j' djL' hj' hG' hd' hc' => ?_⟩
      by_cases hg : g0 = g0'
      · right; refine ⟨hg, fun hjeq => hii' ?_⟩
        subst hjeq
        let sV : V ≃ₗ[K] V := djL'.trans (diagU0L j).symm
        have hG'B : ∀ x y, B (djL' x) (djL' y) = B x y := by
          obtain ⟨L, hL, hB'⟩ := hG'
          have hLe : L = djL' := LinearEquiv.toEquiv_injective hL.symm
          subst hLe; exact hB'
        have hsV_GUV : sV.toEquiv ∈ GUV K V B := ⟨sV, rfl, fun x y => (hdsymm_B j (djL' x) (djL' y)).trans (hG'B x y)⟩
        have hsV_SLV : sV.toEquiv ∈ SLV K V := (mem_SLV_iff_det sV).2 (by
          show LinearMap.det ((diagU0L j).symm.toLinearMap ∘ₗ djL'.toLinearMap) = 1
          rw [LinearMap.det_comp, hd']; exact hdsymm_det j)
        refine (hcos_uniq i' i (C.ι.symm.permCongr sV.toEquiv) ⟨sV.toEquiv, ⟨hsV_GUV, hsV_SLV⟩, rfl⟩ ?_).symm
        change (rc0.flatMap fun g0 => dP.map fun dj => g0 * dj).get i' =
          (rc0.flatMap fun g0 => dP.map fun dj => g0 * dj).get i * C.ι.symm.permCongr sV.toEquiv
        have hX : (rc0.flatMap fun g0 => dP.map fun dj => g0 * dj).get i = g0 * C.ι.symm.permCongr (diagU0L j).toEquiv := heq_c.symm
        rw [hc', hX, ← hg, mul_assoc, ← Equiv.permCongr_mul]
        congr 2; ext v; simp [sV, Perm.mul_apply]
      · exact Or.inl hg

theorem subgroup_index_two_cosets {α : Type*} [Group α] {G H : Subgroup α} (hHG : H ≤ G)
    (hidx : (H.subgroupOf G).index = 2) {x : α} (hxG : x ∈ G) (hxH : x ∉ H) :
    ∀ g ∈ G, g ∈ H ∨ ∃ h ∈ H, g = x * h := by
  classical
  let H' := H.subgroupOf G
  have hxH' : (⟨x, hxG⟩ : G) ∉ H' := fun h => hxH (Subgroup.mem_subgroupOf.1 h)
  obtain ⟨a, -, hb⟩ := (Subgroup.index_eq_two_iff_exists_notMem_and'.1 hidx)
  have hxa : a * (⟨x, hxG⟩ : G)⁻¹ ∈ H' := by
    rcases hb (⟨x, hxG⟩ : G)⁻¹ with h | h
    · exact h
    · exact absurd (by simpa using H'.inv_mem h) hxH'
  have key : ∀ γ : G, γ ∈ H' ∨ ∃ η ∈ H', γ = ⟨x, hxG⟩ * η := by
    intro γ
    by_cases hγ : γ ∈ H'
    · exact Or.inl hγ
    · refine Or.inr ⟨(⟨x, hxG⟩ : G)⁻¹ * γ, ?_, by group⟩
      rcases hb ((⟨x, hxG⟩ : G)⁻¹ * γ) with h | h
      · exfalso
        have h' : a * (⟨x, hxG⟩ : G)⁻¹ * γ ∈ H' := by simpa only [mul_assoc] using h
        have hmem : (a * (⟨x, hxG⟩ : G)⁻¹)⁻¹ * (a * (⟨x, hxG⟩ : G)⁻¹ * γ) ∈ H' :=
          H'.mul_mem (H'.inv_mem hxa) h'
        have heq : (a * (⟨x, hxG⟩ : G)⁻¹)⁻¹ * (a * (⟨x, hxG⟩ : G)⁻¹ * γ) = γ := by group
        exact hγ (heq ▸ hmem)
      · exact h
  intro g hg
  rcases key ⟨g, hg⟩ with h | ⟨η, hη, hηg⟩
  · left; exact Subgroup.mem_subgroupOf.1 h
  · right
    refine ⟨η, Subgroup.mem_subgroupOf.1 hη, ?_⟩
    have := congrArg Subtype.val hηg
    simpa using this

theorem orth_Q_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {m : ℕ} (e : Fin m → V)
    (horth : ∀ i j : Fin m, i ≠ j → QuadraticMap.polarBilin Q (e i) (e j) = 0)
    (c : Fin m → K) :
    Q (∑ i : Fin m, c i • e i) = ∑ i : Fin m, (c i) ^ 2 * Q (e i) := by
  classical
  have hgen : ∀ s : Finset (Fin m), Q (∑ i ∈ s, c i • e i) = ∑ i ∈ s, (c i) ^ 2 * Q (e i) := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply Q,
          QuadraticMap.map_smul, smul_eq_mul, ih, map_sum]
        have h0 : (∑ i ∈ s, (QuadraticMap.polarBilin Q (c a • e a)) (c i • e i)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [LinearMap.map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul,
              horth a i (fun he => ha (he ▸ hi)), mul_zero, mul_zero]
        rw [h0, add_zero, pow_two]
  exact hgen Finset.univ

noncomputable def reflV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v : V) (hv : Q v ≠ 0) : V ≃ₗ[K] V where
  toFun x := x - (QuadraticMap.polarBilin Q v x / Q v) • v
  invFun x := x - (QuadraticMap.polarBilin Q v x / Q v) • v
  map_add' x y := by simp only [map_add, add_div, add_smul]; abel
  map_smul' a x := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_div_assoc, ← smul_smul]; rw [smul_sub]
  left_inv x := by
    dsimp only
    have hB : QuadraticMap.polarBilin Q v (x - (QuadraticMap.polarBilin Q v x / Q v) • v) =
        -QuadraticMap.polarBilin Q v x := by
      rw [map_sub, map_smul, smul_eq_mul, polar_self_eq]; field_simp [hv]; ring
    rw [hB, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv x := by
    dsimp only
    have hB : QuadraticMap.polarBilin Q v (x - (QuadraticMap.polarBilin Q v x / Q v) • v) =
        -QuadraticMap.polarBilin Q v x := by
      rw [map_sub, map_smul, smul_eq_mul, polar_self_eq]; field_simp [hv]; ring
    rw [hB, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem reflV_Q {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v : V) (hv : Q v ≠ 0) (x : V) :
    Q (reflV Q v hv x) = Q x := by
  change Q (x - (QuadraticMap.polarBilin Q v x / Q v) • v) = Q x
  rw [sub_eq_add_neg, QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply Q,
    ← neg_smul, QuadraticMap.map_smul, smul_eq_mul, LinearMap.map_smul, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]
  field_simp [hv]; ring

theorem reflV_det {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hp2 : (2 : K) ≠ 0) (v : V) (hv : Q v ≠ 0) :
    LinearMap.det (reflV Q v hv).toLinearMap = -1 := by
  classical
  let φ : V →ₗ[K] K := QuadraticMap.polarBilin Q v
  have hφv : φ v = 2 * Q v := polar_self_eq Q v
  have hφv0 : φ v ≠ 0 := by rw [hφv]; exact mul_ne_zero hp2 hv
  have hker_dim : Module.finrank K (LinearMap.ker φ) + 1 = Module.finrank K V := by
    have hrg := LinearMap.finrank_range_add_finrank_ker φ
    have htop : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun c =>
      ⟨(c / (2 * Q v)) • v, by simp only [map_smul, smul_eq_mul, hφv]; field_simp [hφv0]⟩
    rw [htop] at hrg
    have h1 : Module.finrank K (⊤ : Submodule K K) = 1 := by
      rw [finrank_top, Module.finrank_self]
    rw [h1] at hrg
    omega
  let b0 := Module.finBasis K (LinearMap.ker φ)
  let m := Module.finrank K (LinearMap.ker φ)
  let vecs : Fin (m + 1) → V := fun i => if h : i.1 = 0 then v else (b0 ⟨i.1 - 1, by omega⟩ : V)
  have hli : LinearIndependent K vecs := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 : g 0 = 0 := by
      have hφg := congrArg φ hg
      rw [map_zero, map_sum, Finset.sum_eq_single (0 : Fin (m + 1)) (fun j _ hj => by
        rw [map_smul, smul_eq_mul]; dsimp only [vecs]
        split_ifs with h0
        · exact absurd h0 (Fin.ext_iff.not.1 hj)
        · rw [(b0 ⟨j.1 - 1, _⟩).2, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)] at hφg
      simp only [vecs, Fin.val_zero, ↓reduceDIte, map_smul, smul_eq_mul, hφv] at hφg
      exact (mul_eq_zero.1 hφg).resolve_right (by rw [← hφv]; exact hφv0)
    rcases eq_or_ne i 0 with rfl | hi0
    · exact h0
    · have hg' : ∑ j : Fin m, g ⟨j.1 + 1, by omega⟩ • (b0 j : V) = 0 := by
        rw [← hg, Fin.sum_univ_succ]; simp [vecs, h0]; refine Finset.sum_congr rfl fun j _ => rfl
      have hsub : (LinearMap.ker φ).subtype (∑ j : Fin m, g ⟨j.1 + 1, by omega⟩ • b0 j) = 0 := by
        simpa [map_sum, map_smul] using hg'
      have hb0 := Fintype.linearIndependent_iff.1 b0.linearIndependent (fun j => g ⟨j.1 + 1, by omega⟩)
        (Submodule.coe_eq_zero.1 (by simpa using hsub))
      have hi1 : 1 ≤ i.1 := by
        by_contra h
        have h0 : i.1 = 0 := by omega
        exact hi0 (Fin.ext h0)
      have := hb0 ⟨i.1 - 1, by omega⟩
      have hfin : (⟨i.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = i := by
        apply Fin.ext
        show i.1 - 1 + 1 = i.1
        omega
      rw [hfin] at this
      exact this
  have hcard : Fintype.card (Fin (m + 1)) = Module.finrank K V := by
    rw [Fintype.card_fin]
    show m + 1 = Module.finrank K V
    rw [show m = Module.finrank K (LinearMap.ker φ) from rfl]
    exact hker_dim
  let b : Module.Basis (Fin (m + 1)) K V := basisOfLinearIndependentOfCardEqFinrank hli hcard
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (reflV Q v hv).toLinearMap =
      Matrix.diagonal fun i : Fin (m + 1) => if i.1 = 0 then (-1 : K) else 1 := by
    ext i j; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hbj : b j = vecs j := by
      have h := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (K := K) (V := V) hli hcard) j
      exact h
    have hrv : (reflV Q v hv) (vecs j) = (if j.1 = 0 then (-1 : K) else 1) • vecs j := by
      dsimp only [reflV, LinearEquiv.coe_mk, vecs]; split_ifs with hj
      · change v - (φ v / Q v) • v = (-1 : K) • v
        rw [hφv]
        have h2 : (2 * Q v) / Q v = 2 := by field_simp [hv]
        rw [h2]
        module
      · have hkj : φ (b0 ⟨j.1 - 1, by omega⟩ : V) = 0 := (b0 ⟨j.1 - 1, by omega⟩).2
        change (b0 ⟨j.1 - 1, _⟩ : V) - (φ _ / Q v) • v = (1 : K) • _; rw [hkj, zero_div, zero_smul, sub_zero, one_smul]
    rw [hbj, show ((reflV Q v hv).toLinearMap) (vecs j) = (if j.1 = 0 then (-1 : K) else 1) • vecs j from hrv,
      map_smul, ← hbj, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, eq_comm]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hmat, Matrix.det_diagonal, Finset.prod_eq_single (0 : Fin (m + 1))
    (fun k _ hk => by rw [if_neg (fun h => hk (Fin.ext (by rw [Fin.val_zero]; exact h)))]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

section OrthOddCosetsAux

variable {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]

theorem polarBilin_eq_sub {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (x y : V) :
    QuadraticMap.polarBilin Q x y = Q (x + y) - Q x - Q y := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]

theorem fin_sum_cast {α : Type*} [AddCommMonoid α] {a b : ℕ} (h : a = b) (g : ℕ → α) :
    (∑ i : Fin a, g i.1) = ∑ i : Fin b, g i.1 := by subst h; rfl

theorem orthOdd_sum_pairs {α : Type*} [AddCommMonoid α] (k : ℕ) (g : ℕ → α) :
    (∑ j : Fin (2 * k), g j.1) = ∑ i : Fin k, (g (2 * i.1) + g (2 * i.1 + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [fin_sum_cast h2 g, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, add_assoc]

def orthOddNz {n : ℕ} (M : F3ClB1Model n) : List (Fin M.q) :=
  (List.finRange M.q).filter fun x => x != M.ops.zero

theorem orthOddNz_nodup {n : ℕ} (M : F3ClB1Model n) : (orthOddNz M).Nodup :=
  (List.nodup_finRange M.q).filter _

theorem mem_orthOddNz {n : ℕ} (M : F3ClB1Model n) (x : Fin M.q) :
    x ∈ orthOddNz M ↔ x ≠ M.ops.zero := by simp [orthOddNz, bne_iff_ne]

def orthOddDenoms {n : ℕ} (M : F3ClB1Model n) (d : Fin M.q) : List (Fin M.q) :=
  let two := M.ops.add M.ops.one M.ops.one
  (List.range M.a0).map fun i => if i + 1 == M.a0 then M.ops.mul two d else two

theorem orthOddDenoms_length {n : ℕ} (M : F3ClB1Model n) (d : Fin M.q) :
    (orthOddDenoms M d).length = M.a0 := by simp [orthOddDenoms]

def orthOddGammaSeq {K : Type*} [Field K] (p : ℕ) (γ0K : K) : ℕ → K :=
  fun k => Nat.rec 1 (fun _ acc => γ0K * acc ^ p) k

theorem orthOddGammaSeq_zero {K : Type*} [Field K] (p : ℕ) (γ0K : K) :
    orthOddGammaSeq p γ0K 0 = 1 := rfl

theorem orthOddGammaSeq_sq {p : ℕ} {K : Type*} [Field K] {γ0K dK : K}
    (hγ0 : γ0K ^ 2 * dK = dK ^ p) (k : ℕ) :
    (orthOddGammaSeq p γ0K k) ^ 2 * dK = dK ^ (p ^ k) := by
  induction k with
  | zero => simp [orthOddGammaSeq]
  | succ k ih =>
      dsimp only [orthOddGammaSeq]
      calc (γ0K * (orthOddGammaSeq p γ0K k) ^ p) ^ 2 * dK
          = (γ0K ^ 2 * dK) * ((orthOddGammaSeq p γ0K k) ^ 2) ^ p := by ring
        _ = dK ^ p * ((orthOddGammaSeq p γ0K k) ^ 2) ^ p := by rw [hγ0]
        _ = ((orthOddGammaSeq p γ0K k) ^ 2 * dK) ^ p := by rw [← mul_pow, mul_comm]
        _ = (dK ^ (p ^ k)) ^ p := by rw [ih]
        _ = dK ^ (p ^ (k + 1)) := by rw [← pow_mul, pow_succ]

theorem orthOddGammaSeq_add {p : ℕ} {K : Type*} [Field K] (γ0K : K) (a b : ℕ) :
    orthOddGammaSeq p γ0K (a + b) = orthOddGammaSeq p γ0K b * (orthOddGammaSeq p γ0K a) ^ (p ^ b) := by
  induction b with
  | zero => simp [orthOddGammaSeq]
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      change γ0K * (orthOddGammaSeq p γ0K (a + b)) ^ p =
        (γ0K * (orthOddGammaSeq p γ0K b) ^ p) * (orthOddGammaSeq p γ0K a) ^ (p ^ (b + 1))
      rw [ih, mul_pow, ← pow_mul, ← pow_succ]; ring

def orthOddFrobPow (C : OrthCtx ℓ M) (es : List (Fin M.a0 → Fin M.q)) (d γ0 : Fin M.q)
    (he_len : es.length = M.a0) (r : ℕ) (v : Fin M.a0 → GaloisField M.p M.fDeg) :
    Fin M.a0 → GaloisField M.p M.fDeg :=
  ∑ i : Fin es.length,
    ((if i.1 + 1 = es.length then orthOddGammaSeq M.p (C.ρ γ0) r else 1) *
      (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ es[i.1]) v /
        C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact Nat.lt_of_lt_of_eq i.2 he_len))) ^ (M.p ^ r)) •
    vecOf C.ρ es[i.1]

theorem orthOddFrobPow_zero (C : OrthCtx ℓ M) (es : List (Fin M.a0 → Fin M.q)) (d γ0 : Fin M.q)
    (he_len : es.length = M.a0)
    (hB_eq : ∀ u v, C.ρ (ffPolarBilin M.ops M.qMat u v) =
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ u) (vecOf C.ρ v))
    (horth_d : ∀ i j : Fin M.a0, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat)
      (vecOf C.ρ (es[i.1]'(by omega))) (vecOf C.ρ (es[j.1]'(by omega))) =
      if i = j then C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) else 0)
    (hdne : ∀ i : Fin M.a0, C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) ≠ 0)
    (v : Fin M.a0 → GaloisField M.p M.fDeg) :
    orthOddFrobPow C es d γ0 he_len 0 v = v := by
  have hsum := orthoCoords_sum_eq C.ρ C.h0 C.h1 C.hadd C.hmul (ffPolarBilin M.ops M.qMat)
    (fun u v => QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) u v)
    (fun x y z => map_add (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) x) y z)
    (fun x c y => by simp [map_smul])
    (fun x y z => by simp [map_add]) (fun c x z h => by simp [map_smul, h])
    hB_eq (fun w hw => C.hQnd.2 w hw) (orthOddDenoms M d) es he_len
    (orthOddDenoms_length M d) horth_d hdne (fun j => C.ρ.symm (v j))
  rw [show vecOf C.ρ (fun j => C.ρ.symm (v j)) = v from funext fun j => Equiv.apply_symm_apply _ _] at hsum
  conv_rhs => rw [hsum]
  dsimp only [orthOddFrobPow]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [orthOddGammaSeq_zero, pow_zero, pow_one, ite_self, one_mul]

theorem orthOddFrobPow_coord (C : OrthCtx ℓ M) (es : List (Fin M.a0 → Fin M.q)) (d γ0 : Fin M.q)
    (he_len : es.length = M.a0)
    (horth_d : ∀ i j : Fin M.a0, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat)
      (vecOf C.ρ (es[i.1]'(by omega))) (vecOf C.ρ (es[j.1]'(by omega))) =
      if i = j then C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) else 0)
    (r : ℕ) (v : Fin M.a0 → GaloisField M.p M.fDeg) (i : Fin es.length) :
    QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ es[i.1])
      (orthOddFrobPow C es d γ0 he_len r v) =
    (if i.1 + 1 = es.length then orthOddGammaSeq M.p (C.ρ γ0) r else 1) *
      (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ es[i.1]) v /
        C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact Nat.lt_of_lt_of_eq i.2 he_len))) ^ (M.p ^ r) *
      C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact Nat.lt_of_lt_of_eq i.2 he_len)) := by
  dsimp only [orthOddFrobPow]; rw [map_sum]
  rw [Finset.sum_eq_single i (fun k _ hk => by
    rw [map_smul, smul_eq_mul, show QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat)
        (vecOf C.ρ es[i.1]) (vecOf C.ρ es[k.1]) = 0 from by
      have := horth_d ⟨i.1, Nat.lt_of_lt_of_eq i.2 he_len⟩ ⟨k.1, Nat.lt_of_lt_of_eq k.2 he_len⟩
      simp only [Fin.ext_iff] at this
      rw [ite_eq_right (fun h => hk (Fin.ext h).symm)] at this; exact this, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [map_smul, smul_eq_mul]; congr 1
  simpa [Fin.ext_iff] using horth_d ⟨i.1, Nat.lt_of_lt_of_eq i.2 he_len⟩ ⟨i.1, Nat.lt_of_lt_of_eq i.2 he_len⟩

theorem orthOddFrobPow_mul (C : OrthCtx ℓ M) (es : List (Fin M.a0 → Fin M.q)) (d γ0 : Fin M.q)
    (he_len : es.length = M.a0)
    (horth_d : ∀ i j : Fin M.a0, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat)
      (vecOf C.ρ (es[i.1]'(by omega))) (vecOf C.ρ (es[j.1]'(by omega))) =
      if i = j then C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) else 0)
    (hdne : ∀ i : Fin M.a0, C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) ≠ 0)
    (a b : ℕ) (v : Fin M.a0 → GaloisField M.p M.fDeg) :
    orthOddFrobPow C es d γ0 he_len a (orthOddFrobPow C es d γ0 he_len b v) =
      orthOddFrobPow C es d γ0 he_len (b + a) v := by
  change (∑ i : Fin es.length, _) = ∑ i : Fin es.length, _
  refine Finset.sum_congr rfl fun i _ => ?_; congr 1
  rw [orthOddFrobPow_coord C es d γ0 he_len horth_d b v i,
    mul_div_cancel_right₀ _ (hdne ⟨i.1, Nat.lt_of_lt_of_eq i.2 he_len⟩), mul_pow, ← pow_mul, mul_comm (M.p ^ b), ← pow_add]
  by_cases h : i.1 + 1 = es.length
  · simp only [h, ↓reduceIte]; rw [← mul_assoc, ← orthOddGammaSeq_add (C.ρ γ0) b a, Nat.add_comm b a]
  · simp only [h, ↓reduceIte, one_pow, one_mul, Nat.add_comm b a]

theorem orthOddFrobPow_cyc (C : OrthCtx ℓ M) (es : List (Fin M.a0 → Fin M.q)) (d γ0 : Fin M.q)
    (he_len : es.length = M.a0)
    (hB_eq : ∀ u v, C.ρ (ffPolarBilin M.ops M.qMat u v) =
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ u) (vecOf C.ρ v))
    (horth_d : ∀ i j : Fin M.a0, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat)
      (vecOf C.ρ (es[i.1]'(by omega))) (vecOf C.ρ (es[j.1]'(by omega))) =
      if i = j then C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) else 0)
    (hdne : ∀ i : Fin M.a0, C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) ≠ 0)
    (hγ_cyc : orthOddGammaSeq M.p (C.ρ γ0) (2 * M.fDeg) = 1)
    (v : Fin M.a0 → GaloisField M.p M.fDeg) :
    orthOddFrobPow C es d γ0 he_len (2 * M.fDeg) v = v := by
  have hp2f : ∀ x : GaloisField M.p M.fDeg, x ^ (M.p ^ (2 * M.fDeg)) = x := fun x => by
    rw [two_mul, pow_add, pow_mul, sigmaP_pow_fDeg C.hfDeg, sigmaP_pow_fDeg C.hfDeg]
  have h0 : orthOddFrobPow C es d γ0 he_len (2 * M.fDeg) v = orthOddFrobPow C es d γ0 he_len 0 v := by
    dsimp only [orthOddFrobPow]; refine Finset.sum_congr rfl fun i _ => ?_; congr 1
    rw [hγ_cyc, hp2f, pow_zero, pow_one, orthOddGammaSeq_zero, ite_self]
  exact h0.trans (orthOddFrobPow_zero C es d γ0 he_len hB_eq horth_d hdne v)

def orthOddFrobPerm (C : OrthCtx ℓ M) (es : List (Fin M.a0 → Fin M.q)) (d γ0 : Fin M.q)
    (he_len : es.length = M.a0)
    (hB_eq : ∀ u v, C.ρ (ffPolarBilin M.ops M.qMat u v) =
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ u) (vecOf C.ρ v))
    (horth_d : ∀ i j : Fin M.a0, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat)
      (vecOf C.ρ (es[i.1]'(by omega))) (vecOf C.ρ (es[j.1]'(by omega))) =
      if i = j then C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) else 0)
    (hdne : ∀ i : Fin M.a0, C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) ≠ 0)
    (hγ_cyc : orthOddGammaSeq M.p (C.ρ γ0) (2 * M.fDeg) = 1) (r : ℕ) :
    Perm (Fin M.a0 → GaloisField M.p M.fDeg) :=
  have hcyc : ∀ k w, orthOddFrobPow C es d γ0 he_len (2 * M.fDeg * k) w = w := fun k => by
    induction k with
    | zero => exact orthOddFrobPow_zero C es d γ0 he_len hB_eq horth_d hdne
    | succ k ih =>
        intro w
        rw [Nat.mul_succ, add_comm, ← orthOddFrobPow_mul C es d γ0 he_len horth_d hdne,
          orthOddFrobPow_cyc C es d γ0 he_len hB_eq horth_d hdne hγ_cyc, ih]
  have hdiv := Nat.div_add_mod r (2 * M.fDeg)
  have hmod := Nat.mod_lt r (by have := C.hfDeg; omega : 0 < 2 * M.fDeg)
  ⟨orthOddFrobPow C es d γ0 he_len r, orthOddFrobPow C es d γ0 he_len (2 * M.fDeg - r % (2 * M.fDeg)),
    fun v => by
      rw [orthOddFrobPow_mul C es d γ0 he_len horth_d hdne,
        show r + (2 * M.fDeg - r % (2 * M.fDeg)) = 2 * M.fDeg * (r / (2 * M.fDeg) + 1) by
          rw [Nat.mul_add, Nat.mul_one]; omega]
      exact hcyc _ v,
    fun v => by
      rw [orthOddFrobPow_mul C es d γ0 he_len horth_d hdne,
        show (2 * M.fDeg - r % (2 * M.fDeg)) + r = 2 * M.fDeg * (r / (2 * M.fDeg) + 1) by
          rw [Nat.mul_add, Nat.mul_one]; omega]
      exact hcyc _ v⟩

def orthOddRefl {n : ℕ} (M : F3ClB1Model n) (u x : Fin M.a0 → Fin M.q) : Fin M.a0 → Fin M.q :=
  vSub M.ops x (vScale M.ops (ffDiv M.ops (ffPolarBilin M.ops M.qMat u x) (evalQuadMat M.ops M.a0 M.qMat u)) u)

def orthOddScL {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (c : Kˣ) : V ≃ₗ[K] V :=
  { toFun := fun v => (c : K) • v, invFun := fun v => (c⁻¹ : Kˣ) • v
    left_inv := fun v => by simp [Units.smul_def, smul_smul]
    right_inv := fun v => by simp [Units.smul_def, smul_smul]
    map_add' := fun _ _ => smul_add _ _ _
    map_smul' := fun a v => by simp [smul_smul, mul_comm] }

theorem orthOddScL_Q {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (c : Kˣ) (v : V) :
    Q (orthOddScL c v) = (c : K) ^ 2 * Q v := by
  change Q ((c : K) • v) = (c : K) ^ 2 * Q v; rw [QuadraticMap.map_smul, smul_eq_mul]; ring

def orthOddStepSq {n : ℕ} (M : F3ClB1Model n) (acc : List (Fin M.q)) (x : Fin M.q) : List (Fin M.q) :=
  if x == M.ops.one || ffNeg M.ops x ∈ acc then acc else acc ++ [x]

def orthOddMapPairs {n : ℕ} (M : F3ClB1Model n) (es : List (Fin M.a0 → Fin M.q))
    (d lam a1 b1 a2 b2 : Fin M.q) (inv : Bool) (v : Fin M.a0 → Fin M.q) : Fin M.a0 → Fin M.q :=
  let cs := orthoCoords M.ops (ffPolarBilin M.ops M.qMat) (orthOddDenoms M d) es v
  let il := if inv then ffInv M.ops lam else M.ops.one
  orthoRecon M.ops es <| (List.range (M.a0 / 2)).flatMap fun i =>
    let isL := i + 1 == M.a0 / 2; let d' := if isL then d else M.ops.one
    let (α, β) := if isL then (a2, b2) else (a1, b1)
    let (α', β') := if inv then (M.ops.mul α il, ffNeg M.ops (M.ops.mul β il)) else (α, β)
    let x := cs.getD (2 * i) M.ops.zero; let y := cs.getD (2 * i + 1) M.ops.zero
    [ffSub M.ops (M.ops.mul α' x) (M.ops.mul (M.ops.mul d' β') y),
     M.ops.add (M.ops.mul β' x) (M.ops.mul α' y)]

def orthOddScaleEven? {n : ℕ} (M : F3ClB1Model n)
    (es : List (Fin M.a0 → Fin M.q)) (d lam : Fin M.q) : Option (Perm (Fin n)) :=
  if lam == M.ops.one then affPerm? M id id
  else (ffSumSqRep? M.q M.ops M.ops.one M.ops.one lam).bind fun (a1, b1) =>
    (ffSumSqRep? M.q M.ops M.ops.one d lam).bind fun (a2, b2) =>
      affPerm? M (orthOddMapPairs M es d lam a1 b1 a2 b2 false) (orthOddMapPairs M es d lam a1 b1 a2 b2 true)

theorem orthOddScaleEven?_step {n : ℕ} (M : F3ClB1Model n) (es : List (Fin M.a0 → Fin M.q)) (d lam : Fin M.q)
    (hl1 : lam ≠ M.ops.one) {a1 b1 a2 b2 : Fin M.q}
    (ha1 : ffSumSqRep? M.q M.ops M.ops.one M.ops.one lam = some (a1, b1))
    (ha2 : ffSumSqRep? M.q M.ops M.ops.one d lam = some (a2, b2)) :
    orthOddScaleEven? M es d lam =
      affPerm? M (orthOddMapPairs M es d lam a1 b1 a2 b2 false) (orthOddMapPairs M es d lam a1 b1 a2 b2 true) := by
  dsimp only [orthOddScaleEven?]
  rw [ite_eq_right (beq_iff_eq.not.2 hl1), ha1, Option.bind_some]; dsimp only; rw [ha2, Option.bind_some]

theorem orthOddCosets?_eq {n : ℕ} (M : F3ClB1Model n) (es : List (Fin M.a0 → Fin M.q)) (d δ₀ : Fin M.q) :
    orthOddCosets? M es d δ₀ =
      ((List.finRange M.q).find? fun γ => M.ops.mul (M.ops.mul γ γ) d == M.ops.pow d M.p).bind fun γ =>
        let e0 := es.headD (vZero M.ops M.a0)
        let fwd := basisFrobPow M.ops (ffPolarBilin M.ops M.qMat) (orthOddDenoms M d) es γ M.p
        (affPerm? M fwd (Nat.iterate fwd (2 * M.fDeg - 1))).bind fun φp =>
          ((List.finRange n).find? fun x => evalQuadMat M.ops M.a0 M.qMat (M.coord x) == δ₀).bind fun xw =>
            (affPerm? M (fun x => orthOddRefl M e0 (orthOddRefl M (M.coord xw) x))
              (fun x => orthOddRefl M (M.coord xw) (orthOddRefl M e0 x))).bind fun gSO =>
              if M.a0 % 2 == 1 then
                let sqReps := (orthOddNz M).foldl (orthOddStepSq M) [M.ops.one]
                (sqReps.mapM fun lam => affPerm? M (vScale M.ops lam) (vScale M.ops (ffInv M.ops lam))).bind fun sP =>
                  (affPerm? M (vNeg M.ops) (vNeg M.ops)).map fun negI =>
                    let rc := (List.range M.fDeg).flatMap fun r => sP.flatMap fun s => [(φp ^ r) * s, (φp ^ r) * s * negI]
                    (rc, gSO, rc.flatMap fun g0 => [g0, g0 * gSO])
              else
                ((orthOddNz M).mapM (orthOddScaleEven? M es d)).bind fun mP =>
                  (affPerm? M (orthOddRefl M e0) (orthOddRefl M e0)).map fun r0 =>
                    let rc := (List.range M.fDeg).flatMap fun r => mP.flatMap fun m => [(φp ^ r) * m, (φp ^ r) * m * r0]
                    (rc, gSO, rc.flatMap fun g0 => [g0, g0 * gSO]) := rfl

structure OrthOddCtx (C : OrthCtx ℓ M) (es : List (Fin M.a0 → Fin M.q)) (d δ₀ : Fin M.q) where
  hp2 : M.p ≠ 2
  hδ₀ : C.ρ δ₀ ≠ 0 ∧ ¬ IsSquare (C.ρ δ₀)
  hLit : PrimitiveLiterature
  htwoNe : (2 : GaloisField M.p M.fDeg) ≠ 0
  he_len : es.length = M.a0
  hd_mem : d = M.ops.one ∨ d = δ₀
  hd_ne : C.ρ d ≠ 0
  hQ_all : ∀ i : Fin M.a0, quadFormOfMat C.ρ M.qMat (vecOf C.ρ (es[i.1]'(by omega))) =
    if i.1 + 1 = M.a0 then C.ρ d else 1
  hdne : ∀ i : Fin M.a0, C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) ≠ 0
  hB_eq : ∀ u v, C.ρ (ffPolarBilin M.ops M.qMat u v) =
    QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ u) (vecOf C.ρ v)
  horth_d : ∀ i j : Fin M.a0, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat)
    (vecOf C.ρ (es[i.1]'(by omega))) (vecOf C.ρ (es[j.1]'(by omega))) =
    if i = j then C.ρ ((orthOddDenoms M d)[i.1]'(by rw [orthOddDenoms_length]; exact i.2)) else 0
  hli : LinearIndependent (GaloisField M.p M.fDeg)
    (fun i : Fin (es.map (vecOf C.ρ)).length => (es.map (vecOf C.ρ))[i.1])
  htop : ⊤ ≤ Submodule.span (GaloisField M.p M.fDeg)
    (Set.range fun i : Fin (es.map (vecOf C.ρ)).length => (es.map (vecOf C.ρ))[i.1])
  γ0 : Fin M.q
  hγ0 : (List.finRange M.q).find? (fun γ => M.ops.mul (M.ops.mul γ γ) d == M.ops.pow d M.p) = some γ0
  hγ0_eq : (C.ρ γ0) ^ 2 * C.ρ d = (C.ρ d) ^ M.p
  hγ_cyc : orthOddGammaSeq M.p (C.ρ γ0) (2 * M.fDeg) = 1
  xw : Fin f.natDegree
  hxw : (List.finRange f.natDegree).find? (fun x => evalQuadMat M.ops M.a0 M.qMat (M.coord x) == δ₀) = some xw
  hwQ : quadFormOfMat C.ρ M.qMat (vecOf C.ρ (M.coord xw)) = C.ρ δ₀
  hQ0 : quadFormOfMat C.ρ M.qMat (vecOf C.ρ (es[0]'(by rw [he_len]; have := C.ha15; omega))) = 1

def orthOddFrob {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (r : ℕ) : Perm (Fin M.a0 → GaloisField M.p M.fDeg) :=
  orthOddFrobPerm C es d S.γ0 S.he_len S.hB_eq S.horth_d S.hdne S.hγ_cyc r

def orthOddRe0 {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) :
    (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg) :=
  reflV (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ (es[0]'(by rw [S.he_len]; have := C.ha15; omega))) (S.hQ0 ▸ one_ne_zero)

def orthOddRw0 {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) :
    (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg) :=
  reflV (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ (M.coord S.xw)) (S.hwQ ▸ S.hδ₀.1)

def orthOddNegIL (M : F3ClB1Model f.natDegree) [Fact M.p.Prime] :
    (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg) :=
  orthOddScL (-1 : (GaloisField M.p M.fDeg)ˣ)

theorem orthOddRe0_Q {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) (y : Fin M.a0 → GaloisField M.p M.fDeg) :
    quadFormOfMat C.ρ M.qMat (orthOddRe0 S y) = quadFormOfMat C.ρ M.qMat y := reflV_Q _ _ _ y

theorem orthOddNegIL_Q (M : F3ClB1Model f.natDegree) [Fact M.p.Prime]
    (Q : QuadraticForm (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg))
    (v : Fin M.a0 → GaloisField M.p M.fDeg) : Q (orthOddNegIL M v) = Q v := by
  dsimp only [orthOddNegIL]; rw [orthOddScL_Q, Units.val_neg, Units.val_one, neg_one_sq, one_mul]

def OrthOddCosetsPost {C : OrthCtx ℓ M} {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (S : OrthOddCtx C es d δ₀) : Prop :=
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  (∃ rc gSO cosetsA0, orthOddCosets? M es d δ₀ = some (rc, gSO, cosetsA0)) ∧
  (∀ rc gSO cosetsA0, orthOddCosets? M es d δ₀ = some (rc, gSO, cosetsA0) →
    gSO ∈ Geometry.tr C.ι.symm (SOV K V Q) ∧ gSO ∉ Geometry.tr C.ι.symm (OmegaV K V Q) ∧
    (∃ (e0 w : V) (he0 : Q e0 = 1) (hw : Q w = C.ρ δ₀),
      C.ι.permCongr gSO = (reflV Q e0 (he0 ▸ one_ne_zero)).toEquiv * (reflV Q w (hw ▸ S.hδ₀.1)).toEquiv) ∧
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
          (LinearMap.det L.toLinearMap = -1 ∨ L.toEquiv = C.ι.permCongr gSO ∨ L.toEquiv = (C.ι.permCongr gSO)⁻¹)))))

end OrthOddCosetsAux

end Part1B_Cosets

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
