import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.CosetsBase

/-!
# `F3.cl b ≥ 2` Affine Outer Unitary Cosets (`PhaseC_HA/F3ClBGe2Outer/CosetsU.lean`)

Proves `c2CosetsA0?_su` for the `.su` (`X = SUV`) case.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section

section CosetsU

private def c2SuDiagL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : K ≃+* K) (B : V → V → K) (hHerm : IsHermitianForm σ B)
    (e₀ : V) (he0 : B e₀ e₀ = 1) (α : Kˣ) (hα : (α : K) * σ (α : K) = 1) : V ≃ₗ[K] V where
  toFun x := x + (((α : K) - 1) * B e₀ x) • e₀
  invFun x := x + ((σ (α : K) - 1) * B e₀ x) • e₀
  map_add' x y := by simp only [hHerm.1, mul_add, add_smul]; abel
  map_smul' c x := by
    simp only [hHerm.2.1, smul_add, smul_smul, RingHom.id_apply]; congr 1; ring_nf
  left_inv x := by
    dsimp only
    have hBx : B e₀ (x + (((α : K) - 1) * B e₀ x) • e₀) = (α : K) * B e₀ x := by
      rw [hHerm.1, hHerm.2.1, he0, mul_one]; ring
    rw [hBx, add_assoc, ← add_smul]
    have hc : ((α : K) - 1) * B e₀ x + (σ (α : K) - 1) * ((α : K) * B e₀ x) = 0 := by
      calc ((α : K) - 1) * B e₀ x + (σ (α : K) - 1) * ((α : K) * B e₀ x)
          = (((α : K) * σ (α : K)) - 1) * B e₀ x := by ring
        _ = 0 := by rw [hα, sub_self, zero_mul]
    rw [hc, zero_smul, add_zero]
  right_inv x := by
    dsimp only
    have hBx : B e₀ (x + ((σ (α : K) - 1) * B e₀ x) • e₀) = σ (α : K) * B e₀ x := by
      rw [hHerm.1, hHerm.2.1, he0, mul_one]; ring
    rw [hBx, add_assoc, ← add_smul]
    have hc : (σ (α : K) - 1) * B e₀ x + ((α : K) - 1) * (σ (α : K) * B e₀ x) = 0 := by
      calc (σ (α : K) - 1) * B e₀ x + ((α : K) - 1) * (σ (α : K) * B e₀ x)
          = (((α : K) * σ (α : K)) - 1) * B e₀ x := by ring
        _ = 0 := by rw [hα, sub_self, zero_mul]
    rw [hc, zero_smul, add_zero]

private lemma c2SuDiagL_B {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : K ≃+* K) (B : V → V → K) (hHerm : IsHermitianForm σ B)
    (e₀ : V) (he0 : B e₀ e₀ = 1) (α : Kˣ) (hα : (α : K) * σ (α : K) = 1) (x y : V) :
    B (c2SuDiagL σ B hHerm e₀ he0 α hα x) (c2SuDiagL σ B hHerm e₀ he0 α hα y) = B x y := by
  change B (x + (((α : K) - 1) * B e₀ x) • e₀) (y + (((α : K) - 1) * B e₀ y) • e₀) = B x y
  have h1 : ∀ u v c, B (u + c • e₀) v = B u v + σ c * B e₀ v := fun u v c => by
    rw [herm_add_left hHerm, herm_smul_left hHerm]
  rw [hHerm.1, h1, h1, hHerm.2.1, hHerm.2.1, he0, mul_one]
  have hBx : B x e₀ = σ (B e₀ x) := hHerm.2.2.1 x e₀
  rw [hBx]; simp only [map_mul, map_sub, map_one]
  calc _ = B x y + ((α : K) * σ (α : K) - 1) * (σ (B e₀ x) * B e₀ y) := by ring
    _ = B x y := by rw [hα, sub_self, zero_mul, add_zero]

private lemma c2SuDiagL_det {p dQ a₀ : ℕ} [Fact p.Prime] (ha₀ : 0 < a₀)
    (σ : GaloisField p dQ ≃+* GaloisField p dQ)
    (B : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hHerm : IsHermitianForm σ B) (es : List (Fin a₀ → GaloisField p dQ)) (he_len : es.length = a₀)
    (horth : ∀ i j : Fin es.length, B es[i.1] es[j.1] = if i = j then 1 else 0)
    (α : (GaloisField p dQ)ˣ) (hα : (α : GaloisField p dQ) * σ (α : GaloisField p dQ) = 1) :
    let e0 := es[0]'(by omega)
    have he0 : B e0 e0 = 1 := by simpa using horth ⟨0, by omega⟩ ⟨0, by omega⟩
    LinearMap.det (c2SuDiagL σ B hHerm e0 he0 α hα).toLinearMap = (α : GaloisField p dQ) := by
  classical
  let K := GaloisField p dQ
  intro e0 he0
  have ⟨hli, htop⟩ := ortho_coords_lin_basis B hHerm.1 (fun u c v => hHerm.2.1 c u v)
    (List.replicate a₀ (1 : K)) es he_len (by simp)
    (fun i j => by simpa using horth i j) (fun _ => by simp)
  let b : Module.Basis (Fin es.length) K (Fin a₀ → K) := Module.Basis.mk hli (le_of_eq htop.symm)
  have hbe : ∀ i, b i = es[i.1] := fun i => Module.Basis.mk_apply hli _ i
  let d : Fin es.length → K := fun i => if i.1 = 0 then (α : K) else 1
  have hmat : LinearMap.toMatrix b b (c2SuDiagL σ B hHerm e0 he0 α hα).toLinearMap =
      Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hL : c2SuDiagL σ B hHerm e0 he0 α hα (b j) = d j • b j := by
      rw [hbe j]
      change es[j.1] + (((α : K) - 1) * B e0 es[j.1]) • e0 = d j • es[j.1]
      dsimp only [d]
      have hj0 := horth ⟨0, by omega⟩ j
      change B e0 es[j.1] = if (⟨0, by omega⟩ : Fin es.length) = j then 1 else 0 at hj0
      by_cases hj : j.1 = 0
      · have hj' : (⟨0, by omega⟩ : Fin es.length) = j := Fin.ext hj.symm
        rw [hj', if_pos rfl] at hj0
        rw [hj0, mul_one, if_pos hj]
        have he0j : e0 = es[j.1] := congrArg (fun k : Fin es.length => es[k.1]) hj'
        rw [he0j]; module
      · have hj' : (⟨0, by omega⟩ : Fin es.length) ≠ j := fun h => hj (congrArg Fin.val h).symm
        rw [if_neg hj'] at hj0
        rw [hj0, mul_zero, zero_smul, add_zero, if_neg hj, one_smul]
    change (b.repr (c2SuDiagL σ B hHerm e0 he0 α hα (b j))) i = _
    rw [hL, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  rw [Finset.prod_eq_single ⟨0, by omega⟩]
  · simp [d]
  · intro j _ hj; simp [d, Fin.ext_iff.not.1 hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private def c2SuFrobPerm {p dQ a₀ : ℕ} [Fact p.Prime]
    (σ : GaloisField p dQ ≃+* GaloisField p dQ)
    (B : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hHerm : IsHermitianForm σ B) (es : List (Fin a₀ → GaloisField p dQ))
    (horth : ∀ i j : Fin es.length, B es[i.1] es[j.1] = if i = j then 1 else 0)
    (hrecon : ∀ v, v = ∑ i : Fin es.length, B es[i.1] v • es[i.1])
    (r : ℕ) : Perm (Fin a₀ → GaloisField p dQ) where
  toFun v := ∑ i : Fin es.length, ((sigmaP ^ r) (B es[i.1] v) • es[i.1])
  invFun v := ∑ i : Fin es.length, ((sigmaP ^ r).symm (B es[i.1] v) • es[i.1])
  left_inv v := by
    have hcoeff : ∀ (c : Fin es.length → _) (j : Fin es.length),
        B es[j.1] (∑ i, c i • es[i.1]) = c j := fun c j => by
      rw [herm_sum hHerm]; simp only [hHerm.2.1, horth j, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hrecon v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoeff, RingEquiv.symm_apply_apply]
  right_inv v := by
    have hcoeff : ∀ (c : Fin es.length → _) (j : Fin es.length),
        B es[j.1] (∑ i, c i • es[i.1]) = c j := fun c j => by
      rw [herm_sum hHerm]; simp only [hHerm.2.1, horth j, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hrecon v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoeff, RingEquiv.apply_symm_apply]

private lemma c2Herm_sum_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hHerm : IsHermitianForm σ B)
    {ι : Type*} (s : Finset ι) (f : ι → V) (w : V) :
    B (∑ i ∈ s, f i) w = ∑ i ∈ s, B (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul K (0 : V), herm_smul_left hHerm, map_zero, zero_mul]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, herm_add_left hHerm, ih]

private lemma c2SuFrobPerm_B {p dQ a₀ : ℕ} [Fact p.Prime]
    (σ : GaloisField p dQ ≃+* GaloisField p dQ)
    (B : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hHerm : IsHermitianForm σ B) (es : List (Fin a₀ → GaloisField p dQ))
    (horth : ∀ i j : Fin es.length, B es[i.1] es[j.1] = if i = j then 1 else 0)
    (hrecon : ∀ v, v = ∑ i : Fin es.length, B es[i.1] v • es[i.1])
    (hσ_comm : ∀ r x, σ ((sigmaP ^ r) x) = (sigmaP ^ r) (σ x)) (r : ℕ) (u v : Fin a₀ → GaloisField p dQ) :
    B (c2SuFrobPerm σ B hHerm es horth hrecon r u) (c2SuFrobPerm σ B hHerm es horth hrecon r v) =
      (sigmaP ^ r) (B u v) := by
  change B (∑ i : Fin es.length, (sigmaP ^ r) (B es[i.1] u) • es[i.1])
      (∑ i : Fin es.length, (sigmaP ^ r) (B es[i.1] v) • es[i.1]) = _
  rw [c2Herm_sum_left hHerm]
  have h1 : ∀ i : Fin es.length,
      B ((sigmaP ^ r) (B es[i.1] u) • es[i.1]) (∑ j : Fin es.length, (sigmaP ^ r) (B es[j.1] v) • es[j.1]) =
        σ ((sigmaP ^ r) (B es[i.1] u)) * (sigmaP ^ r) (B es[i.1] v) := fun i => by
    rw [herm_smul_left hHerm, herm_sum hHerm]
    simp only [hHerm.2.1, horth i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [h1]
  conv_rhs => rw [hrecon u, hrecon v, c2Herm_sum_left hHerm]
  have h2 : ∀ i : Fin es.length,
      B (B es[i.1] u • es[i.1]) (∑ j : Fin es.length, B es[j.1] v • es[j.1]) = σ (B es[i.1] u) * B es[i.1] v := fun i => by
    rw [herm_smul_left hHerm, herm_sum hHerm]
    simp only [hHerm.2.1, horth i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [h2, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => by rw [hσ_comm]

private lemma c2SuFrobPerm_add {p dQ a₀ : ℕ} [Fact p.Prime]
    (σ : GaloisField p dQ ≃+* GaloisField p dQ)
    (B : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hHerm : IsHermitianForm σ B) (es : List (Fin a₀ → GaloisField p dQ))
    (horth : ∀ i j : Fin es.length, B es[i.1] es[j.1] = if i = j then 1 else 0)
    (hrecon : ∀ v, v = ∑ i : Fin es.length, B es[i.1] v • es[i.1]) (r : ℕ) (u v : Fin a₀ → GaloisField p dQ) :
    c2SuFrobPerm σ B hHerm es horth hrecon r (u + v) =
      c2SuFrobPerm σ B hHerm es horth hrecon r u + c2SuFrobPerm σ B hHerm es horth hrecon r v := by
  change (∑ i : Fin es.length, (sigmaP ^ r) (B es[i.1] (u + v)) • es[i.1]) =
    (∑ i : Fin es.length, (sigmaP ^ r) (B es[i.1] u) • es[i.1]) +
    (∑ i : Fin es.length, (sigmaP ^ r) (B es[i.1] v) • es[i.1])
  simp only [hHerm.1, map_add, add_smul, Finset.sum_add_distrib]

private lemma c2SuFrobPerm_smul {p dQ a₀ : ℕ} [Fact p.Prime]
    (σ : GaloisField p dQ ≃+* GaloisField p dQ)
    (B : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hHerm : IsHermitianForm σ B) (es : List (Fin a₀ → GaloisField p dQ))
    (horth : ∀ i j : Fin es.length, B es[i.1] es[j.1] = if i = j then 1 else 0)
    (hrecon : ∀ v, v = ∑ i : Fin es.length, B es[i.1] v • es[i.1])
    (r : ℕ) (c : GaloisField p dQ) (u : Fin a₀ → GaloisField p dQ) :
    c2SuFrobPerm σ B hHerm es horth hrecon r (c • u) =
      (sigmaP ^ r) c • c2SuFrobPerm σ B hHerm es horth hrecon r u := by
  change (∑ i : Fin es.length, (sigmaP ^ r) (B es[i.1] (c • u)) • es[i.1]) =
    (sigmaP ^ r) c • ∑ i : Fin es.length, (sigmaP ^ r) (B es[i.1] u) • es[i.1]
  simp only [hHerm.2.1, map_mul, mul_smul, Finset.smul_sum]

private lemma list_headD_eq_getElem0 {α : Type*} (l : List α) (d : α) (h : 0 < l.length) :
    l.headD d = l[0]'h := by
  cases l with | nil => simp at h | cons _ _ => rfl

private lemma list_cons_tail_getElem {α : Type*} (x : α) (l : List α) {i : ℕ}
    (hi0 : i ≠ 0) (hi : i < l.length) (hi' : i < (x :: l.tail).length) :
    (x :: l.tail)[i]'hi' = l[i]'hi := by
  cases l with
  | nil => simp at hi
  | cons a t => obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0; rfl

private lemma orthoCoords_getElem {q a₀ : ℕ} (ops : FFOps q)
    (B : (Fin a₀ → Fin q) → (Fin a₀ → Fin q) → Fin q) (denoms : List (Fin q))
    (es : List (Fin a₀ → Fin q)) (v : Fin a₀ → Fin q) (i : ℕ)
    (hi : i < (orthoCoords ops B denoms es v).length)
    (he : i < es.length) (hd : i < denoms.length) :
    (orthoCoords ops B denoms es v)[i]'hi = ffDiv ops (B (es[i]'he) v) (denoms[i]'hd) := by
  unfold orthoCoords at hi ⊢; simp only [List.getElem_map, List.getElem_zip]

private lemma c2Su_frob_sum_eq {p dQ a₀ : ℕ} [Fact p.Prime] {q : ℕ} (ops : FFOps q)
    (ρ : Fin q ≃ GaloisField p dQ) (h1 : ρ ops.one = 1)
    (σ : GaloisField p dQ ≃+* GaloisField p dQ)
    (B : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hHm : IsHermitianForm σ B) (es : List (Fin a₀ → Fin q))
    (esV : List (Fin a₀ → GaloisField p dQ)) (hesV : esV = es.map (vecOf ρ))
    (horth : ∀ i j : Fin esV.length, B esV[i.1] esV[j.1] = if i = j then 1 else 0)
    (hrecon : ∀ v, v = ∑ i : Fin esV.length, B esV[i.1] v • esV[i.1])
    (denoms : List (Fin q)) (hd_len : denoms.length = es.length)
    (hd1 : ∀ i : Fin denoms.length, ρ denoms[i.1] = 1)
    (r : ℕ) (u : Fin a₀ → Fin q) (i : Fin a₀) :
    (∑ j : Fin es.length, ((if j.1 + 1 = es.length then ρ ops.one else 1) *
        (B (vecOf ρ es[j.1]) (vecOf ρ u) / ρ (denoms[j.1]'(by omega))) ^ p ^ r) • vecOf ρ es[j.1]) i =
      c2SuFrobPerm σ B hHm esV horth hrecon r (vecOf ρ u) i := by
  dsimp only [c2SuFrobPerm, Equiv.coe_fn_mk]
  exact congrFun (Fintype.sum_equiv (finCongr (by subst hesV; simp : es.length = esV.length))
    (fun j => ((if j.1 + 1 = es.length then ρ ops.one else 1) *
      (B (vecOf ρ es[j.1]) (vecOf ρ u) / ρ (denoms[j.1]'(by omega))) ^ p ^ r) • vecOf ρ es[j.1])
    (fun j => (sigmaP ^ r) (B esV[j.1] (vecOf ρ u)) • esV[j.1])
    fun j => by
      have h1j : (if j.1 + 1 = es.length then ρ ops.one else 1) = 1 := by split_ifs <;> simp [h1]
      have hdj : ρ (denoms[j.1]'(by omega)) = 1 := hd1 ⟨j.1, by omega⟩
      have hej : esV[(finCongr (by subst hesV; simp : es.length = esV.length) j).1] = vecOf ρ es[j.1] := by
        subst hesV; simp
      rw [h1j, one_mul, hdj, div_one, sigmaP_pow_apply, hej]) i

set_option maxHeartbeats 800000 in
lemma c2CosetsA0?_su {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hxt : M.polar.xType = .su) (ζ : Fin (M.p ^ M.dQ))
    (hζ0 : C.ρ ζ ≠ 0) (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x) :
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
    (∃ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?)) ∧
    (∀ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?) →
      0 < cosetsA0.length ∧ cosetsA0.length ≤ f.natDegree ∧
      (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 ∧
      (∀ c ∈ cosetsA0, c ∈ C.A₀) ∧
      (∀ g ∈ C.A₀, ∃ c ∈ cosetsA0, ∃ s ∈ C.S₀, g = c * s) ∧
      ∀ (i j : Fin cosetsA0.length) s, s ∈ C.S₀ →
        cosetsA0[i.1]'i.2 = cosetsA0[j.1]'j.2 * s → i = j) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
  let q := M.p ^ M.dQ; let q_u := M.p ^ (M.dQ / 2)
  let frobSU : Fin q → Fin q := fun x => C.ops.pow x q_u
  have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
  have hpol := C.hXpol; rw [hxt] at hpol; dsimp only at hpol
  rcases hpol with ⟨Hmat, hH_some, fu, σu, hdu, hs2, hne, hpow, hHm, hSU, _⟩
  let B : V → V → K_Q := fun u v => ∑ i, ∑ j, σu (u i) * C.eF (Hmat i j) * v j
  have hfu1 : 1 ≤ fu := by have := C.hdQ1; omega
  have hq0_eq : q_u = M.p ^ fu := by simp [q_u, hdu]
  have hfrob : ∀ x, σu (C.ρ x) = C.ρ (frobSU x) := fun x => by
    change σu (C.ρ x) = C.ρ (C.ops.pow x q_u)
    rw [ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, hq0_eq, hpow]
  have hunit := unitary_norm_and_ker hfu1 hdu rfl hq0_eq C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.1
    C.hT.2.2.2.2.1 hfrob hs2 hne
  obtain ⟨u0, hu0_some, hu0_norm, hu0_gen⟩ := hunit.2
  have hu0_ne : C.ρ u0 ≠ 0 := fun h => (one_ne_zero : (1 : K_Q) ≠ 0) (by simpa [h] using hu0_norm.symm)
  obtain ⟨⟨es, hes_some⟩, hes_spec⟩ := c2SuOrthoBasis?_spec C hdu hs2 hne hpow B (fun _ _ => rfl) hHm hζ0 hζ
  obtain ⟨he_len, horth⟩ := hes_spec es hes_some
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let hMatQ : Fin M.a₀ → Fin M.a₀ → Fin q := fun i j => eZ (Hmat i j)
  let Bff := ffHermBilin C.ops frobSU hMatQ
  let denoms := List.replicate M.a₀ C.ops.one
  have hd_len : denoms.length = M.a₀ := by simp [denoms]
  have hdne : ∀ i : Fin M.a₀, C.ρ (denoms[i.1]'(by omega)) ≠ 0 := fun i => by simp [denoms, C.hT.2.1]
  have hB_ff : ∀ u v, C.ρ (Bff u v) = B (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
    have hm := ffHermBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 hfrob hMatQ u v
    rw [hm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hce : C.ρ (eZ (Hmat i j)) = C.eF (Hmat i j) := by simp [C2Ctx.ρ, eZ]
    simp [vecOf, hMatQ, hce]
  have hHmB : IsHermitianForm σu B := hHm
  have hB_nd : ∀ w : V, (∀ u, B u w = 0) → w = 0 := fun w hw => by
    have htop := (ortho_coords_lin_basis B hHmB.1 (fun u c v => hHmB.2.1 c u v)
      (List.replicate M.a₀ (1 : K_Q)) (es.map (vecOf C.ρ)) (by simp [he_len]) (by simp)
      (fun (i j : Fin (es.map (vecOf C.ρ)).length) => by
        simpa [Fin.ext_iff] using horth ⟨i.1, by simpa [List.length_map] using i.2⟩
          ⟨j.1, by simpa [List.length_map] using j.2⟩)
      (fun _ => by simp)).2
    have hmem : w ∈ Submodule.span K_Q (Set.range fun i : Fin (es.map (vecOf C.ρ)).length => (es.map (vecOf C.ρ))[i.1]) := by
      rw [htop]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem; rw [← hc]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hwi := hw ((es.map (vecOf C.ρ))[i.1])
    rw [← hc, herm_sum hHmB] at hwi
    have horth' : ∀ a b : Fin (es.map (vecOf C.ρ)).length,
        B (es.map (vecOf C.ρ))[a.1] (es.map (vecOf C.ρ))[b.1] = if a = b then 1 else 0 := fun a b => by
      simpa [Fin.ext_iff] using horth ⟨a.1, by simpa [List.length_map] using a.2⟩
        ⟨b.1, by simpa [List.length_map] using b.2⟩
    simp only [hHmB.2.1, horth' i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hwi
    simp [hwi]
  have hrecon_vec : ∀ v : Fin M.a₀ → Fin q,
      vecOf C.ρ v = ∑ i : Fin es.length, B (vecOf C.ρ es[i.1]) (vecOf C.ρ v) • vecOf C.ρ es[i.1] :=
    fun v => by
      have h := orthoCoords_sum_eq C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.1 C.hT.2.2.2.2.1 Bff B
        hHmB.1 (fun u c v => hHmB.2.1 c u v) (herm_add_left hHmB)
        (fun c u w h => by rw [herm_smul_left hHmB, h, mul_zero]) hB_ff hB_nd denoms es he_len hd_len
        (fun i j => by
          have := horth ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
          simpa [denoms, C.hT.2.1, Fin.ext_iff] using this) hdne v
      simpa [denoms, C.hT.2.1] using h
  have hrecon : ∀ v : V, v = ∑ i : Fin es.length, B (vecOf C.ρ es[i.1]) v • vecOf C.ρ es[i.1] :=
    fun v => by
      have hv : vecOf C.ρ (fun i => C.ρ.symm (v i)) = v := funext fun i => Equiv.apply_symm_apply _ _
      simpa [hv] using hrecon_vec (fun i => C.ρ.symm (v i))
  let suFixed := (List.finRange q).filter fun c => c != C.ops.zero && frobSU c == c
  have hsuF_nd : suFixed.Nodup := (List.nodup_finRange q).filter _
  have hsuF_spec : ∀ c ∈ suFixed, C.ρ c ≠ 0 ∧ σu (C.ρ c) = C.ρ c := fun c hc => by
    rw [List.mem_filter] at hc; obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.1 hc.2
    exact ⟨fun h => bne_iff_ne.1 hc1 (C.ρ.injective (h.trans C.hT.1.symm)),
      (hfrob c).trans (congrArg C.ρ (beq_iff_eq.1 hc2))⟩
  have h1_suF : C.ops.one ∈ suFixed := List.mem_filter.2 ⟨List.mem_finRange _,
    Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 fun h => (one_ne_zero : (1 : K_Q) ≠ 0) (by
        have h' := congrArg C.ρ h; simpa [C.hT.1, C.hT.2.1] using h'),
      beq_iff_eq.2 (C.ρ.injective (by rw [← hfrob, C.hT.2.1, map_one]))⟩⟩
  let getLam : Fin q → Option (Fin q) := fun c =>
    if c == C.ops.one then some C.ops.one else ffNormRep? q C.ops frobSU c
  have hlam_prop : ∀ c ∈ suFixed, ∃ lam, getLam c = some lam ∧ C.ρ lam * σu (C.ρ lam) = C.ρ c := by
    intro c hc; obtain ⟨hc0, hcσ⟩ := hsuF_spec c hc
    by_cases h1 : c = C.ops.one
    · refine ⟨C.ops.one, by simp [getLam, h1], by simp [h1, C.hT.2.1]⟩
    · obtain ⟨α, hα_some, hα_eq⟩ := hunit.1 c hc0 hcσ
      refine ⟨α, ?_, hα_eq⟩
      dsimp only [getLam]; simp only [h1, beq_iff_eq, ↓reduceIte]; exact hα_some
  have hlams_spec := list_mapM_prop getLam (fun c lam => C.ρ lam * σu (C.ρ lam) = C.ρ c) suFixed hlam_prop
  obtain ⟨lams, hlams_some⟩ := hlams_spec.1
  have hlams_m := hlams_spec.2 lams hlams_some
  have hlams_nd : lams.Nodup := by
    refine list_mapM_nodup getLam suFixed lams hsuF_nd hlams_some fun c₁ hc1 c₂ hc2 lam h1 h2 => ?_
    obtain ⟨a₁, ha1, hn1⟩ := hlam_prop c₁ hc1
    obtain ⟨a₂, ha2, hn2⟩ := hlam_prop c₂ hc2
    have he1 : lam = a₁ := Option.some.inj (h1.symm.trans ha1)
    have he2 : lam = a₂ := Option.some.inj (h2.symm.trans ha2)
    rw [← he1] at hn1; rw [← he2] at hn2
    exact C.ρ.injective (hn1.symm.trans hn2)
  have hsuF_len : suFixed.length ≤ q_u := by
    let P : Polynomial K_Q := Polynomial.X ^ q_u - Polynomial.X
    have hq_u2 : 2 ≤ q_u := by
      have : 1 ≤ M.dQ / 2 := by rw [hdu, Nat.mul_div_cancel_left _ (by norm_num)]; exact hfu1
      exact Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : M.p.Prime).one_lt (by omega))
    have hPne : P ≠ 0 := fun h => by
      have hc := congrArg (fun g : Polynomial K_Q => g.coeff 1) h
      simp [P, Polynomial.coeff_X_pow, show (1 : ℕ) ≠ q_u by omega] at hc
    have himg : (suFixed.map C.ρ).toFinset ⊆ P.roots.toFinset := fun x hx => by
      rcases List.mem_map.1 (List.mem_toFinset.1 hx) with ⟨c, hc, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      have hsc := (hsuF_spec c hc).2
      rw [hpow, ← hq0_eq] at hsc; simp [P, hsc]
    have hnd_map : (suFixed.map C.ρ).Nodup := hsuF_nd.map C.ρ.injective
    calc suFixed.length = (suFixed.map C.ρ).length := (List.length_map _).symm
      _ = (suFixed.map C.ρ).toFinset.card := (List.toFinset_card_of_nodup hnd_map).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
      _ ≤ q_u := Polynomial.natDegree_sub_le _ _ |>.trans (by simp; omega)
  let esV : List V := es.map (vecOf C.ρ)
  have heV_len : esV.length = M.a₀ := by simp [esV, he_len]
  have heV_orth : ∀ i j : Fin esV.length, B esV[i.1] esV[j.1] = if i = j then 1 else 0 := fun i j => by
    have hi : i.1 < es.length := by simpa [esV] using i.2
    have hj : j.1 < es.length := by simpa [esV] using j.2
    simpa [esV, Fin.ext_iff] using horth ⟨i.1, hi⟩ ⟨j.1, hj⟩
  have hrecon_V : ∀ v : V, v = ∑ i : Fin esV.length, B esV[i.1] v • esV[i.1] := fun v => by
    conv_lhs => rw [hrecon v]
    exact Fintype.sum_equiv (finCongr (by simp [esV] : es.length = esV.length))
      (fun i => B (vecOf C.ρ es[i.1]) v • vecOf C.ρ es[i.1]) (fun i => B esV[i.1] v • esV[i.1])
      fun i => by simp [esV]
  let e₀ : V := esV[0]'(by omega)
  have he0 : B e₀ e₀ = 1 := by simpa using heV_orth ⟨0, by omega⟩ ⟨0, by omega⟩
  let ts : List (Fin q × ℕ) := lams.flatMap fun lam => (List.range (q_u + 1)).map fun j => (lam, j)
  have hts_nd : ts.Nodup := List.nodup_flatMap.2 ⟨fun lam _ =>
    List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2,
    hlams_nd.imp fun {l₁ l₂} hne p hp1 hp2 => by
      rcases List.mem_map.1 hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.1 hp2 with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm⟩
  have hlams_ne : ∀ lam ∈ lams, C.ρ lam ≠ 0 := fun lam hlam => by
    rcases hlams_m.1 lam hlam with ⟨c, hc, _, hnorm⟩
    intro h0; rw [h0, zero_mul] at hnorm; exact (hsuF_spec c hc).1 hnorm.symm
  have hu0_pow_norm : ∀ j : ℕ, (C.ρ u0 ^ j) * σu (C.ρ u0 ^ j) = 1 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, map_mul]
      calc (C.ρ u0 ^ j * C.ρ u0) * (σu (C.ρ u0 ^ j) * σu (C.ρ u0))
          = (C.ρ u0 ^ j * σu (C.ρ u0 ^ j)) * (C.ρ u0 * σu (C.ρ u0)) := by ring
        _ = 1 := by rw [ih, hu0_norm, mul_one]
  let diagU0 (j : ℕ) (v : Fin M.a₀ → Fin q) :=
    let cs := orthoCoords C.ops Bff denoms es v
    orthoRecon C.ops es (C.ops.mul (C.ops.pow u0 j) (cs.headD C.ops.zero) :: cs.tail)
  let taFn (lj : Fin q × ℕ) (v : Fin M.a₀ → Fin q) := vScale C.ops lj.1 (diagU0 lj.2 v)
  let fA_ta (lj : Fin q × ℕ) : Perm V :=
    if h0 : C.ρ lj.1 = 0 then 1 else
      let αu : K_Qˣ := Units.mk0 (C.ρ u0 ^ lj.2) (pow_ne_zero _ hu0_ne)
      let scL : V ≃ₗ[K_Q] V := LinearEquiv.smulOfNeZero K_Q V (C.ρ lj.1) h0
      ((c2SuDiagL σu B hHm e₀ he0 αu (hu0_pow_norm lj.2)).trans scL).toEquiv
  have hTa_add : ∀ lj u v, fA_ta lj (u + v) = fA_ta lj u + fA_ta lj v := fun lj u v => by
    dsimp only [fA_ta]; split_ifs <;> simp [map_add]
  have hTa_smul : ∀ lj (c : K_Q) u, fA_ta lj (c • u) = c • fA_ta lj u := fun lj c u => by
    dsimp only [fA_ta]; split_ifs <;> simp [map_smul]
  have hTa_gam : ∀ lj ∈ ts, C.inGammaX (fA_ta lj) := fun ⟨lam, j⟩ hlj => by
    have hlam : lam ∈ lams := by
      rcases List.mem_flatMap.1 hlj with ⟨lam', hlam', hj'⟩
      rcases List.mem_map.1 hj' with ⟨_, _, h⟩; cases h; exact hlam'
    have hlam0 : C.ρ lam ≠ 0 := hlams_ne lam hlam
    simp only [C2Ctx.inGammaX, hxt]
    refine ⟨Hmat, hH_some, fu, σu, hdu, hs2, hne, hpow, hHm, ?_⟩
    dsimp only [fA_ta]; rw [dite_eq_right (fun h => absurd h hlam0)]
    let αu : K_Qˣ := Units.mk0 (C.ρ u0 ^ j) (pow_ne_zero _ hu0_ne)
    let scL : V ≃ₗ[K_Q] V := LinearEquiv.smulOfNeZero K_Q V (C.ρ lam) hlam0
    let L := (c2SuDiagL σu B hHmB e₀ he0 αu (hu0_pow_norm j)).trans scL
    refine ⟨GLV_le_GammaL _ _ ⟨L, rfl⟩, RingEquiv.refl K_Q, C.ρ lam * σu (C.ρ lam),
      mul_ne_zero hlam0 (fun h => hlam0 (σu.injective (h.trans (map_zero σu).symm))),
      fun a x => L.map_smul a x, fun x y => ?_⟩
    change B (C.ρ lam • c2SuDiagL σu B hHmB e₀ he0 αu (hu0_pow_norm j) x)
        (C.ρ lam • c2SuDiagL σu B hHmB e₀ he0 αu (hu0_pow_norm j) y) = _
    rw [herm_smul_left hHmB, hHmB.2.1, c2SuDiagL_B σu B hHmB e₀ he0 αu (hu0_pow_norm j)]
    rw [RingEquiv.refl_apply, ← mul_assoc, mul_comm (σu (C.ρ lam)) (C.ρ lam)]
  have hTa_eq : ∀ lj ∈ ts, ∀ u i, C.ρ (taFn lj u i) = fA_ta lj (vecOf C.ρ u) i := fun ⟨lam, j⟩ hlj u i => by
    have hlam : lam ∈ lams := by
      rcases List.mem_flatMap.1 hlj with ⟨lam', hlam', hj'⟩
      rcases List.mem_map.1 hj' with ⟨_, _, h⟩; cases h; exact hlam'
    have hlam0 : C.ρ lam ≠ 0 := hlams_ne lam hlam
    let cs := orthoCoords C.ops Bff denoms es u
    have hcs_len : cs.length = es.length := by simp [cs, orthoCoords, he_len, hd_len]
    have hdiag_len : (C.ops.mul (C.ops.pow u0 j) (cs.headD C.ops.zero) :: cs.tail).length = es.length := by
      cases hc : cs with
      | nil => simp [hc, he_len] at hcs_len; omega
      | cons hd tl => simp only [hc, List.length_cons, List.tail_cons] at hcs_len ⊢; exact hcs_len
    have hdiag_V : vecOf C.ρ (diagU0 j u) =
        c2SuDiagL σu B hHm e₀ he0 (Units.mk0 (C.ρ u0 ^ j) (pow_ne_zero _ hu0_ne))
          (hu0_pow_norm j) (vecOf C.ρ u) := funext fun k => by
      dsimp only [diagU0]; rw [congrFun (orthoRecon_eq C.ρ C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 es _ hdiag_len) k]
      have hes_pos : 0 < es.length := by rw [he_len]; exact ha0
      have hcs0 : C.ρ (cs.headD C.ops.zero) = B e₀ (vecOf C.ρ u) := by
        have h0_eq := list_headD_eq_getElem0 cs C.ops.zero (by rw [hcs_len]; exact hes_pos)
        have h0 := orthoCoords_getElem C.ops Bff denoms es u 0 (by rw [← hcs_len] at hes_pos; exact hes_pos)
          hes_pos (by rw [hd_len]; exact ha0)
        change cs[0]'(by rw [hcs_len]; exact hes_pos) = _ at h0
        rw [h0_eq, h0]
        change C.ρ (ffDiv C.ops (Bff (es[0]'hes_pos) u) (denoms[(⟨0, ha0⟩ : Fin M.a₀).1]'(by rw [hd_len]; exact ha0))) = _
        rw [ffDiv_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1 (hdne ⟨0, ha0⟩), hB_ff]
        simp [denoms, C.hT.2.1, e₀, esV]
      have hc_tail : ∀ idx : Fin es.length, idx.1 ≠ 0 →
          C.ρ ((C.ops.mul (C.ops.pow u0 j) (cs.headD C.ops.zero) :: cs.tail)[idx.1]'(by rw [hdiag_len]; exact idx.2)) =
            B (vecOf C.ρ es[idx.1]) (vecOf C.ρ u) := fun idx hidx => by
        rw [list_cons_tail_getElem _ cs hidx (by rw [hcs_len]; exact idx.2) (by rw [hdiag_len]; exact idx.2)]
        have hidx_cs := orthoCoords_getElem C.ops Bff denoms es u idx.1
          (by rw [hcs_len]; exact idx.2) idx.2 (by rw [hd_len]; omega)
        change cs[idx.1]'(by rw [hcs_len]; exact idx.2) =
          ffDiv C.ops (Bff es[idx.1] u) (denoms[(⟨idx.1, by omega⟩ : Fin M.a₀).1]'(by rw [hd_len]; omega)) at hidx_cs
        rw [hidx_cs, ffDiv_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1 (hdne ⟨idx.1, by omega⟩), hB_ff]
        simp [denoms, C.hT.2.1]
      have hsum_d : (∑ idx : Fin es.length,
          C.ρ ((C.ops.mul (C.ops.pow u0 j) (cs.headD C.ops.zero) :: cs.tail)[idx.1]'(by omega)) •
            vecOf C.ρ es[idx.1]) =
          vecOf C.ρ u + ((C.ρ u0 ^ j - 1) * B e₀ (vecOf C.ρ u)) • e₀ := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun idx : Fin es.length =>
            C.ρ ((C.ops.mul (C.ops.pow u0 j) (cs.headD C.ops.zero) :: cs.tail)[idx.1]'(by omega)) •
              vecOf C.ρ es[idx.1]) (Finset.mem_univ ⟨0, hes_pos⟩)
        have hu_split := Finset.add_sum_erase Finset.univ
          (fun idx : Fin es.length => B (vecOf C.ρ es[idx.1]) (vecOf C.ρ u) • vecOf C.ρ es[idx.1])
          (Finset.mem_univ ⟨0, hes_pos⟩)
        have htail_eq : ∑ idx ∈ Finset.univ.erase (⟨0, hes_pos⟩ : Fin es.length),
            C.ρ ((C.ops.mul (C.ops.pow u0 j) (cs.headD C.ops.zero) :: cs.tail)[idx.1]'(by omega)) •
              vecOf C.ρ es[idx.1] =
            ∑ idx ∈ Finset.univ.erase (⟨0, hes_pos⟩ : Fin es.length),
              B (vecOf C.ρ es[idx.1]) (vecOf C.ρ u) • vecOf C.ρ es[idx.1] :=
          Finset.sum_congr rfl fun idx hidx => by
            rw [hc_tail idx (fun h => (Finset.mem_erase.1 hidx).1 (Fin.ext h))]
        rw [← hsplit, htail_eq]; conv_rhs => enter [1]; rw [hrecon (vecOf C.ρ u), ← hu_split]
        simp only [List.getElem_cons_zero, C.hT.2.2.2.2.1, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, hcs0]
        have he0_eq : vecOf C.ρ (es[0]'hes_pos) = e₀ := by simp [e₀, esV]
        rw [he0_eq]
        change (C.ρ u0 ^ j * B e₀ (vecOf C.ρ u)) • e₀ + _ = B e₀ (vecOf C.ρ u) • e₀ + _ + _
        module
      exact congrFun hsum_d k
    dsimp only [taFn, fA_ta]; rw [dite_eq_right (fun h => absurd h hlam0)]
    change (vecOf C.ρ (vScale C.ops lam (diagU0 j u))) i = _
    rw [vecOf_vScale C.ρ C.hT.2.2.2.2.1, Pi.smul_apply, smul_eq_mul, hdiag_V]; rfl
  let aFrob := c2SuFrobPerm σu B hHmB esV heV_orth hrecon_V
  let aFrobQ (r : ℕ) := basisFrobPow C.ops Bff denoms es C.ops.one (M.p ^ r)
  have hσ_comm : ∀ r x, σu ((sigmaP ^ r) x) = (sigmaP ^ r) (σu x) := fun r x => by
    rw [hpow, sigmaP_pow_apply, sigmaP_pow_apply, hpow, ← pow_mul, ← pow_mul, mul_comm]
  have hFrob_B : ∀ r u v, B (aFrob r u) (aFrob r v) = (sigmaP ^ r) (B u v) :=
    c2SuFrobPerm_B σu B hHmB esV heV_orth hrecon_V hσ_comm
  have hFrob_add : ∀ r u v, aFrob r (u + v) = aFrob r u + aFrob r v :=
    c2SuFrobPerm_add σu B hHmB esV heV_orth hrecon_V
  have hFrob_smul : ∀ r (c : K_Q) u, aFrob r (c • u) = (sigmaP ^ r) c • aFrob r u :=
    c2SuFrobPerm_smul σu B hHmB esV heV_orth hrecon_V
  have hFrob_gam : ∀ r < M.dQ, C.inGammaX (aFrob r) := fun r _ => by
    simp only [C2Ctx.inGammaX, hxt]
    refine ⟨Hmat, hH_some, fu, σu, hdu, hs2, hne, hpow, hHm, ⟨sigmaP ^ r, hFrob_add r, hFrob_smul r⟩,
      sigmaP ^ r, 1, one_ne_zero, hFrob_smul r, fun x y => by rw [one_mul]; exact hFrob_B r x y⟩
  have hFrob_eq : ∀ r < M.dQ, ∀ u i, C.ρ (aFrobQ r u i) = aFrob r (vecOf C.ρ u) i := fun r _ u i => by
    have hb := congrFun (basisFrobPow_vecOf C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.1 C.hT.2.2.2.2.1 Bff B hB_ff
      denoms es he_len hd_len hdne C.ops.one (M.p ^ r) u) i
    change vecOf C.ρ (aFrobQ r u) i = _; rw [hb]
    exact c2Su_frob_sum_eq C.ops C.ρ C.hT.2.1 σu B hHmB es esV rfl heV_orth hrecon_V
      denoms (by rw [hd_len, he_len]) (fun j => by simp [denoms, C.hT.2.1]) r u i
  have hcomb := c2Combine_spec C ts taFn fA_ta hTa_add hTa_smul hTa_gam hTa_eq
    aFrobQ aFrob hFrob_add hFrob_smul hFrob_gam hFrob_eq
  have hcos_eq : ∀ pglB, c2CosetsA0? C.eT M C.ops pglB ζ =
      (((List.range M.dQ).flatMap fun r =>
        (ts.map taFn).flatMap fun (ta : (Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) =>
          pglB.map fun lb => (r, ta, lb)).mapM
        fun (x : ℕ × ((Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) × (Fin M.b → Fin M.b → Fin q)) =>
          c2TensorPerm? C.eT M C.ops (fun v => aFrobQ x.1 (x.2.1 v)) x.2.2).map
        fun cs => (cs, C.ops.one, none) := fun pglB => by
    dsimp only [c2CosetsA0?]; rw [hxt]
    rw [hH_some, Option.bind_some, hu0_some, Option.bind_some, hes_some, Option.bind_some]
    change ((suFixed.mapM getLam).bind fun ls => _) = _
    rw [hlams_some, Option.bind_some]
    have haActs : ts.map taFn =
        lams.flatMap fun lam => (List.range (q_u + 1)).map fun j => fun v => vScale C.ops lam (diagU0 j v) := by
      simp only [ts, List.map_flatMap, List.map_map, Function.comp_def, taFn]; rfl
    dsimp only [aFrobQ]; rw [← haActs]
  obtain ⟨cs0, hcs0⟩ := hcomb.1
  refine ⟨⟨cs0, C.ops.one, none, by rw [hcos_eq, hcs0]; rfl⟩, fun cosetsA0 dOrth gSO? hc => ?_⟩
  rw [hcos_eq] at hc
  let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
  cases hcomb_v : (((List.range M.dQ).flatMap fun r =>
      (ts.map taFn).flatMap fun (ta : (Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) =>
        pglB.map fun lb => (r, ta, lb)).mapM
      fun (x : ℕ × ((Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) × (Fin M.b → Fin M.b → Fin q)) =>
        c2TensorPerm? C.eT M C.ops (fun v => aFrobQ x.1 (x.2.1 v)) x.2.2) with
  | none => rw [hcomb_v] at hc; cases hc
  | some cs =>
    rw [hcomb_v] at hc; cases hc
    obtain ⟨hlen, hA0, hcov_sp, huniq_sp⟩ := hcomb.2 cosetsA0 hcomb_v
    obtain ⟨lb1, hlb1, hlb1_eq⟩ := c2PglB_exists_one C
    have h1_lams : C.ops.one ∈ lams := by
      rcases hlams_m.2 C.ops.one h1_suF with ⟨lam, hlam, hget, _⟩
      have he1 : lam = C.ops.one := Option.some.inj (hget.symm.trans (by simp [getLam]))
      exact he1 ▸ hlam
    have h10_ts : (C.ops.one, 0) ∈ ts := List.mem_flatMap.2 ⟨C.ops.one, h1_lams,
      List.mem_map.2 ⟨0, List.mem_range.2 (Nat.zero_lt_succ _), rfl⟩⟩
    have h1_mem : (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 := by
      obtain ⟨c1, hc1_mem, Bmat0, fB0, hLB0, hfB0, htmul⟩ := hcov_sp 0 (C.ops.one, 0) lb1 C.hdQ1 h10_ts hlb1
      have h1_eq : c1 = 1 := c2Coset_eq_of_tensor C (hA0 c1 hc1_mem) C.A₀.one_mem fun x u w hx => by
        rw [htmul x u w hx]
        have hfA1 : (aFrob 0 * fA_ta (C.ops.one, 0)) u = u := by
          have h0 : aFrob 0 = 1 := Equiv.ext fun v => by
            dsimp only [aFrob, c2SuFrobPerm, Equiv.coe_fn_mk]; simp; exact (hrecon_V v).symm
          rw [h0, one_mul]; dsimp only [fA_ta]
          rw [dite_eq_right (fun h => absurd h (hlams_ne _ h1_lams))]
          ext i; simp [c2SuDiagL, C.hT.2.1]
        have hfB1 : fB0 w = w := funext fun m' => by
          rw [hfB0]
          have hBm : ∀ m, Bmat0 m' m = if m' = m then 1 else 0 := fun m =>
            (RingHom.injective (@algebraMap (GaloisField M.p M.f₀) K_Q _ _ C.alg)) (by
              rw [← hLB0 m' m, hlb1_eq m' m])
          simp [hBm]
        rw [hfA1, hfB1, Perm.one_apply, ← hx, ← C.hφ]
      exact h1_eq ▸ hc1_mem
    have hpos : 0 < cosetsA0.length := List.length_pos_of_mem h1_mem
    have hts_len : ts.length ≤ 4 * q := by
      have hl_len : lams.length = suFixed.length := list_mapM_length getLam suFixed lams hlams_some
      have ht_eq : ts.length = lams.length * (q_u + 1) := by
        simp [ts, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate]
      have hdu2 : M.dQ / 2 = fu := by rw [hdu, Nat.mul_div_right _ (by decide)]
      have hq_eq : q = q_u * q_u := by dsimp only [q, q_u]; rw [hdu2, hdu, two_mul, pow_add]
      have hqu1 : 1 ≤ q_u := Nat.one_le_pow _ _ (by have := M.hp; omega)
      calc ts.length = suFixed.length * (q_u + 1) := by rw [ht_eq, hl_len]
        _ ≤ q_u * (q_u + 1) := Nat.mul_le_mul_right _ hsuF_len
        _ = q_u * q_u + q_u := by ring
        _ ≤ 4 * (q_u * q_u) := by nlinarith
        _ = 4 * q := by rw [hq_eq]
    have hlen_le : cosetsA0.length ≤ f.natDegree := by
      rw [hlen]; exact c2Cosets_len_bound C hts_len
    refine ⟨hpos, hlen_le, h1_mem, hA0, ?_, ?_⟩
    · intro g hg
      obtain ⟨r, _, lb, hlb, BmatB, fB, fA', hr, hfA'_add, hfA'_smul, hfA'_gam, hLB, hfB, htmul_g⟩ :=
        c2Coset_split_of_A0 C hg
      simp only [C2Ctx.inGammaX, hxt] at hfA'_gam
      rcases hfA'_gam with ⟨Hm', hH', fu', σu', hdu', hs2', hne', hpow', hHm', _, τg, cg, hcg0, hτ_smul, hBg⟩
      obtain rfl : Hm' = Hmat := Option.some.inj (hH'.symm.trans hH_some)
      have hfu_eq : fu' = fu := by omega
      subst hfu_eq
      have hσu_eq : σu' = σu := RingEquiv.ext fun x => (hpow' x).trans (hpow x).symm
      rw [hσu_eq] at hBg
      have hτ_eq : τg = sigmaP ^ r := by
        have hfe : fA' e₀ ≠ 0 := fun h => by
          have he00 : e₀ = 0 := fA'.injective (h.trans (c2_map_zero_of_add hfA'_add).symm)
          have hz : B 0 0 = 0 := by have h0 := hHmB.2.1 0 0 0; simpa using h0
          rw [he00, hz] at he0; exact (one_ne_zero : (1 : K_Q) ≠ 0) he0.symm
        refine RingEquiv.ext fun c => ?_
        have h1 := hfA'_smul c e₀; rw [hτ_smul c e₀] at h1
        exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, sub_eq_zero, h1] :
          (τg c - (sigmaP ^ r) c) • fA' e₀ = 0)).resolve_right hfe)
      subst hτ_eq
      let f_lin : Perm V := (aFrob r)⁻¹ * fA'
      have hf_add : ∀ u v, f_lin (u + v) = f_lin u + f_lin v := fun u v => by
        apply (aFrob r).injective; simp [f_lin, Perm.mul_apply, hfA'_add, hFrob_add]
      have hf_smul : ∀ (a : K_Q) u, f_lin (a • u) = a • f_lin u := fun a u => by
        apply (aFrob r).injective; simp [f_lin, Perm.mul_apply, hfA'_smul, hFrob_smul]
      let L : V ≃ₗ[K_Q] V := { toEquiv := f_lin, map_add' := hf_add, map_smul' := hf_smul }
      let cg' : K_Q := (sigmaP ^ r).symm cg
      have hcg'0 : cg' ≠ 0 := by simpa [cg'] using hcg0
      have hBL : ∀ u v, B (L u) (L v) = cg' * B u v := fun u v => by
        have h1 : (sigmaP ^ r) (B (L u) (L v)) = cg * (sigmaP ^ r) (B u v) := by
          rw [← hFrob_B r]; change B (aFrob r ((aFrob r)⁻¹ (fA' u))) (aFrob r ((aFrob r)⁻¹ (fA' v))) = _
          simp only [perm_apply_inv_self]; exact hBg u v
        have h2 := congrArg (sigmaP ^ r).symm h1
        rw [RingEquiv.symm_apply_apply, map_mul, RingEquiv.symm_apply_apply] at h2; exact h2
      have hcg'_fix : σu cg' = cg' := by
        have h1 := hBL e₀ e₀; rw [he0, mul_one] at h1; rw [← h1]; exact (hHmB.2.2.1 (L e₀) (L e₀)).symm
      let c_su := C.ρ.symm cg'
      have hc_mem : c_su ∈ suFixed := List.mem_filter.2 ⟨List.mem_finRange _,
        Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 fun h => hcg'0 (by
          have h' := congrArg C.ρ h; rw [Equiv.apply_symm_apply, C.hT.1] at h'; exact h'),
          beq_iff_eq.2 (C.ρ.injective (by rw [← hfrob, Equiv.apply_symm_apply, hcg'_fix]))⟩⟩
      obtain ⟨lam, hlam_mem, _, hlam_norm⟩ := hlams_m.2 c_su hc_mem
      have hlam0 : C.ρ lam ≠ 0 := hlams_ne lam hlam_mem
      have hlam_n' : C.ρ lam * σu (C.ρ lam) = cg' := hlam_norm.trans (Equiv.apply_symm_apply _ _)
      let scL : V ≃ₗ[K_Q] V := LinearEquiv.smulOfNeZero K_Q V (C.ρ lam) hlam0
      let M_u : V ≃ₗ[K_Q] V := L.trans scL.symm
      have hM_B : ∀ u v, B (M_u u) (M_u v) = B u v := fun u v => by
        have h1 : B (L u) (L v) = B ((C.ρ lam) • M_u u) ((C.ρ lam) • M_u v) := by
          change B (L u) (L v) = B (scL (scL.symm (L u))) (scL (scL.symm (L v)))
          rw [scL.apply_symm_apply, scL.apply_symm_apply]
        rw [hBL, herm_smul_left hHmB, hHmB.2.1] at h1
        have h1' : cg' * B u v = cg' * B (M_u u) (M_u v) := by
          calc cg' * B u v = σu (C.ρ lam) * (C.ρ lam * B (M_u u) (M_u v)) := h1
            _ = (C.ρ lam * σu (C.ρ lam)) * B (M_u u) (M_u v) := by ring
            _ = cg' * B (M_u u) (M_u v) := by rw [hlam_n']
        exact (mul_left_cancel₀ hcg'0 h1').symm
      have hdet_norm := det_GUV_norm hHm esV heV_len heV_orth hM_B
      obtain ⟨j, hj_lt, hj_det⟩ := hu0_gen (LinearMap.det M_u.toLinearMap) hdet_norm
      have hj_ts : (lam, j) ∈ ts := List.mem_flatMap.2 ⟨lam, hlam_mem,
        List.mem_map.2 ⟨j, List.mem_range.2 hj_lt, rfl⟩⟩
      let αu : K_Qˣ := Units.mk0 (C.ρ u0 ^ j) (pow_ne_zero _ hu0_ne)
      let diagL := c2SuDiagL σu B hHm e₀ he0 αu (hu0_pow_norm j)
      have hfA_ta_eq : fA_ta (lam, j) = (diagL.trans scL).toEquiv := by
        dsimp only [fA_ta]; exact dite_eq_right (fun h => absurd h hlam0)
      let sAL : V ≃ₗ[K_Q] V := M_u.trans diagL.symm
      have hsAL_B : ∀ u v, B (sAL u) (sAL v) = B u v := fun u v => by
        rw [show sAL u = diagL.symm (M_u u) from rfl, show sAL v = diagL.symm (M_u v) from rfl]
        rw [← hM_B u v]; conv_rhs => rw [← diagL.apply_symm_apply (M_u u), ← diagL.apply_symm_apply (M_u v)]
        exact (c2SuDiagL_B σu B hHm e₀ he0 αu (hu0_pow_norm j) _ _).symm
      have hsAL_det : LinearMap.det sAL.toLinearMap = 1 := by
        rw [LinearEquiv.coe_trans, LinearMap.det_comp, LinearEquiv.det_coe_symm,
          c2SuDiagL_det ha0 σu B hHm esV heV_len heV_orth αu (hu0_pow_norm j),
          Units.val_mk0, ← hj_det]
        exact inv_mul_cancel₀ (by rw [hj_det, ← LinearEquiv.coe_det]; exact (LinearEquiv.det M_u).ne_zero)
      have hsA_X : sAL.toEquiv ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by
        rw [hSU]; exact ⟨⟨sAL, rfl, hsAL_B⟩, ⟨sAL, Units.ext (by rw [LinearEquiv.coe_det]; exact hsAL_det), rfl⟩⟩
      obtain ⟨c0, hc0_mem, Bmat0, fB0, hLB0, hfB0, htmul_c⟩ := hcov_sp r (lam, j) lb hr hj_ts hlb
      obtain ⟨s, hsS, hgc⟩ := c2Coset_cover_of_decomp C hg (hA0 c0 hc0_mem) hsA_X hLB hLB0 hfB hfB0 (by
        rw [hfA_ta_eq]; ext1 u
        change aFrob r (scL (diagL (diagL.symm (scL.symm (L u))))) = fA' u
        rw [diagL.apply_symm_apply, scL.apply_symm_apply]; exact perm_apply_inv_self (aFrob r) (fA' u)) htmul_g htmul_c
      exact ⟨c0, hc0_mem, s, hsS, hgc⟩
    · refine huniq_sp hts_nd fun r₁ hr1 ⟨lam₁, j₁⟩ hj1 r₂ hr2 ⟨lam₂, j₂⟩ hj2 sA hsA_X heq => ?_
      obtain ⟨sAL, hsAL⟩ := c2XToS0Hom_linear C ⟨sA, hsA_X⟩
      change sAL.toEquiv = sA at hsAL
      have hsA_smul : ∀ (a : K_Q) u, sA (a • u) = a • sA u := by rw [← hsAL]; exact sAL.map_smul
      have hr_eq : r₁ = r₂ := c2Frob_eq_of_semilin C hr1 hr2
        (fun a u => by simp [Perm.mul_apply, hTa_smul, hFrob_smul])
        (fun a u => by simp [Perm.mul_apply, hsA_smul, hTa_smul, hFrob_smul])
        (by
          have hs0 : sA 0 = 0 := by rw [← hsAL]; simp
          have ht0 : fA_ta (lam₂, j₂) 0 = 0 := c2_map_zero_of_add (hTa_add (lam₂, j₂))
          have hf0 : aFrob r₂ 0 = 0 := c2_map_zero_of_add (hFrob_add r₂)
          simp [Perm.mul_apply, hs0, ht0, hf0]) heq
      subst hr_eq
      have hta_eq : fA_ta (lam₁, j₁) = fA_ta (lam₂, j₂) * sA := mul_left_cancel (a := aFrob r₁) (by
        simpa [mul_assoc] using heq)
      have hlam1_mem : lam₁ ∈ lams := by
        rcases List.mem_flatMap.1 hj1 with ⟨l', hl', hj'⟩
        rcases List.mem_map.1 hj' with ⟨_, _, h⟩; cases h; exact hl'
      have hlam2_mem : lam₂ ∈ lams := by
        rcases List.mem_flatMap.1 hj2 with ⟨l', hl', hj'⟩
        rcases List.mem_map.1 hj' with ⟨_, _, h⟩; cases h; exact hl'
      have hj1_lt : j₁ < q_u + 1 := by
        rcases List.mem_flatMap.1 hj1 with ⟨l', _, hj'⟩
        rcases List.mem_map.1 hj' with ⟨j', hj'', h⟩; cases h; exact List.mem_range.1 hj''
      have hj2_lt : j₂ < q_u + 1 := by
        rcases List.mem_flatMap.1 hj2 with ⟨l', _, hj'⟩
        rcases List.mem_map.1 hj' with ⟨j', hj'', h⟩; cases h; exact List.mem_range.1 hj''
      have hlam1_0 : C.ρ lam₁ ≠ 0 := hlams_ne lam₁ hlam1_mem
      have hlam2_0 : C.ρ lam₂ ≠ 0 := hlams_ne lam₂ hlam2_mem
      have hsA_SU : (∀ u v, B (sA u) (sA v) = B u v) ∧ LinearMap.det sAL.toLinearMap = 1 := by
        have h := hsA_X; rw [hSU] at h
        refine ⟨fun u v => ?_, (mem_SLV_iff_det sAL).1 (by rw [hsAL]; exact h.2)⟩
        rcases h.1 with ⟨L, hLe, hLB⟩; rw [hLe]; exact hLB u v
      have hB_cmp : B (fA_ta (lam₁, j₁) e₀) (fA_ta (lam₁, j₁) e₀) =
          B (fA_ta (lam₂, j₂) (sA e₀)) (fA_ta (lam₂, j₂) (sA e₀)) := by rw [hta_eq]; rfl
      have hB_ta : ∀ lam j (h0 : C.ρ lam ≠ 0) u,
          B (fA_ta (lam, j) u) (fA_ta (lam, j) u) = (C.ρ lam * σu (C.ρ lam)) * B u u := fun lam j h0 u => by
        dsimp only [fA_ta]; rw [dite_eq_right (fun h => absurd h h0)]
        let αu : K_Qˣ := Units.mk0 (C.ρ u0 ^ j) (pow_ne_zero _ hu0_ne)
        have hαu : (αu : K_Q) * σu (αu : K_Q) = 1 := hu0_pow_norm j
        change B (C.ρ lam • c2SuDiagL σu B hHm e₀ he0 αu hαu u)
          (C.ρ lam • c2SuDiagL σu B hHm e₀ he0 αu hαu u) = _
        rw [herm_smul_left hHmB, hHmB.2.1, c2SuDiagL_B σu B hHm e₀ he0 αu hαu]; ring
      rw [hB_ta lam₁ j₁ hlam1_0, hB_ta lam₂ j₂ hlam2_0, hsA_SU.1, he0, mul_one, mul_one] at hB_cmp
      obtain ⟨c₁, _, hget1, hnorm1⟩ := hlams_m.1 lam₁ hlam1_mem
      obtain ⟨c₂, _, hget2, hnorm2⟩ := hlams_m.1 lam₂ hlam2_mem
      have hc12 : c₁ = c₂ := C.ρ.injective (hnorm1.symm.trans (hB_cmp.trans hnorm2))
      subst hc12
      have hlam_eq : lam₁ = lam₂ := Option.some.inj (hget1.symm.trans hget2)
      subst hlam_eq
      let scL : V ≃ₗ[K_Q] V := LinearEquiv.smulOfNeZero K_Q V (C.ρ lam₁) hlam1_0
      let αu₁ : K_Qˣ := Units.mk0 (C.ρ u0 ^ j₁) (pow_ne_zero _ hu0_ne)
      let αu₂ : K_Qˣ := Units.mk0 (C.ρ u0 ^ j₂) (pow_ne_zero _ hu0_ne)
      have hL_eq : ((c2SuDiagL σu B hHm e₀ he0 αu₁ (hu0_pow_norm j₁)).trans scL).toLinearMap =
          ((c2SuDiagL σu B hHm e₀ he0 αu₂ (hu0_pow_norm j₂)).trans scL).toLinearMap.comp sAL.toLinearMap := by
        exact LinearMap.ext fun u => by
          have h := congrArg (fun p : Perm V => p u) hta_eq
          have hf1 : fA_ta (lam₁, j₁) = ((c2SuDiagL σu B hHm e₀ he0 αu₁ (hu0_pow_norm j₁)).trans scL).toEquiv := by
            dsimp only [fA_ta]; exact dite_eq_right (fun h => absurd h hlam1_0)
          have hf2 : fA_ta (lam₁, j₂) = ((c2SuDiagL σu B hHm e₀ he0 αu₂ (hu0_pow_norm j₂)).trans scL).toEquiv := by
            dsimp only [fA_ta]; exact dite_eq_right (fun h => absurd h hlam1_0)
          rw [hf1, hf2] at h; rw [← hsAL] at h; exact h
      have hdet := congrArg LinearMap.det hL_eq
      rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.det_comp, LinearMap.det_comp,
        LinearMap.det_comp, c2SuDiagL_det ha0 σu B hHm esV heV_len heV_orth αu₁ (hu0_pow_norm j₁),
        c2SuDiagL_det ha0 σu B hHm esV heV_len heV_orth αu₂ (hu0_pow_norm j₂), hsA_SU.2, mul_one] at hdet
      have hsc_ne : LinearMap.det scL.toLinearMap ≠ 0 := by
        rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det scL).ne_zero
      have hu_det : (αu₁ : K_Q) = (αu₂ : K_Q) := mul_left_cancel₀ hsc_ne hdet
      have hj_eq : j₁ = j₂ := by
        let _ : Fintype K_Q := Fintype.ofFinite K_Q
        let normS : Type := {y : K_Qˣ // (y : K_Q) * σu (y : K_Q) = 1}
        let _ : Fintype normS := Subtype.fintype _
        let fPow : Fin (q_u + 1) → normS := fun k =>
          ⟨Units.mk0 (C.ρ u0 ^ k.1) (pow_ne_zero _ hu0_ne), hu0_pow_norm k.1⟩
        have hsurj : Function.Surjective fPow := fun ⟨y, hy⟩ => by
          obtain ⟨k, hk, hky⟩ := hu0_gen (y : K_Q) hy
          exact ⟨⟨k, hk⟩, Subtype.ext (Units.ext hky)⟩
        have hcard_le : Fintype.card normS ≤ q_u + 1 :=
          (Fintype.card_le_of_surjective fPow hsurj).trans (by simp)
        have hq_u2 : 2 ≤ q_u := by
          have : 1 ≤ M.dQ / 2 := by rw [hdu, Nat.mul_div_cancel_left _ (by norm_num)]; exact hfu1
          exact Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : M.p.Prime).one_lt (by omega))
        let powH : K_Qˣ →* K_Qˣ :=
          { toFun := fun x => x ^ (q_u - 1), map_one' := by simp, map_mul' := fun a b => mul_pow _ _ _ }
        have hker_le : Fintype.card powH.ker ≤ q_u - 1 := by
          let P : Polynomial K_Q := Polynomial.X ^ (q_u - 1) - 1
          have hPne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < q_u - 1) 1
          have himg : (Finset.univ.image (fun x : powH.ker => (x.1 : K_Q))) ⊆ P.roots.toFinset := by
            intro z hz; rcases Finset.mem_image.1 hz with ⟨x, _, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
            have hx : (x.1 : K_Qˣ) ^ (q_u - 1) = 1 := x.2
            simp [P, ← Units.val_pow_eq_pow_val, hx]
          have hinj_v : Function.Injective (fun x : powH.ker => (x.1 : K_Q)) := fun a b h =>
            Subtype.ext (Units.ext h)
          calc Fintype.card powH.ker = (Finset.univ.image (fun x : powH.ker => (x.1 : K_Q))).card :=
                (Finset.card_image_of_injective _ hinj_v).symm
            _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
            _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
            _ ≤ q_u - 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
        have hdu2 : M.dQ / 2 = fu := by rw [hdu, Nat.mul_div_cancel_left _ (by norm_num)]
        have hcardK : Fintype.card K_Qˣ = q_u * q_u - 1 := by
          rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card M.p M.dQ (by have := C.hdQ1; omega)]
          have : M.p ^ M.dQ = q_u * q_u := by dsimp only [q_u]; rw [hdu2, hdu, two_mul, pow_add]
          rw [this]
        have hrng_sub : ∀ y ∈ powH.range, (y : K_Q) * σu (y : K_Q) = 1 := by
          rintro _ ⟨x, rfl⟩
          dsimp only [powH, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [hpow, ← hq0_eq, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_add, ← mul_one_add, add_comm 1 q_u]
          have hq_eq : (q_u - 1) * (q_u + 1) = M.p ^ M.dQ - 1 := by
            have : M.p ^ M.dQ = q_u * q_u := by dsimp only [q_u]; rw [hdu2, hdu, two_mul, pow_add]
            rw [this]; zify [show 1 ≤ q_u by omega, show 1 ≤ q_u * q_u by nlinarith]; ring
          rw [hq_eq, ← GaloisField.card M.p M.dQ (by have := C.hdQ1; omega), Nat.card_eq_fintype_card]
          exact FiniteField.pow_card_sub_one_eq_one _ x.ne_zero
        have hrange_le : Fintype.card powH.range ≤ Fintype.card normS := by
          refine Fintype.card_le_of_injective
            (fun y => (⟨y.1, hrng_sub y.1 y.2⟩ : normS)) fun a b h => Subtype.ext (congrArg (fun x : normS => x.1) h)
        have hcard_mul : Fintype.card powH.range * Fintype.card powH.ker = q_u * q_u - 1 := by
          have h1 := Fintype.card_congr (QuotientGroup.quotientKerEquivRange powH).toEquiv
          have h2 : Fintype.card (K_Qˣ ⧸ powH.ker) * Fintype.card powH.ker = Fintype.card K_Qˣ := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
            exact (Subgroup.card_eq_card_quotient_mul_card_subgroup powH.ker).symm
          rw [hcardK] at h2; rw [← h1, h2]
        have hcard_ge : q_u + 1 ≤ Fintype.card normS := by
          have hker_pos : 0 < Fintype.card powH.ker := Fintype.card_pos
          have hmul_le : Fintype.card powH.range * Fintype.card powH.ker ≤ Fintype.card normS * (q_u - 1) :=
            Nat.mul_le_mul hrange_le hker_le
          have hsub_eq : (q_u + 1) * (q_u - 1) = q_u * q_u - 1 := by
            zify [show 1 ≤ q_u by omega, show 1 ≤ q_u * q_u by nlinarith]; ring
          rw [hcard_mul, ← hsub_eq] at hmul_le
          exact Nat.le_of_mul_le_mul_right hmul_le (by omega)
        have hcard_eq : Fintype.card normS = Fintype.card (Fin (q_u + 1)) := by
          rw [Fintype.card_fin]; omega
        have hinj := (Fintype.bijective_iff_surjective_and_card fPow).2 ⟨hsurj, hcard_eq.symm⟩ |>.1
        have heq_f : fPow ⟨j₁, hj1_lt⟩ = fPow ⟨j₂, hj2_lt⟩ := Subtype.ext (Units.ext hu_det)
        exact congrArg Fin.val (hinj heq_f)
      exact ⟨rfl, Prod.ext rfl hj_eq⟩

end CosetsU

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
