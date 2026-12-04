import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterBase

/-!
# `F3.cl b = 1` Affine Outer Solver Basis & Coordinate Spec (`PhaseC_HA/F3ClB1OuterBasis.lean`)

Reusable orthonormal/hyperbolic basis specs (`unitaryOrthoBasis?_spec`, `orthOddOrthoBasis?_spec`,
`orthEvenBasis?_spec`) and coordinate reconstruction (`orthoCoords_recon_id`) for `F3ClB1OuterCore`
and `F3ClBGe2Outer`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

theorem option_foldlM_inv {α β : Type*} (P : β → Prop) (f : β → α → Option β)
    (hf : ∀ b a, P b → ∃ b', f b a = some b' ∧ P b') :
    ∀ (l : List α) (b₀ : β), P b₀ → ∃ b, l.foldlM f b₀ = some b ∧ P b
  | [], b₀, hb => ⟨b₀, rfl, hb⟩
  | a :: as, b₀, hb => by
      obtain ⟨b₁, h1, hb1⟩ := hf b₀ a hb; obtain ⟨b, hb', hPb⟩ := option_foldlM_inv P f hf as b₁ hb1
      exact ⟨b, by simp [List.foldlM_cons, h1, hb'], hPb⟩

theorem option_foldlM_sound {α β : Type*} (P : ℕ → β → Prop) (f : β → α → Option β)
    (hf : ∀ k b a b', P k b → f b a = some b' → P (k + 1) b') :
    ∀ (l : List α) (k : ℕ) (b₀ b : β), P k b₀ → l.foldlM f b₀ = some b → P (k + l.length) b
  | [], k, b₀, b, hb, h => by cases h; simpa using hb
  | a :: as, k, b₀, b, hb, h => by
      cases h1 : f b₀ a with
      | none => simp [List.foldlM_cons, h1] at h
      | some b₁ =>
          rw [List.foldlM_cons, h1] at h
          simpa [Nat.add_assoc, Nat.add_comm 1 as.length] using
            option_foldlM_sound P f hf as (k + 1) b₁ b (hf k b₀ a b₁ hb h1) h

theorem list_foldlM_congr {α β : Type*} {f g : β → α → Option β}
    (h : ∀ b a, f b a = g b a) : ∀ (l : List α) (b : β), l.foldlM f b = l.foldlM g b
  | [], b => rfl
  | a :: as, b => by
      rw [List.foldlM_cons, List.foldlM_cons, h]
      congr 1
      funext x
      exact list_foldlM_congr h as x

section VecHelpers

variable {q a0 : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)

def vecOf (v : Fin a0 → Fin q) : Fin a0 → K := fun j => ρ (v j)

omit [Field K] in
theorem vecOf_inj : Function.Injective (vecOf (a0 := a0) ρ) := fun _ _ h => funext fun j => ρ.injective (congrFun h j)
theorem vecOf_vZero (h0 : ρ ops.zero = 0) : vecOf ρ (vZero ops a0) = 0 := funext fun _ => h0
theorem vecOf_vAdd (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (u v : Fin a0 → Fin q) :
    vecOf ρ (vAdd ops u v) = vecOf ρ u + vecOf ρ v := funext fun j => hadd (u j) (v j)
theorem vecOf_vNeg (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (u : Fin a0 → Fin q) :
    vecOf ρ (vNeg ops u) = -vecOf ρ u := funext fun j => ffNeg_eq ρ h0 hadd (u j)
theorem vecOf_vSub (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (u v : Fin a0 → Fin q) :
    vecOf ρ (vSub ops u v) = vecOf ρ u - vecOf ρ v := funext fun j => ffSub_eq ρ h0 hadd (u j) (v j)
theorem vecOf_vScale (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y) (c : Fin q) (u : Fin a0 → Fin q) :
    vecOf ρ (vScale ops c u) = ρ c • vecOf ρ u := funext fun j => hmul c (u j)

theorem exists_vec_not_mem_span {n : ℕ} (ι : Fin n ≃ (Fin a0 → K)) (S : Finset (Fin a0 → K)) (hS : S.card < a0) :
    ∃ x : Fin n, ι x ∉ Submodule.span K (S : Set (Fin a0 → K)) := by
  by_contra hall; push Not at hall
  have htop : Submodule.span K (S : Set (Fin a0 → K)) = ⊤ := eq_top_iff.2 fun v _ => by simpa using hall (ι.symm v)
  have hle : Module.finrank K (Submodule.span K (S : Set (Fin a0 → K))) ≤ S.card := by
    simpa using finrank_span_le_card (R := K) (S : Set (Fin a0 → K))
  rw [htop, finrank_top, Module.finrank_fin_fun] at hle; omega

theorem herm_add_left {V : Type*} [AddCommGroup V] [Module K V] {σ : K ≃+* K}
    {B : V → V → K} (hB : IsHermitianForm σ B) (u₁ u₂ v : V) : B (u₁ + u₂) v = B u₁ v + B u₂ v := by
  rw [hB.2.2.1 (u₁ + u₂) v, hB.1 v u₁ u₂, map_add, ← hB.2.2.1 u₁ v, ← hB.2.2.1 u₂ v]

theorem herm_smul_left {V : Type*} [AddCommGroup V] [Module K V] {σ : K ≃+* K}
    {B : V → V → K} (hB : IsHermitianForm σ B) (c : K) (u v : V) : B (c • u) v = σ c * B u v := by
  rw [hB.2.2.1 (c • u) v, hB.2.1 c v u, map_mul, ← hB.2.2.1 u v]

theorem herm_sum {V : Type*} [AddCommGroup V] [Module K V] {σ : K ≃+* K}
    {B : V → V → K} (hB : IsHermitianForm σ B) {ι : Type*} (s : Finset ι) (u : V) (f : ι → V) :
    B u (∑ i ∈ s, f i) = ∑ i ∈ s, B u (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (hB.2.1 0 u 0).trans (zero_mul _)
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, ih]

theorem herm_sub {V : Type*} [AddCommGroup V] [Module K V] {σ : K ≃+* K}
    {B : V → V → K} (hB : IsHermitianForm σ B) (u a b : V) : B u (a - b) = B u a - B u b := by
  have := hB.1 u (a - b) b; rw [sub_add_cancel] at this; linear_combination -this

theorem nondeg_herm_perp_exists {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {σ : K ≃+* K} (hσne : σ ≠ RingEquiv.refl K) {B : V → V → K} (hB : IsHermitianForm σ B)
    (es : List V) (horth : ∀ i j : Fin es.length, B es[i.1] es[j.1] = if i = j then 1 else 0)
    (hlen : es.length < Module.finrank K V) :
    ∃ v : V, (∀ i : Fin es.length, B es[i.1] v = 0) ∧ B v v ≠ 0 := by
  classical
  let U := Submodule.span K ((es.toFinset : Finset V) : Set V)
  have hfinU : Module.finrank K U ≤ es.length := (finrank_span_le_card (R := K) (es.toFinset : Set V)).trans (by simpa using List.toFinset_card_le es)
  obtain ⟨x, hxU⟩ : ∃ x : V, x ∉ U := by
    by_contra h; push Not at h; have htop : U = ⊤ := eq_top_iff.2 fun y _ => h y; rw [htop, finrank_top] at hfinU; omega
  let proj (w : V) : V := w - ∑ i : Fin es.length, B es[i.1] w • es[i.1]
  have hproj_mem : ∀ w, w - proj w ∈ U := fun w => by
    simp only [proj, sub_sub_cancel]
    exact Submodule.sum_mem U fun i _ => Submodule.smul_mem U _ (Submodule.subset_span (List.mem_toFinset.2 (List.getElem_mem i.2)))
  have hproj_perp : ∀ w (j : Fin es.length), B es[j.1] (proj w) = 0 := fun w j => by
    dsimp only [proj]; rw [herm_sub hB, herm_sum hB]; simp [hB.2.1, horth]
  let v₀ := proj x; have hv₀ne : v₀ ≠ 0 := fun h => hxU (by simpa [v₀, h] using hproj_mem x)
  by_cases hv₀ : B v₀ v₀ ≠ 0
  · exact ⟨v₀, hproj_perp x, hv₀⟩
  · push Not at hv₀
    obtain ⟨y, hy⟩ : ∃ y : V, B v₀ y ≠ 0 := by by_contra h; push Not at h; exact hv₀ne (hB.2.2.2 v₀ h)
    let w := proj y
    have hvw : B v₀ w ≠ 0 := by
      have h0 : B v₀ (∑ i : Fin es.length, B es[i.1] y • es[i.1]) = 0 := by
        rw [herm_sum hB]; exact Finset.sum_eq_zero fun i _ => by rw [hB.2.1, hB.2.2.1 v₀ es[i.1], hproj_perp x i, map_zero, mul_zero]
      dsimp only [w, proj]; rw [herm_sub hB, h0, sub_zero]; exact hy
    by_cases hw : B w w ≠ 0
    · exact ⟨w, hproj_perp y, hw⟩
    · push Not at hw
      have hσc : ∃ c : K, σ c ≠ c := by by_contra h; push Not at h; exact hσne (RingEquiv.ext h)
      obtain ⟨c, hc⟩ := hσc
      have hexp : ∀ a : K, B (v₀ + a • w) (v₀ + a • w) = a * B v₀ w + σ a * B w v₀ := fun a => by
        rw [herm_add_left hB, herm_smul_left hB, hB.1, hB.1, hB.2.1, hB.2.1, hv₀, hw]; ring
      have hperp : ∀ a : K, ∀ j : Fin es.length, B es[j.1] (v₀ + a • w) = 0 := fun a j => by
        rw [hB.1, hB.2.1, hproj_perp x j, hproj_perp y j, mul_zero, add_zero]
      by_cases h1 : B v₀ w + B w v₀ ≠ 0
      · exact ⟨v₀ + w, fun j => by simpa using hperp 1 j, by rw [show v₀ + w = v₀ + (1 : K) • w by simp, hexp (1 : K), map_one, one_mul, one_mul]; exact h1⟩
      · push Not at h1; refine ⟨v₀ + c • w, hperp c, fun h2 => hc ?_⟩
        rw [hexp c] at h2; symm; rw [← sub_eq_zero]; exact mul_right_cancel₀ hvw (by linear_combination h2 - σ c * h1)

theorem polar_self_eq {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (v : V) :
    QuadraticMap.polarBilin Q v v = 2 * Q v :=
  (QuadraticMap.polarBilin_apply_apply Q v v).trans (by rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat])

end VecHelpers

structure UnitaryCtx {f : ℤ[X]} (ℓ : Labelling f) (M : F3ClB1Model f.natDegree) [Fact M.p.Prime] where
  hfDeg : 1 ≤ M.fDeg
  hq : M.q = M.p ^ M.fDeg
  hn : f.natDegree = M.q ^ M.a0
  ha14 : 14 ≤ M.a0
  f0 : ℕ
  hf0 : 1 ≤ f0
  hf2 : M.fDeg = 2 * f0
  hq0 : M.q0 = M.p ^ f0
  ρ : Fin M.q ≃ GaloisField M.p M.fDeg
  h0 : ρ M.ops.zero = 0
  h1 : ρ M.ops.one = 1
  hadd : ∀ x y, ρ (M.ops.add x y) = ρ x + ρ y
  hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y
  ι : Fin f.natDegree ≃ (Fin M.a0 → GaloisField M.p M.fDeg)
  hι : ∀ x j, ι x j = ρ (M.coord x j)
  hUn : ∀ v, M.uncoord v = ι.symm (fun j => ρ (v j))
  hOrig : M.coord M.origin = (fun _ => M.ops.zero)
  hGensV : genGroup M.gensV = Geometry.tr ι.symm (VTrans (GaloisField M.p M.fDeg) M.a0)
  σ : GaloisField M.p M.fDeg ≃+* GaloisField M.p M.fDeg
  hσ2 : σ.symm = σ
  hσne : σ ≠ RingEquiv.refl _
  hσ : ∀ x, σ (ρ x) = ρ (M.frob x)
  hHerm : IsHermitianForm σ (hermFormOfMat σ ρ M.hMat)
  hSU : SUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (hermFormOfMat σ ρ M.hMat) ≤
    Geometry.tr ι (GalLab f ℓ) ⊓ stabilizer (Perm (Fin M.a0 → GaloisField M.p M.fDeg)) (0 : Fin M.a0 → GaloisField M.p M.fDeg)
  hGam : Geometry.tr ι (GalLab f ℓ) ⊓ stabilizer (Perm (Fin M.a0 → GaloisField M.p M.fDeg)) (0 : Fin M.a0 → GaloisField M.p M.fDeg) ≤
    GammaUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (hermFormOfMat σ ρ M.hMat)

structure OrthCtx {f : ℤ[X]} (ℓ : Labelling f) (M : F3ClB1Model f.natDegree) [Fact M.p.Prime] where
  hfDeg : 1 ≤ M.fDeg
  hq : M.q = M.p ^ M.fDeg
  hn : f.natDegree = M.q ^ M.a0
  ha15 : 15 ≤ M.a0
  ρ : Fin M.q ≃ GaloisField M.p M.fDeg
  h0 : ρ M.ops.zero = 0
  h1 : ρ M.ops.one = 1
  hadd : ∀ x y, ρ (M.ops.add x y) = ρ x + ρ y
  hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y
  ι : Fin f.natDegree ≃ (Fin M.a0 → GaloisField M.p M.fDeg)
  hι : ∀ x j, ι x j = ρ (M.coord x j)
  hUn : ∀ v, M.uncoord v = ι.symm (fun j => ρ (v j))
  hOrig : M.coord M.origin = (fun _ => M.ops.zero)
  hGensV : genGroup M.gensV = Geometry.tr ι.symm (VTrans (GaloisField M.p M.fDeg) M.a0)
  hQnd : (QuadraticMap.polarBilin (quadFormOfMat ρ M.qMat)).Nondegenerate
  hOm : OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat ρ M.qMat) ≤
    Geometry.tr ι (GalLab f ℓ) ⊓ stabilizer (Perm (Fin M.a0 → GaloisField M.p M.fDeg)) (0 : Fin M.a0 → GaloisField M.p M.fDeg)
  hGam : Geometry.tr ι (GalLab f ℓ) ⊓ stabilizer (Perm (Fin M.a0 → GaloisField M.p M.fDeg)) (0 : Fin M.a0 → GaloisField M.p M.fDeg) ≤
    GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat ρ M.qMat)

theorem mkUnitaryCtx {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .unitary) : ∃ hFact : Fact M.p.Prime, Nonempty (@UnitaryCtx f ℓ M hFact) := by
  rcases hV with ⟨_, hfDeg, hq, hn, _, hFact, ρ, h0, h1, hadd, hmul, ι, hι, hUn, hOrig, hGV, _, _, hBr⟩
  rw [hk] at hBr; rcases hBr with ⟨ha14, f0, hf0, hf2, hq0, σ, hσ2, hσne, hσ, hHerm, hSU, _, hGam⟩
  exact ⟨hFact, ⟨⟨hfDeg, hq, hn, ha14, f0, hf0, hf2, hq0, ρ, h0, h1, hadd, hmul, ι, hι, hUn, hOrig, hGV, σ, hσ2, hσne, hσ, hHerm, hSU, hGam⟩⟩⟩

theorem mkOrthCtx {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .orth) : ∃ hFact : Fact M.p.Prime, Nonempty (@OrthCtx f ℓ M hFact) := by
  rcases hV with ⟨_, hfDeg, hq, hn, _, hFact, ρ, h0, h1, hadd, hmul, ι, hι, hUn, hOrig, hGV, _, _, hBr⟩
  rw [hk] at hBr; rcases hBr with ⟨ha15, hQnd, hOm, _, hGam⟩
  exact ⟨hFact, ⟨⟨hfDeg, hq, hn, ha15, ρ, h0, h1, hadd, hmul, ι, hι, hUn, hOrig, hGV, hQnd, hOm, hGam⟩⟩⟩

theorem unitaryOrthoBasis?_spec {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : UnitaryCtx ℓ M) :
    (∃ es, unitaryOrthoBasis? M = some es) ∧
    (∀ es, unitaryOrthoBasis? M = some es → es.length = M.a0 ∧
      ∀ i j : Fin es.length, hermFormOfMat C.σ C.ρ M.hMat (vecOf C.ρ es[i.1]) (vecOf C.ρ es[j.1]) = if i = j then 1 else 0) := by
  let B := hermFormOfMat C.σ C.ρ M.hMat
  let stepFn := fun (acc : List (Fin M.a0 → Fin M.q)) (_ : ℕ) =>
    ((List.finRange f.natDegree).findSome? fun x =>
      let v := acc.foldl (fun w ei => vSub M.ops w (vScale M.ops (ffHermBilin M.ops M.frob M.hMat ei w) ei)) (M.coord x)
      let nrm := ffHermBilin M.ops M.frob M.hMat v v
      if nrm != M.ops.zero then (ffNormRep? M.q M.ops M.frob nrm).map fun α => vScale M.ops (ffInv M.ops α) v else none).map fun enew => acc ++ [enew]
  let inv (k : ℕ) (acc : List (Fin M.a0 → Fin M.q)) : Prop :=
    acc.length = k ∧ ∀ i j : Fin acc.length, B (vecOf C.ρ acc[i.1]) (vecOf C.ρ acc[j.1]) = if i = j then 1 else 0
  have hstep_sound : ∀ k acc a acc', inv k acc → stepFn acc a = some acc' → inv (k + 1) acc' := by
    intro k acc a acc' ⟨hlen, horth⟩ hs
    simp only [stepFn, Option.map_eq_some_iff] at hs; rcases hs with ⟨enew, hcand, rfl⟩
    obtain ⟨x, _, hcandx⟩ := (findSome?_spec (List.finRange f.natDegree) _).2 enew hcand; split_ifs at hcandx with hnrm
    simp only [Option.map_eq_some_iff] at hcandx; rcases hcandx with ⟨α, hα, rfl⟩
    have hα_mul : C.ρ α * C.σ (C.ρ α) = C.ρ (ffHermBilin M.ops M.frob M.hMat
        (acc.foldl (fun w ei => vSub M.ops w (vScale M.ops (ffHermBilin M.ops M.frob M.hMat ei w) ei)) (M.coord x))
        (acc.foldl (fun w ei => vSub M.ops w (vScale M.ops (ffHermBilin M.ops M.frob M.hMat ei w) ei)) (M.coord x))) := by
      unfold ffNormRep? at hα
      rw [C.hσ, ← C.hmul, beq_iff_eq.1 (List.find?_some (p := fun x_1 => M.ops.mul x_1 (M.frob x_1) == _) hα)]
    have hα_ne : C.ρ α ≠ 0 := fun h => bne_iff_ne.1 hnrm (C.ρ.injective (by rw [C.h0, ← hα_mul, h, zero_mul]))
    have hσ_ne : C.σ (C.ρ α) ≠ 0 := fun h => hα_ne (by simpa [RingEquiv.ext_iff.1 C.hσ2] using congrArg C.σ h)
    have hfold_perp : ∀ (l : List (Fin M.a0 → Fin M.q)) (w0 : Fin M.a0 → Fin M.q),
        (∀ i j : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ l[j.1]) = if i = j then 1 else 0) →
        ∀ i : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ (l.foldl (fun w ei =>
          vSub M.ops w (vScale M.ops (ffHermBilin M.ops M.frob M.hMat ei w) ei)) w0)) = 0 := by
      intro l; induction l using List.reverseRecOn with
      | nil => intro _ _ i; exact absurd i.2 (Nat.not_lt_zero _)
      | append_singleton l e ih =>
          intro w0 hor; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hw1 := ih w0 fun i j => by
            have hij := hor ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt i.isLt) (by simp)⟩
              ⟨j.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) (by simp)⟩
            simpa [Fin.ext_iff] using hij
          set w1 := l.foldl (fun w ei => vSub M.ops w (vScale M.ops (ffHermBilin M.ops M.frob M.hMat ei w) ei)) w0
          intro i; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi
          · have hle : hermFormOfMat C.σ C.ρ M.hMat (vecOf C.ρ l[i.1]) (vecOf C.ρ e) = 0 := by
              have h0 := hor ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt hi) (by simp)⟩
                ⟨l.length, Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (by simp)⟩
              simp only [List.getElem_append_left hi, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at h0
              exact h0.trans (ite_eq_right (fun h => Nat.ne_of_lt hi (congrArg Fin.val h)))
            have hwi : hermFormOfMat C.σ C.ρ M.hMat (vecOf C.ρ l[i.1]) (vecOf C.ρ w1) = 0 := hw1 ⟨i.1, hi⟩
            rw [List.getElem_append_left hi, vecOf_vSub C.ρ C.h0 C.hadd, vecOf_vScale C.ρ C.hmul]; dsimp only [B]
            rw [herm_sub C.hHerm, C.hHerm.2.1, hwi, hle, mul_zero, sub_zero]
          · have hee : hermFormOfMat C.σ C.ρ M.hMat (vecOf C.ρ e) (vecOf C.ρ e) = 1 := by
              simpa using hor ⟨l.length, by simp⟩ ⟨l.length, by simp⟩
            have hi_eq : (l ++ [e])[i.1] = e := by simp [hi]
            have hBe : C.ρ (ffHermBilin M.ops M.frob M.hMat e w1) = hermFormOfMat C.σ C.ρ M.hMat (vecOf C.ρ e) (vecOf C.ρ w1) :=
              ffHermBilin_eq C.h0 C.hadd C.hmul C.hσ M.hMat e w1
            rw [hi_eq, vecOf_vSub C.ρ C.h0 C.hadd, vecOf_vScale C.ρ C.hmul]; dsimp only [B]
            rw [herm_sub C.hHerm, C.hHerm.2.1, hee, mul_one, hBe, sub_self]
    let v0 := acc.foldl (fun w ei => vSub M.ops w (vScale M.ops (ffHermBilin M.ops M.frob M.hMat ei w) ei)) (M.coord x)
    have hv0_perp := hfold_perp acc (M.coord x) horth
    have hnorm_enew : B (vecOf C.ρ (vScale M.ops (ffInv M.ops α) v0)) (vecOf C.ρ (vScale M.ops (ffInv M.ops α) v0)) = 1 := by
      have hBv0 : C.ρ (ffHermBilin M.ops M.frob M.hMat v0 v0) = hermFormOfMat C.σ C.ρ M.hMat (vecOf C.ρ v0) (vecOf C.ρ v0) :=
        ffHermBilin_eq C.h0 C.hadd C.hmul C.hσ M.hMat v0 v0
      dsimp only [B]; rw [vecOf_vScale C.ρ C.hmul, herm_smul_left C.hHerm, C.hHerm.2.1, ffInv_eq C.ρ C.h1 C.hmul hα_ne, map_inv₀]
      rw [← hBv0, ← hα_mul]; field_simp [hα_ne, hσ_ne]
    refine ⟨by simp [hlen], fun i j => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi <;>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using j.2)) with hj | hj
    · simpa [List.getElem_append_left hi, List.getElem_append_left hj, Fin.ext_iff] using horth ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · have hij : i ≠ j := fun h => by subst h; omega
      have hj_eq : (acc ++ [vScale M.ops (ffInv M.ops α) v0])[j.1] = vScale M.ops (ffInv M.ops α) v0 := by simp [hj]
      have hpi : hermFormOfMat C.σ C.ρ M.hMat (vecOf C.ρ acc[i.1]) (vecOf C.ρ v0) = 0 := hv0_perp ⟨i.1, hi⟩
      dsimp only [B]; rw [ite_eq_right hij, List.getElem_append_left hi, hj_eq, vecOf_vScale C.ρ C.hmul, C.hHerm.2.1, hpi, mul_zero]
    · have hij : i ≠ j := fun h => by subst h; omega
      have hi_eq : (acc ++ [vScale M.ops (ffInv M.ops α) v0])[i.1] = vScale M.ops (ffInv M.ops α) v0 := by simp [hi]
      have hpj : hermFormOfMat C.σ C.ρ M.hMat (vecOf C.ρ acc[j.1]) (vecOf C.ρ v0) = 0 := hv0_perp ⟨j.1, hj⟩
      dsimp only [B]; rw [ite_eq_right hij, List.getElem_append_left hj, hi_eq, C.hHerm.2.2.1, vecOf_vScale C.ρ C.hmul, C.hHerm.2.1, hpj, mul_zero, map_zero]
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      have hi_eq : (acc ++ [vScale M.ops (ffInv M.ops α) v0])[i.1] = vScale M.ops (ffInv M.ops α) v0 := by simp [hi]
      have hj_eq : (acc ++ [vScale M.ops (ffInv M.ops α) v0])[j.1] = vScale M.ops (ffInv M.ops α) v0 := by simp [hj]
      rw [ite_eq_left hij, hi_eq, hj_eq]; exact hnorm_enew
  have hstep_ex : ∀ acc, acc.length < M.a0 → inv acc.length acc → ∃ acc', stepFn acc 0 = some acc' ∧ inv (acc.length + 1) acc' := by
    intro acc hlt hinv
    obtain ⟨v0, hv0p, hv0n⟩ := nondeg_herm_perp_exists C.hσne C.hHerm (acc.map (vecOf C.ρ))
      (fun i j => by simpa [Fin.ext_iff] using hinv.2 ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩) (by simpa [Module.finrank_fin_fun] using hlt)
    let x := C.ι.symm v0; have hcx : vecOf C.ρ (M.coord x) = v0 := funext fun j => by change C.ρ (M.coord x j) = v0 j; rw [← C.hι x j]; simp [x]
    have hfold_id : ∀ (l : List (Fin M.a0 → Fin M.q)) (w0 : Fin M.a0 → Fin M.q), (∀ e ∈ l, B (vecOf C.ρ e) (vecOf C.ρ w0) = 0) →
        l.foldl (fun w ei => vSub M.ops w (vScale M.ops (ffHermBilin M.ops M.frob M.hMat ei w) ei)) w0 = w0 := by
      intro l; induction l with | nil => intro _ _; rfl | cons e ls ih =>
        intro w0 hw; rw [List.foldl_cons]
        have he0 : ffHermBilin M.ops M.frob M.hMat e w0 = M.ops.zero := C.ρ.injective (by
          rw [ffHermBilin_eq C.h0 C.hadd C.hmul C.hσ M.hMat, C.h0]; exact hw e List.mem_cons_self)
        rw [he0, (vecOf_inj C.ρ (by rw [vecOf_vSub C.ρ C.h0 C.hadd, vecOf_vScale C.ρ C.hmul, C.h0, zero_smul, sub_zero]) :
          vSub M.ops w0 (vScale M.ops M.ops.zero e) = w0)]
        exact ih w0 fun e' he' => hw e' (List.mem_cons_of_mem _ he')
    have hvid := hfold_id acc (M.coord x) fun e he => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he; rw [hcx]; simpa using hv0p ⟨i, by simpa using hi⟩
    have hBxx : C.ρ (ffHermBilin M.ops M.frob M.hMat (M.coord x) (M.coord x)) = hermFormOfMat C.σ C.ρ M.hMat (vecOf C.ρ (M.coord x)) (vecOf C.ρ (M.coord x)) :=
      ffHermBilin_eq C.h0 C.hadd C.hmul C.hσ M.hMat (M.coord x) (M.coord x)
    have hBne0 : C.ρ (ffHermBilin M.ops M.frob M.hMat (M.coord x) (M.coord x)) ≠ 0 := fun h => hv0n (by rw [← hcx, ← hBxx]; exact h)
    have hnrm_ne : (ffHermBilin M.ops M.frob M.hMat (M.coord x) (M.coord x) != M.ops.zero) = true :=
      bne_iff_ne.2 fun h => hBne0 (by rw [h, C.h0])
    obtain ⟨α, hα, _⟩ := (unitary_norm_and_ker C.hf0 C.hf2 C.hq C.hq0 C.ρ C.h0 C.h1 C.hadd C.hmul
      C.hσ C.hσ2 C.hσne).1 (ffHermBilin M.ops M.frob M.hMat (M.coord x) (M.coord x)) hBne0
      (by rw [hBxx]; exact (C.hHerm.2.2.1 _ _).symm)
    have hex_some : (stepFn acc 0).isSome := by
      cases hc : stepFn acc 0 with
      | some _ => rfl
      | none =>
          simp only [stepFn, Option.map_eq_none_iff] at hc
          have hnone := (findSome?_spec (List.finRange f.natDegree) _).1 hc x (List.mem_finRange x)
          rw [hvid, hnrm_ne, ite_eq_left rfl, hα] at hnone; cases hnone
    obtain ⟨acc', hs⟩ := Option.isSome_iff_exists.1 hex_some
    exact ⟨acc', hs, hstep_sound acc.length acc 0 acc' ⟨rfl, hinv.2⟩ hs⟩
  constructor
  · have hfold_ex : ∀ (l : List ℕ) (acc : List (Fin M.a0 → Fin M.q)), acc.length + l.length ≤ M.a0 →
        inv acc.length acc → ∃ es, l.foldlM stepFn acc = some es ∧ inv (acc.length + l.length) es := by
      intro l; induction l with | nil => intro acc _ hi; exact ⟨acc, rfl, hi⟩ | cons _ as ih =>
        intro acc hle hi; obtain ⟨acc', h1, hi'⟩ := hstep_ex acc (by simp at hle; omega) hi
        obtain ⟨es, h2, hies⟩ := ih acc' (by simp [hi'.1] at hle ⊢; omega) (hi'.1 ▸ hi')
        have hstep_a : ∀ b, stepFn acc b = some acc' := fun _ => h1
        exact ⟨es, by simp only [List.foldlM_cons, hstep_a]; exact h2, by
          simpa [List.length_cons, hi'.1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hies⟩
    obtain ⟨es, hes, _⟩ := hfold_ex (List.range M.a0) [] (by simp) ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _)⟩
    exact ⟨es, hes⟩
  · intro es hes; simpa [List.length_range] using option_foldlM_sound inv stepFn hstep_sound (List.range M.a0) 0 [] es
      ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _)⟩ hes

theorem orthoRecon_eq {q a0 : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    (es : List (Fin a0 → Fin q)) (cs : List (Fin q)) (hlen : cs.length = es.length) :
    vecOf ρ (orthoRecon ops es cs) = ∑ i : Fin es.length, ρ (cs[i.1]'(by omega)) • vecOf ρ es[i.1] := by
  have hgen : ∀ (l : List ((Fin a0 → Fin q) × Fin q)) (acc : Fin a0 → Fin q),
      vecOf ρ (l.foldl (fun a (e, c) => vAdd ops a (vScale ops c e)) acc) = vecOf ρ acc + ∑ i : Fin l.length, ρ l[i.1].2 • vecOf ρ l[i.1].1 := by
    intro l; induction l with | nil => intro acc; simp | cons p l ih =>
      intro acc; rw [List.foldl_cons, ih, vecOf_vAdd ρ hadd, vecOf_vScale ρ hmul, add_assoc]
      congr 1; simp only [List.length_cons, Fin.sum_univ_succ, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
  rw [orthoRecon, hgen, vecOf_vZero ρ h0, zero_add]
  have hlenz : (es.zip cs).length = es.length := by simp [hlen]
  exact Fintype.sum_equiv (finCongr hlenz)
    (fun i : Fin (es.zip cs).length => ρ (es.zip cs)[i.1].2 • vecOf ρ (es.zip cs)[i.1].1)
    (fun i : Fin es.length => ρ (cs[i.1]'(by omega)) • vecOf ρ es[i.1])
    fun i => by simp

theorem orthoCoords_recon_id {q a0 : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    (Bff : (Fin a0 → Fin q) → (Fin a0 → Fin q) → Fin q) (BK : (Fin a0 → K) → (Fin a0 → K) → K)
    (hBK_add : ∀ u v w, BK u (v + w) = BK u v + BK u w) (hBK_smul : ∀ u (c : K) v, BK u (c • v) = c * BK u v)
    (hBK_la : ∀ u v w, BK (u + v) w = BK u w + BK v w) (hBK_ls : ∀ (c : K) u w, BK u w = 0 → BK (c • u) w = 0)
    (hBK_eq : ∀ u v, ρ (Bff u v) = BK (vecOf ρ u) (vecOf ρ v)) (hBK_nd : ∀ w, (∀ u, BK u w = 0) → w = 0)
    (denoms : List (Fin q)) (es : List (Fin a0 → Fin q)) (he_len : es.length = a0) (hd_len : denoms.length = a0)
    (horth : ∀ i j : Fin a0, BK (vecOf ρ (es[i.1]'(by omega))) (vecOf ρ (es[j.1]'(by omega))) = if i = j then ρ (denoms[i.1]'(by omega)) else 0)
    (hdne : ∀ i : Fin a0, ρ (denoms[i.1]'(by omega)) ≠ 0) (v : Fin a0 → Fin q) :
    orthoRecon ops es (orthoCoords ops Bff denoms es v) = v := by
  let w := orthoRecon ops es (orthoCoords ops Bff denoms es v)
  have hclen : (orthoCoords ops Bff denoms es v).length = es.length := by simp [orthoCoords, he_len, hd_len]
  have hw_eq : vecOf ρ w = ∑ i : Fin es.length, (BK (vecOf ρ es[i.1]) (vecOf ρ v) / ρ (denoms[i.1]'(by omega))) • vecOf ρ es[i.1] := by
    rw [orthoRecon_eq ρ h0 hadd hmul es _ hclen]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [orthoCoords, List.getElem_map, List.getElem_zip]; rw [ffDiv_eq ρ h1 hmul (hdne ⟨i.1, by omega⟩), hBK_eq]
  have hlin : ∀ (s : Finset (Fin es.length)) (u : Fin a0 → K) (g : Fin es.length → Fin a0 → K), BK u (∑ i ∈ s, g i) = ∑ i ∈ s, BK u (g i) := fun s u g => by
    classical
    induction s using Finset.induction with
    | empty => simpa using (hBK_smul u 0 0).trans (zero_mul _)
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hBK_add, ih]
  have hBK_span : ∀ i : Fin es.length, BK (vecOf ρ es[i.1]) (vecOf ρ w) = BK (vecOf ρ es[i.1]) (vecOf ρ v) := fun i => by
    rw [hw_eq, hlin]
    have hterm : ∀ j : Fin es.length, BK (vecOf ρ es[i.1])
        ((BK (vecOf ρ es[j.1]) (vecOf ρ v) / ρ (denoms[j.1]'(by omega))) • vecOf ρ es[j.1]) =
        if j = i then BK (vecOf ρ es[i.1]) (vecOf ρ v) else 0 := fun j => by
      rw [hBK_smul]; have hij := horth ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      split_ifs with heq
      · subst heq; rw [ite_eq_left rfl] at hij; rw [hij]; field_simp [hdne ⟨j.1, by omega⟩]
      · have hne : (⟨i.1, by omega⟩ : Fin a0) ≠ ⟨j.1, by omega⟩ := fun h => heq (Fin.ext (congrArg Fin.val h).symm)
        rw [ite_eq_right hne] at hij; simp [hij]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hli : LinearIndependent K (fun i : Fin es.length => vecOf ρ es[i.1]) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have := hlin Finset.univ (vecOf ρ es[i.1]) (fun j => g j • vecOf ρ es[j.1])
    rw [hg, show BK (vecOf ρ es[i.1]) 0 = 0 from by simpa using (hBK_smul _ 0 0).trans (zero_mul _)] at this
    have h0j : ∀ j : Fin es.length, BK (vecOf ρ es[i.1]) (g j • vecOf ρ es[j.1]) =
        if j = i then g i * ρ (denoms[i.1]'(by omega)) else 0 := fun j => by
      rw [hBK_smul]; have hij := horth ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      split_ifs with heq
      · subst heq; rw [ite_eq_left rfl] at hij; simp [hij]
      · have hne : (⟨i.1, by omega⟩ : Fin a0) ≠ ⟨j.1, by omega⟩ := fun h => heq (Fin.ext (congrArg Fin.val h).symm)
        rw [ite_eq_right hne] at hij; simp [hij]
    simp_rw [h0j] at this
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
    exact mul_right_cancel₀ (hdne ⟨i.1, by omega⟩) (by simpa using this.symm)
  have htop : Submodule.span K (Set.range fun i : Fin es.length => vecOf ρ es[i.1]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun, he_len])
  refine vecOf_inj ρ (sub_eq_zero.1 (hBK_nd (vecOf ρ w - vecOf ρ v) fun u => ?_))
  induction (htop ▸ Submodule.mem_top : u ∈ Submodule.span K _) using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨i, rfl⟩
    have := hBK_add (vecOf ρ es[i.1]) (vecOf ρ w - vecOf ρ v) (vecOf ρ v); rw [sub_add_cancel] at this; linear_combination -this + hBK_span i
  | zero => have h0s := hBK_la 0 0 (vecOf ρ w - vecOf ρ v); rw [add_zero] at h0s; exact left_eq_add.1 h0s
  | add _ _ _ _ ha hb => rw [hBK_la, ha, hb, add_zero]
  | smul c a _ ha => exact hBK_ls c a (vecOf ρ w - vecOf ρ v) ha

theorem orth_perp_exists {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) (hp2 : (2 : K) ≠ 0)
    (es : List V) (horth : ∀ i j : Fin es.length, QuadraticMap.polarBilin Q es[i.1] es[j.1] = if i = j then 2 * Q es[i.1] else 0)
    (hqne : ∀ i : Fin es.length, Q es[i.1] ≠ 0) (hlen : es.length < Module.finrank K V) :
    ∃ v : V, (∀ i : Fin es.length, QuadraticMap.polarBilin Q es[i.1] v = 0) ∧ Q v ≠ 0 := by
  classical
  let B := QuadraticMap.polarBilin Q; let U := Submodule.span K ((es.toFinset : Finset V) : Set V)
  have hfinU : Module.finrank K U ≤ es.length := (finrank_span_le_card (R := K) (es.toFinset : Set V)).trans (by simpa using List.toFinset_card_le es)
  obtain ⟨x, hxU⟩ : ∃ x : V, x ∉ U := by
    by_contra h; push Not at h; have htop : U = ⊤ := eq_top_iff.2 fun y _ => h y; rw [htop, finrank_top] at hfinU; omega
  let proj (w : V) : V := w - ∑ i : Fin es.length, (B es[i.1] w / (2 * Q es[i.1])) • es[i.1]
  have hproj_mem : ∀ w, w - proj w ∈ U := fun w => by
    simp only [proj, sub_sub_cancel]; exact Submodule.sum_mem U fun i _ => Submodule.smul_mem U _ (Submodule.subset_span (List.mem_toFinset.2 (List.getElem_mem i.2)))
  have hproj_perp : ∀ w (j : Fin es.length), B es[j.1] (proj w) = 0 := fun w j => by
    dsimp only [proj]; simp only [map_sub, map_sum]
    simp [show ∀ i : Fin es.length, (B es[i.1] w / (2 * Q es[i.1])) * B es[j.1] es[i.1] = if j = i then B es[j.1] w else 0 from fun i => by
      rw [horth j i]; split_ifs with hij; · subst hij; field_simp [hp2, hqne j]
      · simp]
  let v₀ := proj x; have hv₀ne : v₀ ≠ 0 := fun h => hxU (by simpa [v₀, h] using hproj_mem x)
  by_cases hv₀ : Q v₀ ≠ 0
  · exact ⟨v₀, hproj_perp x, hv₀⟩
  · push Not at hv₀; obtain ⟨y, hy⟩ : ∃ y : V, B v₀ y ≠ 0 := by by_contra h; push Not at h; exact hv₀ne (hQnd.1 v₀ fun z => by simpa [B] using h z)
    let w := proj y
    have hvw : B v₀ w ≠ 0 := by
      have hwy : B v₀ (y - w) = 0 := by
        dsimp only [w, proj]; simp only [sub_sub_cancel, map_sum]
        exact Finset.sum_eq_zero fun i _ => by
          rw [map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply Q v₀ es[i.1],
            QuadraticMap.polar_comm Q v₀ es[i.1], ← QuadraticMap.polarBilin_apply_apply Q es[i.1] v₀,
            show QuadraticMap.polarBilin Q es[i.1] v₀ = B es[i.1] v₀ from rfl, hproj_perp x i, mul_zero]
      have := map_sub (B v₀) y w; rw [hwy] at this; exact fun h => hy (by linear_combination -this + h)
    by_cases hw : Q w ≠ 0
    · exact ⟨w, hproj_perp y, hw⟩
    · push Not at hw; refine ⟨v₀ + w, fun j => by rw [map_add, hproj_perp x j, hproj_perp y j, add_zero], ?_⟩
      have hB : Q (v₀ + w) = Q v₀ + Q w + B v₀ w := by simpa [B, QuadraticMap.polarBilin_apply_apply] using QuadraticMap.map_add Q v₀ w
      rw [hB, hv₀, hw, zero_add, zero_add]; exact hvw

theorem non_sq_div_isSquare {q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    {ops : FFOps q} (ρ : Fin q ≃ GaloisField p fDeg) (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1)
    (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y) {a b : GaloisField p fDeg} (ha : a ≠ 0) (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) :
    IsSquare (b / a) := by
  obtain ⟨ζ, _, hζ⟩ := ffPrimGen?_exists hf hq ρ h0 h1 hmul
  have hb0 : b ≠ 0 := fun h => hnb (by rw [h]; exact ⟨0, by ring⟩)
  obtain ⟨ka, _, hka⟩ := hζ a ha; obtain ⟨kb, _, hkb⟩ := hζ b hb0
  have hodd : ∀ k, ¬ IsSquare ((ρ ζ) ^ k) → k % 2 = 1 := fun k hn => by
    by_contra hev; exact hn ⟨(ρ ζ) ^ (k / 2), by rw [← pow_two, ← pow_mul]; congr 1; omega⟩
  have := hodd ka (hka ▸ hna); have := hodd kb (hkb ▸ hnb)
  refine ⟨(ρ ζ) ^ ((kb + ka) / 2) / a, ?_⟩
  rw [div_mul_div_comm, ← pow_add, show (kb + ka) / 2 + (kb + ka) / 2 = kb + ka by omega, pow_add, hkb, hka]; field_simp [ha]

private theorem orth_stepNorm_inv {q a0 : ℕ} {K : Type*} [Field K] (ρ : Fin q ≃ K) (Q : QuadraticForm K (Fin a0 → K))
    (k : ℕ) (cur : List (Fin a0 → Fin q)) (hlt : k + 1 < cur.length)
    (hqn : ∀ i : Fin cur.length, Q (vecOf ρ cur[i.1]) ≠ 0)
    (hor : ∀ i j : Fin cur.length, QuadraticMap.polarBilin Q (vecOf ρ cur[i.1]) (vecOf ρ cur[j.1]) = if i = j then 2 * Q (vecOf ρ cur[i.1]) else 0)
    (h1k : ∀ i : Fin cur.length, i.1 < k → Q (vecOf ρ cur[i.1]) = 1)
    (u' v' : Fin a0 → Fin q) (α β γ δ : K)
    (hu' : vecOf ρ u' = α • vecOf ρ cur[k] + β • vecOf ρ cur[k + 1])
    (hv' : vecOf ρ v' = γ • vecOf ρ cur[k] + δ • vecOf ρ cur[k + 1])
    (hqu' : Q (vecOf ρ u') = 1) (hqv' : Q (vecOf ρ v') = Q (vecOf ρ cur[k]) * Q (vecOf ρ cur[k + 1]))
    (huv' : QuadraticMap.polarBilin Q (vecOf ρ u') (vecOf ρ v') = 0) :
    let nxt := (cur.set k u').set (k + 1) v'
    nxt.length = cur.length ∧
    (∀ i : Fin nxt.length, Q (vecOf ρ nxt[i.1]) ≠ 0) ∧
    (∀ i j : Fin nxt.length, QuadraticMap.polarBilin Q (vecOf ρ nxt[i.1]) (vecOf ρ nxt[j.1]) = if i = j then 2 * Q (vecOf ρ nxt[i.1]) else 0) ∧
    (∀ i : Fin nxt.length, i.1 < k + 1 → Q (vecOf ρ nxt[i.1]) = 1) := by
  set nxt := (cur.set k u').set (k + 1) v'
  have hnxt_len : nxt.length = cur.length := by simp [nxt]
  have hget : ∀ i : Fin nxt.length, nxt[i.1] = if i.1 = k then u' else if i.1 = k + 1 then v' else cur[i.1]'(hnxt_len ▸ i.2) := fun i => by
    dsimp only [nxt]; split_ifs with h1 h2
    · simp [h1, List.getElem_set_ne (by omega : k + 1 ≠ k)]
    · simp [h2]
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have hqu := hqn ⟨k, by omega⟩; have hqv := hqn ⟨k + 1, hlt⟩
  refine ⟨hnxt_len, fun i => ?_, fun i j => ?_, fun i hi => ?_⟩
  · rw [hget i]; split_ifs; exact hqu' ▸ one_ne_zero; exact hqv' ▸ mul_ne_zero hqu hqv; exact hqn ⟨i.1, hnxt_len ▸ i.2⟩
  · by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact polar_self_eq Q _
    · rw [ite_eq_right hij, hget i, hget j]
      have hb_other : ∀ m : Fin cur.length, m.1 ≠ k → m.1 ≠ k + 1 →
          QuadraticMap.polarBilin Q (vecOf ρ cur[m.1]) (vecOf ρ u') = 0 ∧ QuadraticMap.polarBilin Q (vecOf ρ cur[m.1]) (vecOf ρ v') = 0 := fun m hmk hm1 => by
        have hu0 : QuadraticMap.polarBilin Q (vecOf ρ cur[m.1]) (vecOf ρ cur[k]) = 0 := (hor m ⟨k, by omega⟩).trans (ite_eq_right (fun h => hmk (congrArg Fin.val h)))
        have hv0 : QuadraticMap.polarBilin Q (vecOf ρ cur[m.1]) (vecOf ρ cur[k + 1]) = 0 := (hor m ⟨k + 1, hlt⟩).trans (ite_eq_right (fun h => hm1 (congrArg Fin.val h)))
        constructor
        · rw [hu', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu0, hv0, mul_zero, mul_zero, add_zero]
        · rw [hv', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu0, hv0, mul_zero, mul_zero, add_zero]
      by_cases hi1 : i.1 = k
      · rw [ite_eq_left hi1]; by_cases hj1 : j.1 = k
        · exact absurd (Fin.ext (hi1.trans hj1.symm)) hij
        · rw [ite_eq_right hj1]; by_cases hj2 : j.1 = k + 1
          · rw [ite_eq_left hj2]; exact huv'
          · rw [ite_eq_right hj2]; exact (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans
              ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (hb_other ⟨j.1, hnxt_len ▸ j.2⟩ hj1 hj2).1))
      · rw [ite_eq_right hi1]; by_cases hi2 : i.1 = k + 1
        · rw [ite_eq_left hi2]; by_cases hj1 : j.1 = k
          · rw [ite_eq_left hj1]; exact (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans
              ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans huv'))
          · rw [ite_eq_right hj1]; by_cases hj2 : j.1 = k + 1
            · exact absurd (Fin.ext (hi2.trans hj2.symm)) hij
            · rw [ite_eq_right hj2]; exact (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans
                ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (hb_other ⟨j.1, hnxt_len ▸ j.2⟩ hj1 hj2).2))
        · rw [ite_eq_right hi2]; by_cases hj1 : j.1 = k
          · rw [ite_eq_left hj1]; exact (hb_other ⟨i.1, hnxt_len ▸ i.2⟩ hi1 hi2).1
          · rw [ite_eq_right hj1]; by_cases hj2 : j.1 = k + 1
            · rw [ite_eq_left hj2]; exact (hb_other ⟨i.1, hnxt_len ▸ i.2⟩ hi1 hi2).2
            · rw [ite_eq_right hj2]; simpa [Fin.ext_iff, show i.1 ≠ j.1 from fun h => hij (Fin.ext h)] using hor ⟨i.1, hnxt_len ▸ i.2⟩ ⟨j.1, hnxt_len ▸ j.2⟩
  · rw [hget i]; by_cases h1 : i.1 = k
    · rw [ite_eq_left h1]; exact hqu'
    · rw [ite_eq_right h1]; by_cases h2 : i.1 = k + 1
      · exact absurd h2 (by omega)
      · rw [ite_eq_right h2]; exact h1k ⟨i.1, hnxt_len ▸ i.2⟩ (show i.1 < k by omega)

private lemma orth_lastStep_inv {p q a0 fDeg : ℕ} [Fact p.Prime] {ops : FFOps q} {qMat : Matrix (Fin a0) (Fin a0) (Fin q)}
    (ρ : Fin q ≃ GaloisField p fDeg) (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    (Q : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg)) (hQeq : Q = quadFormOfMat ρ qMat)
    (es1 : List (Fin a0 → Fin q)) (hlen : es1.length = a0) (hpos : 0 < es1.length)
    (hor : ∀ i j : Fin es1.length, QuadraticMap.polarBilin Q (vecOf ρ es1[i.1]) (vecOf ρ es1[j.1]) = if i = j then 2 * Q (vecOf ρ es1[i.1]) else 0)
    (h1k : ∀ i : Fin es1.length, i.1 < a0 - 1 → Q (vecOf ρ es1[i.1]) = 1)
    (y d0 : Fin q) (hyd : ρ (evalQuadMat ops a0 qMat (es1[es1.length - 1]'(Nat.sub_lt hpos Nat.one_pos))) * (ρ y * ρ y) = ρ d0) :
    let r := es1.set (es1.length - 1) (vScale ops y (es1[es1.length - 1]'(Nat.sub_lt hpos Nat.one_pos)))
    r.length = a0 ∧ (∀ i j : Fin r.length, QuadraticMap.polarBilin Q (vecOf ρ r[i.1]) (vecOf ρ r[j.1]) = if i = j then 2 * Q (vecOf ρ r[i.1]) else 0) ∧
    (∀ i : Fin r.length, Q (vecOf ρ r[i.1]) = if i.1 + 1 = a0 then ρ d0 else 1) := by
  subst hQeq
  let last := es1[es1.length - 1]'(Nat.sub_lt hpos Nat.one_pos)
  have hyd' : ρ (evalQuadMat ops a0 qMat last) * (ρ y * ρ y) = ρ d0 := hyd
  rw [evalQuadMat_eq_Q h0 hadd hmul qMat last] at hyd'
  change quadFormOfMat ρ qMat (vecOf ρ last) * (ρ y * ρ y) = ρ d0 at hyd'
  have hqy : quadFormOfMat ρ qMat (vecOf ρ (vScale ops y last)) = ρ d0 := by
    rw [vecOf_vScale ρ hmul, QuadraticMap.map_smul, smul_eq_mul, mul_comm]; exact hyd'
  let r := es1.set (es1.length - 1) (vScale ops y last)
  have hrl : r.length = es1.length := List.length_set
  refine ⟨by rw [hrl, hlen], fun i j => ?_, fun i => ?_⟩
  · by_cases hij : i = j; · subst hij; rw [ite_eq_left rfl]; exact polar_self_eq _ _
    · rw [ite_eq_right hij]
      have hi_lt : i.1 < es1.length := Nat.lt_of_lt_of_eq i.2 hrl
      have hj_lt : j.1 < es1.length := Nat.lt_of_lt_of_eq j.2 hrl
      have hget : ∀ m : Fin r.length, r[m.1] = if m.1 = es1.length - 1 then vScale ops y last else es1[m.1]'(Nat.lt_of_lt_of_eq m.2 hrl) := fun m => by
        by_cases hm : m.1 = es1.length - 1
        · rw [ite_eq_left hm]; simp only [r, hm]; exact List.getElem_set_self (by rw [List.length_set]; exact Nat.sub_lt hpos Nat.one_pos)
        · rw [ite_eq_right hm]; exact List.getElem_set_ne (Ne.symm hm) _
      rw [hget i, hget j]
      by_cases hi : i.1 = es1.length - 1 <;> by_cases hj : j.1 = es1.length - 1
      · exact absurd (Fin.ext (hi.trans hj.symm)) hij
      · rw [ite_eq_left hi, ite_eq_right hj, vecOf_vScale ρ hmul, LinearMap.map_smul₂, smul_eq_mul]
        have h0' := hor ⟨es1.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ ⟨j.1, hj_lt⟩
        have hne : (⟨es1.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin es1.length) ≠ ⟨j.1, hj_lt⟩ := by simp [Fin.ext_iff, Ne.symm hj]
        rw [ite_eq_right hne] at h0'
        have h0'' : (QuadraticMap.polarBilin (quadFormOfMat ρ qMat)) (vecOf ρ last) (vecOf ρ (es1[j.1]'hj_lt)) = 0 := h0'
        rw [h0'', mul_zero]
      · rw [ite_eq_right hi, ite_eq_left hj, vecOf_vScale ρ hmul, map_smul, smul_eq_mul]
        have h0' := hor ⟨i.1, hi_lt⟩ ⟨es1.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
        have hne : (⟨i.1, hi_lt⟩ : Fin es1.length) ≠ ⟨es1.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by simp [Fin.ext_iff, hi]
        rw [ite_eq_right hne] at h0'
        have h0'' : (QuadraticMap.polarBilin (quadFormOfMat ρ qMat)) (vecOf ρ (es1[i.1]'hi_lt)) (vecOf ρ last) = 0 := h0'
        rw [h0'', mul_zero]
      · rw [ite_eq_right hi, ite_eq_right hj]
        have h0' := hor ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩
        have hne : (⟨i.1, hi_lt⟩ : Fin es1.length) ≠ ⟨j.1, hj_lt⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
        rw [ite_eq_right hne] at h0'; exact h0'
  · have hi_lt : i.1 < es1.length := Nat.lt_of_lt_of_eq i.2 hrl
    by_cases hi : i.1 = es1.length - 1
    · rw [show r[i.1] = vScale ops y last from by simp only [r, hi]; exact List.getElem_set_self (by rw [List.length_set]; exact Nat.sub_lt hpos Nat.one_pos), ite_eq_left (by omega), hqy]
    · rw [show r[i.1] = es1[i.1]'hi_lt from List.getElem_set_ne (Ne.symm hi) _, ite_eq_right (by omega)]
      have hi_lt' : i.1 < a0 := Nat.lt_of_lt_of_eq hi_lt hlen
      have hne' : i.1 ≠ a0 - 1 := fun h => hi (h.trans (congrArg (· - 1) hlen.symm))
      exact h1k ⟨i.1, hi_lt⟩ (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi_lt') hne')

theorem orthOddOrthoBasis?_spec {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : OrthCtx ℓ M) (hp2 : M.p ≠ 2) {δ₀ : Fin M.q} (hδ₀ : C.ρ δ₀ ≠ 0 ∧ ¬ IsSquare (C.ρ δ₀)) :
    (∃ res, orthOddOrthoBasis? M δ₀ = some res) ∧
    (∀ es d, orthOddOrthoBasis? M δ₀ = some (es, d) → es.length = M.a0 ∧ (d = M.ops.one ∨ d = δ₀) ∧
      (∀ i j : Fin es.length, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ es[i.1]) (vecOf C.ρ es[j.1]) =
        if i = j then 2 * quadFormOfMat C.ρ M.qMat (vecOf C.ρ es[i.1]) else 0) ∧
      (∀ i : Fin es.length, quadFormOfMat C.ρ M.qMat (vecOf C.ρ es[i.1]) = if i.1 + 1 = M.a0 then C.ρ d else 1)) := by
  let K := GaloisField M.p M.fDeg; let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  let two := M.ops.add M.ops.one M.ops.one; have htwoK : C.ρ two = 2 := by rw [C.hadd, C.h1, one_add_one_eq_two]
  have htwoNe : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) (Fact.out : M.p.Prime).ne_one).1
    ((CharP.cast_eq_zero_iff K M.p 2).1 h)).symm
  let orthoFn := fun (acc : List (Fin M.a0 → Fin M.q)) (_ : ℕ) =>
    ((List.finRange f.natDegree).findSome? fun x =>
      let v := acc.foldl (fun w ei => vSub M.ops w (vScale M.ops (ffDiv M.ops (ffPolarBilin M.ops M.qMat ei w) (M.ops.mul two (evalQuadMat M.ops M.a0 M.qMat ei))) ei)) (M.coord x)
      if evalQuadMat M.ops M.a0 M.qMat v != M.ops.zero then some v else none).map fun enew => acc ++ [enew]
  let invO (k : ℕ) (acc : List (Fin M.a0 → Fin M.q)) : Prop :=
    acc.length = k ∧ (∀ i : Fin acc.length, Q (vecOf C.ρ acc[i.1]) ≠ 0) ∧
    (∀ i j : Fin acc.length, B (vecOf C.ρ acc[i.1]) (vecOf C.ρ acc[j.1]) = if i = j then 2 * Q (vecOf C.ρ acc[i.1]) else 0)
  have horth_fold_perp : ∀ (l : List (Fin M.a0 → Fin M.q)) (w0 : Fin M.a0 → Fin M.q),
      (∀ i : Fin l.length, Q (vecOf C.ρ l[i.1]) ≠ 0) →
      (∀ i j : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ l[j.1]) = if i = j then 2 * Q (vecOf C.ρ l[i.1]) else 0) →
      ∀ i : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ (l.foldl (fun w ei =>
        vSub M.ops w (vScale M.ops (ffDiv M.ops (ffPolarBilin M.ops M.qMat ei w) (M.ops.mul two (evalQuadMat M.ops M.a0 M.qMat ei))) ei)) w0)) = 0 := by
    intro l; induction l using List.reverseRecOn with | nil => intro _ _ _ i; exact absurd i.2 (Nat.not_lt_zero _) | append_singleton l e ih =>
      intro w0 hqn hor; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; set w1 := l.foldl _ w0
      have hw1 := ih w0 (fun i => by simpa using hqn ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt i.2) (by simp)⟩)
        (fun i j => by
          have hij := hor ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt i.2) (by simp)⟩ ⟨j.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.2) (by simp)⟩
          simpa [Fin.ext_iff] using hij)
      have hqe : Q (vecOf C.ρ e) ≠ 0 := by simpa using hqn ⟨l.length, by simp⟩
      have hee : B (vecOf C.ρ e) (vecOf C.ρ e) = 2 * Q (vecOf C.ρ e) := by simpa using hor ⟨l.length, by simp⟩ ⟨l.length, by simp⟩
      have hden : C.ρ (M.ops.mul two (evalQuadMat M.ops M.a0 M.qMat e)) = 2 * Q (vecOf C.ρ e) := by
        rw [C.hmul, htwoK, evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat e]; rfl
      intro i; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi
      · have hle : B (vecOf C.ρ l[i.1]) (vecOf C.ρ e) = 0 := by
          have h0 := hor ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt hi) (by simp)⟩
            ⟨l.length, Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (by simp)⟩
          simp only [List.getElem_append_left hi, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at h0
          exact h0.trans (ite_eq_right (fun h => Nat.ne_of_lt hi (congrArg Fin.val h)))
        have hwi : B (vecOf C.ρ l[i.1]) (vecOf C.ρ w1) = 0 := hw1 ⟨i.1, hi⟩
        rw [List.getElem_append_left hi, vecOf_vSub C.ρ C.h0 C.hadd, vecOf_vScale C.ρ C.hmul, map_sub, map_smul, smul_eq_mul, hwi, hle, mul_zero, sub_zero]
      · have hi_eq : (l ++ [e])[i.1] = e := by simp [hi]
        have hBew : C.ρ (ffPolarBilin M.ops M.qMat e w1) = B (vecOf C.ρ e) (vecOf C.ρ w1) :=
          ffPolarBilin_eq C.h0 C.hadd C.hmul M.qMat e w1
        rw [hi_eq, vecOf_vSub C.ρ C.h0 C.hadd, vecOf_vScale C.ρ C.hmul, map_sub, map_smul, smul_eq_mul,
          ffDiv_eq C.ρ C.h1 C.hmul (hden ▸ mul_ne_zero htwoNe hqe), hBew, hden, hee]
        field_simp [htwoNe, hqe]; ring
  have hstepO_sound : ∀ k acc a acc', invO k acc → orthoFn acc a = some acc' → invO (k + 1) acc' := by
    intro k acc a acc' ⟨hlen, hqn, hor⟩ hs; simp only [orthoFn, Option.map_eq_some_iff] at hs; rcases hs with ⟨enew, hcand, rfl⟩
    obtain ⟨x, _, hx⟩ := (findSome?_spec (List.finRange f.natDegree) _).2 enew hcand
    by_cases hqv : (evalQuadMat M.ops M.a0 M.qMat (acc.foldl (fun w ei =>
        vSub M.ops w (vScale M.ops (ffDiv M.ops (ffPolarBilin M.ops M.qMat ei w) (M.ops.mul two (evalQuadMat M.ops M.a0 M.qMat ei))) ei)) (M.coord x)) != M.ops.zero) = true
    · rw [ite_eq_left hqv] at hx; have hx_eq := Option.some.inj hx
      have hQe : C.ρ (evalQuadMat M.ops M.a0 M.qMat enew) = Q (vecOf C.ρ enew) := evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat enew
      have hqne : Q (vecOf C.ρ enew) ≠ 0 := fun h => bne_iff_ne.1 hqv (C.ρ.injective (by rw [hx_eq, hQe, h, C.h0]))
      have hp := horth_fold_perp acc (M.coord x) hqn hor
      have h_enew_eq : vecOf C.ρ enew = vecOf C.ρ (acc.foldl (fun w ei => vSub M.ops w (vScale M.ops (ffDiv M.ops (ffPolarBilin M.ops M.qMat ei w) (M.ops.mul two (evalQuadMat M.ops M.a0 M.qMat ei))) ei)) (M.coord x)) := by rw [← hx_eq]
      refine ⟨by simp [hlen], fun i => ?_, fun i j => ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi
        · simpa [List.getElem_append_left hi] using hqn ⟨i.1, hi⟩
        · simpa [hi] using hqne
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi <;> rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using j.2)) with hj | hj
        · simpa [List.getElem_append_left hi, List.getElem_append_left hj, Fin.ext_iff] using hor ⟨i.1, hi⟩ ⟨j.1, hj⟩
        · rw [ite_eq_right (fun h => by subst h; omega), List.getElem_append_left hi, show (acc ++ [enew])[j.1] = enew by simp [hj], h_enew_eq]
          exact hp ⟨i.1, hi⟩
        · have hj_eq : (acc ++ [enew])[j.1] = acc[j.1] := List.getElem_append_left hj
          have hi_eq : (acc ++ [enew])[i.1] = enew := by simp [hi]
          rw [ite_eq_right (fun h => by subst h; omega), hj_eq, hi_eq, h_enew_eq]
          exact (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans
            ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (hp ⟨j.1, hj⟩)))
        · rw [ite_eq_left (Fin.ext (hi.trans hj.symm)), show (acc ++ [enew])[i.1] = enew by simp [hi], show (acc ++ [enew])[j.1] = enew by simp [hj]]
          change QuadraticMap.polarBilin Q _ _ = _; exact polar_self_eq Q _
    · rw [ite_eq_right hqv] at hx; cases hx
  have hstepO_ex : ∀ acc, acc.length < M.a0 → invO acc.length acc → ∃ acc', orthoFn acc 0 = some acc' ∧ invO (acc.length + 1) acc' := by
    intro acc hlt ⟨_, hqn, hor⟩
    have hlen_m : (acc.map (vecOf C.ρ)).length = acc.length := List.length_map _
    obtain ⟨v0, hv0p, hv0n⟩ := orth_perp_exists C.hQnd htwoNe (acc.map (vecOf C.ρ))
      (fun i j => by
        have hij := hor ⟨i.1, hlen_m ▸ i.2⟩ ⟨j.1, hlen_m ▸ j.2⟩
        change QuadraticMap.polarBilin Q _ _ = _ at hij
        simpa [Fin.ext_iff] using hij)
      (fun i => by simpa using hqn ⟨i.1, hlen_m ▸ i.2⟩) (by simpa [Module.finrank_fin_fun] using hlt)
    let x := C.ι.symm v0; have hcx : vecOf C.ρ (M.coord x) = v0 := funext fun j => by change C.ρ (M.coord x j) = v0 j; rw [← C.hι x j]; simp [x]
    have hfold_id : ∀ (l : List (Fin M.a0 → Fin M.q)) (w0 : Fin M.a0 → Fin M.q), (∀ i : Fin l.length, Q (vecOf C.ρ l[i.1]) ≠ 0) →
        (∀ i : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ w0) = 0) →
        l.foldl (fun w ei => vSub M.ops w (vScale M.ops (ffDiv M.ops (ffPolarBilin M.ops M.qMat ei w) (M.ops.mul two (evalQuadMat M.ops M.a0 M.qMat ei))) ei)) w0 = w0 := by
      intro l; induction l with | nil => intro _ _ _; rfl | cons e ls ih =>
        intro w0 hq0 hb0; rw [List.foldl_cons]
        have hd : C.ρ (M.ops.mul two (evalQuadMat M.ops M.a0 M.qMat e)) ≠ 0 := by
          rw [C.hmul, htwoK, evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat e]; exact mul_ne_zero htwoNe (hq0 ⟨0, by simp⟩)
        have hBe0 : C.ρ (ffPolarBilin M.ops M.qMat e w0) = B (vecOf C.ρ e) (vecOf C.ρ w0) :=
          ffPolarBilin_eq C.h0 C.hadd C.hmul M.qMat e w0
        have hdiv0 : ffDiv M.ops (ffPolarBilin M.ops M.qMat e w0) (M.ops.mul two (evalQuadMat M.ops M.a0 M.qMat e)) = M.ops.zero :=
          C.ρ.injective (by
            have h0b := hb0 ⟨0, by simp⟩; simp only [List.getElem_cons_zero] at h0b
            rw [ffDiv_eq C.ρ C.h1 C.hmul hd, hBe0, h0b, zero_div, C.h0])
        rw [hdiv0, (vecOf_inj C.ρ (by rw [vecOf_vSub C.ρ C.h0 C.hadd, vecOf_vScale C.ρ C.hmul, C.h0, zero_smul, sub_zero]) :
          vSub M.ops w0 (vScale M.ops M.ops.zero e) = w0)]
        exact ih w0 (fun i => hq0 ⟨i.1 + 1, by simp [i.2]⟩) (fun i => hb0 ⟨i.1 + 1, by simp [i.2]⟩)
    have hvid := hfold_id acc (M.coord x) hqn fun i => by
      have hi := hv0p ⟨i.1, by simp [i.2]⟩
      simp only [List.getElem_map] at hi; rw [hcx]; exact hi
    have hQx : C.ρ (evalQuadMat M.ops M.a0 M.qMat (M.coord x)) = Q (vecOf C.ρ (M.coord x)) :=
      evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat (M.coord x)
    have hq_ne : (evalQuadMat M.ops M.a0 M.qMat (M.coord x) != M.ops.zero) = true := bne_iff_ne.2 fun h =>
      hv0n (by rw [← hcx, ← hQx, h, C.h0])
    have hex_some : (orthoFn acc 0).isSome := by
      cases hc : orthoFn acc 0 with
      | some _ => rfl
      | none =>
          simp only [orthoFn, Option.map_eq_none_iff] at hc
          have hnone := (findSome?_spec (List.finRange f.natDegree) _).1 hc x (List.mem_finRange x)
          rw [hvid, hq_ne] at hnone; cases hnone
    obtain ⟨acc', hs⟩ := Option.isSome_iff_exists.1 hex_some
    exact ⟨acc', hs, hstepO_sound acc.length acc 0 acc' ⟨rfl, hqn, hor⟩ hs⟩
  let stepNorm := fun (cur : List (Fin M.a0 → Fin M.q)) (idx : ℕ) =>
    if h : idx + 1 < cur.length then
      let u := cur[idx]'(Nat.lt_of_succ_lt h); let v := cur[idx + 1]'h
      (ffSumSqRep? M.q M.ops (evalQuadMat M.ops M.a0 M.qMat u) (evalQuadMat M.ops M.a0 M.qMat v) M.ops.one).map fun (a, b) =>
        (cur.set idx (vAdd M.ops (vScale M.ops a u) (vScale M.ops b v))).set (idx + 1)
          (vAdd M.ops (vScale M.ops (ffNeg M.ops (M.ops.mul b (evalQuadMat M.ops M.a0 M.qMat v))) u) (vScale M.ops (M.ops.mul a (evalQuadMat M.ops M.a0 M.qMat u)) v))
    else none
  let invN (k : ℕ) (cur : List (Fin M.a0 → Fin M.q)) : Prop := invO cur.length cur ∧ cur.length = M.a0 ∧ ∀ i : Fin cur.length, i.1 < k → Q (vecOf C.ρ cur[i.1]) = 1
  have hQcomb : ∀ (c d : K) (u v : Fin M.a0 → K), B u v = 0 → Q (c • u + d • v) = c ^ 2 * Q u + d ^ 2 * Q v := fun c d u v huv => by
    have := QuadraticMap.map_add Q (c • u) (d • v)
    rw [← QuadraticMap.polarBilin_apply_apply Q (c • u) (d • v), QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul] at this
    have hsm : QuadraticMap.polarBilin Q (c • u) (d • v) = c * d * QuadraticMap.polarBilin Q u v := by
      rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    change QuadraticMap.polarBilin Q u v = 0 at huv
    rw [hsm, huv, mul_zero, add_zero] at this; rw [sq, sq]; exact this
  have hstepN : ∀ k cur, k < M.a0 - 1 → invN k cur →
      (∃ cur', stepNorm cur k = some cur' ∧ invN (k + 1) cur') ∧ (∀ cur', stepNorm cur k = some cur' → invN (k + 1) cur') := by
    intro k cur hk ⟨⟨_, hqn, hor⟩, hlen, h1k⟩; have hlt : k + 1 < cur.length := by omega
    let u := cur[k]'(by omega); let v := cur[k + 1]'hlt
    have hqu : Q (vecOf C.ρ u) ≠ 0 := hqn ⟨k, by omega⟩; have hqv : Q (vecOf C.ρ v) ≠ 0 := hqn ⟨k + 1, hlt⟩
    have huv : B (vecOf C.ρ u) (vecOf C.ρ v) = 0 := by simpa [Fin.ext_iff] using hor ⟨k, by omega⟩ ⟨k + 1, hlt⟩
    have hnorm_calc : ∀ a b : Fin M.q, C.ρ (evalQuadMat M.ops M.a0 M.qMat u) * C.ρ a ^ 2 + C.ρ (evalQuadMat M.ops M.a0 M.qMat v) * C.ρ b ^ 2 = C.ρ M.ops.one →
        let u' := vAdd M.ops (vScale M.ops a u) (vScale M.ops b v)
        let v' := vAdd M.ops (vScale M.ops (ffNeg M.ops (M.ops.mul b (evalQuadMat M.ops M.a0 M.qMat v))) u) (vScale M.ops (M.ops.mul a (evalQuadMat M.ops M.a0 M.qMat u)) v)
        invN (k + 1) ((cur.set k u').set (k + 1) v') := fun a b hab => by
      have hQu_eq : C.ρ (evalQuadMat M.ops M.a0 M.qMat u) = Q (vecOf C.ρ u) := evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat u
      have hQv_eq : C.ρ (evalQuadMat M.ops M.a0 M.qMat v) = Q (vecOf C.ρ v) := evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat v
      rw [hQu_eq, hQv_eq, C.h1] at hab
      let u' := vAdd M.ops (vScale M.ops a u) (vScale M.ops b v)
      let v' := vAdd M.ops (vScale M.ops (ffNeg M.ops (M.ops.mul b (evalQuadMat M.ops M.a0 M.qMat v))) u) (vScale M.ops (M.ops.mul a (evalQuadMat M.ops M.a0 M.qMat u)) v)
      have hu' : vecOf C.ρ u' = C.ρ a • vecOf C.ρ u + C.ρ b • vecOf C.ρ v := by rw [vecOf_vAdd C.ρ C.hadd, vecOf_vScale C.ρ C.hmul, vecOf_vScale C.ρ C.hmul]
      have hv' : vecOf C.ρ v' = (-(C.ρ b * Q (vecOf C.ρ v))) • vecOf C.ρ u + (C.ρ a * Q (vecOf C.ρ u)) • vecOf C.ρ v := by
        rw [vecOf_vAdd C.ρ C.hadd, vecOf_vScale C.ρ C.hmul, vecOf_vScale C.ρ C.hmul, ffNeg_eq C.ρ C.h0 C.hadd, C.hmul, C.hmul, hQu_eq, hQv_eq]
      have hqu' : Q (vecOf C.ρ u') = 1 := by rw [hu', hQcomb _ _ _ _ huv]; linear_combination hab
      have hqv' : Q (vecOf C.ρ v') = Q (vecOf C.ρ u) * Q (vecOf C.ρ v) := by
        rw [hv', hQcomb _ _ _ _ huv]
        calc _ = Q (vecOf C.ρ u) * Q (vecOf C.ρ v) * (Q (vecOf C.ρ u) * C.ρ a ^ 2 + Q (vecOf C.ρ v) * C.ρ b ^ 2) := by ring
          _ = _ := by rw [hab, mul_one]
      have huv' : B (vecOf C.ρ u') (vecOf C.ρ v') = 0 := by
        rw [hu', hv']
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, huv,
          show B (vecOf C.ρ v) (vecOf C.ρ u) = B (vecOf C.ρ u) (vecOf C.ρ v) from (QuadraticMap.polarBilin_apply_apply Q _ _).trans
            ((QuadraticMap.polar_comm Q _ _).trans (QuadraticMap.polarBilin_apply_apply Q _ _).symm)]
        rw [polar_self_eq, polar_self_eq]; ring
      obtain ⟨hl, hq', ho', hk'⟩ := orth_stepNorm_inv C.ρ Q k cur hlt hqn hor h1k u' v' (C.ρ a) (C.ρ b) (-(C.ρ b * Q (vecOf C.ρ v))) (C.ρ a * Q (vecOf C.ρ u)) hu' hv' hqu' hqv' huv'
      exact ⟨⟨rfl, hq', ho'⟩, hl.trans hlen, hk'⟩
    constructor
    · obtain ⟨a, b, hab_some, hab_eq⟩ := ffSumSqRep?_exists C.hfDeg C.hq hp2 C.ρ C.hadd C.hmul
        (by rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat u]; exact hqu) (by rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat v]; exact hqv) M.ops.one
      exact ⟨_, by simp only [stepNorm, dite_eq_left hlt]; exact by dsimp only [u, v] at hab_some ⊢; rw [hab_some]; rfl, hnorm_calc a b hab_eq⟩
    · intro cur' hs; simp only [stepNorm, dite_eq_left hlt, Option.map_eq_some_iff] at hs; rcases hs with ⟨⟨a, b⟩, hab_some, rfl⟩
      obtain ⟨_, _, hinner⟩ := (findSome?_spec (List.finRange M.q) _).2 (a, b) hab_some
      obtain ⟨_, _, hy⟩ := (findSome?_spec (List.finRange M.q) _).2 (a, b) hinner; split_ifs at hy with hPt; cases hy
      exact hnorm_calc a b (by simpa [C.hadd, C.hmul, ← sq] using congrArg C.ρ (beq_iff_eq.1 hPt))
  have hfoldN : ∀ m cur₀, m ≤ M.a0 - 1 → invN 0 cur₀ →
      (∃ cur', (List.range m).foldlM stepNorm cur₀ = some cur' ∧ invN m cur') ∧ (∀ cur', (List.range m).foldlM stepNorm cur₀ = some cur' → invN m cur') := by
    intro m; induction m with | zero => intro cur₀ _ h0; exact ⟨⟨cur₀, rfl, h0⟩, fun cur' h => by cases h; exact h0⟩ | succ m ih =>
      intro cur₀ hm h0; have ihm := ih cur₀ (by omega) h0
      rw [List.range_succ, List.foldlM_append]; simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
      constructor
      · obtain ⟨bm, hbm, hPm⟩ := ihm.1; obtain ⟨b', hb', hP'⟩ := (hstepN m bm (by omega) hPm).1; exact ⟨b', by simp [hbm, hb'], hP'⟩
      · intro cur' h
        cases hbm : (List.range m).foldlM stepNorm cur₀ with
        | none => simp [hbm] at h
        | some bm => simp [hbm] at h; exact (hstepN m bm (by omega) (ihm.2 bm hbm)).2 cur' h
  let lastStepFn (es1 : List (Fin M.a0 → Fin M.q)) :=
    if hpos : 0 < es1.length then
      let last := es1[es1.length - 1]'(Nat.sub_lt hpos Nat.one_pos); let ql := evalQuadMat M.ops M.a0 M.qMat last
      match (List.finRange M.q).find? fun y => M.ops.mul ql (M.ops.mul y y) == M.ops.one with
      | some y => some (es1.set (es1.length - 1) (vScale M.ops y last), M.ops.one)
      | none => ((List.finRange M.q).find? fun y => M.ops.mul ql (M.ops.mul y y) == δ₀).map fun y => (es1.set (es1.length - 1) (vScale M.ops y last), δ₀) else none
  have hlast_step : ∀ es1, invN (M.a0 - 1) es1 → (∃ res, lastStepFn es1 = some res) ∧ ∀ es d, lastStepFn es1 = some (es, d) →
      es.length = M.a0 ∧ (d = M.ops.one ∨ d = δ₀) ∧
      (∀ i j : Fin es.length, B (vecOf C.ρ es[i.1]) (vecOf C.ρ es[j.1]) = if i = j then 2 * Q (vecOf C.ρ es[i.1]) else 0) ∧
      (∀ i : Fin es.length, Q (vecOf C.ρ es[i.1]) = if i.1 + 1 = M.a0 then C.ρ d else 1) := by
    intro es1 ⟨⟨_, hqn, hor⟩, hlen, h1k⟩; have hpos : 0 < es1.length := by have := C.ha15; omega
    let last := es1[es1.length - 1]'(Nat.sub_lt hpos Nat.one_pos); have hql_ne := hqn ⟨es1.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
    constructor
    · dsimp only [lastStepFn]; rw [dite_eq_left hpos]
      cases hf1 : (List.finRange M.q).find? fun y => M.ops.mul (evalQuadMat M.ops M.a0 M.qMat last) (M.ops.mul y y) == M.ops.one with
      | some _ => exact ⟨_, rfl⟩
      | none =>
          have hql := evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat last
          change C.ρ (evalQuadMat M.ops M.a0 M.qMat last) = Q (vecOf C.ρ last) at hql
          have hnsq : ¬ IsSquare (Q (vecOf C.ρ last)) := fun ⟨z, hz⟩ => by
            have hiz : z ≠ 0 := fun h => hql_ne (by rw [hz, h, mul_zero])
            have hp1 := List.find?_eq_none.1 hf1 (C.ρ.symm z⁻¹) (List.mem_finRange _); simp only [beq_iff_eq] at hp1
            exact hp1 (C.ρ.injective (by rw [C.hmul, C.hmul, hql, C.h1, Equiv.apply_symm_apply, hz]; field_simp [hiz]))
          obtain ⟨w, hw⟩ := non_sq_div_isSquare C.hfDeg C.hq C.ρ C.h0 C.h1 C.hmul hql_ne hnsq hδ₀.2
          obtain ⟨y, hy, _⟩ := find?_finRange_some_of_ex
            (p := fun y => M.ops.mul (evalQuadMat M.ops M.a0 M.qMat last) (M.ops.mul y y) == δ₀) ⟨C.ρ.symm w, by
            rw [beq_iff_eq]; apply C.ρ.injective; rw [C.hmul, C.hmul, hql, Equiv.apply_symm_apply]
            have hql_ne' : Q (vecOf C.ρ last) ≠ 0 := hql_ne
            have hw' : C.ρ δ₀ / Q (vecOf C.ρ last) = w * w := hw
            have hmul_w : Q (vecOf C.ρ last) * (w * w) = C.ρ δ₀ := by rw [← hw', mul_div_cancel₀ _ hql_ne']
            exact hmul_w⟩
          rw [show es1[es1.length - 1] = last from rfl, hy]; exact ⟨_, rfl⟩
    · intro es d hd; dsimp only [lastStepFn] at hd; rw [dite_eq_left hpos] at hd
      cases hf1 : (List.finRange M.q).find? fun y => M.ops.mul (evalQuadMat M.ops M.a0 M.qMat last) (M.ops.mul y y) == M.ops.one with
      | some y =>
          rw [hf1] at hd; cases hd
          have h_ := List.find?_some hf1; rw [beq_iff_eq] at h_
          have hs := orth_lastStep_inv C.ρ C.h0 C.hadd C.hmul Q rfl es1 hlen hpos hor h1k y M.ops.one
            (by rw [← C.hmul, ← C.hmul]; exact congrArg C.ρ h_)
          exact ⟨hs.1, Or.inl rfl, hs.2⟩
      | none =>
          rw [hf1, Option.map_eq_some_iff] at hd; rcases hd with ⟨y, hy, heq⟩; cases heq
          have h_ := List.find?_some hy; rw [beq_iff_eq] at h_
          have hs := orth_lastStep_inv C.ρ C.h0 C.hadd C.hmul Q rfl es1 hlen hpos hor h1k y δ₀
            (by rw [← C.hmul, ← C.hmul]; exact congrArg C.ρ h_)
          exact ⟨hs.1, Or.inr rfl, hs.2⟩
  have heq_odd : orthOddOrthoBasis? M δ₀ = ((List.range M.a0).foldlM orthoFn []).bind
      (fun es0 => ((List.range (M.a0 - 1)).foldlM stepNorm es0).bind lastStepFn) := by
    unfold orthOddOrthoBasis?
    dsimp only
    congr 1
    · funext es0
      congr 1
      · funext es
        by_cases hpos : 0 < es.length
        · simp only [lastStepFn, dite_eq_left hpos]
          cases hf : (List.finRange M.q).find? (fun y => M.ops.mul (evalQuadMat M.ops M.a0 M.qMat (List.get es ⟨es.length - 1, Nat.sub_lt hpos Nat.one_pos⟩)) (M.ops.mul y y) == M.ops.one) with
          | some y => rfl
          | none => rfl
        · simp only [lastStepFn, dite_eq_right hpos]
  constructor
  · have hfoldO : ∀ (l : List ℕ) (acc : List (Fin M.a0 → Fin M.q)), acc.length + l.length ≤ M.a0 →
        invO acc.length acc → ∃ es, l.foldlM orthoFn acc = some es ∧ invO (acc.length + l.length) es := by
      intro l; induction l with | nil => intro acc _ hi; exact ⟨acc, rfl, hi⟩ | cons _ as ih =>
        intro acc hle hi; obtain ⟨acc', h1, hi'⟩ := hstepO_ex acc (by simp at hle; omega) hi
        obtain ⟨es, h2, hies⟩ := ih acc' (by simp [hi'.1] at hle ⊢; omega) (hi'.1 ▸ hi')
        have h1' : ∀ b, orthoFn acc b = some acc' := fun _ => h1
        exact ⟨es, by simp only [List.foldlM_cons, h1']; exact h2, by
          simp only [List.length_cons] at hle ⊢; rw [hi'.1] at hies
          rw [show acc.length + (as.length + 1) = acc.length + 1 + as.length from by omega]; exact hies⟩
    obtain ⟨es0, hes0, his0⟩ := hfoldO (List.range M.a0) [] (by simp) ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _)⟩
    simp only [List.length_nil, List.length_range, zero_add] at his0
    obtain ⟨es1, hes1, his1⟩ := (hfoldN (M.a0 - 1) es0 le_rfl ⟨by rw [his0.1]; exact his0, his0.1, fun i hi => by omega⟩).1
    obtain ⟨res, hres⟩ := (hlast_step es1 his1).1
    exact ⟨res, by rw [heq_odd, hes0]; simp only [Option.bind_some]; rw [hes1]; exact hres⟩
  · intro es d hd; rw [heq_odd] at hd; simp only [Option.bind_eq_some_iff] at hd; rcases hd with ⟨es0, hes0, es1, hes1, hlast⟩
    have his0 := option_foldlM_sound invO orthoFn hstepO_sound (List.range M.a0) 0 [] es0 ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _)⟩ hes0
    rw [zero_add, List.length_range] at his0
    exact (hlast_step es1 ((hfoldN (M.a0 - 1) es0 le_rfl ⟨by rw [his0.1]; exact his0, his0.1, fun i hi => by omega⟩).2 es1 hes1)).2 es d hlast

private def orthEvenPairStep {n : ℕ} (M : F3ClB1Model n)
    (e0 f0 : Fin M.a0 → Fin M.q) : Option ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)) :=
  let bef := ffPolarBilin M.ops M.qMat e0 f0
  let f1 := vScale M.ops (ffInv M.ops bef) f0
  if evalQuadMat M.ops M.a0 M.qMat e0 == M.ops.zero then
    some (e0, vSub M.ops f1 (vScale M.ops (evalQuadMat M.ops M.a0 M.qMat f1) e0))
  else match (List.finRange M.q).find? fun t => evalQuadMat M.ops M.a0 M.qMat (vAdd M.ops (vScale M.ops t e0) f1) == M.ops.zero with
    | some t => let e' := vAdd M.ops (vScale M.ops t e0) f1; some (e', vSub M.ops e0 (vScale M.ops (evalQuadMat M.ops M.a0 M.qMat e0) e'))
    | none => let sr := M.ops.pow (evalQuadMat M.ops M.a0 M.qMat e0) (M.q / 2); some (vScale M.ops (ffInv M.ops sr) e0, vScale M.ops sr f1)

private lemma orthEven_pair_inv {n p fDeg : ℕ} [Fact p.Prime] {M : F3ClB1Model n}
    (ρ : Fin M.q ≃ GaloisField p fDeg) (hp2 : p = 2) (hfDeg : 0 < fDeg) (hq : M.q = 2 ^ fDeg)
    (h0 : ρ M.ops.zero = 0) (h1 : ρ M.ops.one = 1) (hadd : ∀ x y, ρ (M.ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y)
    (Q : QuadraticForm (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg)) (hQeq : Q = quadFormOfMat ρ M.qMat)
    (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) (e0 f0 e f_v : Fin M.a0 → Fin M.q)
    (hp0 : ∀ i : Fin ps.length, QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].1) (vecOf ρ e0) = 0 ∧ QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].2) (vecOf ρ e0) = 0)
    (hp1 : ∀ i : Fin ps.length, QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].1) (vecOf ρ f0) = 0 ∧ QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].2) (vecOf ρ f0) = 0)
    (hbef_ne : ρ (ffPolarBilin M.ops M.qMat e0 f0) ≠ 0)
    (hx2 : orthEvenPairStep M e0 f0 = some (e, f_v)) :
    QuadraticMap.polarBilin Q (vecOf ρ e) (vecOf ρ f_v) = 1 ∧ (Q (vecOf ρ e) = 0 ∨ Q (vecOf ρ e) = 1) ∧ (Q (vecOf ρ e) = 0 → Q (vecOf ρ f_v) = 0) ∧
    (∀ i : Fin ps.length, QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].1) (vecOf ρ e) = 0 ∧ QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].2) (vecOf ρ e) = 0 ∧
      QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].1) (vecOf ρ f_v) = 0 ∧ QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].2) (vecOf ρ f_v) = 0) := by
  unfold orthEvenPairStep at hx2; dsimp only at hx2; subst hQeq
  let K := GaloisField p fDeg; let Q' := quadFormOfMat ρ M.qMat; let B := QuadraticMap.polarBilin Q'
  have hchar2 : CharP K 2 := ⟨fun n => by simpa [hp2] using CharP.cast_eq_zero_iff K p n⟩
  have h2eq0 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg_eq : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_right (by rw [← two_mul, h2eq0, zero_mul])).symm
  have hself0 : ∀ v : Fin M.a0 → K, B v v = 0 := fun v => by rw [show B = QuadraticMap.polarBilin Q' from rfl, polar_self_eq, h2eq0, zero_mul]
  have hQsub : ∀ u v : Fin M.a0 → K, Q' (u - v) = Q' u + Q' v + B u v := fun u v => by simpa [B, QuadraticMap.polarBilin_apply_apply, map_neg, hneg_eq, sub_eq_add_neg] using QuadraticMap.map_add Q' u (-v)
  let bef := ffPolarBilin M.ops M.qMat e0 f0; let f1 := vScale M.ops (ffInv M.ops bef) f0
  have hbf1 : B (vecOf ρ e0) (vecOf ρ f1) = 1 := by
    have hbe0 := ffPolarBilin_eq h0 hadd hmul M.qMat e0 f0
    change ρ bef = B (vecOf ρ e0) (vecOf ρ f0) at hbe0
    rw [show f1 = vScale M.ops (ffInv M.ops bef) f0 from rfl, vecOf_vScale ρ hmul, map_smul, smul_eq_mul, ffInv_eq ρ h1 hmul hbef_ne, ← hbe0, inv_mul_cancel₀ hbef_ne]
  have hsc0 : ∀ c (i : Fin ps.length), B (vecOf ρ ps[i.1].1) (vecOf ρ (vScale M.ops c e0)) = 0 ∧ B (vecOf ρ ps[i.1].2) (vecOf ρ (vScale M.ops c e0)) = 0 := fun c i =>
    ⟨by rw [vecOf_vScale ρ hmul, map_smul, smul_eq_mul, (hp0 i).1, mul_zero],
     by rw [vecOf_vScale ρ hmul, map_smul, smul_eq_mul, (hp0 i).2, mul_zero]⟩
  have hsc1 : ∀ c (i : Fin ps.length), B (vecOf ρ ps[i.1].1) (vecOf ρ (vScale M.ops c f0)) = 0 ∧ B (vecOf ρ ps[i.1].2) (vecOf ρ (vScale M.ops c f0)) = 0 := fun c i =>
    ⟨by rw [vecOf_vScale ρ hmul, map_smul, smul_eq_mul, (hp1 i).1, mul_zero],
     by rw [vecOf_vScale ρ hmul, map_smul, smul_eq_mul, (hp1 i).2, mul_zero]⟩
  have hf1p : ∀ (i : Fin ps.length), B (vecOf ρ ps[i.1].1) (vecOf ρ f1) = 0 ∧ B (vecOf ρ ps[i.1].2) (vecOf ρ f1) = 0 := fun i => hsc1 (ffInv M.ops bef) i
  by_cases hqe0 : (evalQuadMat M.ops M.a0 M.qMat e0 == M.ops.zero) = true
  · rw [ite_eq_left hqe0] at hx2; cases hx2
    have hqe0_eq := evalQuadMat_eq_Q h0 hadd hmul M.qMat e0
    change ρ (evalQuadMat M.ops M.a0 M.qMat e0) = Q' (vecOf ρ e0) at hqe0_eq
    have hqe : Q' (vecOf ρ e0) = 0 := by rw [← hqe0_eq, beq_iff_eq.1 hqe0, h0]
    have hqf1_eq := evalQuadMat_eq_Q h0 hadd hmul M.qMat f1
    change ρ (evalQuadMat M.ops M.a0 M.qMat f1) = Q' (vecOf ρ f1) at hqf1_eq
    have hbf1' : B (vecOf ρ f1) (vecOf ρ e0) = 1 :=
      (QuadraticMap.polarBilin_apply_apply Q' _ _).trans ((QuadraticMap.polar_comm Q' _ _).trans ((QuadraticMap.polarBilin_apply_apply Q' _ _).symm.trans hbf1))
    have hq_sc : Q' (vecOf ρ (vScale M.ops (evalQuadMat M.ops M.a0 M.qMat f1) e0)) = 0 := by
      rw [vecOf_vScale ρ hmul, QuadraticMap.map_smul, hqe, smul_eq_mul, mul_zero]
    have hB_sc : B (vecOf ρ f1) (vecOf ρ (vScale M.ops (evalQuadMat M.ops M.a0 M.qMat f1) e0)) = ρ (evalQuadMat M.ops M.a0 M.qMat f1) := by
      rw [show vecOf ρ (vScale M.ops (evalQuadMat M.ops M.a0 M.qMat f1) e0) = ρ (evalQuadMat M.ops M.a0 M.qMat f1) • vecOf ρ e0 from vecOf_vScale ρ hmul _ _, map_smul, smul_eq_mul, hbf1', mul_one]
    refine ⟨by rw [vecOf_vSub ρ h0 hadd, map_sub, show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl, hbf1, vecOf_vScale ρ hmul, map_smul, smul_eq_mul, hself0, mul_zero, sub_zero], Or.inl hqe, fun _ => by
      rw [vecOf_vSub ρ h0 hadd, hQsub, show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl, hq_sc, hB_sc, add_zero, hqf1_eq, ← two_mul, h2eq0, zero_mul],
      fun i => ⟨(hp0 i).1, (hp0 i).2,
        by rw [vecOf_vSub ρ h0 hadd, map_sub, show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl, (hf1p i).1, (hsc0 _ i).1, sub_zero],
        by rw [vecOf_vSub ρ h0 hadd, map_sub, show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl, (hf1p i).2, (hsc0 _ i).2, sub_zero]⟩⟩
  · rw [ite_eq_right hqe0] at hx2
    cases hft : (List.finRange M.q).find? (fun t => evalQuadMat M.ops M.a0 M.qMat (vAdd M.ops (vScale M.ops t e0) f1) == M.ops.zero) with
    | some t =>
        change (match (List.finRange M.q).find? (fun t => evalQuadMat M.ops M.a0 M.qMat (vAdd M.ops (vScale M.ops t e0) f1) == M.ops.zero) with | some t => _ | none => _) = some (e, f_v) at hx2
        rw [hft] at hx2; cases hx2
        have hqe'_eq := evalQuadMat_eq_Q h0 hadd hmul M.qMat (vAdd M.ops (vScale M.ops t e0) f1)
        change ρ (evalQuadMat M.ops M.a0 M.qMat (vAdd M.ops (vScale M.ops t e0) f1)) = Q' (vecOf ρ (vAdd M.ops (vScale M.ops t e0) f1)) at hqe'_eq
        have hft_eq := List.find?_some hft; rw [beq_iff_eq] at hft_eq
        have hqe' : Q' (vecOf ρ (vAdd M.ops (vScale M.ops t e0) f1)) = 0 := by rw [← hqe'_eq, hft_eq, h0]
        have hqe0_eq := evalQuadMat_eq_Q h0 hadd hmul M.qMat e0
        change ρ (evalQuadMat M.ops M.a0 M.qMat e0) = Q' (vecOf ρ e0) at hqe0_eq
        have hbe' : B (vecOf ρ e0) (vecOf ρ (vAdd M.ops (vScale M.ops t e0) f1)) = 1 := by
          rw [vecOf_vAdd ρ hadd, map_add, hbf1, vecOf_vScale ρ hmul, map_smul, smul_eq_mul, hself0, mul_zero, zero_add]
        have he'p : ∀ (i : Fin ps.length), B (vecOf ρ ps[i.1].1) (vecOf ρ (vAdd M.ops (vScale M.ops t e0) f1)) = 0 ∧ B (vecOf ρ ps[i.1].2) (vecOf ρ (vAdd M.ops (vScale M.ops t e0) f1)) = 0 := fun i =>
          ⟨by rw [vecOf_vAdd ρ hadd, map_add, (hsc0 t i).1, (hf1p i).1, zero_add],
           by rw [vecOf_vAdd ρ hadd, map_add, (hsc0 t i).2, (hf1p i).2, zero_add]⟩
        have hq_sc' : Q' (vecOf ρ (vScale M.ops (evalQuadMat M.ops M.a0 M.qMat e0) (vAdd M.ops (vScale M.ops t e0) f1))) = 0 := by
          rw [vecOf_vScale ρ hmul, QuadraticMap.map_smul, hqe', smul_eq_mul, mul_zero]
        have hB_sc' : B (vecOf ρ e0) (vecOf ρ (vScale M.ops (evalQuadMat M.ops M.a0 M.qMat e0) (vAdd M.ops (vScale M.ops t e0) f1))) = ρ (evalQuadMat M.ops M.a0 M.qMat e0) := by
          rw [vecOf_vScale ρ hmul, map_smul, smul_eq_mul, hbe', mul_one]
        refine ⟨by rw [show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl, vecOf_vSub ρ h0 hadd, map_sub,
            QuadraticMap.polarBilin_apply_apply Q' _ (vecOf ρ e0), QuadraticMap.polar_comm Q',
            ← QuadraticMap.polarBilin_apply_apply Q' (vecOf ρ e0), hbe', vecOf_vScale ρ hmul, map_smul, smul_eq_mul, hself0, mul_zero, sub_zero],
          Or.inl hqe', fun _ => by rw [show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl,
            vecOf_vSub ρ h0 hadd, hQsub, hq_sc', hB_sc', add_zero, hqe0_eq, ← two_mul, h2eq0, zero_mul],
          fun i => ⟨(he'p i).1, (he'p i).2,
            by rw [show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl, vecOf_vSub ρ h0 hadd, map_sub, (hp0 i).1,
                 vecOf_vScale ρ hmul, map_smul, smul_eq_mul, (he'p i).1, mul_zero, sub_zero],
            by rw [show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl, vecOf_vSub ρ h0 hadd, map_sub, (hp0 i).2,
                 vecOf_vScale ρ hmul, map_smul, smul_eq_mul, (he'p i).2, mul_zero, sub_zero]⟩⟩
    | none =>
        change (match (List.finRange M.q).find? (fun t => evalQuadMat M.ops M.a0 M.qMat (vAdd M.ops (vScale M.ops t e0) f1) == M.ops.zero) with | some t => _ | none => _) = some (e, f_v) at hx2
        rw [hft] at hx2; cases hx2; let sr := M.ops.pow (evalQuadMat M.ops M.a0 M.qMat e0) (M.q / 2)
        have hqe0_eq := evalQuadMat_eq_Q h0 hadd hmul M.qMat e0
        change ρ (evalQuadMat M.ops M.a0 M.qMat e0) = Q' (vecOf ρ e0) at hqe0_eq
        have hqe0_ne : Q' (vecOf ρ e0) ≠ 0 := fun h => hqe0 (beq_iff_eq.2 (ρ.injective (by rw [hqe0_eq, h, h0])))
        have hsr_sq : ρ sr ^ 2 = Q' (vecOf ρ e0) := by
          rw [show ρ sr = (Q' (vecOf ρ e0)) ^ (M.q / 2) from by rw [show sr = M.ops.pow (evalQuadMat M.ops M.a0 M.qMat e0) (M.q / 2) from rfl, ffPow_eq ρ h1 hmul, hqe0_eq], ← pow_mul]
          have hq_even : 2 * (M.q / 2) = M.q := Nat.mul_div_cancel' (by rw [hq]; exact dvd_pow_self 2 hfDeg.ne')
          let instF : Fintype K := Fintype.ofFinite K
          have hcard : @Fintype.card K instF = M.q := by rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg hfDeg.ne', hp2, ← hq]
          have hpc := @FiniteField.pow_card K _ instF (Q' (vecOf ρ e0))
          rw [hcard] at hpc; rw [mul_comm, hq_even, hpc]
        have hsr_ne : ρ sr ≠ 0 := fun h => hqe0_ne (by rw [← hsr_sq, h]; ring)
        have hq1 : Q' (vecOf ρ (vScale M.ops (ffInv M.ops sr) e0)) = 1 := by
          rw [vecOf_vScale ρ hmul, QuadraticMap.map_smul, smul_eq_mul, ffInv_eq ρ h1 hmul hsr_ne, ← hsr_sq]; field_simp [hsr_ne]
        refine ⟨by rw [show M.ops.pow (evalQuadMat M.ops M.a0 M.qMat e0) (M.q / 2) = sr from rfl, vecOf_vScale ρ hmul, vecOf_vScale ρ hmul, map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul, ffInv_eq ρ h1 hmul hsr_ne,
            show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl, hbf1]; field_simp [hsr_ne],
          Or.inr hq1, fun h => absurd (hq1.symm.trans h) one_ne_zero, fun i => ⟨(hsc0 _ i).1, (hsc0 _ i).2,
            by rw [vecOf_vScale ρ hmul, map_smul, smul_eq_mul, show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl, (hf1p i).1, mul_zero],
            by rw [vecOf_vScale ρ hmul, map_smul, smul_eq_mul, show vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat e0 f0)) f0 = f1 from rfl, (hf1p i).2, mul_zero]⟩⟩

private def orthEvenProjPerp {n : ℕ} (M : F3ClB1Model n)
    (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) (v0 : Fin M.a0 → Fin M.q) : Fin M.a0 → Fin M.q :=
  ps.foldl (fun w (e, f) => vSub M.ops w (vAdd M.ops (vScale M.ops (ffPolarBilin M.ops M.qMat f w) e) (vScale M.ops (ffPolarBilin M.ops M.qMat e w) f))) v0

private def orthEvenStepPair? {n : ℕ} (M : F3ClB1Model n) (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) :
    Option ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)) :=
  (List.finRange n).findSome? fun x1 =>
    let e0 := orthEvenProjPerp M ps (M.coord x1)
    if e0 == vZero M.ops M.a0 then none else (List.finRange n).findSome? fun x2 =>
      let f0 := orthEvenProjPerp M ps (M.coord x2); let bef := ffPolarBilin M.ops M.qMat e0 f0
      if bef == M.ops.zero then none else orthEvenPairStep M e0 f0

private def orthEvenStepP {n : ℕ} (M : F3ClB1Model n) (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) (_ : ℕ) :
    Option (List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) :=
  (orthEvenStepPair? M ps).map fun p => ps ++ [p]

private lemma orthEvenBasis_eq_foldlM {n : ℕ} (M : F3ClB1Model n) :
    orthEvenBasis? M = (List.range (M.a0 / 2)).foldlM (orthEvenStepP M) [] := by
  unfold orthEvenBasis?
  exact list_foldlM_congr (fun ps a => rfl) _ _

private lemma orthEven_projPerp {n p fDeg : ℕ} [Fact p.Prime] {M : F3ClB1Model n}
    (ρ : Fin M.q ≃ GaloisField p fDeg) (hp2 : p = 2)
    (h0 : ρ M.ops.zero = 0) (hadd : ∀ x y, ρ (M.ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y)
    (Q : QuadraticForm (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg)) (hQeq : Q = quadFormOfMat ρ M.qMat)
    (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) (w0 : Fin M.a0 → Fin M.q)
    (hp_hyp : ∀ i : Fin ps.length, QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].1) (vecOf ρ ps[i.1].2) = 1)
    (hp_orth : ∀ i j : Fin ps.length, i ≠ j →
      QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].1) (vecOf ρ ps[j.1].1) = 0 ∧
      QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].1) (vecOf ρ ps[j.1].2) = 0 ∧
      QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].2) (vecOf ρ ps[j.1].2) = 0) :
    (∀ i : Fin ps.length, QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].1) (vecOf ρ (orthEvenProjPerp M ps w0)) = 0 ∧
      QuadraticMap.polarBilin Q (vecOf ρ ps[i.1].2) (vecOf ρ (orthEvenProjPerp M ps w0)) = 0) ∧
    (vecOf ρ w0 - vecOf ρ (orthEvenProjPerp M ps w0)) ∈ Submodule.span (GaloisField p fDeg)
      ((@List.toFinset _ (Classical.decEq _) (ps.flatMap fun p => [vecOf ρ p.1, vecOf ρ p.2]) : Finset _) : Set (Fin M.a0 → GaloisField p fDeg)) := by
  classical
  subst hQeq
  let K := GaloisField p fDeg; let Q' := quadFormOfMat ρ M.qMat; let B := QuadraticMap.polarBilin Q'
  have hchar2 : CharP K 2 := ⟨fun n => by simpa [hp2] using CharP.cast_eq_zero_iff K p n⟩
  have h2eq0 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hself0 : ∀ v : Fin M.a0 → K, B v v = 0 := fun v => by rw [show B = QuadraticMap.polarBilin Q' from rfl, polar_self_eq, h2eq0, zero_mul]
  have hBsub : ∀ u v w : Fin M.a0 → K, B u (v - w) = B u v - B u w := fun u v w => map_sub (B u) v w
  have hBadd : ∀ u v w : Fin M.a0 → K, B u (v + w) = B u v + B u w := fun u v w => map_add (B u) v w
  have hBsmul : ∀ u (c : K) (v : Fin M.a0 → K), B u (c • v) = c * B u v := fun u c v => by rw [map_smul, smul_eq_mul]
  induction ps using List.reverseRecOn with
  | nil => exact ⟨fun i => absurd i.2 (Nat.not_lt_zero _), by simp [orthEvenProjPerp]⟩
  | append_singleton ps p ih =>
      have hlt_s : ∀ m, m < ps.length → m < (ps ++ [p]).length := fun m hm => by rw [List.length_append, List.length_singleton]; omega
      have hlt_l : ps.length < (ps ++ [p]).length := by simp
      obtain ⟨ihp, ihspan⟩ := ih
        (fun i => by have h := hp_hyp ⟨i.1, hlt_s i.1 i.2⟩; rw [List.getElem_append_left i.2] at h; exact h)
        (fun i j hij => by
          have h := hp_orth ⟨i.1, hlt_s i.1 i.2⟩ ⟨j.1, hlt_s j.1 j.2⟩ (fun he => hij (Fin.ext (Fin.mk.inj he)))
          rw [List.getElem_append_left i.2, List.getElem_append_left j.2] at h; exact h)
      have hpf : B (vecOf ρ p.1) (vecOf ρ p.2) = 1 := by
        have h := hp_hyp ⟨ps.length, hlt_l⟩; rw [show (ps ++ [p])[ps.length] = p from by simp] at h; exact h
      have hpe : ∀ i : Fin ps.length, B (vecOf ρ ps[i.1].1) (vecOf ρ p.1) = 0 ∧
          B (vecOf ρ ps[i.1].1) (vecOf ρ p.2) = 0 ∧ B (vecOf ρ ps[i.1].2) (vecOf ρ p.2) = 0 := fun i => by
        have h := hp_orth ⟨i.1, hlt_s i.1 i.2⟩ ⟨ps.length, hlt_l⟩ (by simp [Fin.ext_iff, Nat.ne_of_lt i.2])
        simp only [List.getElem_append_left i.2, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at h
        exact h
      set w1 := orthEvenProjPerp M ps w0
      have hw_step : vecOf ρ (orthEvenProjPerp M (ps ++ [p]) w0) = vecOf ρ w1 - (B (vecOf ρ p.2) (vecOf ρ w1) • vecOf ρ p.1 + B (vecOf ρ p.1) (vecOf ρ w1) • vecOf ρ p.2) := by
        have hfp2 := ffPolarBilin_eq h0 hadd hmul M.qMat p.2 w1; have hfp1 := ffPolarBilin_eq h0 hadd hmul M.qMat p.1 w1
        change ρ _ = B (vecOf ρ p.2) (vecOf ρ w1) at hfp2; change ρ _ = B (vecOf ρ p.1) (vecOf ρ w1) at hfp1
        have hfold : orthEvenProjPerp M (ps ++ [p]) w0 =
            vSub M.ops w1 (vAdd M.ops (vScale M.ops (ffPolarBilin M.ops M.qMat p.2 w1) p.1) (vScale M.ops (ffPolarBilin M.ops M.qMat p.1 w1) p.2)) := by
          simp [orthEvenProjPerp, List.foldl_append, w1]
        rw [hfold, vecOf_vSub ρ h0 hadd, vecOf_vAdd ρ hadd, vecOf_vScale ρ hmul, vecOf_vScale ρ hmul, hfp2, hfp1]
      constructor
      · intro i; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi
        · rw [List.getElem_append_left hi, hw_step]
          have h03 : B (vecOf ρ ps[i.1].2) (vecOf ρ p.1) = 0 :=
            (QuadraticMap.polarBilin_apply_apply Q' _ _).trans ((QuadraticMap.polar_comm Q' _ _).trans
              ((QuadraticMap.polarBilin_apply_apply Q' _ _).symm.trans (by
                have h := (hp_orth ⟨ps.length, hlt_l⟩ ⟨i.1, hlt_s i.1 hi⟩ (by simp [Fin.ext_iff, Nat.ne_of_gt hi])).2.1
                simp only [List.getElem_append_left hi, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at h
                exact h)))
          have hb1 : B (vecOf ρ ps[i.1].1) (vecOf ρ w1) = 0 := (ihp ⟨i.1, hi⟩).1
          have hb2 : B (vecOf ρ ps[i.1].1) (vecOf ρ p.1) = 0 := (hpe ⟨i.1, hi⟩).1
          have hb3 : B (vecOf ρ ps[i.1].1) (vecOf ρ p.2) = 0 := (hpe ⟨i.1, hi⟩).2.1
          have hb4 : B (vecOf ρ ps[i.1].2) (vecOf ρ w1) = 0 := (ihp ⟨i.1, hi⟩).2
          have hb5 : B (vecOf ρ ps[i.1].2) (vecOf ρ p.2) = 0 := (hpe ⟨i.1, hi⟩).2.2
          refine ⟨?_, ?_⟩
          · rw [hBsub, hBadd, hBsmul, hBsmul, hb1, hb2, hb3]; ring
          · rw [hBsub, hBadd, hBsmul, hBsmul, hb4, h03, hb5]; ring
        · rw [show (ps ++ [p])[i.1] = p by simp [hi], hw_step]
          have hfp : B (vecOf ρ p.2) (vecOf ρ p.1) = 1 :=
            (QuadraticMap.polarBilin_apply_apply Q' _ _).trans ((QuadraticMap.polar_comm Q' _ _).trans
              ((QuadraticMap.polarBilin_apply_apply Q' _ _).symm.trans hpf))
          refine ⟨?_, ?_⟩
          · rw [hBsub, hBadd, hBsmul, hBsmul, hself0 (vecOf ρ p.1), hpf]; ring
          · rw [hBsub, hBadd, hBsmul, hBsmul, hself0 (vecOf ρ p.2), hfp]; ring
      · rw [show vecOf ρ w0 - vecOf ρ (orthEvenProjPerp M (ps ++ [p]) w0) = (vecOf ρ w0 - vecOf ρ w1) +
          (B (vecOf ρ p.2) (vecOf ρ w1) • vecOf ρ p.1 + B (vecOf ρ p.1) (vecOf ρ w1) • vecOf ρ p.2) from by rw [hw_step]; abel]
        refine Submodule.add_mem _ (Submodule.span_mono (fun y hy => ?_) ihspan) (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
        · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap] at hy ⊢; rcases hy with ⟨q0, hq, hqy⟩; exact ⟨q0, List.mem_append_left _ hq, hqy⟩
        · exact Submodule.subset_span (by
            simpa using (List.mem_flatMap.2 ⟨p, List.mem_append_right _ (List.mem_singleton_self _), by simp⟩ : vecOf ρ p.1 ∈ (ps ++ [p]).flatMap fun p => [vecOf ρ p.1, vecOf ρ p.2]))
        · exact Submodule.subset_span (by
            simpa using (List.mem_flatMap.2 ⟨p, List.mem_append_right _ (List.mem_singleton_self _), by simp⟩ : vecOf ρ p.2 ∈ (ps ++ [p]).flatMap fun p => [vecOf ρ p.1, vecOf ρ p.2]))

private lemma orthEven_mod2_eq_zero {p q a0 fDeg : ℕ} [Fact p.Prime] {qMat : Matrix (Fin a0) (Fin a0) (Fin q)}
    (ρ : Fin q ≃ GaloisField p fDeg) (hp2 : p = 2)
    (Q : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg)) (hQeq : Q = quadFormOfMat ρ qMat)
    (ps0 : List ((Fin a0 → Fin q) × (Fin a0 → Fin q))) (hlen0 : ps0.length = a0 / 2)
    (hp_hyp : ∀ i : Fin ps0.length, QuadraticMap.polarBilin Q (vecOf ρ ps0[i.1].1) (vecOf ρ ps0[i.1].2) = 1)
    (hp_orth : ∀ i j : Fin ps0.length, i ≠ j →
      QuadraticMap.polarBilin Q (vecOf ρ ps0[i.1].1) (vecOf ρ ps0[j.1].1) = 0 ∧
      QuadraticMap.polarBilin Q (vecOf ρ ps0[i.1].1) (vecOf ρ ps0[j.1].2) = 0 ∧
      QuadraticMap.polarBilin Q (vecOf ρ ps0[i.1].2) (vecOf ρ ps0[j.1].2) = 0)
    (hex : 2 * ps0.length < a0 →
      ∃ e0 f0 : Fin a0 → GaloisField p fDeg,
        (∀ i : Fin ps0.length, QuadraticMap.polarBilin Q (vecOf ρ ps0[i.1].1) e0 = 0 ∧
          QuadraticMap.polarBilin Q (vecOf ρ ps0[i.1].2) e0 = 0 ∧
          QuadraticMap.polarBilin Q (vecOf ρ ps0[i.1].1) f0 = 0 ∧
          QuadraticMap.polarBilin Q (vecOf ρ ps0[i.1].2) f0 = 0) ∧
        QuadraticMap.polarBilin Q e0 f0 ≠ 0) :
    a0 % 2 = 0 := by
  subst hQeq
  let K := GaloisField p fDeg; let Q' := quadFormOfMat ρ qMat; let B := QuadraticMap.polarBilin Q'
  have hchar2 : CharP K 2 := ⟨fun n => by simpa [hp2] using CharP.cast_eq_zero_iff K p n⟩
  have h2eq0 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hself0 : ∀ v : Fin a0 → K, B v v = 0 := fun v => by rw [show B = QuadraticMap.polarBilin Q' from rfl, polar_self_eq, h2eq0, zero_mul]
  by_contra hmod; obtain ⟨e0, f0, hperp0, hbf0⟩ := hex (by rw [hlen0]; omega)
  let m := ps0.length
  let vecs : Fin (2 * m + 1) → Fin a0 → K := fun idx =>
    if h : idx.1 < 2 * m then if idx.1 % 2 = 0 then vecOf ρ (ps0[idx.1 / 2]'(by omega)).1 else vecOf ρ (ps0[idx.1 / 2]'(by omega)).2 else e0
  have hBei : ∀ (i : Fin m) (j : Fin (2 * m + 1)), B (vecOf ρ ps0[i.1].1) (vecs j) = if j.1 = 2 * i.1 + 1 then 1 else 0 := fun ⟨iv, hiv⟩ ⟨jv, hjv⟩ => by
    change B (vecOf ρ ps0[iv].1) (vecs ⟨jv, hjv⟩) = if jv = 2 * iv + 1 then 1 else 0
    dsimp only [vecs]; by_cases h1 : jv < 2 * m
    · rw [dite_eq_left h1]; by_cases h2 : jv % 2 = 0
      · rw [ite_eq_left h2, ite_eq_right (by omega : jv ≠ 2 * iv + 1)]
        by_cases heq : jv / 2 = iv
        · rw [show ps0[jv / 2]'(by omega) = ps0[iv] from by congr 1]; exact hself0 _
        · exact (hp_orth ⟨iv, hiv⟩ ⟨jv / 2, by omega⟩ (fun h => heq (congrArg Fin.val h).symm)).1
      · rw [ite_eq_right h2]; by_cases heq : jv / 2 = iv
        · have heq' : jv = 2 * iv + 1 := by omega
          rw [ite_eq_left heq', show ps0[jv / 2]'(by omega) = ps0[iv] from by congr 1]; exact hp_hyp ⟨iv, hiv⟩
        · rw [ite_eq_right (by omega : jv ≠ 2 * iv + 1)]; exact (hp_orth ⟨iv, hiv⟩ ⟨jv / 2, by omega⟩ (fun h => heq (congrArg Fin.val h).symm)).2.1
    · rw [dite_eq_right h1, ite_eq_right (by omega : jv ≠ 2 * iv + 1)]; exact (hperp0 ⟨iv, hiv⟩).1
  have hBfi : ∀ (i : Fin m) (j : Fin (2 * m + 1)), B (vecOf ρ ps0[i.1].2) (vecs j) = if j.1 = 2 * i.1 then 1 else 0 := fun ⟨iv, hiv⟩ ⟨jv, hjv⟩ => by
    change B (vecOf ρ ps0[iv].2) (vecs ⟨jv, hjv⟩) = if jv = 2 * iv then 1 else 0
    dsimp only [vecs]; by_cases h1 : jv < 2 * m
    · rw [dite_eq_left h1]; by_cases h2 : jv % 2 = 0
      · rw [ite_eq_left h2]; by_cases heq : jv / 2 = iv
        · have heq' : jv = 2 * iv := by omega
          rw [ite_eq_left heq', show ps0[jv / 2]'(by omega) = ps0[iv] from by congr 1]
          exact (QuadraticMap.polarBilin_apply_apply Q' _ _).trans ((QuadraticMap.polar_comm Q' _ _).trans
            ((QuadraticMap.polarBilin_apply_apply Q' _ _).symm.trans (hp_hyp ⟨iv, hiv⟩)))
        · rw [ite_eq_right (by omega : jv ≠ 2 * iv)]
          exact (QuadraticMap.polarBilin_apply_apply Q' _ _).trans ((QuadraticMap.polar_comm Q' _ _).trans
            ((QuadraticMap.polarBilin_apply_apply Q' _ _).symm.trans (hp_orth ⟨jv / 2, by omega⟩ ⟨iv, hiv⟩ (fun h => heq (congrArg Fin.val h))).2.1))
      · rw [ite_eq_right h2, ite_eq_right (by omega : jv ≠ 2 * iv)]
        by_cases heq : jv / 2 = iv
        · rw [show ps0[jv / 2]'(by omega) = ps0[iv] from by congr 1]; exact hself0 _
        · exact (hp_orth ⟨iv, hiv⟩ ⟨jv / 2, by omega⟩ (fun h => heq (congrArg Fin.val h).symm)).2.2
    · rw [dite_eq_right h1, ite_eq_right (by omega : jv ≠ 2 * iv)]; exact (hperp0 ⟨iv, hiv⟩).2.1
  have hcoeff_lt : ∀ (g : Fin (2 * m + 1) → K) (w : Fin a0 → K), (∀ i : Fin m, B (vecOf ρ ps0[i.1].1) w = 0 ∧ B (vecOf ρ ps0[i.1].2) w = 0) →
      ∑ j : Fin (2 * m + 1), g j • vecs j = w → ∀ idx : Fin (2 * m + 1), idx.1 < 2 * m → g idx = 0 := fun g w hperp hw idx hlti => by
    obtain ⟨i, hi_eq⟩ : ∃ i : Fin m, i.1 = idx.1 / 2 := ⟨⟨idx.1 / 2, by omega⟩, rfl⟩
    by_cases he : idx.1 % 2 = 0
    · have hs := congrArg (B (vecOf ρ ps0[i.1].2)) hw; rw [map_sum, (hperp i).2] at hs
      simp_rw [map_smul, smul_eq_mul, hBfi i] at hs
      rw [Finset.sum_eq_single idx] at hs
      · rw [ite_eq_left (by omega : idx.1 = 2 * i.1), mul_one] at hs; exact hs
      · intro j _ hj; rw [ite_eq_right (fun h => hj (Fin.ext (by omega))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hs := congrArg (B (vecOf ρ ps0[i.1].1)) hw; rw [map_sum, (hperp i).1] at hs
      simp_rw [map_smul, smul_eq_mul, hBei i] at hs
      rw [Finset.sum_eq_single idx] at hs
      · rw [ite_eq_left (by omega : idx.1 = 2 * i.1 + 1), mul_one] at hs; exact hs
      · intro j _ hj; rw [ite_eq_right (fun h => hj (Fin.ext (by omega))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hli : LinearIndependent K vecs := by
    rw [Fintype.linearIndependent_iff]; intro g hg idx; by_cases hlti : idx.1 < 2 * m; exact hcoeff_lt g 0 (fun _ => by simp) hg idx hlti
    have hidx : idx = ⟨2 * m, Nat.lt_succ_self _⟩ := by
      apply Fin.ext
      show idx.1 = 2 * m
      omega
    have hs := Finset.sum_eq_single idx (f := fun j : Fin (2 * m + 1) => g j • vecs j)
      (fun j _ hj => by
        rw [hcoeff_lt g 0 (fun _ => by simp) hg j (by
          have hjne : j.1 ≠ 2 * m := fun h => hj (by rw [hidx]; exact Fin.ext h)
          omega), zero_smul]) fun h => absurd (Finset.mem_univ _) h
    have h0z : g idx • vecs idx = 0 := hs.symm.trans hg
    rcases smul_eq_zero.1 h0z with h | h
    · exact h
    · rw [show vecs idx = e0 from by simp [vecs, hidx]] at h
      exact False.elim (hbf0 (by rw [h, map_zero, LinearMap.zero_apply]))
  have htop : Submodule.span K (Set.range vecs) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]; omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := K) (v := vecs)).1 (htop ▸ Submodule.mem_top (x := f0))
  have hs := Finset.sum_eq_single (⟨2 * m, Nat.lt_succ_self _⟩ : Fin (2 * m + 1)) (f := fun j : Fin (2 * m + 1) => c j • vecs j)
    (fun j _ hj => by
      rw [hcoeff_lt c f0 (fun i => ⟨(hperp0 i).2.2.1, (hperp0 i).2.2.2⟩) hc j (by
        have hjne : j.1 ≠ 2 * m := fun h => hj (Fin.ext h)
        omega), zero_smul]) fun h => absurd (Finset.mem_univ _) h
  exact False.elim (hbf0 (by rw [show f0 = c ⟨2 * m, Nat.lt_succ_self _⟩ • e0 from by simpa [vecs] using hc.symm.trans hs, map_smul, smul_eq_mul, hself0, mul_zero]))

theorem orthEvenBasis?_spec {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : OrthCtx ℓ M) (hp2 : M.p = 2) :
    M.a0 % 2 = 0 ∧ (∃ ps, orthEvenBasis? M = some ps) ∧
    (∀ ps, orthEvenBasis? M = some ps → ps.length = M.a0 / 2 ∧
      (∀ i : Fin ps.length, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1 ∧
        (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 ∨ quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 1) ∧
        (quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].1) = 0 → quadFormOfMat C.ρ M.qMat (vecOf C.ρ ps[i.1].2) = 0)) ∧
      (∀ i j : Fin ps.length, i ≠ j →
        QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0 ∧
        QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = 0 ∧
        QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0)) := by
  classical
  let K := GaloisField M.p M.fDeg; let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  let projPerp := orthEvenProjPerp M
  let invH (k : ℕ) (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) : Prop :=
    ps.length = k ∧ (∀ i : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1 ∧
      (Q (vecOf C.ρ ps[i.1].1) = 0 ∨ Q (vecOf C.ρ ps[i.1].1) = 1) ∧ (Q (vecOf C.ρ ps[i.1].1) = 0 → Q (vecOf C.ρ ps[i.1].2) = 0)) ∧
    (∀ i j : Fin ps.length, i ≠ j → B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0 ∧ B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = 0 ∧ B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0)
  have hproj_perp : ∀ (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) (w0 : Fin M.a0 → Fin M.q), invH ps.length ps →
      (∀ i : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ (projPerp ps w0)) = 0 ∧ B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ (projPerp ps w0)) = 0) ∧
      (vecOf C.ρ w0 - vecOf C.ρ (projPerp ps w0)) ∈ Submodule.span K ((@List.toFinset _ (Classical.decEq _) (ps.flatMap fun p => [vecOf C.ρ p.1, vecOf C.ρ p.2]) : Finset _) : Set (Fin M.a0 → K)) :=
    fun ps w0 ⟨_, hp_hyp, hp_orth⟩ => orthEven_projPerp C.ρ hp2 C.h0 C.hadd C.hmul Q rfl ps w0 (fun i => (hp_hyp i).1) hp_orth
  let stepPair? := orthEvenStepPair? M
  let stepP := orthEvenStepP M
  have hstepP_sound : ∀ k ps a ps', invH k ps → stepP ps a = some ps' → invH (k + 1) ps' := by
    intro k ps a ps' ⟨hlen, hp_hyp, hp_orth⟩ hs
    simp only [stepP, stepPair?, orthEvenStepP, orthEvenStepPair?, Option.map_eq_some_iff] at hs
    rcases hs with ⟨⟨e, f_v⟩, hpair, rfl⟩
    obtain ⟨x1, _, hx1⟩ := (findSome?_spec (List.finRange f.natDegree) _).2 (e, f_v) hpair
    by_cases he0z : (projPerp ps (M.coord x1) == vZero M.ops M.a0) = true
    · rw [ite_eq_left he0z] at hx1; cases hx1
    rw [ite_eq_right he0z] at hx1
    obtain ⟨x2, _, hx2⟩ := (findSome?_spec (List.finRange f.natDegree) _).2 (e, f_v) hx1
    by_cases hbefz : (ffPolarBilin M.ops M.qMat (projPerp ps (M.coord x1)) (projPerp ps (M.coord x2)) == M.ops.zero) = true
    · rw [ite_eq_left hbefz] at hx2; cases hx2
    rw [ite_eq_right hbefz] at hx2
    let e0 := projPerp ps (M.coord x1); let f0 := projPerp ps (M.coord x2); let bef := ffPolarBilin M.ops M.qMat e0 f0
    have hbef_ne : C.ρ bef ≠ 0 := fun h => hbefz (beq_iff_eq.2 (C.ρ.injective (h.trans C.h0.symm)))
    have hp0 := (hproj_perp ps (M.coord x1) ⟨hlen ▸ rfl, hp_hyp, hp_orth⟩).1; have hp1 := (hproj_perp ps (M.coord x2) ⟨hlen ▸ rfl, hp_hyp, hp_orth⟩).1
    have h_pair := orthEven_pair_inv C.ρ hp2 C.hfDeg (hp2 ▸ C.hq) C.h0 C.h1 C.hadd C.hmul Q rfl ps (projPerp ps (M.coord x1)) (projPerp ps (M.coord x2)) e f_v hp0 hp1 hbef_ne hx2
    refine ⟨by simp [hlen], fun i => ?_, fun i j hij => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi
      · rw [List.getElem_append_left hi]; exact hp_hyp ⟨i.1, hi⟩
      · rw [show (ps ++ [(e, f_v)])[i.1] = (e, f_v) from by simp [hi]]
        exact ⟨h_pair.1, h_pair.2.1, h_pair.2.2.1⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi <;> rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using j.2)) with hj | hj
      · rw [List.getElem_append_left hi, List.getElem_append_left hj]; exact hp_orth ⟨i.1, hi⟩ ⟨j.1, hj⟩ (by simpa [Fin.ext_iff] using hij)
      · have hpi := h_pair.2.2.2 ⟨i.1, hi⟩
        rw [List.getElem_append_left hi, show (ps ++ [(e, f_v)])[j.1] = (e, f_v) from by simp [hj]]
        exact ⟨hpi.1, hpi.2.2.1, hpi.2.2.2⟩
      · have hpj := h_pair.2.2.2 ⟨j.1, hj⟩
        rw [List.getElem_append_left hj, show (ps ++ [(e, f_v)])[i.1] = (e, f_v) from by simp [hi]]
        exact ⟨(QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans hpj.1)),
          (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans hpj.2.1)),
          (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans hpj.2.2.2))⟩
      · exact absurd (Fin.ext (hi.trans hj.symm)) hij
  have hstepP_ex : ∀ ps, invH ps.length ps → 2 * ps.length < M.a0 →
      ∃ e0 f0 : Fin M.a0 → K, (∀ i : Fin ps.length, B (vecOf C.ρ ps[i.1].1) e0 = 0 ∧ B (vecOf C.ρ ps[i.1].2) e0 = 0 ∧
        B (vecOf C.ρ ps[i.1].1) f0 = 0 ∧ B (vecOf C.ρ ps[i.1].2) f0 = 0) ∧ B e0 f0 ≠ 0 ∧
      ∃ x1 x2 : Fin f.natDegree, projPerp ps (M.coord x1) ≠ vZero M.ops M.a0 ∧ ffPolarBilin M.ops M.qMat (projPerp ps (M.coord x1)) (projPerp ps (M.coord x2)) ≠ M.ops.zero := by
    intro ps hinv hlt; let S := @List.toFinset _ (Classical.decEq _) (ps.flatMap fun p => [vecOf C.ρ p.1, vecOf C.ρ p.2])
    have hflat_len : ∀ l : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)),
        (l.flatMap fun p => [vecOf C.ρ p.1, vecOf C.ρ p.2]).length = 2 * l.length := fun l => by
      induction l with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; ring
    have hScard : S.card ≤ 2 * ps.length := (@List.toFinset_card_le _ (Classical.decEq _) _).trans (le_of_eq (hflat_len ps))
    obtain ⟨x1, hx1⟩ := exists_vec_not_mem_span C.ι S (Nat.lt_of_le_of_lt hScard hlt); let e0ff := projPerp ps (M.coord x1); let e0 := vecOf C.ρ e0ff
    have he0_perp := (hproj_perp ps (M.coord x1) hinv).1; have he0_diff := (hproj_perp ps (M.coord x1) hinv).2
    have he0_ne0 : e0 ≠ 0 := fun h => hx1 (by
      have hd := he0_diff
      have hmx : vecOf C.ρ (M.coord x1) = C.ι x1 := funext fun j => (C.hι x1 j).symm
      change vecOf C.ρ (M.coord x1) - e0 ∈ _ at hd
      rw [hmx, h, sub_zero] at hd; exact hd)
    obtain ⟨y, hy⟩ : ∃ y : Fin M.a0 → K, B e0 y ≠ 0 := by by_contra h; push Not at h; exact he0_ne0 (C.hQnd.1 e0 fun z => h z)
    let x2 := C.ι.symm y; let f0ff := projPerp ps (M.coord x2); let f0 := vecOf C.ρ f0ff; have hf0_perp := (hproj_perp ps (M.coord x2) hinv).1
    have hbf0 : B e0 f0 ≠ 0 := by
      have hsub := (hproj_perp ps (M.coord x2) hinv).2
      have hmy : vecOf C.ρ (M.coord x2) = y := funext fun j => by change C.ρ (M.coord x2 j) = y j; rw [← C.hι x2 j]; simp [x2]
      change vecOf C.ρ (M.coord x2) - f0 ∈ _ at hsub; rw [hmy] at hsub
      have he0_U : ∀ w ∈ Submodule.span K ((@List.toFinset _ (Classical.decEq _) (ps.flatMap fun p => [vecOf C.ρ p.1, vecOf C.ρ p.2]) : Finset _) : Set (Fin M.a0 → K)),
          B e0 w = 0 := fun w hw => by
        induction hw using Submodule.span_induction with
        | mem z hz =>
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap] at hz; rcases hz with ⟨q, hq, hqz⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
          rcases List.mem_cons.1 hqz with rfl | hq2
          · exact (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (he0_perp ⟨i, hi⟩).1))
          · rcases List.mem_singleton.1 hq2 with rfl
            exact (QuadraticMap.polarBilin_apply_apply Q _ _).trans ((QuadraticMap.polar_comm Q _ _).trans ((QuadraticMap.polarBilin_apply_apply Q _ _).symm.trans (he0_perp ⟨i, hi⟩).2))
        | zero => simp
        | add a b _ _ ha hb => simp [map_add, ha, hb]
        | smul c a _ ha => simp [map_smul, ha]
      have := map_sub (B e0) y f0; rw [he0_U (y - f0) hsub] at this; exact fun h => hy (by linear_combination -this + h)
    refine ⟨e0, f0, fun i => ⟨(he0_perp i).1, (he0_perp i).2, (hf0_perp i).1, (hf0_perp i).2⟩, hbf0,
      x1, x2, fun h => he0_ne0 (by
        have heq : vecOf C.ρ (projPerp ps (M.coord x1)) = vecOf C.ρ (vZero M.ops M.a0) := congrArg (vecOf C.ρ) h
        simpa [vecOf_vZero C.ρ C.h0] using heq), fun h => hbf0 ?_⟩
    have hBe0f0 : C.ρ (ffPolarBilin M.ops M.qMat e0ff f0ff) = B e0 f0 := ffPolarBilin_eq C.h0 C.hadd C.hmul M.qMat e0ff f0ff
    dsimp only [e0ff, f0ff] at hBe0f0; rw [← hBe0f0, h, C.h0]
  have hfoldP : ∀ (l : List ℕ) (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))),
      ps.length + l.length ≤ M.a0 / 2 → invH ps.length ps → ∃ ps', l.foldlM stepP ps = some ps' ∧ invH (ps.length + l.length) ps' := by
    intro l; induction l with | nil => intro ps _ hi; exact ⟨ps, rfl, hi⟩ | cons _ as ih =>
      intro ps hle hi; obtain ⟨_, _, _, _, x1, x2, he0ne, hbefne⟩ := hstepP_ex ps hi (by simp at hle; omega)
      have hex : (stepPair? ps).isSome := by
        cases hf1 : stepPair? ps with
        | some _ => rfl | none =>
            dsimp only [stepPair?, orthEvenStepPair?] at hf1
            have h1 := (findSome?_spec (List.finRange f.natDegree) _).1 hf1 x1 (List.mem_finRange x1); rw [ite_eq_right (by simpa [beq_iff_eq] using he0ne)] at h1
            have h2 := (findSome?_spec (List.finRange f.natDegree) _).1 h1 x2 (List.mem_finRange x2); rw [ite_eq_right (by simpa [beq_iff_eq] using hbefne)] at h2
            have hsome : (orthEvenPairStep M (orthEvenProjPerp M ps (M.coord x1))
                (orthEvenProjPerp M ps (M.coord x2))).isSome := by
              unfold orthEvenPairStep
              dsimp only
              split_ifs with hq
              · rfl
              · cases hf : (List.finRange M.q).find? (fun t => evalQuadMat M.ops M.a0 M.qMat (vAdd M.ops (vScale M.ops t (orthEvenProjPerp M ps (M.coord x1))) (vScale M.ops (ffInv M.ops (ffPolarBilin M.ops M.qMat (orthEvenProjPerp M ps (M.coord x1)) (orthEvenProjPerp M ps (M.coord x2)))) (orthEvenProjPerp M ps (M.coord x2)))) == M.ops.zero) with
                | some t => rfl
                | none => rfl
            rw [h2] at hsome; cases hsome
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hex
      have hp' : orthEvenStepPair? M ps = some p := by simpa only [stepPair?] using hp
      have hs : ∀ b, stepP ps b = some (ps ++ [p]) := fun _ => by simp [stepP, orthEvenStepP, hp']
      have hi1 := hstepP_sound ps.length ps 0 (ps ++ [p]) hi (hs 0)
      obtain ⟨ps', h2, hip'⟩ := ih (ps ++ [p]) (by simp [hi1.1] at hle ⊢; omega) (hi1.1 ▸ hi1)
      exact ⟨ps', by simp [List.foldlM_cons, hs, h2], by
        simp; rw [hi1.1] at hip'
        rw [show ps.length + (as.length + 1) = ps.length + 1 + as.length from by omega]; exact hip'⟩
  obtain ⟨ps0, hps0, hips0⟩ := hfoldP (List.range (M.a0 / 2)) [] (by simp) ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _)⟩
  simp only [List.length_nil, List.length_range, zero_add] at hips0
  have hev : M.a0 % 2 = 0 := orthEven_mod2_eq_zero C.ρ hp2 Q rfl ps0 hips0.1 (fun i => (hips0.2.1 i).1) hips0.2.2
    fun hlt => let ⟨e0, f0, hp0, hbf, _⟩ := hstepP_ex ps0 (hips0.1 ▸ hips0) hlt; ⟨e0, f0, hp0, hbf⟩
  refine ⟨hev, ⟨ps0, by rw [orthEvenBasis_eq_foldlM]; exact hps0⟩, fun ps hps => ?_⟩
  rw [orthEvenBasis_eq_foldlM] at hps
  have hres := option_foldlM_sound invH stepP hstepP_sound (List.range (M.a0 / 2)) 0 [] ps ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _)⟩ hps
  rw [zero_add, List.length_range] at hres; exact ⟨hres.1, hres.2.1, hres.2.2⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
