import GaloisGroups.E2E.OuterSubs.QCoordForm2
import GaloisGroups.E2E.OuterSubs.QCoordCoord

/-!
# Family (Q): the coordinate equivalence `cc x = M (Rv x + Rv o)`

Given a symplectic family `b : Fin (2d) → Fin n × Fin n` of differences (with partner involution
`τ`), the computable coordinates

`cc x i = pqB (bf cp o) (x, o) (b (τ i)) = B (Rv x + Rv o) (w (τ i))`

are the image of `Rv x + Rv o` under a linear equivalence `M` (`cc_spec`): the pairings with a
symplectic basis are the coordinates.

Uncharged local work: `cc` is `2d` pairings per label, each four additions.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

namespace QCC

open QCoordMap QBil QF2

variable {n d : ℕ}

theorem finrank_V2 {d : ℕ} : Module.finrank (ZMod 2) (V2 d) = 2 * d := by
  simp [Module.finrank_prod, Fintype.card_fin]
  omega

set_option maxHeartbeats 1000000 in
/-- **The coordinate equivalence.**  The pairings with a symplectic family of differences are the
coordinates of `Rv x + Rv o` under a linear equivalence. -/
theorem cc_spec {R : Fin n → V2 d} {c : ZMod 2}
    {cp : Fin n → Fin n → Fin n → Fin n → Bool}
    (hR : Function.Injective R)
    (hcp : ∀ a b e f : Fin n, cp a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ R f = R a + R b + R e))
    (himg : ∀ v : V2 d, (∃ y, R y = v) ↔ Q0 d v = c)
    {m : ℕ} (hm : m = 2 * d) (hm0 : 0 < m) {b : Fin m → Fin n × Fin n} {τ : Fin m → Fin m}
    (hτ : ∀ i, τ (τ i) = i) (hτne : ∀ i, τ i ≠ i)
    (o : Fin n)
    (hsymp : ∀ i j : Fin m, pqB (QF2.bf cp o) (b i) (b j) = if j = τ i then 1 else 0) :
    ∃ M : V2 d ≃ₗ[ZMod 2] (Fin m → ZMod 2),
      ∀ x : Fin n, (fun i => pqB (QF2.bf cp o) (x, o) (b (τ i))) = M (R x + R o) := by
  classical
  set w : Fin m → V2 d := fun i => Vp R (b i) with hwdef
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hw : ∀ i j : Fin m, stdSympF2 d (w i) (w j) = if j = τ i then 1 else 0 := by
    intro i j
    have h1 : pqB (QF2.bf cp o) (b i) (b j) = stdSympF2 d (Vp R (b i)) (Vp R (b j)) :=
      pqBf_spec hR hcp himg o (b i) (b j)
    rw [show Vp R (b i) = w i from rfl, show Vp R (b j) = w j from rfl] at h1
    rw [← h1, hsymp i j]
  have hind : LinearIndependent (ZMod 2) w := by
    rw [Fintype.linearIndependent_iff]
    intro cc hcc
    intro i
    exact congrFun (symp_indep (w := w) (τ := τ) hτ hw cc hcc) i
  have hspan : Submodule.span (ZMod 2) (Set.range w) = ⊤ := by
    refine hind.span_eq_top_of_card_eq_finrank ?_
    simp only [Fintype.card_fin]
    rw [finrank_V2, hm]
  -- the linear map given by the pairings
  let M : V2 d →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun v i => BLin d v (w (τ i))
      map_add' := fun v v' => by
        funext i
        rw [Pi.add_apply, map_add (BLin d) v v', LinearMap.add_apply]
      map_smul' := fun t v => by
        funext i
        rw [Pi.smul_apply, RingHom.id_apply, map_smul (BLin d) t v, LinearMap.smul_apply,
          smul_eq_mul] }
  have hMapply : ∀ (v : V2 d) (i : Fin m), M v i = stdSympF2 d v (w (τ i)) :=
    fun v i => BLin_apply v (w (τ i))
  have hinj : Function.Injective M := by
    intro v v' h
    have h1 : ∀ i, stdSympF2 d (v + v') (w i) = 0 := by
      intro i
      have h2 := congrFun h (τ i)
      rw [hMapply, hMapply, hτ i] at h2
      rw [B_add_left, h2]
      exact QCoord.z2_self _
    have h2 : v + v' = 0 := by
      apply B_nondeg
      intro u
      have hu : u ∈ Submodule.span (ZMod 2) (Set.range w) := by
        rw [hspan]; exact Submodule.mem_top
      obtain ⟨cc, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ZMod 2) (v := w)).1 hu
      rw [show stdSympF2 d (0 : V2 d) (∑ i, cc i • w i) = 0 from B_zero_left _]
      rw [show stdSympF2 d (v + v') (∑ i, cc i • w i) =
        ∑ i, stdSympF2 d (v + v') (cc i • w i) from
        (map_sum (BLin d (v + v')) (fun i => cc i • w i) Finset.univ)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← BLin_apply, map_smul (BLin d (v + v')) (cc i) (w i), smul_eq_mul, BLin_apply, h1 i,
        mul_zero]
    exact eq_of_add_eq_zero_V2 h2
  have hfin : Module.finrank (ZMod 2) (V2 d) = Module.finrank (ZMod 2) (Fin m → ZMod 2) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_V2, hm]
  have hsurj : Function.Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := M)).1 hinj
  refine ⟨LinearEquiv.ofBijective M ⟨hinj, hsurj⟩, ?_⟩
  intro x
  funext i
  show pqB (QF2.bf cp o) (x, o) (b (τ i)) = M (R x + R o) i
  rw [hMapply]
  rw [pqBf_spec (R := R) (c := c) hR hcp himg o (x, o) (b (τ i))]
  simp only [w, Vp]

end QCC

end GaloisGroups.E2E.OuterSubs
