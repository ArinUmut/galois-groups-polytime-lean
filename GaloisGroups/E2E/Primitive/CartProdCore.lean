import Mathlib
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.CameronGalois.StructComp
import GaloisGroups.E2E.Cameron.ProductAction

/-!
# Shared Cartesian Product-Action Core (`GaloisGroups.E2E.Primitive.CartProdCore`)

Shared computable primitives and graph-automorphism proofs for Cartesian product actions
(`PhaseA_TW_HC_CD`, `PhaseB_PA_Cameron_F1`, `PhaseB_PA_Classical`):

1. **`aut_piBox_of_prime`**: Proved purely from `IsPrimeGraph` and Mathlib: every graph
   automorphism of `piBox F` (for finite prime connected factors `F i`) permutes the coordinate
   fibers and induces a wreath-product element in `Wr`.
2. **`CartProdCand`, `findCartCandsP`, `paFactorizeP`**: Computes connected symmetrized 2-orbital
   graphs via `PolyTools.{symOrbitalGraphsP, graphComponentsP}`, factors them via
   `PolyTools.cartesianFactorP`, validates uniform `l ≥ 2`, `m ≥ max mMin 2`, `n = m ^ l`, and
   `CoordOK`, with proved soundness, completeness (using `SabidussiUnique`), and polynomial cost.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.CartProdCore

open Polynomial Equiv Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ## Section 1: Wreath product vector action and `aut_piBox_of_prime` -/

section VecAct

variable {m r : ℕ}

/-- Left action of `Wr m r` on coordinate vectors `Fin r → Fin m`:
`(w • z) c = w.left c (z (w.right⁻¹ c))`. -/
def vecAct (w : Wr m r) (z : Fin r → Fin m) : Fin r → Fin m :=
  fun c => w.left c (z (w.right⁻¹ c))

theorem vecAct_mul (a b : Wr m r) (z : Fin r → Fin m) :
    vecAct (a * b) z = vecAct a (vecAct b z) := by
  funext c
  simp only [vecAct, Wr.mul_left_apply, Wr.mul_right', mul_inv_rev, Perm.mul_apply]

theorem vecAct_one (z : Fin r → Fin m) : vecAct (1 : Wr m r) z = z := by
  funext c
  simp [vecAct]

/-- `Wr m r →* Perm (Fin r → Fin m)` via `vecAct`. -/
def vecHom (m r : ℕ) : Wr m r →* Perm (Fin r → Fin m) where
  toFun w :=
    { toFun := vecAct w
      invFun := vecAct w⁻¹
      left_inv := fun z => by rw [← vecAct_mul, inv_mul_cancel, vecAct_one]
      right_inv := fun z => by rw [← vecAct_mul, mul_inv_cancel, vecAct_one] }
  map_one' := Equiv.ext vecAct_one
  map_mul' a b := Equiv.ext (vecAct_mul a b)

theorem vecHom_apply (w : Wr m r) (z : Fin r → Fin m) : vecHom m r w z = vecAct w z := rfl

theorem vecHom_injective (hm : 2 ≤ m) : Function.Injective (vecHom m r) := by
  intro a b hab
  have h : ∀ z c, vecAct a z c = vecAct b z c := fun z c =>
    congrFun (congrArg (fun g : Perm (Fin r → Fin m) => g z) hab) c
  have hne_z : NeZero m := ⟨by omega⟩
  have hright : a.right = b.right := by
    have hinv : a.right⁻¹ = b.right⁻¹ := by
      apply Equiv.ext
      intro c
      by_contra hne
      let z0 : Fin r → Fin m := fun _ => ⟨0, by omega⟩
      let z1 : Fin r → Fin m := Function.update z0 (a.right⁻¹ c) ⟨1, by omega⟩
      have h0 := h z0 c
      have h1 := h z1 c
      simp only [vecAct, z0] at h0
      have hz1a : z1 (a.right⁻¹ c) = ⟨1, by omega⟩ := Function.update_self _ _ _
      have hz1b : z1 (b.right⁻¹ c) = ⟨0, by omega⟩ := by
        dsimp only [z1]
        rw [Function.update_of_ne (Ne.symm hne)]
      simp only [vecAct, hz1a, hz1b] at h1
      have heq : a.left c ⟨1, by omega⟩ = a.left c ⟨0, by omega⟩ := h1.trans h0.symm
      have h10 := (a.left c).injective heq
      have hval := congrArg Fin.val h10
      norm_num at hval
    exact inv_injective hinv
  have hleft : a.left = b.left := by
    funext c
    apply Equiv.ext
    intro x
    have hx := h (fun _ => x) c
    simpa [vecAct, hright] using hx
  exact SemidirectProduct.ext hleft hright

end VecAct

section ComputableVecChecks
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.vecAct
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.vecHom
end ComputableVecChecks

/-! ### Graph automorphisms of `piBox` of finite prime graphs -/

section AutPiBox

open SimpleGraph

section PiBoxMetric

variable {s : ℕ} {V : Fin s → Type} (F : ∀ i, SimpleGraph (V i))

theorem piBox_adj_unique_coord {x y : ∀ i, V i} {i i' : Fin s}
    (hi : (F i).Adj (x i) (y i)) (hi' : ∀ j, j ≠ i' → x j = y j) : i = i' := by
  by_contra h
  exact hi.ne (hi' i h)

theorem piBox_update_adj [DecidableEq (Fin s)] (x : ∀ i, V i) (c : Fin s) {u w : V c}
    (h : (F c).Adj u w) :
    (piBox F).Adj (Function.update x c u) (Function.update x c w) :=
  ⟨c, by simpa using h, fun d hd => by simp [Function.update_of_ne hd]⟩

theorem piBox_walk_reachable [DecidableEq (Fin s)] (x : ∀ i, V i) (c : Fin s) {u w : V c}
    (p : (F c).Walk u w) :
    (piBox F).Reachable (Function.update x c u) (Function.update x c w) := by
  induction p with
  | nil => exact Reachable.refl _
  | cons h _ ih => exact (piBox_update_adj F x c h).reachable.trans ih

theorem piBox_update_dist_le [DecidableEq (Fin s)] (hconn : ∀ i, (F i).Connected)
    (x : ∀ i, V i) (c : Fin s) (w : V c) :
    (piBox F).dist x (Function.update x c w) ≤ (F c).dist (x c) w := by
  obtain ⟨p, hp⟩ := (hconn c).exists_walk_length_eq_dist (x c) w
  let q : (piBox F).Walk (Function.update x c (x c)) (Function.update x c w) :=
    p.map ⟨fun u => Function.update x c u, fun {a b} hab => piBox_update_adj F x c hab⟩
  have hq : q.length = (F c).dist (x c) w := by simp [q, hp]
  have hd : (piBox F).dist x (Function.update x c w) ≤ q.length := by
    calc (piBox F).dist x (Function.update x c w)
        = (piBox F).dist (Function.update x c (x c)) (Function.update x c w) := by
            rw [Function.update_eq_self]
      _ ≤ q.length := dist_le q
  exact hd.trans_eq hq

theorem piBox_connected (hconn : ∀ i, (F i).Connected) : (piBox F).Connected := by
  classical
  have : ∀ i, Nonempty (V i) := fun i => (hconn i).nonempty
  refine ⟨fun x y => ?_⟩
  have hz : ∀ S : Finset (Fin s),
      (piBox F).Reachable x (fun c => if c ∈ S then y c else x c) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · simp
    · intro c S _ ih
      have heq : (fun d => if d ∈ insert c S then y d else x d) =
          Function.update (fun d => if d ∈ S then y d else x d) c (y c) := by
        funext d
        by_cases hd : d = c
        · subst hd; simp
        · simp [hd]
      rw [heq]
      obtain ⟨p⟩ := (hconn c).preconnected (if c ∈ S then y c else x c) (y c)
      have hr := piBox_walk_reachable F (fun d => if d ∈ S then y d else x d) c p
      rw [Function.update_eq_self] at hr
      exact ih.trans hr
  simpa using hz Finset.univ

theorem dist_piBox_le_sum (hconn : ∀ i, (F i).Connected) (x y : ∀ i, V i) :
    (piBox F).dist x y ≤ ∑ i, (F i).dist (x i) (y i) := by
  classical
  have hz : ∀ S : Finset (Fin s),
      (piBox F).dist x (fun c => if c ∈ S then y c else x c) ≤
        ∑ i ∈ S, (F i).dist (x i) (y i) := by
    intro S
    refine Finset.induction_on S (by simp) fun c S hc ih => ?_
    have heq : (fun d => if d ∈ insert c S then y d else x d) =
        Function.update (fun d => if d ∈ S then y d else x d) c (y c) := by
      funext d
      by_cases hd : d = c
      · subst hd; simp
      · simp [hd]
    rw [heq, Finset.sum_insert hc]
    have htri := (piBox_connected F hconn).dist_triangle
      (u := x) (v := fun d => if d ∈ S then y d else x d)
      (w := Function.update (fun d => if d ∈ S then y d else x d) c (y c))
    have hstep := piBox_update_dist_le F hconn (fun d => if d ∈ S then y d else x d) c (y c)
    simp only [hc, ↓reduceIte] at hstep
    omega
  simpa using hz Finset.univ

theorem sum_dist_le_walk_length (hconn : ∀ i, (F i).Connected) {x y : ∀ i, V i}
    (w : (piBox F).Walk x y) : ∑ i, (F i).dist (x i) (y i) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons x z y h w' ih =>
    have h' := h
    obtain ⟨i₀, hi₀, heq⟩ := h
    have hterm : ∀ i : Fin s, (F i).dist (x i) (y i) ≤
        (if i = i₀ then 1 else 0) + (F i).dist (z i) (y i) := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have htri := (hconn i).dist_triangle (u := x i) (v := z i) (w := y i)
        have h1 : (F i).dist (x i) (z i) = 1 := dist_eq_one_iff_adj.mpr hi₀
        simp only [↓reduceIte]
        omega
      · rw [heq i hi]
        simp [hi]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    calc ∑ i, (F i).dist (x i) (y i)
        ≤ 1 + ∑ i, (F i).dist (z i) (y i) := hsum
      _ ≤ 1 + w'.length := Nat.add_le_add_left ih 1
      _ = (Walk.cons h' w').length := by rw [Walk.length_cons, Nat.add_comm]

theorem dist_piBox_eq_sum (hconn : ∀ i, (F i).Connected) (x y : ∀ i, V i) :
    (piBox F).dist x y = ∑ i, (F i).dist (x i) (y i) := by
  apply le_antisymm (dist_piBox_le_sum F hconn x y)
  obtain ⟨w, hw⟩ := (piBox_connected F hconn).exists_walk_length_eq_dist x y
  rw [← hw]
  exact sum_dist_le_walk_length F hconn w

theorem dist_piBox_update (hconn : ∀ i, (F i).Connected) (x : ∀ i, V i) (c : Fin s) (u v : V c) :
    (piBox F).dist (Function.update x c u) (Function.update x c v) = (F c).dist u v := by
  classical
  rw [dist_piBox_eq_sum F hconn]
  rw [Finset.sum_eq_single c]
  · simp
  · intro i _ hi
    simp [Function.update_of_ne hi]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

end PiBoxMetric

section ProdRelation

/-- Djoković–Winkler relation `Θ` on directed edges of `G`. -/
def ThetaRel {V : Type*} (G : SimpleGraph V) (p q : V × V) : Prop :=
  G.Adj p.1 p.2 ∧ G.Adj q.1 q.2 ∧
    G.dist p.1 q.1 + G.dist p.2 q.2 ≠ G.dist p.1 q.2 + G.dist p.2 q.1

/-- `x ~ y` and `x ~ z` span a unique chordless 4-cycle `(x, y, w, z)`. -/
def UniqueSquare {V : Type*} (G : SimpleGraph V) (x y z : V) : Prop :=
  y ≠ z ∧ ¬ G.Adj y z ∧ (∃! w, w ≠ x ∧ G.Adj y w ∧ G.Adj z w) ∧
    (∀ w, w ≠ x → G.Adj y w → G.Adj z w → ¬ G.Adj x w)

/-- Adjacent edges `(x, y)` and `(x, z)` that do NOT span a unique chordless 4-cycle. -/
def NotUniqueSquareRel {V : Type*} (G : SimpleGraph V) (p q : V × V) : Prop :=
  G.Adj p.1 p.2 ∧ G.Adj q.1 q.2 ∧ p.1 = q.1 ∧ ¬ UniqueSquare G p.1 p.2 q.2

/-- Elementary step of the Cartesian relation `σ` on directed edges. -/
def ProdStep {V : Type*} (G : SimpleGraph V) (p q : V × V) : Prop :=
  (G.Adj p.1 p.2 ∧ q = (p.2, p.1)) ∨ ThetaRel G p q ∨ NotUniqueSquareRel G p q

/-- The Cartesian equivalence relation `σ` on pairs of vertices. -/
def ProdRel {V : Type*} (G : SimpleGraph V) : V × V → V × V → Prop :=
  Relation.EqvGen (ProdStep G)

theorem iso_thetaRel_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (p q : V × V) :
    ThetaRel H (φ p.1, φ p.2) (φ q.1, φ q.2) ↔ ThetaRel G p q := by
  simp only [ThetaRel, φ.map_adj_iff, φ.dist_eq]

theorem iso_uniqueSquare_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (x y z : V) :
    UniqueSquare H (φ x) (φ y) (φ z) ↔ UniqueSquare G x y z := by
  constructor
  · rintro ⟨hne, hnadj, ⟨w, ⟨hw1, hw2, hw3⟩, hwuniq⟩, hndiag⟩
    refine ⟨fun e => hne (by rw [e]), fun h => hnadj ((φ.map_adj_iff).2 h),
      ⟨φ.symm w, ⟨fun h => hw1 (by rw [← h, φ.apply_symm_apply]),
        (φ.map_adj_iff).1 (by simpa using hw2), (φ.map_adj_iff).1 (by simpa using hw3)⟩,
      fun w' hw' => ?_⟩, fun w' h1 h2 h3 hadj => ?_⟩
    · apply φ.injective
      rw [φ.apply_symm_apply]
      exact hwuniq (φ w') ⟨fun h => hw'.1 (φ.injective h),
        (φ.map_adj_iff).2 hw'.2.1, (φ.map_adj_iff).2 hw'.2.2⟩
    · exact hndiag (φ w') (fun h => h1 (φ.injective h)) ((φ.map_adj_iff).2 h2)
        ((φ.map_adj_iff).2 h3) ((φ.map_adj_iff).2 hadj)
  · rintro ⟨hne, hnadj, ⟨w, ⟨hw1, hw2, hw3⟩, hwuniq⟩, hndiag⟩
    refine ⟨fun e => hne (φ.injective e), fun h => hnadj ((φ.map_adj_iff).1 h),
      ⟨φ w, ⟨fun h => hw1 (φ.injective h), (φ.map_adj_iff).2 hw2, (φ.map_adj_iff).2 hw3⟩,
      fun w' hw' => ?_⟩, fun w' h1 h2 h3 hadj => ?_⟩
    · have := hwuniq (φ.symm w') ⟨fun h => hw'.1 (by rw [← h, φ.apply_symm_apply]),
        (φ.map_adj_iff).1 (by simpa using hw'.2.1), (φ.map_adj_iff).1 (by simpa using hw'.2.2)⟩
      rw [← this, φ.apply_symm_apply]
    · exact hndiag (φ.symm w') (fun h => h1 (by rw [← h, φ.apply_symm_apply]))
        ((φ.map_adj_iff).1 (by simpa using h2)) ((φ.map_adj_iff).1 (by simpa using h3))
        ((φ.map_adj_iff).1 (by simpa using hadj))

theorem iso_prodStep_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (p q : V × V) :
    ProdStep H (φ p.1, φ p.2) (φ q.1, φ q.2) ↔ ProdStep G p q := by
  simp only [ProdStep, NotUniqueSquareRel, iso_thetaRel_iff φ, iso_uniqueSquare_iff φ,
    φ.map_adj_iff, φ.injective.eq_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2, h3⟩ | h | h)
    · exact Or.inl ⟨h1, Prod.ext h2 h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨h1, rfl⟩ | h | h)
    · exact Or.inl ⟨h1, rfl, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem iso_prodRel_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {p q : V × V} (h : ProdRel G p q) :
    ProdRel H (φ p.1, φ p.2) (φ q.1, φ q.2) := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ ((iso_prodStep_iff φ x y).2 hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem iso_prodRel_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {p q : V × V} :
    ProdRel H (φ p.1, φ p.2) (φ q.1, φ q.2) ↔ ProdRel G p q := by
  refine ⟨fun h => ?_, iso_prodRel_map φ⟩
  have h' := iso_prodRel_map φ.symm h
  simpa using h'

end ProdRelation

section PrimeSplitting

/-- If a finite connected graph `F` admits a nontrivial bipartition `(E₁, E₂)` of its edges
closed under `ProdStep F`, then `F` splits as a nontrivial Cartesian product `G₁ □ G₂`,
contradicting `IsPrimeGraph F`. -/
theorem prime_graph_not_split_of_rel {V : Type}
    {F : SimpleGraph V} (hprime : IsPrimeGraph F)
    (E₁ E₂ : V → V → Prop)
    (hsym1 : ∀ u v, E₁ u v → E₁ v u) (hsym2 : ∀ u v, E₂ u v → E₂ v u)
    (hdisj : ∀ u v, ¬ (E₁ u v ∧ E₂ u v))
    (hcov : ∀ u v, F.Adj u v ↔ E₁ u v ∨ E₂ u v)
    (hne1 : ∃ a b, E₁ a b) (hne2 : ∃ a b, E₂ a b)
    (hclosed : ∀ p q, ProdStep F p q → (E₁ p.1 p.2 ↔ E₁ q.1 q.2)) : False := by
  have hconn := hprime.1
  have hlo1 : ∀ u, ¬ E₁ u u := fun u h => F.loopless.irrefl u ((hcov u u).2 (Or.inl h))
  have hlo2 : ∀ u, ¬ E₂ u u := fun u h => F.loopless.irrefl u ((hcov u u).2 (Or.inr h))
  let G₁ : SimpleGraph V := { Adj := E₁, symm := ⟨fun _ _ h => hsym1 _ _ h⟩, loopless := ⟨hlo1⟩ }
  let G₂ : SimpleGraph V := { Adj := E₂, symm := ⟨fun _ _ h => hsym2 _ _ h⟩, loopless := ⟨hlo2⟩ }
  -- Opposite classes satisfy UniqueSquare and cannot satisfy ThetaRel
  have hnot_theta : ∀ {x y u v : V}, E₁ x y → E₂ u v →
      (F.dist x u : ℤ) + F.dist y v = F.dist x v + F.dist y u := by
    intro x y u v h1 h2
    by_contra hne
    have hth : ThetaRel F (x, y) (u, v) :=
      ⟨(hcov x y).2 (Or.inl h1), (hcov u v).2 (Or.inr h2), fun e => hne (by exact_mod_cast e)⟩
    have heqv := (hclosed (x, y) (u, v) (Or.inr (Or.inl hth))).1 h1
    exact hdisj u v ⟨heqv, h2⟩
  have hsq : ∀ {u v w : V}, E₁ u v → E₂ u w →
      ∃ z, z ≠ u ∧ E₂ v z ∧ E₁ w z ∧ ¬ F.Adj v w ∧ ¬ F.Adj u z := by
    intro u v w h1 h2
    have hnu : UniqueSquare F u v w := by
      by_contra hnot
      have hrel : NotUniqueSquareRel F (u, v) (u, w) :=
        ⟨(hcov u v).2 (Or.inl h1), (hcov u w).2 (Or.inr h2), rfl, hnot⟩
      have heqv := (hclosed (u, v) (u, w) (Or.inr (Or.inr hrel))).1 h1
      exact hdisj u w ⟨heqv, h2⟩
    rcases hnu with ⟨hvne, hnvw, ⟨z, ⟨hzu, hvz, hwz⟩, _⟩, hndiag⟩
    have hnuz := hndiag z hzu hvz hwz
    have hduw : F.dist u w = 1 := dist_eq_one_iff_adj.mpr ((hcov u w).2 (Or.inr h2))
    have hdvz : F.dist v z = 1 := dist_eq_one_iff_adj.mpr hvz
    have hduz : F.dist u z = 2 := by
      apply le_antisymm
      · exact dist_le (.cons ((hcov u v).2 (Or.inl h1)) (.cons hvz .nil))
      · exact hconn.one_lt_dist_of_ne_of_not_adj hzu.symm hnuz
    have hdvw : F.dist v w = 2 := by
      apply le_antisymm
      · exact dist_le (.cons ((hcov u v).2 (Or.inl h1)).symm (.cons ((hcov u w).2 (Or.inr h2)) .nil))
      · exact hconn.one_lt_dist_of_ne_of_not_adj hvne hnvw
    have hth1 : ThetaRel F (u, v) (w, z) :=
      ⟨(hcov u v).2 (Or.inl h1), hwz, by
        change F.dist u w + F.dist v z ≠ F.dist u z + F.dist v w
        omega⟩
    have hth2 : ThetaRel F (u, w) (v, z) :=
      ⟨(hcov u w).2 (Or.inr h2), hvz, by
        change F.dist u v + F.dist w z ≠ F.dist u z + F.dist w v
        have hduv : F.dist u v = 1 := dist_eq_one_iff_adj.mpr ((hcov u v).2 (Or.inl h1))
        have hdwz : F.dist w z = 1 := dist_eq_one_iff_adj.mpr hwz
        rw [SimpleGraph.dist_comm (G := F) (u := w) (v := v)]
        omega⟩
    have he1wz : E₁ w z := (hclosed (u, v) (w, z) (Or.inr (Or.inl hth1))).1 h1
    have he1vz_not : ¬ E₁ v z := by
      intro hbad
      have hbad2 := (hclosed (u, w) (v, z) (Or.inr (Or.inl hth2))).2 hbad
      exact hdisj u w ⟨hbad2, h2⟩
    have he2vz : E₂ v z := by
      rcases (hcov v z).1 hvz with h | h
      · exact absurd h he1vz_not
      · exact h
    exact ⟨z, hzu, he2vz, he1wz, hnvw, hnuz⟩
  have hsq_sym : ∀ {u v w : V}, E₂ u v → E₁ u w →
      ∃ z, z ≠ u ∧ E₁ v z ∧ E₂ w z := by
    intro u v w h2 h1
    obtain ⟨z, hzu, h2', h1', -, -⟩ := hsq h1 h2
    exact ⟨z, hzu, h1', h2'⟩
  -- Every vertex is incident to both an E₁-edge and an E₂-edge
  have hdeg1 : ∀ x : V, ∃ y, E₁ x y := by
    obtain ⟨a, b, hab⟩ := hne1
    have key : ∀ {u v : V}, F.Walk u v → (∃ y, E₁ u y) → (∃ y, E₁ v y) := by
      intro u v p
      induction p with
      | nil => exact id
      | @cons u w v huw _ ih =>
        intro ⟨y, huy⟩
        apply ih
        rcases (hcov u w).1 huw with h1 | h2
        · exact ⟨u, hsym1 _ _ h1⟩
        · obtain ⟨z, -, -, hwz, -, -⟩ := hsq huy h2
          exact ⟨z, hwz⟩
    intro x
    obtain ⟨p⟩ := hconn.preconnected a x
    exact key p ⟨b, hab⟩
  have hdeg2 : ∀ x : V, ∃ y, E₂ x y := by
    obtain ⟨a, b, hab⟩ := hne2
    have key : ∀ {u v : V}, F.Walk u v → (∃ y, E₂ u y) → (∃ y, E₂ v y) := by
      intro u v p
      induction p with
      | nil => exact id
      | @cons u w v huw _ ih =>
        intro ⟨y, huy⟩
        apply ih
        rcases (hcov u w).1 huw with h1 | h2
        · obtain ⟨z, -, -, hwz⟩ := hsq_sym huy h1
          exact ⟨z, hwz⟩
        · exact ⟨u, hsym2 _ _ h2⟩
    intro x
    obtain ⟨p⟩ := hconn.preconnected a x
    exact key p ⟨b, hab⟩
  -- Distance telescoping along opposite components
  have htele1 : ∀ {x p z : V}, E₁ x p → G₂.Reachable x z → F.dist p z = F.dist x z + 1 := by
    intro x p z hxp ⟨w⟩
    suffices h : ∀ {u v : V}, G₂.Walk u v →
        (F.dist x v : ℤ) - F.dist p v = (F.dist x u : ℤ) - F.dist p u by
      have h' := h w
      have hxx : F.dist x x = 0 := dist_self
      have hpx : F.dist p x = 1 := dist_eq_one_iff_adj.mpr ((hcov x p).2 (Or.inl hxp)).symm
      omega
    intro u v q
    induction q with
    | nil => rfl
    | @cons u v' v huv _ ih =>
      have hst := hnot_theta hxp huv
      omega
  have htele2 : ∀ {x p z : V}, E₂ x p → G₁.Reachable x z → F.dist p z = F.dist x z + 1 := by
    intro x p z hxp ⟨w⟩
    suffices h : ∀ {u v : V}, G₁.Walk u v →
        (F.dist x v : ℤ) - F.dist p v = (F.dist x u : ℤ) - F.dist p u by
      have h' := h w
      have hxx : F.dist x x = 0 := dist_self
      have hpx : F.dist p x = 1 := dist_eq_one_iff_adj.mpr ((hcov x p).2 (Or.inr hxp)).symm
      omega
    intro u v q
    induction q with
    | nil => rfl
    | @cons u v' v huv _ ih =>
      have hst := hnot_theta huv hxp
      rw [SimpleGraph.dist_comm (G := F) (u := u) (v := x),
          SimpleGraph.dist_comm (G := F) (u := v') (v := x),
          SimpleGraph.dist_comm (G := F) (u := u) (v := p),
          SimpleGraph.dist_comm (G := F) (u := v') (v := p)] at hst
      omega
  -- A(x) ∩ B(x) = {x}
  have hinter_eq : ∀ {x z : V}, G₁.Reachable x z → G₂.Reachable x z → x = z := by
    intro x z hr1 hr2
    by_contra hne
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x z
    cases p with
    | nil => exact hne rfl
    | @cons _ p₁ _ hadj q =>
      have hdp : F.dist p₁ z + 1 ≤ F.dist x z := by
        have := dist_le q
        simp only [Walk.length_cons] at hp
        omega
      rcases (hcov x p₁).1 hadj with h1 | h2
      · have := htele1 h1 hr2
        omega
      · have := htele2 h2 hr1
        omega
  -- Pushing G₁-edges along G₂-walks and G₁-walks along G₂-walks
  have hpush1 : ∀ {a v a' : V}, G₂.Reachable a v → E₁ a a' →
      ∃ v', G₂.Reachable a' v' ∧ E₁ v v' := by
    intro a v a' ⟨w⟩ haa'
    induction w generalizing a' with
    | nil => exact ⟨a', Reachable.refl _, haa'⟩
    | @cons a b v hab _ ih =>
      obtain ⟨b', -, hb1, hb2⟩ := hsq_sym hab haa'
      obtain ⟨v', hv'1, hv'2⟩ := ih hb1
      exact ⟨v', Adj.reachable (G := G₂) hb2 |>.trans hv'1, hv'2⟩
  have hpush2 : ∀ {a v a' : V}, G₁.Reachable a v → E₂ a a' →
      ∃ v', G₁.Reachable a' v' ∧ E₂ v v' := by
    intro a v a' ⟨w⟩ haa'
    induction w generalizing a' with
    | nil => exact ⟨a', Reachable.refl _, haa'⟩
    | @cons a b v hab _ ih =>
      obtain ⟨b', -, hb2, hb1, -, -⟩ := hsq hab haa'
      obtain ⟨v', hv'1, hv'2⟩ := ih hb2
      exact ⟨v', Adj.reachable (G := G₁) hb1 |>.trans hv'1, hv'2⟩
  have hgrid : ∀ {x a b : V}, G₁.Reachable x a → G₂.Reachable x b →
      ∃ v, G₂.Reachable a v ∧ G₁.Reachable b v := by
    intro x a b ⟨w⟩ hxb
    induction w generalizing b with
    | nil => exact ⟨b, hxb, Reachable.refl _⟩
    | @cons x x' a hxx' _ ih =>
      obtain ⟨b', hbb', hx'b'⟩ := hpush1 hxb hxx'
      obtain ⟨v, hav, hb'v⟩ := ih hbb'
      exact ⟨v, hav, (Adj.reachable (G := G₁) hx'b').trans hb'v⟩
  -- Pick basepoint v₀ and form A, B
  obtain ⟨v₀⟩ := hconn.nonempty
  let A := {a : V // G₁.Reachable v₀ a}
  let B := {b : V // G₂.Reachable v₀ b}
  let GA : SimpleGraph A := G₁.induce {a | G₁.Reachable v₀ a}
  let GB : SimpleGraph B := G₂.induce {b | G₂.Reachable v₀ b}
  have hntA : Nontrivial A := by
    obtain ⟨a₁, ha₁⟩ := hdeg1 v₀
    refine ⟨⟨v₀, Reachable.refl _⟩, ⟨a₁, Adj.reachable (G := G₁) ha₁⟩, fun h => ?_⟩
    exact hlo1 v₀ (by convert ha₁; exact congrArg Subtype.val h)
  have hntB : Nontrivial B := by
    obtain ⟨b₁, hb₁⟩ := hdeg2 v₀
    refine ⟨⟨v₀, Reachable.refl _⟩, ⟨b₁, Adj.reachable (G := G₂) hb₁⟩, fun h => ?_⟩
    exact hlo2 v₀ (by convert hb₁; exact congrArg Subtype.val h)
  have hex_uniq : ∀ (p : A × B), ∃! v : V, G₂.Reachable p.1.1 v ∧ G₁.Reachable p.2.1 v := by
    intro ⟨a, b⟩
    obtain ⟨v, hav, hbv⟩ := hgrid a.2 b.2
    refine ⟨v, ⟨hav, hbv⟩, fun v' ⟨hav', hbv'⟩ => ?_⟩
    exact (hinter_eq (hbv.symm.trans hbv') (hav.symm.trans hav')).symm
  let f : A × B → V := fun p => (hex_uniq p).choose
  have hf_spec : ∀ p : A × B, G₂.Reachable p.1.1 (f p) ∧ G₁.Reachable p.2.1 (f p) :=
    fun p => (hex_uniq p).choose_spec.1
  have hf_inj : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have hf1 := hf_spec (a, b)
    have hf2 := hf_spec (a', b')
    rw [h] at hf1
    have ha : a = a' := Subtype.ext (hinter_eq (a.2.symm.trans a'.2) (hf1.1.trans hf2.1.symm))
    have hb : b = b' := Subtype.ext (hinter_eq (hf1.2.trans hf2.2.symm) (b.2.symm.trans b'.2))
    exact Prod.ext ha hb
  -- Surjectivity of f by induction on F-walks from v₀
  have hf_surj : Function.Surjective f := by
    have hstep_walk : ∀ {u v : V} (w : F.Walk u v), (∃ p : A × B, f p = u) → ∃ p : A × B, f p = v := by
      intro u v w
      induction w with
      | nil => exact id
      | @cons u v' _ huv _ ih =>
        rintro ⟨⟨a, b⟩, hab_eq⟩
        apply ih
        have hfp := hf_spec (a, b)
        rw [hab_eq] at hfp
        rcases (hcov u v').1 huv with h1 | h2
        · obtain ⟨a', ha', haa'⟩ := hpush1 hfp.1.symm h1
          have ha'mem : G₁.Reachable v₀ a' := a.2.trans (Adj.reachable (G := G₁) haa')
          refine ⟨(⟨a', ha'mem⟩, b), ?_⟩
          exact (hex_uniq (⟨a', ha'mem⟩, b)).unique (hf_spec _)
            ⟨ha'.symm, hfp.2.trans (Adj.reachable (G := G₁) h1)⟩
        · obtain ⟨b', hb', hbb'⟩ := hpush2 hfp.2.symm h2
          have hb'mem : G₂.Reachable v₀ b' := b.2.trans (Adj.reachable (G := G₂) hbb')
          refine ⟨(a, ⟨b', hb'mem⟩), ?_⟩
          exact (hex_uniq (a, ⟨b', hb'mem⟩)).unique (hf_spec _)
            ⟨hfp.1.trans (Adj.reachable (G := G₂) h2), hb'.symm⟩
    intro v
    obtain ⟨w⟩ := hconn.preconnected v₀ v
    exact hstep_walk w ⟨(⟨v₀, Reachable.refl _⟩, ⟨v₀, Reachable.refl _⟩),
      (hex_uniq _).unique (hf_spec _) ⟨Reachable.refl _, Reachable.refl _⟩⟩
  let eEquiv : (A × B) ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hadj : ∀ p q : A × B, (GA □ GB).Adj p q ↔ F.Adj (f p) (f q) := by
    intro ⟨a, b⟩ ⟨a', b'⟩
    constructor
    · rintro (⟨ha, heqb⟩ | ⟨hb, heqa⟩)
      · have heqb' : b = b' := heqb
        subst heqb'
        obtain ⟨w, hw2, hw1⟩ := hpush1 (hf_spec (a, b)).1 ha
        have hw_eq : w = f (a', b) :=
          (hex_uniq (a', b)).unique ⟨hw2, (hf_spec (a, b)).2.trans (Adj.reachable (G := G₁) hw1)⟩
            (hf_spec (a', b))
        rw [← hw_eq]
        exact (hcov _ _).2 (Or.inl hw1)
      · have heqa' : a = a' := heqa
        subst heqa'
        obtain ⟨w, hw1, hw2⟩ := hpush2 (hf_spec (a, b)).2 hb
        have hw_eq : w = f (a, b') :=
          (hex_uniq (a, b')).unique ⟨(hf_spec (a, b)).1.trans (Adj.reachable (G := G₂) hw2), hw1⟩
            (hf_spec (a, b'))
        rw [← hw_eq]
        exact (hcov _ _).2 (Or.inr hw2)
    · intro h
      rcases (hcov _ _).1 h with h1 | h2
      · obtain ⟨a'', ha'', haa''⟩ := hpush1 (hf_spec (a, b)).1.symm h1
        have ha''_eq : a'' = a'.1 :=
          hinter_eq ((Adj.reachable (G := G₁) haa'').symm.trans (a.2.symm.trans a'.2))
            (ha''.symm.trans (hf_spec (a', b')).1.symm)
        have ha_adj : GA.Adj a a' := by
          change E₁ a.1 a'.1
          rwa [← ha''_eq]
        have hb_eq : b = b' := Subtype.ext (hinter_eq
          ((hf_spec (a, b)).2.trans ((Adj.reachable (G := G₁) h1).trans (hf_spec (a', b')).2.symm))
          (b.2.symm.trans b'.2))
        exact Or.inl ⟨ha_adj, hb_eq⟩
      · obtain ⟨b'', hb'', hbb''⟩ := hpush2 (hf_spec (a, b)).2.symm h2
        have hb''_eq : b'' = b'.1 :=
          hinter_eq (hb''.symm.trans (hf_spec (a', b')).2.symm)
            ((Adj.reachable (G := G₂) hbb'').symm.trans (b.2.symm.trans b'.2))
        have hb_adj : GB.Adj b b' := by
          change E₂ b.1 b'.1
          rwa [← hb''_eq]
        have ha_eq : a = a' := Subtype.ext (hinter_eq (a.2.symm.trans a'.2)
          ((hf_spec (a, b)).1.trans ((Adj.reachable (G := G₂) h2).trans (hf_spec (a', b')).1.symm)))
        exact Or.inr ⟨hb_adj, ha_eq⟩
  let iso : (GA □ GB) ≃g F := ⟨eEquiv, fun {p q} => (hadj p q).symm⟩
  exact (hprime.2.2 A B GA GB hntA hntB).false iso.symm

end PrimeSplitting

section PiBoxProdRel

variable {s : ℕ} {V : Fin s → Type} (F : ∀ i, SimpleGraph (V i))

noncomputable def edgeCoord {x y : ∀ i, V i} (h : (piBox F).Adj x y) : Fin s :=
  Classical.choose h

theorem edgeCoord_adj {x y : ∀ i, V i} (h : (piBox F).Adj x y) :
    (F (edgeCoord F h)).Adj (x (edgeCoord F h)) (y (edgeCoord F h)) :=
  (Classical.choose_spec h).1

theorem edgeCoord_eq {x y : ∀ i, V i} (h : (piBox F).Adj x y) {j : Fin s}
    (hj : j ≠ edgeCoord F h) : x j = y j :=
  (Classical.choose_spec h).2 j hj

theorem edgeCoord_eq_of {x y : ∀ i, V i} (h : (piBox F).Adj x y) {i : Fin s}
    (hi : (F i).Adj (x i) (y i)) : edgeCoord F h = i :=
  (piBox_adj_unique_coord F hi (Classical.choose_spec h).2).symm

theorem edgeCoord_symm {x y : ∀ i, V i} (h : (piBox F).Adj x y) :
    edgeCoord F h.symm = edgeCoord F h :=
  edgeCoord_eq_of F h.symm (edgeCoord_adj F h).symm

omit F in
theorem prodStep_adj {W : Type*} {G : SimpleGraph W} {p q : W × W}
    (h : ProdStep G p q) : G.Adj p.1 p.2 ∧ G.Adj q.1 q.2 := by
  rcases h with ⟨hp, rfl⟩ | hth | hnu
  · exact ⟨hp, hp.symm⟩
  · exact ⟨hth.1, hth.2.1⟩
  · exact ⟨hnu.1, hnu.2.1⟩

omit F in
theorem prodRel_adj_iff {W : Type*} {G : SimpleGraph W} {p q : W × W}
    (h : ProdRel G p q) : G.Adj p.1 p.2 ↔ G.Adj q.1 q.2 := by
  induction h with
  | rel a b hab => exact iff_of_true (prodStep_adj hab).1 (prodStep_adj hab).2
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem prodRel_piBox_coord_eq (hprime : ∀ i, IsPrimeGraph (F i))
    {p q : (∀ i, V i) × (∀ i, V i)} (h : ProdRel (piBox F) p q)
    (hp : (piBox F).Adj p.1 p.2) (hq : (piBox F).Adj q.1 q.2) :
    edgeCoord F hp = edgeCoord F hq := by
  have hconn : ∀ i, (F i).Connected := fun i => (hprime i).1
  suffices key : ∀ p q, ProdRel (piBox F) p q →
      ∀ (hp : (piBox F).Adj p.1 p.2) (hq : (piBox F).Adj q.1 q.2),
        edgeCoord F hp = edgeCoord F hq from key p q h hp hq
  intro p q h
  induction h with
  | rel a b hab =>
    intro ha hb
    rcases hab with ⟨-, rfl⟩ | hth | hnu
    · exact (edgeCoord_symm F ha).symm
    · by_contra hne
      set i := edgeCoord F ha
      set j := edgeCoord F hb
      have hdist_eq : (piBox F).dist a.1 b.1 + (piBox F).dist a.2 b.2 =
          (piBox F).dist a.1 b.2 + (piBox F).dist a.2 b.1 := by
        simp only [dist_piBox_eq_sum F hconn]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hki : k = i
        · have hb_eq : b.1 k = b.2 k := edgeCoord_eq F hb (by rw [hki]; exact hne)
          rw [hb_eq, add_comm]
        · have ha_eq : a.1 k = a.2 k := edgeCoord_eq F ha hki
          rw [ha_eq, add_comm]
      exact hth.2.2 hdist_eq
    · rcases hnu with ⟨-, -, haeq, hnuniq⟩
      by_contra hne
      exfalso
      apply hnuniq
      set i := edgeCoord F ha
      set j := edgeCoord F hb
      have heq1 : a.1 = b.1 := haeq
      have hb' : (piBox F).Adj a.1 b.2 := heq1 ▸ hb
      have hj' : edgeCoord F hb' = j := by
        apply edgeCoord_eq_of F hb'
        rw [heq1]
        exact edgeCoord_adj F hb
      have hbj : ∀ k, k ≠ j → a.1 k = b.2 k := fun k hk =>
        edgeCoord_eq F hb' (by rw [hj']; exact hk)
      have hbadj : (F j).Adj (a.1 j) (b.2 j) := hj' ▸ edgeCoord_adj F hb'
      let w : ∀ k, V k := Function.update b.2 i (a.2 i)
      have hne_ab : a.2 ≠ b.2 := by
        intro heq
        have h1 : a.2 i = b.2 i := congrFun heq i
        have h2 : a.1 i = b.2 i := hbj i hne
        exact (edgeCoord_adj F ha).ne (h2.trans h1.symm)
      have hnadj_ab : ¬ (piBox F).Adj a.2 b.2 := by
        rintro ⟨k, hk, hrest⟩
        by_cases hki : k = i
        · subst hki
          have hbj' : a.2 j = b.2 j := hrest j (Ne.symm hne)
          have haj : a.1 j = a.2 j := edgeCoord_eq F ha (Ne.symm hne)
          exact hbadj.ne (haj.trans hbj')
        · have hai : a.2 i = b.2 i := hrest i (Ne.symm hki)
          have hbi : a.1 i = b.2 i := hbj i hne
          exact (edgeCoord_adj F ha).ne (hbi.trans hai.symm)
      have hwa : w ≠ a.1 := by
        intro heq
        have hi : w i = a.1 i := congrFun heq i
        simp only [w, Function.update_self] at hi
        exact (edgeCoord_adj F ha).ne hi.symm
      have haw : (piBox F).Adj a.2 w := by
        refine ⟨j, ?_, fun k hk => ?_⟩
        · have hwj : w j = b.2 j := by simp [w, Function.update_of_ne (Ne.symm hne)]
          have haj : a.2 j = a.1 j := (edgeCoord_eq F ha (Ne.symm hne)).symm
          rw [hwj, haj]
          exact hbadj
        · by_cases hki : k = i
          · subst hki; simp [w]
          · have hwk : w k = b.2 k := by simp [w, Function.update_of_ne hki]
            have hbk : b.2 k = a.1 k := (hbj k hk).symm
            have hak : a.1 k = a.2 k := edgeCoord_eq F ha hki
            rw [hwk, hbk, hak]
      have hbw : (piBox F).Adj b.2 w := by
        refine ⟨i, ?_, fun k hk => ?_⟩
        · simp only [w, Function.update_self]
          rw [← hbj i hne]
          exact edgeCoord_adj F ha
        · simp [w, Function.update_of_ne hk]
      have hnadj_uw : ¬ (piBox F).Adj a.1 w := by
        rintro ⟨k, hk, hrest⟩
        by_cases hki : k = i
        · subst hki
          have hwj : a.1 j = w j := hrest j (Ne.symm hne)
          have hwj' : w j = b.2 j := by simp [w, Function.update_of_ne (Ne.symm hne)]
          rw [hwj'] at hwj
          exact hbadj.ne hwj
        · have hwi : a.1 i = w i := hrest i (Ne.symm hki)
          simp only [w, Function.update_self] at hwi
          exact (edgeCoord_adj F ha).ne hwi
      have huniq_w' : ∀ w', w' ≠ a.1 → (piBox F).Adj a.2 w' → (piBox F).Adj b.2 w' → w' = w := by
        intro w' hw'1 hw'2 hw'3
        obtain ⟨k1, hk1, hrest1⟩ := hw'2
        obtain ⟨k2, hk2, hrest2⟩ := hw'3
        funext k
        by_cases hki : k = i
        · subst hki
          simp only [w, Function.update_self]
          by_cases hk1i : k1 = i
          · exfalso
            have hwj : a.2 j = w' j := hrest1 j (by rw [hk1i]; exact Ne.symm hne)
            have haj : a.1 j = a.2 j := edgeCoord_eq F ha (Ne.symm hne)
            have hne_bj : b.2 j ≠ w' j :=
              fun e => hbadj.ne (haj.trans (hwj.trans e.symm))
            have hk2j : k2 = j := by
              by_contra hne2
              exact hne_bj (hrest2 j (Ne.symm hne2))
            have hwi : b.2 i = w' i := hrest2 i (by rw [hk2j]; exact hne)
            have hbi : a.1 i = b.2 i := hbj i hne
            apply hw'1
            funext m
            by_cases hmi : m = i
            · rw [hmi, ← hwi, ← hbi]
            · rw [← hrest1 m (by rw [hk1i]; exact hmi)]
              exact (edgeCoord_eq F ha hmi).symm
          · exact (hrest1 i (Ne.symm hk1i)).symm
        · by_cases hkj : k = j
          · subst hkj
            rw [show w j = b.2 j by simp [w, Function.update_of_ne (Ne.symm hne)]]
            by_cases hk2j : k2 = j
            · exfalso
              have hwi : b.2 i = w' i := hrest2 i (by rw [hk2j]; exact hne)
              have hbi : a.1 i = b.2 i := hbj i hne
              have hne_ai : a.2 i ≠ w' i :=
                fun e => (edgeCoord_adj F ha).ne (hbi.trans (hwi.trans e.symm))
              have hk1i : k1 = i := by
                by_contra hne1
                exact hne_ai (hrest1 i (Ne.symm hne1))
              apply hw'1
              funext m
              by_cases hmi : m = i
              · rw [hmi, ← hwi, ← hbi]
              · rw [← hrest1 m (by rw [hk1i]; exact hmi)]
                exact (edgeCoord_eq F ha hmi).symm
            · exact (hrest2 j (Ne.symm hk2j)).symm
          · rw [show w k = b.2 k by simp [w, Function.update_of_ne hki]]
            have hbk : b.2 k = a.1 k := (hbj k hkj).symm
            have hak : a.1 k = a.2 k := edgeCoord_eq F ha hki
            by_cases hk1k : k1 = k
            · have h1 : a.2 i = w' i := hrest1 i (by rw [hk1k]; exact Ne.symm hki)
              have h2 : a.2 j = w' j := hrest1 j (by rw [hk1k]; exact Ne.symm hkj)
              have hk2i : k2 ≠ i := by
                intro e
                have h3 : b.2 j = w' j := hrest2 j (by rw [e]; exact Ne.symm hne)
                have h4 : a.1 j = a.2 j := edgeCoord_eq F ha (Ne.symm hne)
                exact hbadj.ne (h4.trans (h2.trans h3.symm))
              have h3 : b.2 i = w' i := hrest2 i (Ne.symm hk2i)
              have h4 : a.1 i = b.2 i := hbj i hne
              exact absurd (h4.trans (h3.trans h1.symm)) (edgeCoord_adj F ha).ne
            · rw [← hrest1 k (Ne.symm hk1k), ← hak, ← hbk]
      exact ⟨hne_ab, hnadj_ab, ⟨w, ⟨hwa, haw, hbw⟩, fun y ⟨hy1, hy2, hy3⟩ => huniq_w' y hy1 hy2 hy3⟩,
        fun w' hw'1 hw'2 hw'3 => by rw [huniq_w' w' hw'1 hw'2 hw'3]; exact hnadj_uw⟩
  | refl a => intro ha ha'; rfl
  | symm a b _ ih =>
    intro ha hb
    exact (ih hb ha).symm
  | trans a b c hab _ ih1 ih2 =>
    intro ha hc
    have hb : (piBox F).Adj b.1 b.2 := (prodRel_adj_iff hab).1 ha
    exact (ih1 ha hb).trans (ih2 hb hc)

theorem prodRel_piBox_of_update_adj (hprime : ∀ i, IsPrimeGraph (F i))
    {x y : ∀ i, V i} (hxy : (piBox F).Adj x y) (c : Fin s) (hc : c ≠ edgeCoord F hxy)
    {u v : V c} (huv : (F c).Adj u v) :
    ProdRel (piBox F) (Function.update x c u, Function.update y c u)
      (Function.update x c v, Function.update y c v) := by
  set i := edgeCoord F hxy
  have h1 : (piBox F).Adj (Function.update x c u) (Function.update y c u) := by
    refine ⟨i, ?_, fun j hj => ?_⟩
    · simp only [Function.update_of_ne hc.symm]
      exact edgeCoord_adj F hxy
    · by_cases hjc : j = c
      · subst hjc; simp
      · simp [hjc, edgeCoord_eq F hxy hj]
  have h2 : (piBox F).Adj (Function.update x c v) (Function.update y c v) := by
    refine ⟨i, ?_, fun j hj => ?_⟩
    · simp only [Function.update_of_ne hc.symm]
      exact edgeCoord_adj F hxy
    · by_cases hjc : j = c
      · subst hjc; simp
      · simp [hjc, edgeCoord_eq F hxy hj]
  have hconn : ∀ k, (F k).Connected := fun k => (hprime k).1
  have hne : (piBox F).dist (Function.update x c u) (Function.update x c v) +
      (piBox F).dist (Function.update y c u) (Function.update y c v) ≠
      (piBox F).dist (Function.update x c u) (Function.update y c v) +
      (piBox F).dist (Function.update y c u) (Function.update x c v) := by
    simp only [dist_piBox_eq_sum F hconn]
    have hduv : (F c).dist u v = 1 := dist_eq_one_iff_adj.mpr huv
    have hd1 : ∑ k, (F k).dist (Function.update x c u k) (Function.update x c v k) = 1 := by
      rw [← dist_piBox_eq_sum F hconn, dist_piBox_update F hconn]
      exact hduv
    have hd2 : ∑ k, (F k).dist (Function.update y c u k) (Function.update y c v k) = 1 := by
      rw [← dist_piBox_eq_sum F hconn, dist_piBox_update F hconn]
      exact hduv
    have hd3 : ∑ k, (F k).dist (Function.update x c u k) (Function.update y c v k) = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      have hterm_c : (F c).dist (Function.update x c u c) (Function.update y c v c) = 1 := by
        simpa using hduv
      have hterm_i : ∑ k ∈ Finset.univ.erase c,
          (F k).dist (Function.update x c u k) (Function.update y c v k) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp only [Function.update_of_ne hc.symm]
          exact dist_eq_one_iff_adj.mpr (edgeCoord_adj F hxy)
        · intro k hk hki
          have hkc : k ≠ c := (Finset.mem_erase.1 hk).1
          simp [Function.update_of_ne hkc, edgeCoord_eq F hxy hki]
        · intro hi
          exfalso; apply hi
          exact Finset.mem_erase.2 ⟨hc.symm, Finset.mem_univ i⟩
      omega
    have hd4 : ∑ k, (F k).dist (Function.update y c u k) (Function.update x c v k) = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      have hterm_c : (F c).dist (Function.update y c u c) (Function.update x c v c) = 1 := by
        simpa using hduv
      have hterm_i : ∑ k ∈ Finset.univ.erase c,
          (F k).dist (Function.update y c u k) (Function.update x c v k) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp only [Function.update_of_ne hc.symm]
          exact dist_eq_one_iff_adj.mpr (edgeCoord_adj F hxy).symm
        · intro k hk hki
          have hkc : k ≠ c := (Finset.mem_erase.1 hk).1
          simp [Function.update_of_ne hkc, (edgeCoord_eq F hxy hki).symm]
        · intro hi
          exfalso; apply hi
          exact Finset.mem_erase.2 ⟨hc.symm, Finset.mem_univ i⟩
      omega
    omega
  exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨h1, h2, hne⟩))

theorem prodRel_piBox_fiber_shift (hprime : ∀ i, IsPrimeGraph (F i))
    {x y : ∀ i, V i} (hxy : (piBox F).Adj x y) (z : ∀ i, V i) :
    let i := edgeCoord F hxy
    ProdRel (piBox F) (x, y) (Function.update z i (x i), Function.update z i (y i)) := by
  intro i
  have hconn : ∀ k, (F k).Connected := fun k => (hprime k).1
  suffices key : ∀ S : Finset (Fin s), i ∉ S →
      ProdRel (piBox F) (x, y)
        (fun k => if k ∈ S then z k else x k, fun k => if k ∈ S then z k else y k) by
    have hfin := key (Finset.univ \ {i}) (by simp)
    convert hfin using 2 <;> funext k <;> by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
    · subst hki; simp
    · simp [hki]
  intro S hiS
  induction S using Finset.induction_on with
  | empty =>
    have heq : (fun k => if k ∈ (∅ : Finset (Fin s)) then z k else x k,
        fun k => if k ∈ (∅ : Finset (Fin s)) then z k else y k) = (x, y) := by
      ext k <;> simp
    rw [heq]
    exact Relation.EqvGen.refl (x, y)
  | insert c S hcS ih =>
    have hic : i ≠ c := fun e => hiS (e ▸ Finset.mem_insert_self c S)
    have hiS' : i ∉ S := fun h => hiS (Finset.mem_insert_of_mem h)
    have ih' := ih hiS'
    let xS : ∀ k, V k := fun k => if k ∈ S then z k else x k
    let yS : ∀ k, V k := fun k => if k ∈ S then z k else y k
    have hxSyS : (piBox F).Adj xS yS := by
      refine ⟨i, ?_, fun j hj => ?_⟩
      · have h1 : xS i = x i := by simp [xS, hiS']
        have h2 : yS i = y i := by simp [yS, hiS']
        rw [h1, h2]
        exact edgeCoord_adj F hxy
      · by_cases hjS : j ∈ S
        · simp [xS, yS, hjS]
        · simp [xS, yS, hjS, edgeCoord_eq F hxy hj]
    have hic' : c ≠ edgeCoord F hxSyS := by
      have h1 : xS i = x i := by simp [xS, hiS']
      have h2 : yS i = y i := by simp [yS, hiS']
      have hadj_i : (F i).Adj (xS i) (yS i) := by rw [h1, h2]; exact edgeCoord_adj F hxy
      rw [edgeCoord_eq_of F hxSyS hadj_i]
      exact hic.symm
    obtain ⟨p⟩ := (hconn c).preconnected (x c) (z c)
    have hshift : ∀ {u v : V c}, (F c).Walk u v →
        ProdRel (piBox F) (Function.update xS c u, Function.update yS c u)
          (Function.update xS c v, Function.update yS c v) := by
      intro u v q
      induction q with
      | nil => exact Relation.EqvGen.refl _
      | @cons u w v huw _ ihq =>
        exact Relation.EqvGen.trans _ _ _ (prodRel_piBox_of_update_adj F hprime hxSyS c hic' huw) ihq
    have hstep := hshift p
    have h_u : Function.update xS c (x c) = xS := by
      funext k
      by_cases hkc : k = c
      · rw [hkc]; simp [xS, hcS]
      · simp [Function.update_of_ne hkc]
    have h_uy : Function.update yS c (x c) = yS := by
      funext k
      by_cases hkc : k = c
      · rw [hkc]
        have hxyc : x c = y c := edgeCoord_eq F hxy hic.symm
        simp [yS, hcS, hxyc]
      · simp [Function.update_of_ne hkc]
    have h_vx : Function.update xS c (z c) = fun k => if k ∈ insert c S then z k else x k := by
      funext k
      by_cases hkc : k = c
      · rw [hkc]; simp
      · simp [hkc, xS]
    have h_vy : Function.update yS c (z c) = fun k => if k ∈ insert c S then z k else y k := by
      funext k
      by_cases hkc : k = c
      · rw [hkc]; simp
      · simp [hkc, yS]
    rw [h_u, h_uy, h_vx, h_vy] at hstep
    exact Relation.EqvGen.trans _ _ _ ih' hstep

theorem prodRel_piBox_same_fiber (hprime : ∀ i, IsPrimeGraph (F i))
    (z : ∀ i, V i) (i : Fin s) {a b c d : V i}
    (hab : (F i).Adj a b) (hcd : (F i).Adj c d) :
    ProdRel (piBox F) (Function.update z i a, Function.update z i b)
      (Function.update z i c, Function.update z i d) := by
  have hconn : ∀ k, (F k).Connected := fun k => (hprime k).1
  let E₁ : V i → V i → Prop := fun u v =>
    (F i).Adj u v ∧
      ProdRel (piBox F) (Function.update z i a, Function.update z i b)
        (Function.update z i u, Function.update z i v)
  let E₂ : V i → V i → Prop := fun u v => (F i).Adj u v ∧ ¬ E₁ u v
  by_contra hnot
  have hsym1 : ∀ u v, E₁ u v → E₁ v u := by
    rintro u v ⟨huv, hrel⟩
    refine ⟨huv.symm, Relation.EqvGen.trans _ _ _ hrel ?_⟩
    exact Relation.EqvGen.rel _ _ (Or.inl ⟨piBox_update_adj F z i huv, rfl⟩)
  have hsym2 : ∀ u v, E₂ u v → E₂ v u := by
    rintro u v ⟨huv, hn⟩
    exact ⟨huv.symm, fun h => hn (hsym1 v u h)⟩
  have hdisj : ∀ u v, ¬ (E₁ u v ∧ E₂ u v) := fun _ _ ⟨h1, h2⟩ => h2.2 h1
  have hcov : ∀ u v, (F i).Adj u v ↔ E₁ u v ∨ E₂ u v := fun u v =>
    ⟨fun h => by by_cases h1 : E₁ u v <;> [exact Or.inl h1; exact Or.inr ⟨h, h1⟩],
     fun h => h.elim And.left And.left⟩
  have hne1 : ∃ u v, E₁ u v := ⟨a, b, hab, Relation.EqvGen.refl _⟩
  have hne2 : ∃ u v, E₂ u v := ⟨c, d, hcd, fun h => hnot h.2⟩
  have hclosed : ∀ p q : V i × V i, ProdStep (F i) p q → (E₁ p.1 p.2 ↔ E₁ q.1 q.2) := by
    have key : ∀ p q : V i × V i, ProdStep (F i) p q →
        ProdRel (piBox F) (Function.update z i p.1, Function.update z i p.2)
          (Function.update z i q.1, Function.update z i q.2) := by
      rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
      rcases hpq with ⟨hp, hq⟩ | hth | hnu
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        exact Relation.EqvGen.rel _ _ (Or.inl ⟨piBox_update_adj F z i hp, rfl⟩)
      · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨piBox_update_adj F z i hth.1,
          piBox_update_adj F z i hth.2.1, ?_⟩))
        simp only [dist_piBox_update F hconn]
        exact hth.2.2
      · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨piBox_update_adj F z i hnu.1,
          piBox_update_adj F z i hnu.2.1, congrArg (Function.update z i) hnu.2.2.1, ?_⟩))
        intro husq
        apply hnu.2.2.2
        have hp1q1 : p1 = q1 := hnu.2.2.1
        have hcommon : ∀ w : ∀ k, V k, w ≠ Function.update z i p1 →
            (piBox F).Adj (Function.update z i p2) w →
            (piBox F).Adj (Function.update z i q2) w →
            ∃ u : V i, w = Function.update z i u ∧ u ≠ p1 ∧ (F i).Adj p2 u ∧ (F i).Adj q2 u := by
          intro w hw1 hw2 hw3
          have hne_pq : p2 ≠ q2 := by
            intro e
            apply husq.1
            rw [e]
          have hwi_eq : ∀ k, k ≠ i → w k = z k := by
            intro k hk
            by_contra hne_wk
            obtain ⟨k2, hk2, hrest2⟩ := hw2
            obtain ⟨k3, hk3, hrest3⟩ := hw3
            have hk2k : k2 = k := by
              by_contra h
              exact hne_wk (by simpa [Function.update_of_ne hk] using (hrest2 k (Ne.symm h)).symm)
            have hk3k : k3 = k := by
              by_contra h
              exact hne_wk (by simpa [Function.update_of_ne hk] using (hrest3 k (Ne.symm h)).symm)
            have h1 : p2 = w i := by
              have := hrest2 i (by rw [hk2k]; exact hk.symm)
              simpa using this
            have h2 : q2 = w i := by
              have := hrest3 i (by rw [hk3k]; exact hk.symm)
              simpa using this
            exact hne_pq (h1.trans h2.symm)
          have hw_eq : w = Function.update z i (w i) := by
            funext k
            by_cases hkc : k = i
            · subst hkc; simp
            · simp [Function.update_of_ne hkc, hwi_eq k hkc]
          refine ⟨w i, hw_eq, fun e => hw1 (by rw [hw_eq, e]), ?_, ?_⟩
          · obtain ⟨k, hk, hrest⟩ := hw2
            by_cases hki : k = i
            · subst hki; simpa using hk
            · exfalso
              have h2 := hwi_eq k hki
              exact hk.ne (by simpa [Function.update_of_ne hki] using h2.symm)
          · obtain ⟨k, hk, hrest⟩ := hw3
            by_cases hki : k = i
            · subst hki; simpa using hk
            · exfalso
              have h2 := hwi_eq k hki
              exact hk.ne (by simpa [Function.update_of_ne hki] using h2.symm)
        refine ⟨fun e => husq.1 (by rw [e]), fun hadj => husq.2.1 (piBox_update_adj F z i hadj),
          ?_, fun u hu1 hu2 hu3 hadj => ?_⟩
        · obtain ⟨w, ⟨hw1, hw2, hw3⟩, hwuniq⟩ := husq.2.2.1
          obtain ⟨u, hwu, hu1, hu2, hu3⟩ := hcommon w hw1 hw2 hw3
          refine ⟨u, ⟨hu1, hu2, hu3⟩, fun u' ⟨hu'1, hu'2, hu'3⟩ => ?_⟩
          have hweq := hwuniq (Function.update z i u')
            ⟨fun e => hu'1 (by simpa using congrFun e i),
             piBox_update_adj F z i hu'2, piBox_update_adj F z i hu'3⟩
          rw [hwu] at hweq
          simpa using congrFun hweq i
        · exact husq.2.2.2 (Function.update z i u)
            (fun e => hu1 (by simpa using congrFun e i))
            (piBox_update_adj F z i hu2) (piBox_update_adj F z i hu3)
            (piBox_update_adj F z i hadj)
    intro p q hpq
    have hstep := prodStep_adj hpq
    constructor
    · intro hp
      exact ⟨hstep.2, Relation.EqvGen.trans _ _ _ hp.2 (key p q hpq)⟩
    · intro hq
      exact ⟨hstep.1, Relation.EqvGen.trans _ _ _ hq.2 (Relation.EqvGen.symm _ _ (key p q hpq))⟩
  exact prime_graph_not_split_of_rel (hprime i) E₁ E₂ hsym1 hsym2 hdisj hcov hne1 hne2 hclosed

theorem prodRel_piBox_iff (hprime : ∀ i, IsPrimeGraph (F i))
    {p q : (∀ i, V i) × (∀ i, V i)}
    (hp : (piBox F).Adj p.1 p.2) (hq : (piBox F).Adj q.1 q.2) :
    ProdRel (piBox F) p q ↔ edgeCoord F hp = edgeCoord F hq := by
  refine ⟨fun h => prodRel_piBox_coord_eq F hprime h hp hq, fun heq => ?_⟩
  have h1 := prodRel_piBox_fiber_shift F hprime hp p.1
  have h2 := prodRel_piBox_fiber_shift F hprime hq p.1
  set i := edgeCoord F hp
  have hiq : edgeCoord F hq = i := heq.symm
  have h2' : ProdRel (piBox F) (q.1, q.2)
      (Function.update p.1 i (q.1 i), Function.update p.1 i (q.2 i)) := by
    rw [← hiq]
    exact h2
  have hmid : ProdRel (piBox F)
      (Function.update p.1 i (p.1 i), Function.update p.1 i (p.2 i))
      (Function.update p.1 i (q.1 i), Function.update p.1 i (q.2 i)) :=
    prodRel_piBox_same_fiber F hprime p.1 i (edgeCoord_adj F hp) (hiq ▸ edgeCoord_adj F hq)
  exact Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ hmid (Relation.EqvGen.symm _ _ h2'))

end PiBoxProdRel

/-- **Automorphisms of `piBox` of finite prime graphs** ([HIK11, Thm 6.10]):
proved purely from `IsPrimeGraph` and Mathlib. Every automorphism of `piBox F` acts by
permuting the coordinates via `τ : Perm (Fin s)` and applying factor isomorphisms
`ψ c : F c ≃g F (τ c)`. -/
theorem aut_piBox_of_prime_general (s : ℕ) (V : Fin s → Type) [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (F : ∀ i, SimpleGraph (V i))
    (hprime : ∀ i, IsPrimeGraph (F i)) (φ : piBox F ≃g piBox F) :
    ∃ (τ : Perm (Fin s)) (ψ : ∀ c : Fin s, F c ≃g F (τ c)),
      ∀ z c, φ z (τ c) = ψ c (z c) := by
  classical
  by_cases hs : s = 0
  · subst hs
    exact ⟨1, fun c => Fin.elim0 c, fun z c => Fin.elim0 c⟩
  · have hpos : 0 < s := Nat.pos_of_ne_zero hs
    have hconn : ∀ i, (F i).Connected := fun i => (hprime i).1
    have hnt : ∀ i, Nontrivial (V i) := fun i => (hprime i).2.1
    have hpi_conn : (piBox F).Connected := piBox_connected F hconn
    have hex_nbr : ∀ (c : Fin s) (u : V c), ∃ v : V c, (F c).Adj u v := by
      intro c u
      have : Nontrivial (V c) := hnt c
      obtain ⟨w, hw⟩ := exists_ne u
      obtain ⟨p⟩ := (hconn c).preconnected u w
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ v _ huv _ => exact ⟨v, huv⟩
    obtain ⟨x₀⟩ := hpi_conn.nonempty
    let adjAt : (∀ i, V i) → Fin s → ∀ i, V i := fun x c =>
      Function.update x c (hex_nbr c (x c)).choose
    have hadjAt : ∀ x c, (piBox F).Adj x (adjAt x c) := fun x c => by
      simpa [adjAt] using piBox_update_adj F x c (hex_nbr c (x c)).choose_spec
    have hadjAt_coord : ∀ x c, edgeCoord F (hadjAt x c) = c := fun x c =>
      edgeCoord_eq_of F (hadjAt x c) (by simpa [adjAt] using (hex_nbr c (x c)).choose_spec)
    have hphi_adj : ∀ {x y}, (piBox F).Adj x y → (piBox F).Adj (φ x) (φ y) :=
      fun h => (φ.map_adj_iff).2 h
    let τAt : (∀ i, V i) → Fin s → Fin s := fun x c =>
      edgeCoord F (hphi_adj (hadjAt x c))
    have htau_edge : ∀ x y (hxy : (piBox F).Adj x y),
        edgeCoord F (hphi_adj hxy) = τAt x (edgeCoord F hxy) := by
      intro x y hxy
      set c := edgeCoord F hxy
      have hrel : ProdRel (piBox F) (x, y) (x, adjAt x c) :=
        (prodRel_piBox_iff F hprime hxy (hadjAt x c)).2 (hadjAt_coord x c).symm
      exact prodRel_piBox_coord_eq F hprime (iso_prodRel_map φ hrel) (hphi_adj hxy)
        (hphi_adj (hadjAt x c))
    have htau_adj : ∀ {x y : ∀ i, V i}, (piBox F).Adj x y → ∀ c, τAt x c = τAt y c := by
      intro x y hxy c
      set d := edgeCoord F hxy
      by_cases hcd : c = d
      · have hrel1 : ProdRel (piBox F) (x, adjAt x c) (x, y) :=
          (prodRel_piBox_iff F hprime (hadjAt x c) hxy).2 ((hadjAt_coord x c).trans hcd)
        have hrel2 : ProdRel (piBox F) (x, y) (y, x) :=
          Relation.EqvGen.rel _ _ (Or.inl ⟨hxy, rfl⟩)
        have hrel3 : ProdRel (piBox F) (y, x) (y, adjAt y c) :=
          (prodRel_piBox_iff F hprime hxy.symm (hadjAt y c)).2
            ((edgeCoord_symm F hxy).trans (hcd.symm.trans (hadjAt_coord y c).symm))
        have hrel := Relation.EqvGen.trans _ _ _ hrel1 (Relation.EqvGen.trans _ _ _ hrel2 hrel3)
        exact prodRel_piBox_coord_eq F hprime (iso_prodRel_map φ hrel)
          (hphi_adj (hadjAt x c)) (hphi_adj (hadjAt y c))
      · have hrel1 : ProdRel (piBox F) (x, adjAt x c) (y, adjAt y c) := by
          have hc1 := hadjAt x c
          have hc2 := hadjAt y c
          have heq1 : edgeCoord F hc1 = c := hadjAt_coord x c
          have heq2 : edgeCoord F hc2 = c := hadjAt_coord y c
          exact (prodRel_piBox_iff F hprime hc1 hc2).2 (heq1.trans heq2.symm)
        exact prodRel_piBox_coord_eq F hprime (iso_prodRel_map φ hrel1)
          (hphi_adj (hadjAt x c)) (hphi_adj (hadjAt y c))
    have htau_const : ∀ x c, τAt x c = τAt x₀ c := by
      intro x c
      obtain ⟨w⟩ := hpi_conn.preconnected x x₀
      induction w with
      | nil => rfl
      | @cons a b _ hab _ ih => exact (htau_adj hab c).trans ih
    let τFun : Fin s → Fin s := fun c => τAt x₀ c
    have hphi_coord : ∀ {x y} (hxy : (piBox F).Adj x y),
        edgeCoord F (hphi_adj hxy) = τFun (edgeCoord F hxy) := by
      intro x y hxy
      rw [htau_edge x y hxy, htau_const]
    -- Build inverse using φ.symm
    let τAtInv : (∀ i, V i) → Fin s → Fin s := fun x c =>
      edgeCoord F ((φ.symm.map_adj_iff).2 (hadjAt x c))
    have htauInv_edge : ∀ x y (hxy : (piBox F).Adj x y),
        edgeCoord F ((φ.symm.map_adj_iff).2 hxy) = τAtInv x (edgeCoord F hxy) := by
      intro x y hxy
      set c := edgeCoord F hxy
      have hrel : ProdRel (piBox F) (x, y) (x, adjAt x c) :=
        (prodRel_piBox_iff F hprime hxy (hadjAt x c)).2 (hadjAt_coord x c).symm
      exact prodRel_piBox_coord_eq F hprime (iso_prodRel_map φ.symm hrel)
        ((φ.symm.map_adj_iff).2 hxy) ((φ.symm.map_adj_iff).2 (hadjAt x c))
    have htauInv_adj : ∀ {x y : ∀ i, V i}, (piBox F).Adj x y → ∀ c, τAtInv x c = τAtInv y c := by
      intro x y hxy c
      set d := edgeCoord F hxy
      by_cases hcd : c = d
      · have hrel1 : ProdRel (piBox F) (x, adjAt x c) (x, y) :=
          (prodRel_piBox_iff F hprime (hadjAt x c) hxy).2 ((hadjAt_coord x c).trans hcd)
        have hrel2 : ProdRel (piBox F) (x, y) (y, x) :=
          Relation.EqvGen.rel _ _ (Or.inl ⟨hxy, rfl⟩)
        have hrel3 : ProdRel (piBox F) (y, x) (y, adjAt y c) :=
          (prodRel_piBox_iff F hprime hxy.symm (hadjAt y c)).2
            ((edgeCoord_symm F hxy).trans (hcd.symm.trans (hadjAt_coord y c).symm))
        have hrel := Relation.EqvGen.trans _ _ _ hrel1 (Relation.EqvGen.trans _ _ _ hrel2 hrel3)
        exact prodRel_piBox_coord_eq F hprime (iso_prodRel_map φ.symm hrel)
          ((φ.symm.map_adj_iff).2 (hadjAt x c)) ((φ.symm.map_adj_iff).2 (hadjAt y c))
      · have hrel1 : ProdRel (piBox F) (x, adjAt x c) (y, adjAt y c) :=
          (prodRel_piBox_iff F hprime (hadjAt x c) (hadjAt y c)).2
            ((hadjAt_coord x c).trans (hadjAt_coord y c).symm)
        exact prodRel_piBox_coord_eq F hprime (iso_prodRel_map φ.symm hrel1)
          ((φ.symm.map_adj_iff).2 (hadjAt x c)) ((φ.symm.map_adj_iff).2 (hadjAt y c))
    have htauInv_const : ∀ x c, τAtInv x c = τAtInv (φ x₀) c := by
      have key : ∀ {x y : ∀ i, V i}, (piBox F).Reachable x y → ∀ c, τAtInv x c = τAtInv y c := by
        intro x y ⟨w⟩ c
        induction w with
        | nil => rfl
        | @cons a b _ hab _ ih => exact (htauInv_adj hab c).trans ih
      intro x c
      exact key (hpi_conn.preconnected x (φ x₀)) c
    let τInvFun : Fin s → Fin s := fun c => τAtInv (φ x₀) c
    have hleft_inv : ∀ c, τInvFun (τFun c) = c := by
      intro c
      have h1 := htauInv_edge (φ x₀) (φ (adjAt x₀ c)) (hphi_adj (hadjAt x₀ c))
      have h2 := hphi_coord (hadjAt x₀ c)
      rw [hadjAt_coord x₀ c] at h2
      rw [h2] at h1
      have h3 : edgeCoord F ((φ.symm.map_adj_iff).2 (hphi_adj (hadjAt x₀ c))) = c := by
        apply edgeCoord_eq_of F
        have h4 := edgeCoord_adj F (hadjAt x₀ c)
        rw [hadjAt_coord x₀ c] at h4
        simpa using h4
      rw [h3] at h1
      exact h1.symm
    have hright_inv : ∀ c, τFun (τInvFun c) = c := by
      intro c
      have hadj_sym : (piBox F).Adj (φ.symm (φ x₀)) (φ.symm (adjAt (φ x₀) c)) :=
        (φ.symm.map_adj_iff).2 (hadjAt (φ x₀) c)
      have h1 := hphi_coord hadj_sym
      have h2 := htauInv_edge (φ x₀) (adjAt (φ x₀) c) (hadjAt (φ x₀) c)
      rw [hadjAt_coord (φ x₀) c] at h2
      rw [h2] at h1
      have h3 : edgeCoord F (hphi_adj hadj_sym) = c := by
        apply edgeCoord_eq_of F
        have h4 := edgeCoord_adj F (hadjAt (φ x₀) c)
        rw [hadjAt_coord (φ x₀) c] at h4
        simpa using h4
      rw [h3] at h1
      exact h1.symm
    let τ : Perm (Fin s) := ⟨τFun, τInvFun, hleft_inv, hright_inv⟩
    have hcoord_dep : ∀ (x y : ∀ i, V i) (c : Fin s), x c = y c → φ x (τ c) = φ y (τ c) := by
      intro x y c hxyc
      suffices key : ∀ S : Finset (Fin s), c ∉ S →
          φ x (τ c) = φ (fun k => if k ∈ S then y k else x k) (τ c) by
        have hfin := key (Finset.univ \ {c}) (by simp)
        convert hfin using 2
        funext k
        by_cases hkc : k = c
        · subst hkc; simp [hxyc]
        · simp [hkc]
      intro S hcS
      induction S using Finset.induction_on with
      | empty => rfl
      | insert d S hdS ih =>
        have hcd : d ≠ c := fun e => hcS (e ▸ Finset.mem_insert_self d S)
        have hcS' : c ∉ S := fun h => hcS (Finset.mem_insert_of_mem h)
        rw [ih hcS']
        let xS : ∀ k, V k := fun k => if k ∈ S then y k else x k
        obtain ⟨p⟩ := (hconn d).preconnected (xS d) (y d)
        have hwalk : ∀ {u v : V d}, (F d).Walk u v →
            φ (Function.update xS d u) (τ c) = φ (Function.update xS d v) (τ c) := by
          intro u v q
          induction q with
          | nil => rfl
          | @cons u w v huw _ ihq =>
            have hstep : (piBox F).Adj (Function.update xS d u) (Function.update xS d w) :=
              piBox_update_adj F xS d huw
            have hco : edgeCoord F hstep = d :=
              edgeCoord_eq_of F hstep (by simpa using huw)
            have hco_phi : edgeCoord F (hphi_adj hstep) = τ d := by
              rw [hphi_coord hstep, hco]; rfl
            have htau_ne : τ c ≠ τ d := τ.injective.ne hcd.symm
            have heq := edgeCoord_eq F (hphi_adj hstep) (by rw [hco_phi]; exact htau_ne)
            exact heq.trans ihq
        have h_u : Function.update xS d (xS d) = xS := Function.update_eq_self d xS
        have h_v : Function.update xS d (y d) = fun k => if k ∈ insert d S then y k else x k := by
          funext k
          by_cases hkd : k = d
          · subst hkd; simp
          · simp [hkd, xS]
        have hw := hwalk p
        rw [h_u, h_v] at hw
        exact hw
    have hcoord_dep_inv : ∀ (x y : ∀ i, V i) (c : Fin s),
        x (τ c) = y (τ c) → φ.symm x c = φ.symm y c := by
      intro x y c hxyc
      suffices key : ∀ S : Finset (Fin s), (τ c) ∉ S →
          φ.symm x c = φ.symm (fun k => if k ∈ S then y k else x k) c by
        have hfin := key (Finset.univ \ {τ c}) (by simp)
        convert hfin using 2
        funext k
        by_cases hkc : k = τ c
        · subst hkc; simp [hxyc]
        · simp [hkc]
      intro S hcS
      induction S using Finset.induction_on with
      | empty => rfl
      | insert d S hdS ih =>
        have hcd : d ≠ τ c := fun e => hcS (e ▸ Finset.mem_insert_self d S)
        have hcS' : (τ c) ∉ S := fun h => hcS (Finset.mem_insert_of_mem h)
        rw [ih hcS']
        let xS : ∀ k, V k := fun k => if k ∈ S then y k else x k
        obtain ⟨p⟩ := (hconn d).preconnected (xS d) (y d)
        have hwalk : ∀ {u v : V d}, (F d).Walk u v →
            φ.symm (Function.update xS d u) c = φ.symm (Function.update xS d v) c := by
          intro u v q
          induction q with
          | nil => rfl
          | @cons u w v huw _ ihq =>
            have hstep : (piBox F).Adj (Function.update xS d u) (Function.update xS d w) :=
              piBox_update_adj F xS d huw
            have hco : edgeCoord F hstep = d :=
              edgeCoord_eq_of F hstep (by simpa using huw)
            have hco_phi : edgeCoord F ((φ.symm.map_adj_iff).2 hstep) = τ.symm d := by
              rw [htauInv_edge _ _ hstep, htauInv_const, hco]; rfl
            have htau_ne : c ≠ τ.symm d := fun e => hcd (by rw [e, τ.apply_symm_apply])
            have heq := edgeCoord_eq F ((φ.symm.map_adj_iff).2 hstep)
              (by rw [hco_phi]; exact htau_ne)
            exact heq.trans ihq
        have h_u : Function.update xS d (xS d) = xS := Function.update_eq_self d xS
        have h_v : Function.update xS d (y d) = fun k => if k ∈ insert d S then y k else x k := by
          funext k
          by_cases hkd : k = d
          · subst hkd; simp
          · simp [hkd, xS]
        have hw := hwalk p
        rw [h_u, h_v] at hw
        exact hw
    let ψ : ∀ c : Fin s, F c ≃g F (τ c) := fun c =>
      { toFun := fun u => φ (Function.update x₀ c u) (τ c)
        invFun := fun v => φ.symm (Function.update (φ x₀) (τ c) v) c
        left_inv := fun u => by
          dsimp only
          have h := hcoord_dep_inv (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c u) (τ c)))
            (φ (Function.update x₀ c u)) c (by simp)
          rw [h, φ.symm_apply_apply, Function.update_self]
        right_inv := fun v => by
          dsimp only
          have h := hcoord_dep (Function.update x₀ c (φ.symm (Function.update (φ x₀) (τ c) v) c))
            (φ.symm (Function.update (φ x₀) (τ c) v)) c (by simp)
          rw [h, φ.apply_symm_apply, Function.update_self]
        map_rel_iff' := fun {u v} => by
          constructor
          · intro hadj
            have hstep : (piBox F).Adj (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c u) (τ c)))
                (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c v) (τ c))) :=
              piBox_update_adj F (φ x₀) (τ c) hadj
            have hco : edgeCoord F hstep = τ c := edgeCoord_eq_of F hstep (by simpa using hadj)
            have hco_inv : edgeCoord F ((φ.symm.map_adj_iff).2 hstep) = c := by
              rw [htauInv_edge _ _ hstep, htauInv_const, hco]
              exact τ.left_inv c
            have hadj_c := edgeCoord_adj F ((φ.symm.map_adj_iff).2 hstep)
            rw [hco_inv] at hadj_c
            have hu1 := hcoord_dep_inv (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c u) (τ c)))
              (φ (Function.update x₀ c u)) c (by simp)
            have hv1 := hcoord_dep_inv (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c v) (τ c)))
              (φ (Function.update x₀ c v)) c (by simp)
            rw [hu1, hv1, φ.symm_apply_apply, φ.symm_apply_apply,
              Function.update_self, Function.update_self] at hadj_c
            exact hadj_c
          · intro hadj
            have hstep : (piBox F).Adj (Function.update x₀ c u) (Function.update x₀ c v) :=
              piBox_update_adj F x₀ c hadj
            have hco : edgeCoord F hstep = c := edgeCoord_eq_of F hstep (by simpa using hadj)
            have hco_phi : edgeCoord F (hphi_adj hstep) = τ c := by
              rw [hphi_coord hstep, hco]; rfl
            have hadj_tc := edgeCoord_adj F (hphi_adj hstep)
            rw [hco_phi] at hadj_tc
            exact hadj_tc }
    refine ⟨τ, ψ, fun z c => ?_⟩
    exact hcoord_dep z (Function.update x₀ c (z c)) c (by simp)

/-- Fiber-permutation form of `aut_piBox_of_prime_general`. -/
theorem aut_piBox_of_prime_fibers (s : ℕ) (V : Fin s → Type) [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (F : ∀ i, SimpleGraph (V i))
    (hprime : ∀ i, IsPrimeGraph (F i)) (φ : piBox F ≃g piBox F) :
    ∃ (τ : Perm (Fin s)) (σ : ∀ c : Fin s, V c ≃ V (τ c)),
      ∀ c x, φ '' {z : ∀ i, V i | z c = x} = {z : ∀ i, V i | z (τ c) = σ c x} := by
  obtain ⟨τ, ψ, hψ⟩ := aut_piBox_of_prime_general s V F hprime φ
  refine ⟨τ, fun c => (ψ c).toEquiv, fun c x => ?_⟩
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hψ w c, hw]
    rfl
  · intro hz
    refine ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
    have h1 := hψ (φ.symm z) c
    rw [φ.apply_symm_apply] at h1
    apply (ψ c).injective
    exact h1.symm.trans hz

/-- Wreath-product embedding for automorphisms of a graph `Γ` with a valid uniform `FHSOut`
factorization whose factor graphs are prime (`aut_piBox_of_prime`). -/
theorem aut_piBox_of_prime {N m l : ℕ} {Γ : GraphData} {out : FHSOut Γ.N}
    (hN : Γ.N = N) (hs : out.s = l) (hsizes : ∀ i, out.sizes i = m)
    (hcoord : CoordOK Γ out) (hprime : ∀ i, IsPrimeGraph (out.factorGraph i))
    (g : Perm (Fin N)) (hg : ∀ u v : Fin N,
      Γ.toGraph.Adj (finCongr hN.symm (g u)) (finCongr hN.symm (g v)) ↔
        Γ.toGraph.Adj (finCongr hN.symm u) (finCongr hN.symm v)) :
    ∃ w : Wr m l, ∀ u : Fin N, ∀ c : Fin l,
      (finCongr (hsizes (finCongr hs.symm c))
        (out.coord (finCongr hN.symm (g u)) (finCongr hs.symm c))) =
        w.left c (finCongr (hsizes (finCongr hs.symm (w.right⁻¹ c)))
          (out.coord (finCongr hN.symm u) (finCongr hs.symm (w.right⁻¹ c)))) := by
  let eΓ : Γ.toGraph ≃g piBox out.factorGraph :=
    ⟨(coordIso hcoord).toEquiv, fun {a b} => (coordIso hcoord).map_rel_iff'⟩
  let gΓ : Perm (Fin Γ.N) := (finCongr hN.symm).permCongr g
  have hgΓ : ∀ a b : Fin Γ.N, Γ.toGraph.Adj (gΓ a) (gΓ b) ↔ Γ.toGraph.Adj a b := by
    intro a b
    have h1 := hg (finCongr hN a) (finCongr hN b)
    simpa [gΓ, Equiv.permCongr_apply] using h1
  let φΓ : Γ.toGraph ≃g Γ.toGraph := ⟨gΓ, fun {a b} => hgΓ a b⟩
  let φ : piBox out.factorGraph ≃g piBox out.factorGraph :=
    eΓ.symm.trans (φΓ.trans eΓ)
  obtain ⟨τ, ψ, hψ⟩ := aut_piBox_of_prime_general out.s (fun i => Fin (out.sizes i))
    out.factorGraph hprime φ
  let τl : Perm (Fin l) := (finCongr hs).permCongr τ
  have hj_eq : ∀ c : Fin l, τ (finCongr hs.symm (τl⁻¹ c)) = finCongr hs.symm c := by
    intro c
    apply Fin.ext
    change (τ ((finCongr hs).symm (τl.symm c))).1 = (finCongr hs.symm c).1
    have hτl_sym : τl.symm c = finCongr hs (τ.symm (finCongr hs.symm c)) := rfl
    rw [hτl_sym]
    simp
  let σl : Fin l → Perm (Fin m) := fun c =>
    let i := finCongr hs.symm (τl⁻¹ c)
    let j := finCongr hs.symm c
    let eqv : Fin (out.sizes i) ≃ Fin m := finCongr (hsizes i)
    let eqv' : Fin (out.sizes j) ≃ Fin m := finCongr (hsizes j)
    let eqvτ : Fin (out.sizes (τ i)) ≃ Fin (out.sizes j) := finCongr (by rw [hj_eq c])
    eqv.symm.trans ((ψ i).toEquiv.trans (eqvτ.trans eqv'))
  refine ⟨⟨σl, τl⟩, fun u c => ?_⟩
  let a : Fin Γ.N := finCongr hN.symm u
  have hφ_eval : φ (out.coord a) = out.coord (gΓ a) := by
    change eΓ (φΓ (eΓ.symm (out.coord a))) = out.coord (gΓ a)
    have heΓ_a : eΓ a = out.coord a := rfl
    rw [← heΓ_a, eΓ.symm_apply_apply]
    rfl
  let i : Fin out.s := finCongr hs.symm (τl⁻¹ c)
  let j : Fin out.s := finCongr hs.symm c
  have hψ_eval := hψ (out.coord a) i
  rw [hφ_eval] at hψ_eval
  have hgΓ_a : gΓ a = finCongr hN.symm (g u) := by
    simp [gΓ, a, Equiv.permCongr_apply]
  rw [hgΓ_a] at hψ_eval
  apply Fin.ext
  have hval := congrArg Fin.val hψ_eval
  have hL : (finCongr (hsizes j) (out.coord (finCongr hN.symm (g u)) j)).1 =
      (out.coord (finCongr hN.symm (g u)) j).1 := rfl
  have hR : (σl c (finCongr (hsizes i) (out.coord a i))).1 = (ψ i (out.coord a i)).1 := rfl
  rw [hL, hR]
  rw [← congrArg (fun k => (out.coord (finCongr hN.symm (g u)) k).1) (hj_eq c)]
  exact hval

end AutPiBox

/-! ## Section 2: `CartProdCand`, `findCartCandsP`, and `paFactorizeP` -/

section CartProdCands

/-- A validated Cartesian product-action candidate of degree `n = m ^ l` (`l ≥ 2`, `m ≥ 2`),
extracted from a connected symmetrized 2-orbital graph `Γ` and its FHS factorization `out`. -/
structure CartProdCand (n : ℕ) where
  l : ℕ
  m : ℕ
  hl : 2 ≤ l
  hm : 2 ≤ m
  hpow : n = m ^ l
  Γ : GraphData
  hN : Γ.N = n
  out : FHSOut Γ.N
  hs : out.s = l
  hsizes : ∀ i, out.sizes i = m
  hcoord : CoordOK Γ out

namespace CartProdCand

/-- Coordinate map `Fin n → Fin c.l → Fin c.m` induced by `c.out.coord`. -/
def coord {n : ℕ} (c : CartProdCand n) (u : Fin n) (i : Fin c.l) : Fin c.m :=
  finCongr (c.hsizes (finCongr c.hs.symm i))
    (c.out.coord (finCongr c.hN.symm u) (finCongr c.hs.symm i))

/-- Inverse coordinate map `(Fin c.l → Fin c.m) → Fin n`. -/
def coordInv {n : ℕ} (c : CartProdCand n) (z : Fin c.l → Fin c.m) : Fin n :=
  finCongr c.hN
    (GaloisGroups.coordInv c.hcoord fun i =>
      finCongr (c.hsizes i).symm (z (finCongr c.hs i)))

theorem coord_coordInv {n : ℕ} (c : CartProdCand n) (z : Fin c.l → Fin c.m) :
    c.coord (c.coordInv z) = z := by
  funext j
  unfold coord coordInv
  have heq_v : finCongr c.hN.symm (finCongr c.hN
      (GaloisGroups.coordInv c.hcoord fun i =>
        finCongr (c.hsizes i).symm (z (finCongr c.hs i)))) =
      GaloisGroups.coordInv c.hcoord fun i =>
        finCongr (c.hsizes i).symm (z (finCongr c.hs i)) := by
    apply Fin.ext; rfl
  rw [heq_v, GaloisGroups.coord_coordInv]
  apply Fin.ext
  have hj : (finCongr c.hs (finCongr c.hs.symm j)).1 = j.1 := rfl
  exact congrArg (fun k : Fin c.l => (z k).1) (Fin.ext hj)

theorem coordInv_coord {n : ℕ} (c : CartProdCand n) (u : Fin n) :
    c.coordInv (c.coord u) = u := by
  unfold coordInv
  have hvec : (fun i : Fin c.out.s =>
      finCongr (c.hsizes i).symm (c.coord u (finCongr c.hs i))) =
      c.out.coord (finCongr c.hN.symm u) := by
    funext i
    apply Fin.ext
    change (c.out.coord (finCongr c.hN.symm u) (finCongr c.hs.symm (finCongr c.hs i))).1 =
      (c.out.coord (finCongr c.hN.symm u) i).1
    have hi : (finCongr c.hs.symm (finCongr c.hs i)).1 = i.1 := rfl
    exact congrArg (fun k : Fin c.out.s => (c.out.coord (finCongr c.hN.symm u) k).1) (Fin.ext hi)
  rw [hvec]
  have h1 : GaloisGroups.coordInv c.hcoord (c.out.coord (finCongr c.hN.symm u)) =
      finCongr c.hN.symm u := by
    apply c.hcoord.1
    exact GaloisGroups.coord_coordInv c.hcoord _
  rw [h1]
  apply Fin.ext; rfl

/-- Computable equivalence `Fin n ≃ (Fin c.l → Fin c.m)`. -/
def coordVecEquiv {n : ℕ} (c : CartProdCand n) : Fin n ≃ (Fin c.l → Fin c.m) where
  toFun := c.coord
  invFun := c.coordInv
  left_inv := c.coordInv_coord
  right_inv := c.coord_coordInv

/-- Embedding `Wr c.m c.l →* Perm (Fin n)` via `c.coordVecEquiv` and `vecHom`. -/
def wrToPerm {n : ℕ} (c : CartProdCand n) : Wr c.m c.l →* Perm (Fin n) :=
  (Equiv.permCongrHom c.coordVecEquiv.symm).toMonoidHom.comp (vecHom c.m c.l)

theorem wrToPerm_injective {n : ℕ} (c : CartProdCand n) : Function.Injective c.wrToPerm :=
  (Equiv.permCongrHom c.coordVecEquiv.symm).injective.comp (vecHom_injective c.hm)

theorem coord_wrToPerm {n : ℕ} (c : CartProdCand n) (w : Wr c.m c.l) (u : Fin n)
    (i : Fin c.l) :
    c.coord (c.wrToPerm w u) i = w.left i (c.coord u (w.right⁻¹ i)) := by
  change (c.coordVecEquiv (c.coordVecEquiv.symm (vecAct w (c.coordVecEquiv u)))) i = _
  rw [c.coordVecEquiv.apply_symm_apply]
  rfl

/-- All factor graphs of `c.out` are prime graphs. -/
def isPrimeFactors {n : ℕ} (c : CartProdCand n) : Prop :=
  ∀ i, IsPrimeGraph (c.out.factorGraph i)

/-- Every permutation in `G` is an automorphism of `c.Γ.toGraph`. -/
def autInvariant {n : ℕ} (c : CartProdCand n) (G : Subgroup (Perm (Fin n))) : Prop :=
  ∀ g ∈ G, ∀ u v : Fin n,
    c.Γ.toGraph.Adj (finCongr c.hN.symm (g u)) (finCongr c.hN.symm (g v)) ↔
      c.Γ.toGraph.Adj (finCongr c.hN.symm u) (finCongr c.hN.symm v)

/-- If `c.isPrimeFactors` and `c.autInvariant G`, then `G ≤ c.wrToPerm.range`. -/
theorem gal_subset_wr_of_prime {n : ℕ} (c : CartProdCand n) {G : Subgroup (Perm (Fin n))}
    (hprime : c.isPrimeFactors) (hinv : c.autInvariant G) :
    G ≤ c.wrToPerm.range := by
  intro g hg
  obtain ⟨w, hw⟩ := aut_piBox_of_prime c.hN c.hs c.hsizes c.hcoord hprime g (hinv g hg)
  refine ⟨w, ?_⟩
  apply Equiv.ext
  intro u
  apply c.coordVecEquiv.injective
  funext i
  change c.coord (c.wrToPerm w u) i = c.coord (g u) i
  rw [c.coord_wrToPerm]
  exact (hw u i).symm

/-- Convert a `CartProdCand n` to the `(N, out, l, m)` tuple representation. -/
def toSigma {n : ℕ} (c : CartProdCand n) : Σ N : ℕ, FHSOut N × ℕ × ℕ :=
  ⟨c.Γ.N, c.out, c.l, c.m⟩

end CartProdCand

/-- Validate a factorization answer `out` of `Γ` as a uniform Cartesian product candidate of
degree `n = m ^ s` with `2 ≤ s` and `max mMin 2 ≤ m`. -/
def candOfFHS (n mMin : ℕ) (Γ : GraphData) (out : FHSOut Γ.N) : Option (CartProdCand n) :=
  if hN : Γ.N = n then
    if hs : 2 ≤ out.s then
      let m := out.sizes ⟨0, by omega⟩
      if hm : max mMin 2 ≤ m then
        if hpow : n = m ^ out.s then
          if hsizes : ∀ i : Fin out.s, out.sizes i = m then
            if hcoord : CoordOK Γ out then
              some ⟨out.s, m, hs, by omega, hpow, Γ, hN, out, rfl, hsizes, hcoord⟩
            else none
          else none
        else none
      else none
    else none
  else none

/-- Check whether `Γ` is connected via `PolyTools.graphComponentsP`. -/
def isConnectedGraphP (Γ : GraphData) : GProg Bool := do
  let comps ← graphComponentsP Γ
  pure (decide (comps.length = 1))

/-- Filter a list of graphs to connected ones using `isConnectedGraphP`. -/
def filterConnectedGraphsP (graphs : List GraphData) : GProg (List GraphData) := do
  let tagged ← graphs.mapM fun Γ => do
    let b ← isConnectedGraphP Γ
    pure (if b then some Γ else none)
  pure (tagged.filterMap id)

/-- Enumerate all validated Cartesian product-action candidates from connected symmetrized
2-orbital graphs of `f`. -/
def findCartCandsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (mMin : ℕ) :
    GProg (List (CartProdCand f.natDegree)) := do
  let graphs ← symOrbitalGraphsP f a
  let connGraphs ← filterConnectedGraphsP graphs
  stepsLinP (connGraphs.length * (f.natDegree * f.natDegree + 1) + 1)
  let cands ← connGraphs.mapM fun Γ => do
    let out ← cartesianFactorP Γ
    pure (candOfFHS f.natDegree mMin Γ out)
  pure (cands.filterMap id)

/-- One comparison step for `bestCartCand`. -/
def bestCartCandStep {n : ℕ} (acc : Option (CartProdCand n)) (c : CartProdCand n) :
    Option (CartProdCand n) :=
  match acc with
  | none => some c
  | some c₀ => if c₀.l < c.l then some c else some c₀

/-- Choose the Cartesian product candidate maximizing the number of factors `c.l`. -/
def bestCartCand {n : ℕ} (cands : List (CartProdCand n)) : Option (CartProdCand n) :=
  cands.foldl bestCartCandStep none

/-- Run `findCartCandsP` and select the candidate maximizing the number of factors `l`. -/
def paFactorizeP (f : ℤ[X]) (a : List (ℚ × ℚ)) (mMin : ℕ) :
    GProg (Option (CartProdCand f.natDegree)) := do
  let cands ← findCartCandsP f a mMin
  pure (bestCartCand cands)

section ComputableSection2Checks
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.CartProdCand.coord
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.CartProdCand.coordInv
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.CartProdCand.coordVecEquiv
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.CartProdCand.wrToPerm
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.candOfFHS
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.isConnectedGraphP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.filterConnectedGraphsP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.findCartCandsP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.bestCartCand
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.paFactorizeP
end ComputableSection2Checks

open SimpleGraph in
theorem graphComponents_length_one_iff (Γ : GraphData) :
    (graphComponents Γ).length = 1 ↔ Γ.toGraph.Connected := by
  constructor
  · intro hlen
    obtain ⟨B, hB⟩ := List.length_eq_one_iff.1 hlen
    have hBmem : B ∈ graphComponents Γ := by rw [hB]; exact List.mem_cons_self
    have hBne : B ≠ [] := graphComponents_nonempty Γ B hBmem
    obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil B hBne
    have : Nonempty (Fin Γ.N) := ⟨u₀⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨B₁, hB₁, hu⟩ := graphComponents_cover Γ u
    obtain ⟨B₂, hB₂, hv⟩ := graphComponents_cover Γ v
    rw [hB, List.mem_singleton] at hB₁ hB₂
    rw [hB₁] at hu
    rw [hB₂] at hv
    exact (graphComponents_same_iff Γ u v).1 ⟨B, hBmem, hu, hv⟩
  · intro hconn
    obtain ⟨u₀⟩ := hconn.nonempty
    have hpos : 0 < Γ.N := Fin.pos u₀
    let z : Fin Γ.N := ⟨0, hpos⟩
    have hz : z ∈ compReps Γ := (mem_compReps_iff Γ z).2 fun j _ => Nat.zero_le j.1
    have huniq : ∀ i ∈ compReps Γ, i = z := fun i hi => by
      apply Fin.ext
      have hle := (mem_compReps_iff Γ i).1 hi z (hconn.preconnected i z)
      exact Nat.le_zero.1 hle
    have hnodup : (compReps Γ).Nodup := (List.nodup_finRange Γ.N).filter _
    have hreps : compReps Γ = [z] := by
      cases hcr : compReps Γ with
      | nil => rw [hcr] at hz; cases hz
      | cons a l =>
        have ha : a = z := huniq a (hcr ▸ List.mem_cons_self)
        subst ha
        have hlnil : l = [] := by
          cases hl : l with
          | nil => rfl
          | cons b l' =>
            have hb : b = z := huniq b (hcr ▸ List.mem_cons_of_mem _ (hl ▸ List.mem_cons_self))
            rw [hcr, hl, hb] at hnodup
            exact absurd List.mem_cons_self (List.nodup_cons.1 hnodup).1
        rw [hlnil]
    rw [graphComponents_eq, hreps]
    rfl

theorem isConnectedGraphP_run {O : GOracle} (Γ : GraphData) :
    (isConnectedGraphP Γ).run O = true ↔ Γ.toGraph.Connected := by
  simp only [isConnectedGraphP, Prog.run_bind, run_graphComponentsP, Prog.run_pure',
    decide_eq_true_eq]
  exact graphComponents_length_one_iff Γ

theorem mem_filterConnectedGraphsP_iff (O : GOracle) (graphs : List GraphData) (Γ : GraphData) :
    Γ ∈ (filterConnectedGraphsP graphs).run O ↔ Γ ∈ graphs ∧ Γ.toGraph.Connected := by
  rw [filterConnectedGraphsP, Prog.run_bind, Prog.run_pure', List.mem_filterMap]
  simp only [id_eq, Prog.run_mapM, List.mem_map]
  constructor
  · rintro ⟨o, ⟨Γ', hΓ', hEq⟩, hsome⟩
    simp only [Prog.run_bind, Prog.run_pure'] at hEq
    rw [← hEq] at hsome
    split_ifs at hsome with hb
    obtain ⟨rfl⟩ := Option.some.inj hsome
    exact ⟨hΓ', (isConnectedGraphP_run Γ).1 hb⟩
  · rintro ⟨hΓ, hconn⟩
    refine ⟨some Γ, ⟨Γ, hΓ, ?_⟩, rfl⟩
    simp only [Prog.run_bind, Prog.run_pure']
    simp [(isConnectedGraphP_run Γ).2 hconn]

theorem filterConnectedGraphsP_length_le (O : GOracle) (graphs : List GraphData) :
    ((filterConnectedGraphsP graphs).run O).length ≤ graphs.length := by
  rw [filterConnectedGraphsP, Prog.run_bind, Prog.run_pure']
  refine le_trans (List.length_filterMap_le id _) ?_
  rw [Prog.run_mapM, List.length_map]

/-- Soundness of `findCartCandsP`: every returned candidate has connected `Γ`, prime factor graphs,
`GalLab f ℓ`-invariance, `max mMin 2 ≤ cand.m`, and `GalLab f ℓ ≤ cand.wrToPerm.range`
(proved via `aut_piBox_of_prime`). -/
theorem findCartCandsP_sound {O : GOracle} (hO : Level0Spec O) (hfhs : FHSSpec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (mMin : ℕ) {cand : CartProdCand f.natDegree}
    (hcand : cand ∈ (findCartCandsP f a mMin).run O) :
    cand.Γ.toGraph.Connected ∧
      cand.isPrimeFactors ∧
      cand.autInvariant (GalLab f ℓ) ∧
      max mMin 2 ≤ cand.m ∧
      GalLab f ℓ ≤ cand.wrToPerm.range := by
  simp only [findCartCandsP, Prog.run_bind, Prog.run_pure', List.mem_filterMap, id_eq] at hcand
  obtain ⟨o, ho, hsome⟩ := hcand
  rw [Prog.run_mapM, List.mem_map] at ho
  obtain ⟨Γ, hΓconn, hΓout⟩ := ho
  simp only [Prog.run_bind, run_cartesianFactorP, Prog.run_pure'] at hΓout
  rw [← hΓout] at hsome
  simp only [candOfFHS] at hsome
  split_ifs at hsome with hN hs hm hpow hsizes hcoord
  cases hsome
  obtain ⟨hΓ'mem, hconn⟩ := (mem_filterConnectedGraphsP_iff O _ Γ).1 hΓconn
  have hprime : ∀ i, IsPrimeGraph ((ansFHS O Γ).factorGraph i) := (hfhs Γ hconn).1
  have hspec := (symOrbitalGraphsP_spec hO hg).1 Γ hΓ'mem
  obtain ⟨hN', -, -, hinv', -⟩ := hspec
  have hinv : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin f.natDegree,
      Γ.toGraph.Adj (finCongr hN.symm (g u)) (finCongr hN.symm (g v)) ↔
        Γ.toGraph.Adj (finCongr hN.symm u) (finCongr hN.symm v) :=
    fun g hgG u v => hinv' g hgG u v
  refine ⟨hconn, hprime, hinv, hm, ?_⟩
  exact CartProdCand.gal_subset_wr_of_prime _ hprime hinv

theorem bestCartCand_foldl_mem {n : ℕ} (cands : List (CartProdCand n))
    (acc : Option (CartProdCand n)) {c : CartProdCand n}
    (hc : cands.foldl bestCartCandStep acc = some c) :
    acc = some c ∨ c ∈ cands := by
  induction cands generalizing acc with
  | nil => exact Or.inl hc
  | cons x xs ih =>
    simp only [List.foldl_cons] at hc
    rcases ih _ hc with h | h
    · cases acc with
      | none =>
        simp only [bestCartCandStep] at h
        have hxc : x = c := Option.some.inj h
        exact Or.inr (hxc ▸ List.mem_cons_self)
      | some c₀ =>
        simp only [bestCartCandStep] at h
        split_ifs at h
        · have hxc : x = c := Option.some.inj h
          exact Or.inr (hxc ▸ List.mem_cons_self)
        · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem bestCartCand_mem {n : ℕ} {cands : List (CartProdCand n)} {c : CartProdCand n}
    (hc : bestCartCand cands = some c) : c ∈ cands := by
  rcases bestCartCand_foldl_mem cands none hc with h | h
  · cases h
  · exact h

theorem bestCartCand_foldl_max {n : ℕ} (cands : List (CartProdCand n))
    (acc : Option (CartProdCand n)) :
    (∀ c₀, acc = some c₀ → ∃ c, cands.foldl bestCartCandStep acc = some c ∧ c₀.l ≤ c.l) ∧
    (∀ c₀ ∈ cands, ∃ c, cands.foldl bestCartCandStep acc = some c ∧ c₀.l ≤ c.l) := by
  induction cands generalizing acc with
  | nil =>
    refine ⟨fun c₀ h => ⟨c₀, h, le_rfl⟩, fun c₀ h => by cases h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have ih' := ih (bestCartCandStep acc x)
    constructor
    · intro c₀ hacc
      subst hacc
      cases hlt : decide (c₀.l < x.l) with
      | true =>
        have hlt' : c₀.l < x.l := of_decide_eq_true hlt
        have hstep : bestCartCandStep (some c₀) x = some x := by simp [bestCartCandStep, hlt']
        rw [hstep]
        obtain ⟨c, hc, hle⟩ := (ih (some x)).1 x rfl
        exact ⟨c, hc, le_trans (le_of_lt hlt') hle⟩
      | false =>
        have hlt' : ¬ c₀.l < x.l := of_decide_eq_false hlt
        have hstep : bestCartCandStep (some c₀) x = some c₀ := by simp [bestCartCandStep, hlt']
        rw [hstep]
        exact (ih (some c₀)).1 c₀ rfl
    · intro c₀ hc₀
      rcases List.mem_cons.1 hc₀ with rfl | hmem
      · cases acc with
        | none =>
          have hstep : bestCartCandStep none c₀ = some c₀ := rfl
          rw [hstep]
          exact (ih (some c₀)).1 c₀ rfl
        | some a =>
          by_cases hlt : a.l < c₀.l
          · have hstep : bestCartCandStep (some a) c₀ = some c₀ := by simp [bestCartCandStep, hlt]
            rw [hstep]
            exact (ih (some c₀)).1 c₀ rfl
          · have hstep : bestCartCandStep (some a) c₀ = some a := by simp [bestCartCandStep, hlt]
            rw [hstep]
            obtain ⟨c, hc, hle⟩ := (ih (some a)).1 a rfl
            exact ⟨c, hc, le_trans (not_lt.1 hlt) hle⟩
      · exact ih'.2 c₀ hmem

theorem bestCartCand_isSome_of_mem {n : ℕ} {cands : List (CartProdCand n)} {c₀ : CartProdCand n}
    (hc₀ : c₀ ∈ cands) : ∃ c, bestCartCand cands = some c ∧ c₀.l ≤ c.l :=
  (bestCartCand_foldl_max cands none).2 c₀ hc₀

theorem paFactorizeP_sound {O : GOracle} (hO : Level0Spec O) (hfhs : FHSSpec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (mMin : ℕ) {cand : CartProdCand f.natDegree}
    (hcand : (paFactorizeP f a mMin).run O = some cand) :
    cand.Γ.toGraph.Connected ∧
      cand.isPrimeFactors ∧
      cand.autInvariant (GalLab f ℓ) ∧
      max mMin 2 ≤ cand.m ∧
      GalLab f ℓ ≤ cand.wrToPerm.range := by
  simp only [paFactorizeP, Prog.run_bind, Prog.run_pure'] at hcand
  exact findCartCandsP_sound hO hfhs hg mMin (bestCartCand_mem hcand)

/-- The symmetrized orbital graph of `x₀ : Fin 2 ↪ Fin n` under `G`. -/
def orbGraph {n : ℕ} (G : Subgroup (Perm (Fin n))) (x₀ : Fin 2 ↪ Fin n) : SimpleGraph (Fin n) where
  Adj i j := (∃ π ∈ G, π (x₀ 0) = i ∧ π (x₀ 1) = j) ∨ (∃ π ∈ G, π (x₀ 0) = j ∧ π (x₀ 1) = i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by
    rcases h with ⟨π, -, h0, h1⟩ | ⟨π, -, h0, h1⟩
    · exact (show (0 : Fin 2) ≠ 1 by decide) (x₀.injective (π.injective (h0.trans h1.symm)))
    · exact (show (0 : Fin 2) ≠ 1 by decide) (x₀.injective (π.injective (h0.trans h1.symm)))⟩

/-- Complete graphs of size `≥ 2` are prime graphs. -/
theorem completeGraph_isPrimeGraph (n : ℕ) (hn : 2 ≤ n) :
    IsPrimeGraph (⊤ : SimpleGraph (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨⟨fun u v => ?_⟩, ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by
    have hv := congrArg Fin.val h; simp at hv⟩, ?_⟩
  · by_cases huv : u = v
    · rw [huv]
    · exact ((SimpleGraph.top_adj u v).2 huv).reachable
  · intro β γ G H hntβ hntγ
    refine ⟨fun e => ?_⟩
    obtain ⟨b₁, b₂, hb⟩ := hntβ.exists_pair_ne
    obtain ⟨c₁, c₂, hc⟩ := hntγ.exists_pair_ne
    have hne : (b₁, c₁) ≠ (b₂, c₂) := fun h => hb (congrArg Prod.fst h)
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj (e.symm (b₁, c₁)) (e.symm (b₂, c₂)) :=
      (SimpleGraph.top_adj _ _).2 (e.symm.injective.ne hne)
    have hbox : (G □ H).Adj (b₁, c₁) (b₂, c₂) := (e.symm.map_adj_iff).1 hadj
    rcases hbox with ⟨-, hcc⟩ | ⟨-, hbb⟩
    · exact hc hcc
    · exact hb hbb

/-- Completeness of `findCartCandsP` and `paFactorizeP` under `SabidussiUnique` whenever some
symmetrized 2-orbital graph is isomorphic to a Cartesian product of `l ≥ 2` prime graphs on `Fin m`
(`max mMin 2 ≤ m`). -/
theorem findCartCandsP_complete_of_prime_factor {O : GOracle} (hO : Level0Spec O)
    (hfhs : FHSSpec O) (hSab : SabidussiUnique)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {mMin l m : ℕ} (hl : 2 ≤ l) (hm : max mMin 2 ≤ m)
    (F : ∀ _ : Fin l, SimpleGraph (Fin m)) (hFprime : ∀ i, IsPrimeGraph (F i))
    (x₀ : Fin 2 ↪ Fin f.natDegree) (eOrb : orbGraph (GalLab f ℓ) x₀ ≃g piBox F) :
    (∃ cand ∈ (findCartCandsP f a mMin).run O, cand.l = l ∧ cand.m = m) ∧
      (∃ best, (paFactorizeP f a mMin).run O = some best ∧ l ≤ best.l) := by
  obtain ⟨Γ, hΓmem, hN, -, -, hadjΓ⟩ := (symOrbitalGraphsP_spec hO hg).2 x₀
  let eΓ0 : Γ.toGraph ≃g orbGraph (GalLab f ℓ) x₀ :=
    ⟨finCongr hN, fun {u v} => by
      have h1 := hadjΓ (finCongr hN u) (finCongr hN v)
      have hu : finCongr hN.symm (finCongr hN u) = u := by apply Fin.ext; rfl
      have hv : finCongr hN.symm (finCongr hN v) = v := by apply Fin.ext; rfl
      rw [hu, hv] at h1
      exact h1.symm⟩
  let eΓ : Γ.toGraph ≃g piBox F := eΓ0.trans eOrb
  have hpi_conn : (piBox F).Connected := piBox_connected F fun i => (hFprime i).1
  have hconn : Γ.toGraph.Connected := by
    obtain ⟨v₀⟩ := hpi_conn.nonempty
    have : Nonempty (Fin Γ.N) := ⟨eΓ.symm v₀⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hpi_conn.preconnected (eΓ u) (eΓ v)
    have w' := w.map ⟨eΓ.symm, fun {a b} hab => (eΓ.symm.map_adj_iff).2 hab⟩
    simpa using w'.reachable
  obtain ⟨hFHS_prime, eOut, heOut⟩ := hfhs Γ hconn
  set out := ansFHS O Γ
  let eProd : piBox out.factorGraph ≃g piBox F := eOut.symm.trans eΓ
  obtain ⟨πs, hπs⟩ := hSab out.s l (fun i => Fin (out.sizes i)) (fun _ => Fin m)
    out.factorGraph F hFHS_prime hFprime ⟨eProd⟩
  have hs_eq : out.s = l := by
    have hc := Fintype.card_congr πs
    simpa using hc
  have hsizes : ∀ i : Fin out.s, out.sizes i = m := fun i => by
    obtain ⟨eFactor⟩ := hπs i
    have hc := Fintype.card_congr eFactor.toEquiv
    simpa using hc
  have hcoord : CoordOK Γ out := coordOK_of_valid heOut
  have hpow : f.natDegree = out.sizes ⟨0, by omega⟩ ^ out.s := by
    have hc := Fintype.card_congr eΓ.toEquiv
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ] at hc
    rw [hN, ← hs_eq, ← hsizes ⟨0, by omega⟩] at hc
    exact hc
  have hm0 : max mMin 2 ≤ out.sizes ⟨0, by omega⟩ := by
    rw [hsizes ⟨0, by omega⟩]; exact hm
  have hs2 : 2 ≤ out.s := by omega
  have hsizes' : ∀ i : Fin out.s, out.sizes i = out.sizes ⟨0, by omega⟩ := fun i =>
    (hsizes i).trans (hsizes ⟨0, by omega⟩).symm
  set cand : CartProdCand f.natDegree :=
    ⟨out.s, out.sizes ⟨0, by omega⟩, hs2, by omega, hpow, Γ, hN, out, rfl, hsizes', hcoord⟩
  have hcand_some : candOfFHS f.natDegree mMin Γ out = some cand := by
    unfold candOfFHS
    dsimp only
    split_ifs
    rfl
  have hmem_conn : Γ ∈ (filterConnectedGraphsP ((symOrbitalGraphsP f a).run O)).run O :=
    (mem_filterConnectedGraphsP_iff O _ Γ).2 ⟨hΓmem, hconn⟩
  have hmem_cand : cand ∈ (findCartCandsP f a mMin).run O := by
    simp only [findCartCandsP, Prog.run_bind, Prog.run_pure', List.mem_filterMap, id_eq,
      Prog.run_mapM, List.mem_map]
    refine ⟨some cand, ⟨Γ, hmem_conn, ?_⟩, rfl⟩
    simp only [run_cartesianFactorP]
    exact hcand_some
  refine ⟨⟨cand, hmem_cand, hs_eq, hsizes ⟨0, by omega⟩⟩, ?_⟩
  obtain ⟨best, hbest, hle⟩ := bestCartCand_isSome_of_mem hmem_cand
  refine ⟨best, ?_, hs_eq ▸ hle⟩
  simp only [paFactorizeP, Prog.run_bind, Prog.run_pure']
  exact hbest

/-- Completeness of `findCartCandsP` and `paFactorizeP` when `GalLab f ℓ` embeds into `Wr m r`
containing `S^r` for a 2-transitive factor `S` and acting transitively on the `r ≥ 2` coordinates. -/
theorem findCartCandsP_complete_of_twoTrans {O : GOracle} (hO : Level0Spec O)
    (hfhs : FHSSpec O) (hSab : SabidussiUnique)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {mMin r m : ℕ} (hr : 2 ≤ r) (hm : max mMin 2 ≤ m)
    (ι : Fin f.natDegree ≃ (Fin r → Fin m))
    (hle : (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ≤ (vecHom m r).range)
    (S : Subgroup (Perm (Fin m))) (h2tr : MulAction.IsMultiplyPretransitive S (Fin m) 2)
    (hbase : ∀ (c : Fin r) (s : S),
      vecHom m r ⟨Function.update 1 c s.1, 1⟩ ∈
        (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom)
    (htop : ∀ c : Fin r, ∃ w : Wr m r,
      vecHom m r w ∈ (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ∧
        w.right ⟨0, by omega⟩ = c) :
    (∃ cand ∈ (findCartCandsP f a mMin).run O, cand.l = r ∧ cand.m = m) ∧
      (∃ best, (paFactorizeP f a mMin).run O = some best ∧ r ≤ best.l) := by
  let z0 : Fin r → Fin m := fun _ => ⟨0, by omega⟩
  let z1 : Fin r → Fin m := Function.update z0 ⟨0, by omega⟩ ⟨1, by omega⟩
  have hz_ne : z0 ≠ z1 := fun h => by
    have h0 := congrFun h ⟨0, by omega⟩
    have hv := congrArg Fin.val h0
    simp [z0, z1] at hv
  let x₀ : Fin 2 ↪ Fin f.natDegree :=
    ⟨fun i => if i = 0 then ι.symm z0 else ι.symm z1, fun i j hij => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (ι.symm.injective hij) hz_ne
      · exact absurd (ι.symm.injective hij.symm) hz_ne
      · rfl⟩
  have hx0_0 : x₀ 0 = ι.symm z0 := rfl
  have hx0_1 : x₀ 1 = ι.symm z1 := rfl
  have h1tr : MulAction.IsPretransitive S (Fin m) := by
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab; exact ⟨1, one_smul _ _⟩
    · have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by
        have hv := congrArg Fin.val h; simp at hv⟩⟩
      let xa : Fin 2 ↪ Fin m := ⟨fun i => if i = 0 then a else b, fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all⟩
      obtain ⟨c, hc⟩ := exists_ne b
      let xb : Fin 2 ↪ Fin m := ⟨fun i => if i = 0 then b else c, fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
      obtain ⟨s, hs⟩ := h2tr.exists_smul_eq xa xb
      refine ⟨s, ?_⟩
      have h0 := congrArg (fun e : Fin 2 ↪ Fin m => e 0) hs
      change s.1 a = b at h0
      exact h0
  have hbase_all : ∀ fS : Fin r → S,
      vecHom m r ⟨fun c => (fS c).1, 1⟩ ∈
        (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom := by
    intro fS
    let G' := (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom
    suffices key : ∀ T : Finset (Fin r),
        vecHom m r ⟨fun c => if c ∈ T then (fS c).1 else 1, 1⟩ ∈ G' by
      change vecHom m r ⟨fun c => (fS c).1, 1⟩ ∈ G'
      simpa using key Finset.univ
    intro T
    induction T using Finset.induction_on with
    | empty =>
      convert G'.one_mem
      ext c x
      simp [vecHom, vecAct]
    | insert c T hcT ih =>
      have heq : (⟨fun d => if d ∈ insert c T then (fS d).1 else 1, 1⟩ : Wr m r) =
          ⟨Function.update 1 c (fS c).1, 1⟩ * ⟨fun d => if d ∈ T then (fS d).1 else 1, 1⟩ := by
        ext d x
        · simp only [Wr.mul_left_apply, inv_one, Perm.mul_apply]
          by_cases hdc : d = c
          · subst hdc; simp [hcT]
          · simp [hdc]; rfl
        · simp
      rw [heq, map_mul]
      exact G'.mul_mem (hbase c (fS c)) ih
  have hadj : ∀ u v : Fin f.natDegree,
      (orbGraph (GalLab f ℓ) x₀).Adj u v ↔
        (boxPow (⊤ : SimpleGraph (Fin m)) r).Adj (ι u) (ι v) := by
    intro u v
    constructor
    · rintro (⟨π, hπ, hu, hv⟩ | ⟨π, hπ, hv, hu⟩)
      · obtain ⟨w, hw⟩ := hle ⟨π, hπ, rfl⟩
        have hπ_ι : ∀ z, ι (π (ι.symm z)) = vecAct w z := fun z => by
          have := congrArg (fun p : Perm (Fin r → Fin m) => p z) hw
          simpa [Equiv.permCongrHom, Equiv.permCongr_apply, vecHom] using this.symm
        have hu_eq : ι u = vecAct w z0 := by rw [← hu, hx0_0]; exact hπ_ι z0
        have hv_eq : ι v = vecAct w z1 := by rw [← hv, hx0_1]; exact hπ_ι z1
        refine ⟨w.right ⟨0, by omega⟩, ?_, fun j hj => ?_⟩
        · rw [SimpleGraph.top_adj, hu_eq, hv_eq, vecAct, vecAct]
          have hj0 : w.right⁻¹ (w.right ⟨0, by omega⟩) = ⟨0, by omega⟩ :=
            Equiv.symm_apply_apply _ _
          rw [hj0]
          intro h
          have h01 := (w.left (w.right ⟨0, by omega⟩)).injective h
          have hval := congrArg Fin.val h01
          simp [z0, z1] at hval
        · rw [hu_eq, hv_eq, vecAct, vecAct]
          congr 1
          have hj0 : w.right⁻¹ j ≠ ⟨0, by omega⟩ := fun e =>
            hj (by rw [← e]; exact (Equiv.apply_symm_apply _ _).symm)
          exact (Function.update_of_ne hj0 ⟨1, by omega⟩ z0).symm
      · obtain ⟨w, hw⟩ := hle ⟨π, hπ, rfl⟩
        have hπ_ι : ∀ z, ι (π (ι.symm z)) = vecAct w z := fun z => by
          have := congrArg (fun p : Perm (Fin r → Fin m) => p z) hw
          simpa [Equiv.permCongrHom, Equiv.permCongr_apply, vecHom] using this.symm
        have hu_eq : ι u = vecAct w z1 := by rw [← hu, hx0_1]; exact hπ_ι z1
        have hv_eq : ι v = vecAct w z0 := by rw [← hv, hx0_0]; exact hπ_ι z0
        refine ⟨w.right ⟨0, by omega⟩, ?_, fun j hj => ?_⟩
        · rw [SimpleGraph.top_adj, hu_eq, hv_eq, vecAct, vecAct]
          have hj0 : w.right⁻¹ (w.right ⟨0, by omega⟩) = ⟨0, by omega⟩ :=
            Equiv.symm_apply_apply _ _
          rw [hj0]
          intro h
          have h01 := (w.left (w.right ⟨0, by omega⟩)).injective h
          have hval := congrArg Fin.val h01
          simp [z0, z1] at hval
        · rw [hu_eq, hv_eq, vecAct, vecAct]
          congr 1
          have hj0 : w.right⁻¹ j ≠ ⟨0, by omega⟩ := fun e =>
            hj (by rw [← e]; exact (Equiv.apply_symm_apply _ _).symm)
          exact Function.update_of_ne hj0 ⟨1, by omega⟩ z0
    · rintro ⟨c, hc, hrest⟩
      rw [SimpleGraph.top_adj] at hc
      obtain ⟨w₁, hw₁G, hw₁c⟩ := htop c
      let a₀ := (vecAct w₁ z0) c
      let a₁ := (vecAct w₁ z1) c
      have ha_ne : a₀ ≠ a₁ := by
        intro h
        simp only [a₀, a₁, vecAct, ← hw₁c] at h
        have h01 := (w₁.left (w₁.right ⟨0, by omega⟩)).injective h
        have hv := congrArg Fin.val h01
        simp [z0, z1] at hv
      let ea : Fin 2 ↪ Fin m := ⟨fun i => if i = 0 then a₀ else a₁, fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
      let eb : Fin 2 ↪ Fin m := ⟨fun i => if i = 0 then ι u c else ι v c, fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
      obtain ⟨s_c, hs_c⟩ := h2tr.exists_smul_eq ea eb
      have hs_c0 : s_c.1 a₀ = ι u c := by
        have h0 := congrArg (fun e : Fin 2 ↪ Fin m => e 0) hs_c
        change s_c.1 a₀ = ι u c at h0
        exact h0
      have hs_c1 : s_c.1 a₁ = ι v c := by
        have h1 := congrArg (fun e : Fin 2 ↪ Fin m => e 1) hs_c
        change s_c.1 a₁ = ι v c at h1
        exact h1
      have ht : ∀ j : Fin r, ∃ t : S, t.1 ((vecAct w₁ z0) j) = ι u j := fun j =>
        h1tr.exists_smul_eq ((vecAct w₁ z0) j) (ι u j)
      let fS : Fin r → S := fun j => if j = c then s_c else (ht j).choose
      have hprod_mem := hbase_all fS
      have htot_mem := ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom).mul_mem hprod_mem hw₁G
      rw [← map_mul] at htot_mem
      obtain ⟨π, hπG, hπ_eq⟩ := htot_mem
      refine Or.inl ⟨π, hπG, ι.injective ?_, ι.injective ?_⟩
      · have hcall := congrArg (fun p : Perm (Fin r → Fin m) => p z0) hπ_eq
        have hlhs : ((Equiv.permCongrHom ι).toMonoidHom π) z0 = ι (π (x₀ 0)) := by
          rw [hx0_0]
          simp [Equiv.permCongrHom, Equiv.permCongr_apply]
        rw [hlhs] at hcall
        rw [hcall]
        funext j
        change vecAct (⟨fun d => (fS d).1, 1⟩ * w₁) z0 j = ι u j
        rw [vecAct_mul]
        change (fS j).1 ((vecAct w₁ z0) j) = ι u j
        by_cases hjc : j = c
        · rw [hjc]; simp only [fS, ↓reduceIte]; exact hs_c0
        · simp [fS, hjc, (ht j).choose_spec]
      · have hcall := congrArg (fun p : Perm (Fin r → Fin m) => p z1) hπ_eq
        have hlhs : ((Equiv.permCongrHom ι).toMonoidHom π) z1 = ι (π (x₀ 1)) := by
          rw [hx0_1]
          simp [Equiv.permCongrHom, Equiv.permCongr_apply]
        rw [hlhs] at hcall
        rw [hcall]
        funext j
        change vecAct (⟨fun d => (fS d).1, 1⟩ * w₁) z1 j = ι v j
        rw [vecAct_mul]
        change (fS j).1 ((vecAct w₁ z1) j) = ι v j
        by_cases hjc : j = c
        · rw [hjc]; simp only [fS, ↓reduceIte]; exact hs_c1
        · have hj0 : w₁.right⁻¹ j ≠ ⟨0, by omega⟩ := fun e =>
            hjc (by rw [← hw₁c, ← e]; exact (Equiv.apply_symm_apply _ _).symm)
          have hz10 : (vecAct w₁ z1) j = (vecAct w₁ z0) j := by
            simp only [vecAct, z1]
            rw [Function.update_of_ne hj0]
          rw [hz10, ← hrest j hjc]
          simp [fS, hjc, (ht j).choose_spec]
  exact findCartCandsP_complete_of_prime_factor hO hfhs hSab hg hr hm
    (fun _ => ⊤) (fun _ => completeGraph_isPrimeGraph m (by omega)) x₀ ⟨ι, fun {u v} => (hadj u v).symm⟩

/-! ### Cost of `findCartCandsP` and `paFactorizeP` -/

theorem symOrbitalGraphsP_length_bound {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, ((symOrbitalGraphsP f a).run O).length ≤
      K * (f.natDegree ^ 2 + inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := tupleOrbFastP_size hO hA 2
  refine ⟨K, fun f a => ?_⟩
  simp only [symOrbitalGraphsP, Prog.run_bind, Prog.run_pure', List.length_map]
  exact (length_filterMap_head_le_sum _).trans (hK f a)

theorem symOrbitalGraphsP_N_eq {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    ∀ Γ ∈ (symOrbitalGraphsP f a).run O, Γ.N = f.natDegree := by
  intro Γ hΓ
  simp only [symOrbitalGraphsP, Prog.run_bind, Prog.run_pure', List.mem_map,
    List.mem_filterMap] at hΓ
  obtain ⟨x₀, -, rfl⟩ := hΓ
  exact symOrbitalGraph_N _ x₀

theorem findCartCandsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a mMin,
      (findCartCandsP f a mMin).cost O ≤ K * (f.natDegree + inSize f a + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := symOrbitalGraphsP_cost hO hA
  obtain ⟨Klen, hKlen⟩ := symOrbitalGraphsP_length_bound hO hA
  obtain ⟨Kgc, hKgc⟩ := graphComponentsP_cost hO
  obtain ⟨Kfhs, hKfhs⟩ := cost_cartesianFactorP_polyB hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let L : ℕ → ℕ := fun X => Klen * (X ^ 2 + X + 2) ^ Klen
  have hL : PolyB L :=
    polyB_mul (polyB_const Klen)
      (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Klen)
  have hGcB : PolyB fun X => Kgc * (X + 2) ^ Kgc :=
    polyB_mul (polyB_const Kgc) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kgc)
  have hFhsB : PolyB fun X => Kfhs * (X + 2) ^ Kfhs :=
    polyB_mul (polyB_const Kfhs) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kfhs)
  obtain ⟨Kf1, hKf1⟩ := polyB_mul hL hGcB
  obtain ⟨Kf2, hKf2⟩ := polyB_mul hL hFhsB
  have hStepB : PolyB fun X => (L X * (X * X + 1) + 1) * (K₀ * 3 ^ K₀) :=
    polyB_mul
      (polyB_add (polyB_mul hL (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1)))
        (polyB_const 1))
      (polyB_const (K₀ * 3 ^ K₀))
  have hSymB : PolyB fun X => Ks * (X ^ 2 + X + 2) ^ Ks :=
    polyB_mul (polyB_const Ks)
      (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Ks)
  obtain ⟨KSym, hKSym⟩ := hSymB
  obtain ⟨KStep, hKStep⟩ := hStepB
  let K := KSym + Kf1 + KStep + Kf2
  refine ⟨K, fun f a mMin => ?_⟩
  set X := f.natDegree + inSize f a
  have hsym_c : (symOrbitalGraphsP f a).cost O ≤ KSym * (X + 2) ^ KSym := by
    refine (hKs f a).trans (le_trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left ?_ Ks)) (hKSym X))
    have : f.natDegree ≤ X := Nat.le_add_right _ _
    have : inSize f a ≤ X := Nat.le_add_left _ _
    nlinarith
  set graphs := (symOrbitalGraphsP f a).run O
  have hlen_g : graphs.length ≤ L X := by
    refine (hKlen f a).trans (Nat.mul_le_mul_left Klen (Nat.pow_le_pow_left ?_ Klen))
    have : f.natDegree ≤ X := Nat.le_add_right _ _
    have : inSize f a ≤ X := Nat.le_add_left _ _
    nlinarith
  have hN_g : ∀ Γ ∈ graphs, Γ.N ≤ X := fun Γ hΓ => by
    rw [symOrbitalGraphsP_N_eq f a Γ hΓ]
    exact Nat.le_add_right _ _
  have hfilt_c : (filterConnectedGraphsP graphs).cost O ≤ Kf1 * (X + 2) ^ Kf1 := by
    simp only [filterConnectedGraphsP, Prog.cost_bind, Prog.cost_pure', add_zero]
    refine ((Prog.cost_mapM_le O _ graphs fun Γ hΓ => ?_).trans
      (Nat.mul_le_mul_right _ hlen_g)).trans (hKf1 X)
    simp only [isConnectedGraphP, Prog.cost_bind, Prog.cost_pure', add_zero]
    exact (hKgc Γ).trans (Nat.mul_le_mul_left Kgc (Nat.pow_le_pow_left (by have := hN_g Γ hΓ; omega) Kgc))
  set connGraphs := (filterConnectedGraphsP graphs).run O
  have hconn_sub : ∀ Γ ∈ connGraphs, Γ ∈ graphs := fun Γ hΓ =>
    ((mem_filterConnectedGraphsP_iff O graphs Γ).1 hΓ).1
  have hlen_c : connGraphs.length ≤ L X :=
    (filterConnectedGraphsP_length_le O graphs).trans hlen_g
  have hstep_c : (stepsLinP (connGraphs.length * (f.natDegree * f.natDegree + 1) + 1)).cost O ≤
      KStep * (X + 2) ^ KStep := by
    refine (cost_stepsLinP hK₀ _).trans (le_trans (Nat.mul_le_mul_right _ ?_) (hKStep X))
    have h1 : f.natDegree ≤ X := Nat.le_add_right _ _
    have h2 : f.natDegree * f.natDegree + 1 ≤ X * X + 1 := by nlinarith
    exact Nat.add_le_add_right (Nat.mul_le_mul hlen_c h2) 1
  have hmap_c : (connGraphs.mapM fun Γ => do
      let out ← cartesianFactorP Γ
      pure (candOfFHS f.natDegree mMin Γ out)).cost O ≤ Kf2 * (X + 2) ^ Kf2 := by
    refine ((Prog.cost_mapM_le O _ connGraphs fun Γ hΓ => ?_).trans
      (Nat.mul_le_mul_right _ hlen_c)).trans (hKf2 X)
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    exact (hKfhs Γ).trans (Nat.mul_le_mul_left Kfhs
      (Nat.pow_le_pow_left (by have := hN_g Γ (hconn_sub Γ hΓ); omega) Kfhs))
  simp only [findCartCandsP, Prog.cost_bind, Prog.cost_pure', add_zero]
  have e1 := pow_le_pow_add_two (X := X) (by omega : KSym ≤ K)
  have e2 := pow_le_pow_add_two (X := X) (by omega : Kf1 ≤ K)
  have e3 := pow_le_pow_add_two (X := X) (by omega : KStep ≤ K)
  have e4 := pow_le_pow_add_two (X := X) (by omega : Kf2 ≤ K)
  have hsum_le : KSym * (X + 2) ^ KSym + (Kf1 * (X + 2) ^ Kf1 +
      (KStep * (X + 2) ^ KStep + Kf2 * (X + 2) ^ Kf2)) ≤ K * (X + 2) ^ K := by
    have p1 : KSym * (X + 2) ^ KSym ≤ KSym * (X + 2) ^ K := Nat.mul_le_mul_left _ e1
    have p2 : Kf1 * (X + 2) ^ Kf1 ≤ Kf1 * (X + 2) ^ K := Nat.mul_le_mul_left _ e2
    have p3 : KStep * (X + 2) ^ KStep ≤ KStep * (X + 2) ^ K := Nat.mul_le_mul_left _ e3
    have p4 : Kf2 * (X + 2) ^ Kf2 ≤ Kf2 * (X + 2) ^ K := Nat.mul_le_mul_left _ e4
    have hKeq : K * (X + 2) ^ K = KSym * (X + 2) ^ K + (Kf1 * (X + 2) ^ K +
        (KStep * (X + 2) ^ K + Kf2 * (X + 2) ^ K)) := by
      dsimp only [K]; ring
    rw [hKeq]
    exact Nat.add_le_add p1 (Nat.add_le_add p2 (Nat.add_le_add p3 p4))
  exact (Nat.add_le_add hsym_c (Nat.add_le_add hfilt_c (Nat.add_le_add hstep_c hmap_c))).trans hsum_le

theorem paFactorizeP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a mMin,
      (paFactorizeP f a mMin).cost O ≤ K * (f.natDegree + inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := findCartCandsP_cost hO hA
  refine ⟨K, fun f a mMin => ?_⟩
  simp only [paFactorizeP, Prog.cost_bind, Prog.cost_pure', add_zero]
  exact hK f a mMin

end CartProdCands

end GaloisGroups.E2E.Primitive.CartProdCore

