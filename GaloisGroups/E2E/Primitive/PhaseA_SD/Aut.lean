import Mathlib
import GaloisGroups.E2E.Primitive.PhaseA_SD.Recover
import GaloisGroups.E2E.Primitive.PhaseA_SD.RecoverComplete
import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Core.LandauProg
import GaloisGroups.E2E.CameronGalois.ThreeCycles

/-!
# Automorphism Enumeration, Coordinate Permutations, and Invariants (`Aut`)

Provides the computable `Aut(T)` / `Out(T)` enumeration `sdAutP`, explicit `Perm (Fin m)`
realization `sdPermFin`, `rightCoordStep`, `sdNormalCoreGens`, `sdOGenOfAut`, `sdFoliationList`,
and their algebraic / cardinality specifications for `PhaseA_SD`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators Polynomial GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core

/-! ## 1. Pure & Computable `Aut(T)` and Permutation Builders -/

section SDAutComputable

/-- BFS closure of `{t₁, t₂}` in `(Fin t, mulT)` (`fuel = t` rounds). -/
def bfsGenPair (t : ℕ) (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) (t₁ t₂ : Fin t) : Bool :=
  let e0 : Fin t := ⟨0, ht0⟩
  let st0 := [e0, t₁, t₂].foldl (fun (st : Array Bool × List (Fin t) × List (Fin t)) z =>
    if st.1.getD z.1 false then st
    else (st.1.set! z.1 true, z :: st.2.1, z :: st.2.2)) (Array.replicate t false, [], [])
  let rec go : ℕ → Array Bool → List (Fin t) → List (Fin t) → Bool
    | 0, _, all, _ => all.length == t
    | _ + 1, _, all, [] => all.length == t
    | fuel + 1, seen, all, frontier =>
      let st1 := frontier.foldl (fun st a =>
        pushIfUnseen (mulT t₁ a) (pushIfUnseen (mulT a t₁)
          (pushIfUnseen (mulT t₂ a) (pushIfUnseen (mulT a t₂) st)))) (seen, all, [])
      if st1.2.1.length == t then true
      else go fuel st1.1 st1.2.1 st1.2.2
  go t st0.1 st0.2.1 st0.2.2

/-- Find the first generating pair `(t₁, t₂)` of `(Fin t, mulT)`. -/
def findGenPair (t : ℕ) (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) : Option (Fin t × Fin t) :=
  (List.finRange t).findSome? fun a =>
    (List.finRange t).findSome? fun b =>
      if bfsGenPair t ht0 mulT a b then some (a, b) else none

/-- Extend `(t₁ ↦ y₁, t₂ ↦ y₂)` to an injective endomorphism table `Array (Fin t)` if consistent. -/
def extendAutMap (t : ℕ) (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) (t₁ t₂ y₁ y₂ : Fin t) :
    Option (Array (Fin t)) :=
  let e0 : Fin t := ⟨0, ht0⟩
  let init : Option (Array Bool × Array (Fin t) × List (Fin t)) :=
    some ((Array.replicate t false).set! e0.1 true, (Array.replicate t e0).set! e0.1 e0, [e0])
  let stepIns (st : Option (Array Bool × Array (Fin t) × List (Fin t))) (a fa : Fin t) :
      Option (Array Bool × Array (Fin t) × List (Fin t)) :=
    match st with
    | none => none
    | some (seen, mapArr, q) =>
      if seen.getD a.1 false then
        if mapArr.getD a.1 e0 == fa then some (seen, mapArr, q) else none
      else
        some (seen.set! a.1 true, mapArr.set! a.1 fa, a :: q)
  let st0 := stepIns (stepIns init t₁ y₁) t₂ y₂
  let rec go : ℕ → Option (Array Bool × Array (Fin t) × List (Fin t)) → Option (Array (Fin t))
    | _, none => none
    | 0, some (_, mapArr, _) => some mapArr
    | _ + 1, some (_, mapArr, []) => some mapArr
    | fuel + 1, some (seen, mapArr, frontier) =>
      let nxt := frontier.foldl (fun acc a =>
        match acc with
        | none => none
        | some s =>
          let fa := mapArr.getD a.1 e0
          let s1 := stepIns (some s) (mulT a t₁) (mulT fa y₁)
          let s2 := stepIns s1 (mulT t₁ a) (mulT y₁ fa)
          let s3 := stepIns s2 (mulT a t₂) (mulT fa y₂)
          stepIns s3 (mulT t₂ a) (mulT y₂ fa)) (some (seen, mapArr, []))
      go fuel nxt
  match go t st0 with
  | none => none
  | some arr =>
    let okHom := (List.finRange t).all fun a =>
      (List.finRange t).all fun b =>
        arr.getD (mulT a b).1 e0 == mulT (arr.getD a.1 e0) (arr.getD b.1 e0)
    let okBij := (List.finRange t).all fun y =>
      (List.finRange t).any fun x => arr.getD x.1 e0 == y
    if arr.size == t && okHom && okBij then some arr else none

/-- Check whether two automorphisms `α, β` on `(Fin t, mulT, invT)` differ by `innAut`. -/
def sameOutCoset (t : ℕ) (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (t₁ t₂ : Fin t) (α β : Array (Fin t)) : Bool :=
  let e0 : Fin t := ⟨0, ht0⟩
  (List.finRange t).any fun d =>
    let a1 := α.getD t₁.1 e0
    let a2 := α.getD t₂.1 e0
    let b1 := β.getD t₁.1 e0
    let b2 := β.getD t₂.1 e0
    a1 == mulT (mulT d b1) (invT d) && a2 == mulT (mulT d b2) (invT d)

/-- Output of `sdAutP`: generating pair `(t₁, t₂)`, full `Aut(T)` list, and `Out(T)` coset reps
(with identity array at head). -/
structure SDAutData (t : ℕ) where
  t₁ : Fin t
  t₂ : Fin t
  autReps : List (Array (Fin t))
  outReps : List (Array (Fin t))

/-- Compute a generating pair `(t₁, t₂)`, `Aut(T)`, and `Out(T)` coset representatives
of `(SDCarrier rec.t, rec.mulT, rec.invT)`.

Uncharged local steps:
* `findGenPair`: `O(t^3)` BFS checks for a 2-element generating pair;
* `extendAutMap`: `O(t^3)` enumeration over `(y₁, y₂) ∈ Fin t × Fin t` and BFS extension;
* `sameOutCoset` deduplication modulo `Inn(T)`: `O(|Aut(T)|^2 · t)` checks, all charged via
  `stepsLinP (t ^ 4 + t ^ 2 + 1)`. -/
def sdAutP {m : ℕ} (rec : SDRecovery m) : GProg (Option (SDAutData rec.t)) := do
  let t := rec.t
  let ht0 : 0 < t := by have := rec.ht; omega
  stepsLinP (t ^ 4 + t ^ 2 + 1)
  match findGenPair t ht0 rec.mulT with
  | none => pure none
  | some (t₁, t₂) =>
    let idArr : Array (Fin t) := ((List.finRange t).map id).toArray
    let rawAuts : List (Array (Fin t)) :=
      (List.finRange t).flatMap fun y₁ =>
        (List.finRange t).filterMap fun y₂ =>
          extendAutMap t ht0 rec.mulT t₁ t₂ y₁ y₂
    let outReps : List (Array (Fin t)) :=
      rawAuts.foldl (fun reps α =>
        if reps.any (sameOutCoset t ht0 rec.mulT rec.invT t₁ t₂ α) then reps
        else reps ++ [α]) [idArr]
    pure (some ⟨t₁, t₂, rawAuts, outReps⟩)

/-- Apply `sdPerm t α τ` on normalized coordinates `v : Fin (k - 1) → Fin t` of `Fin m`. -/
def sdPermVec {m : ℕ} (rec : SDRecovery m) (tVec : Fin rec.k → Fin rec.t)
    (α : Array (Fin rec.t)) (τ : Perm (Fin rec.k))
    (v : Fin (rec.k - 1) → Fin rec.t) : Fin (rec.k - 1) → Fin rec.t :=
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let hk := rec.hk
  let e0 : Fin rec.t := ⟨0, ht0⟩
  let x : Fin rec.k → Fin rec.t := fun u =>
    if h : u.1 = 0 then e0 else v ⟨u.1 - 1, by omega⟩
  let y0 := rec.mulT (tVec ⟨0, by omega⟩) (α.getD (x (τ⁻¹ ⟨0, by omega⟩)).1 e0)
  let y0inv := rec.invT y0
  fun j =>
    let u : Fin rec.k := ⟨j.1 + 1, by omega⟩
    rec.mulT (rec.mulT (tVec u) (α.getD (x (τ⁻¹ u)).1 e0)) y0inv

/-- Materialize `sdPerm tVec α τ` as an explicit permutation `Perm (Fin m)`. -/
def sdPermFin {m : ℕ} (rec : SDRecovery m) (tVec : Fin rec.k → Fin rec.t)
    (α : Array (Fin rec.t)) (τ : Perm (Fin rec.k)) : Perm (Fin m) :=
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let hm0 : 0 < m := rec.hm ▸ Nat.pow_pos ht0
  let x₀ : Fin m := ⟨0, hm0⟩
  let fwdArr : Array (Fin m) :=
    ((List.finRange m).map fun x => rec.phi (sdPermVec rec tVec α τ (rec.phiInv x))).toArray
  let invArr := invertFinArr m x₀ fwdArr
  if h : checkBij m hm0 fwdArr invArr then
    { toFun := fun x => fwdArr.getD x.1 x₀
      invFun := fun x => invArr.getD x.1 x₀
      left_inv := fun x => by
        simp only [checkBij, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        exact (h.2 x (List.mem_finRange x)).2
      right_inv := fun x => by
        simp only [checkBij, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        exact (h.2 x (List.mem_finRange x)).1 }
  else 1

/-- Right-multiplication coordinate step `⟦x⟧ ↦ ⟦x * coordElem i c⟧` on `Fin m`. -/
def rightCoordStep {m : ℕ} (rec : SDRecovery m) (x : Fin m)
    (i : Fin rec.k) (c : Fin rec.t) : Fin m :=
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let hk := rec.hk
  let e0 : Fin rec.t := ⟨0, ht0⟩
  let vx := rec.phiInv x
  let xv : Fin rec.k → Fin rec.t := fun u =>
    if h : u.1 = 0 then e0 else vx ⟨u.1 - 1, by omega⟩
  let y : Fin rec.k → Fin rec.t := fun u =>
    rec.mulT (xv u) (if u == i then c else e0)
  let y0inv := rec.invT (y ⟨0, by omega⟩)
  rec.phi fun j => rec.mulT (y ⟨j.1 + 1, by omega⟩) y0inv

/-- Explicit generators of `sdNormalCore` on `Fin m` (`coordGens` for `(t₁, t₂)` + `threeCyclesL`). -/
def sdNormalCoreGens {m : ℕ} (rec : SDRecovery m) (t₁ t₂ : Fin rec.t) : List (Perm (Fin m)) :=
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let e0 : Fin rec.t := ⟨0, ht0⟩
  let idArr : Array (Fin rec.t) := ((List.finRange rec.t).map id).toArray
  let coordGens := (List.finRange rec.k).flatMap fun i =>
    [sdPermFin rec (fun u => if u == i then t₁ else e0) idArr 1,
     sdPermFin rec (fun u => if u == i then t₂ else e0) idArr 1]
  let altGens := (threeCyclesL rec.k).map fun τ =>
    sdPermFin rec (fun _ => e0) idArr τ
  coordGens ++ altGens

/-- Deduplicated triple list `O_α` (`sdOGenSet` on `Fin m`) for `α : Array (Fin rec.t)`. -/
def sdOGenOfAut {m : ℕ} (rec : SDRecovery m) (t₁ t₂ : Fin rec.t)
    (α : Array (Fin rec.t)) : List (Fin 3 → Fin m) :=
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let e0 : Fin rec.t := ⟨0, ht0⟩
  let conj : Fin rec.t → Fin rec.t → Fin rec.t := fun a x =>
    rec.mulT (rec.mulT (rec.invT a) x) a
  let raw := (List.finRange m).flatMap fun x =>
    (List.finRange rec.k).flatMap fun i =>
      (List.finRange rec.t).map fun a =>
        let c1 := α.getD (conj a t₁).1 e0
        let c2 := α.getD (conj a t₂).1 e0
        ![x, rightCoordStep rec x i c1, rightCoordStep rec x i c2]
  dedupFirst raw

/-- Coordinate foliation `F_i` (`sdFoliationSet` on `Fin m`) for `i : Fin rec.k`. -/
def sdFoliationList {m : ℕ} (rec : SDRecovery m) (i : Fin rec.k) : List (Fin 2 → Fin m) :=
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let e0 : Fin rec.t := ⟨0, ht0⟩
  (List.finRange m).flatMap fun x =>
    ((List.finRange rec.t).filter (· != e0)).map fun c =>
      ![x, rightCoordStep rec x i c]


section ComputabilityChecks

#assert_computable bfsGenPair findGenPair extendAutMap sameOutCoset sdAutP
  sdPermVec sdPermFin rightCoordStep sdNormalCoreGens sdOGenOfAut sdFoliationList

end ComputabilityChecks

end SDAutComputable
noncomputable section

/-! ## 2. Correctness and Cost of `sdAutP` -/

section SDAutSpec

/-- Convert a verified automorphism table `arr : Array (Fin t)` into `MulAut (SDCarrier t)`. -/
def autOfArr {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true)
    (arr : Array (Fin t))
    (_hsz : arr.size = t)
    (hhom : ∀ a b : Fin t, arr.getD (mulT a b).1 ⟨0, ht0⟩ =
      mulT (arr.getD a.1 ⟨0, ht0⟩) (arr.getD b.1 ⟨0, ht0⟩))
    (hsurj : ∀ y : Fin t, ∃ x : Fin t, arr.getD x.1 ⟨0, ht0⟩ = y) :
    let _ := sdGroupOfTable t ht0 mulT invT hchk
    MulAut (SDCarrier t) :=
  let _ := sdGroupOfTable t ht0 mulT invT hchk
  let f : SDCarrier t → SDCarrier t := fun a => ⟨arr.getD a.1.1 ⟨0, ht0⟩⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).2
    ⟨fun ⟨y⟩ => let ⟨x, hx⟩ := hsurj y; ⟨⟨x⟩, SDCarrier.ext hx⟩, rfl⟩
  MulEquiv.ofBijective
    ({ toFun := f
       map_one' := by
         have he1 : f (1 * 1) = f 1 * f 1 := SDCarrier.ext (hhom ⟨0, ht0⟩ ⟨0, ht0⟩)
         exact (mul_left_cancel (show f 1 * 1 = f 1 * f 1 from by simpa [mul_one, one_mul] using he1)).symm
       map_mul' := fun a b => SDCarrier.ext (hhom a.1 b.1) } : SDCarrier t →* SDCarrier t) hbij

private theorem aut_array_getD_set!_self {α : Type*} (a : Array α) (i : Nat) (v d : α)
    (h : i < a.size) : (a.set! i v).getD i d = v := by
  simp [Array.getD, Array.set!, Array.setIfInBounds, h]

private theorem aut_array_getD_set!_ne {α : Type*} (a : Array α) (i j : Nat) (v d : α)
    (hi : i < a.size) (hj : j < a.size) (hne : i ≠ j) :
    (a.set! i v).getD j d = a.getD j d := by
  have h1 : a.set! i v = a.set i v hi := by simp [Array.set!, Array.setIfInBounds, hi]
  have hsz : (a.set i v hi).size = a.size := Array.size_set ..
  rw [h1]
  simp only [Array.getD, hsz, dite_eq_left_of_eq_true (eq_true hj)]
  change (a.set i v hi)[j]'(hsz.symm ▸ hj) = a[j]'hj
  rw [Array.getElem_set]
  simp only [hne, ↓reduceIte]

private theorem aut_nodup_flatMap {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∈ f a₂ → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
      (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne), ?_⟩
    intro b hb1 b' hb2 heq
    subst heq
    rw [List.mem_flatMap] at hb2
    obtain ⟨a2, ha2, hb2'⟩ := hb2
    exact hdisj a List.mem_cons_self a2 (List.mem_cons_of_mem a ha2) (fun h => hl.1 (h ▸ ha2)) b hb1 hb2'

private theorem aut_length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have h2 := h a List.mem_cons_self
    omega

private theorem finite_genPair_subset {G : Type*} [Group G] [Finite G]
    (t₁ t₂ : G) (S : Set G) (h1 : (1 : G) ∈ S)
    (hm : ∀ x ∈ S, t₁ * x ∈ S ∧ t₂ * x ∈ S) :
    ∀ z ∈ Subgroup.closure ({t₁, t₂} : Set G), z ∈ S := by
  have hstep : ∀ g ∈ ({t₁, t₂} : Set G), ∀ x ∈ S, g * x ∈ S := by
    rintro g (rfl | rfl) x hx
    · exact (hm x hx).1
    · exact (hm x hx).2
  have hpow : ∀ g : G, (∀ x ∈ S, g * x ∈ S) → ∀ n : ℕ, ∀ x ∈ S, g ^ n * x ∈ S := by
    intro g hg n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [pow_succ', mul_assoc]; exact hg _ (ih x hx)
  have hmul_all : ∀ z ∈ Subgroup.closure ({t₁, t₂} : Set G), ∀ x ∈ S, z * x ∈ S := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem g hg => exact hstep g hg
    | one => intro x hx; simpa using hx
    | mul a b _ _ iha ihb => intro x hx; rw [mul_assoc]; exact iha _ (ihb x hx)
    | inv g _ ihg =>
      intro x hx
      have hord : 0 < orderOf g := orderOf_pos g
      have hginv : g⁻¹ = g ^ (orderOf g - 1) := by
        apply Eq.symm; apply eq_inv_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      rw [hginv]; exact hpow g ihg (orderOf g - 1) x hx
  intro z hz
  simpa using hmul_all z hz 1 h1

private theorem sdCarrier_genPair_subset {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t)
    (invT : Fin t → Fin t) (hchk : checkGroupTable t ht0 mulT invT = true)
    (t₁ t₂ : Fin t) (P : Fin t → Prop)
    (h0 : P ⟨0, ht0⟩)
    (hm : ∀ a : Fin t, P a → P (mulT t₁ a) ∧ P (mulT t₂ a)) :
    let _ := sdGroupOfTable t ht0 mulT invT hchk
    ∀ z : SDCarrier t, z ∈ Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) → P z.1 := by
  intro _ z hz
  have hone : (1 : SDCarrier t) = ⟨⟨0, ht0⟩⟩ := rfl
  have hmul : ∀ a b : SDCarrier t, (a * b).1 = mulT a.1 b.1 := fun _ _ => rfl
  have h1 : (1 : SDCarrier t) ∈ ({w : SDCarrier t | P w.1} : Set (SDCarrier t)) := hone.symm ▸ h0
  have hm' : ∀ x ∈ ({w : SDCarrier t | P w.1} : Set (SDCarrier t)),
      (⟨t₁⟩ : SDCarrier t) * x ∈ ({w : SDCarrier t | P w.1} : Set (SDCarrier t)) ∧
      (⟨t₂⟩ : SDCarrier t) * x ∈ ({w : SDCarrier t | P w.1} : Set (SDCarrier t)) := fun x hx => by
    change P (⟨t₁⟩ * x).1 ∧ P (⟨t₂⟩ * x).1
    rw [hmul, hmul]
    exact hm x.1 hx
  exact finite_genPair_subset (G := SDCarrier t) ⟨t₁⟩ ⟨t₂⟩ {w : SDCarrier t | P w.1} h1 hm' z hz

private theorem foldl_genPair_sound {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t)
    (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true) (t₁ t₂ : Fin t) :
    let _ := sdGroupOfTable t ht0 mulT invT hchk
    let S := Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t))
    ∀ fuel seen all frontier,
      seen.size = t → all.Nodup →
      (∀ w : Fin t, seen.getD w.1 false = true ↔ w ∈ all) →
      (∀ w ∈ all, (⟨w⟩ : SDCarrier t) ∈ S) →
      (∀ w ∈ frontier, (⟨w⟩ : SDCarrier t) ∈ S) →
      bfsGenPair.go t mulT t₁ t₂ fuel seen all frontier = true →
      S = ⊤ := by
  intro _ S
  have ht1 : (⟨t₁⟩ : SDCarrier t) ∈ S := Subgroup.subset_closure (by simp)
  have ht2 : (⟨t₂⟩ : SDCarrier t) ∈ S := Subgroup.subset_closure (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro seen all frontier _ hnd _ hS _ hgo
    simp only [bfsGenPair.go, beq_iff_eq] at hgo
    rw [eq_top_iff]; intro y _
    have huniv : all.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup hnd, hgo, Fintype.card_fin])
    exact hS y.1 (List.mem_toFinset.1 (huniv ▸ Finset.mem_univ _))
  | succ fuel ih =>
    intro seen all frontier hsz hnd hseen hS hFr hgo
    cases frontier with
    | nil =>
      simp only [bfsGenPair.go, beq_iff_eq] at hgo
      rw [eq_top_iff]; intro y _
      have huniv : all.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [List.toFinset_card_of_nodup hnd, hgo, Fintype.card_fin])
      exact hS y.1 (List.mem_toFinset.1 (huniv ▸ Finset.mem_univ _))
    | cons a0 as =>
      simp only [bfsGenPair.go] at hgo
      let Inv (st : Array Bool × List (Fin t) × List (Fin t)) : Prop :=
        st.1.size = t ∧ st.2.1.Nodup ∧ (∀ w : Fin t, st.1.getD w.1 false = true ↔ w ∈ st.2.1) ∧
        (∀ w ∈ st.2.1, (⟨w⟩ : SDCarrier t) ∈ S)
      have hpush : ∀ z : Fin t, (⟨z⟩ : SDCarrier t) ∈ S → ∀ st, Inv st → Inv (pushIfUnseen z st) := by
        intro z hz st hst
        unfold pushIfUnseen
        split_ifs with hget
        · exact hst
        · have hz_not : z ∉ st.2.1 := fun hm => hget ((hst.2.2.1 z).2 hm)
          have hltz : z.1 < st.1.size := hst.1.symm ▸ z.2
          refine ⟨by simp [hst.1], List.nodup_cons.2 ⟨hz_not, hst.2.1⟩, fun w => ?_, fun w hw => ?_⟩
          · by_cases hwz : w = z
            · subst hwz; rw [aut_array_getD_set!_self st.1 w.1 true false hltz]; simp
            · have hne : z.1 ≠ w.1 := fun h => hwz (Fin.ext h.symm)
              rw [aut_array_getD_set!_ne st.1 z.1 w.1 true false hltz (hst.1.symm ▸ w.2) hne, hst.2.2.1 w]
              simp [hwz]
          · rcases List.mem_cons.1 hw with rfl | hw'
            · exact hz
            · exact hst.2.2.2 w hw'
      have hst1 : Inv ((a0 :: as).foldl (fun st a =>
          pushIfUnseen (mulT t₁ a) (pushIfUnseen (mulT a t₁)
            (pushIfUnseen (mulT t₂ a) (pushIfUnseen (mulT a t₂) st)))) (seen, all, [])) := by
        refine List.foldlRecOn _ _ ⟨hsz, hnd, hseen, hS⟩ fun st hst a ha => ?_
        have haS : (⟨a⟩ : SDCarrier t) ∈ S := hFr a ha
        exact hpush _ (S.mul_mem ht1 haS) _ (hpush _ (S.mul_mem haS ht1) _
          (hpush _ (S.mul_mem ht2 haS) _ (hpush _ (S.mul_mem haS ht2) _ hst)))
      split_ifs at hgo with hlen
      · have heq := beq_iff_eq.1 hlen
        rw [eq_top_iff]; intro y _
        have huniv : _ = Finset.univ := Finset.eq_univ_of_card _ (by
          rw [List.toFinset_card_of_nodup hst1.2.1, heq, Fintype.card_fin])
        exact hst1.2.2.2 y.1 (List.mem_toFinset.1 (huniv ▸ Finset.mem_univ _))
      · exact ih _ _ _ hst1.1 hst1.2.1 hst1.2.2.1 hst1.2.2.2 (fun w hw => hst1.2.2.2 w (by
          -- every element of `st1.2.2` is in `st1.2.1`
          have hsub : ∀ l : List (Fin t), ∀ st : Array Bool × List (Fin t) × List (Fin t),
              (∀ w ∈ st.2.2, w ∈ st.2.1) →
              ∀ w ∈ (l.foldl (fun st a =>
                pushIfUnseen (mulT t₁ a) (pushIfUnseen (mulT a t₁)
                  (pushIfUnseen (mulT t₂ a) (pushIfUnseen (mulT a t₂) st)))) st).2.2,
              w ∈ (l.foldl (fun st a =>
                pushIfUnseen (mulT t₁ a) (pushIfUnseen (mulT a t₁)
                  (pushIfUnseen (mulT t₂ a) (pushIfUnseen (mulT a t₂) st)))) st).2.1 := by
            intro l
            induction l with
            | nil => intro st h; exact h
            | cons x xs ih_l =>
              intro st h
              apply ih_l
              have hp : ∀ z (s : Array Bool × List (Fin t) × List (Fin t)),
                  (∀ u ∈ s.2.2, u ∈ s.2.1) → ∀ u ∈ (pushIfUnseen z s).2.2, u ∈ (pushIfUnseen z s).2.1 := by
                intro z s hs u hu
                unfold pushIfUnseen at hu ⊢
                split_ifs at hu ⊢
                · exact hs u hu
                · rcases List.mem_cons.1 hu with rfl | hu'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem z (hs u hu')
              exact hp _ _ (hp _ _ (hp _ _ (hp _ _ h)))
          exact hsub (a0 :: as) (seen, all, []) (fun _ h => absurd h List.not_mem_nil) w hw)) hgo

theorem bfsGenPair_sound {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true) {t₁ t₂ : Fin t}
    (h : bfsGenPair t ht0 mulT t₁ t₂ = true) :
    let _ := sdGroupOfTable t ht0 mulT invT hchk
    Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) = ⊤ := by
  let _ := sdGroupOfTable t ht0 mulT invT hchk
  let S := Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t))
  let e0 : Fin t := ⟨0, ht0⟩
  let st0 := [e0, t₁, t₂].foldl (fun (st : Array Bool × List (Fin t) × List (Fin t)) z =>
    if st.1.getD z.1 false then st
    else (st.1.set! z.1 true, z :: st.2.1, z :: st.2.2)) (Array.replicate t false, [], [])
  have hst0 : st0.1.size = t ∧ st0.2.1.Nodup ∧
      (∀ w : Fin t, st0.1.getD w.1 false = true ↔ w ∈ st0.2.1) ∧
      (∀ w ∈ st0.2.1, (⟨w⟩ : SDCarrier t) ∈ S) ∧
      (∀ w ∈ st0.2.2, (⟨w⟩ : SDCarrier t) ∈ S) := by
    refine @List.foldlRecOn (Array Bool × List (Fin t) × List (Fin t)) (Fin t)
      (fun st => st.1.size = t ∧ st.2.1.Nodup ∧
        (∀ w : Fin t, st.1.getD w.1 false = true ↔ w ∈ st.2.1) ∧
        (∀ w ∈ st.2.1, (⟨w⟩ : SDCarrier t) ∈ S) ∧
        (∀ w ∈ st.2.2, (⟨w⟩ : SDCarrier t) ∈ S))
      [e0, t₁, t₂] _ (Array.replicate t false, [], [])
      ⟨by simp, List.nodup_nil, fun w => by simp,
        fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
      fun st hst z hz => ?_
    have hzS : (⟨z⟩ : SDCarrier t) ∈ S := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact S.one_mem
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    split_ifs with hget
    · exact hst
    · have hz_not : z ∉ st.2.1 := fun hm => hget ((hst.2.2.1 z).2 hm)
      have hltz : z.1 < st.1.size := hst.1.symm ▸ z.2
      refine ⟨by simp [hst.1], List.nodup_cons.2 ⟨hz_not, hst.2.1⟩, fun w => ?_,
        fun w hw => by rcases List.mem_cons.1 hw with rfl | hw'; exact hzS; exact hst.2.2.2.1 w hw',
        fun w hw => by rcases List.mem_cons.1 hw with rfl | hw'; exact hzS; exact hst.2.2.2.2 w hw'⟩
      by_cases hwz : w = z
      · subst hwz
        rw [aut_array_getD_set!_self st.1 w.1 true false hltz]
        simp
      · have hne : z.1 ≠ w.1 := fun h => hwz (Fin.ext h.symm)
        rw [aut_array_getD_set!_ne st.1 z.1 w.1 true false hltz (hst.1.symm ▸ w.2) hne, hst.2.2.1 w]
        simp [hwz]
  exact foldl_genPair_sound ht0 mulT invT hchk t₁ t₂ t st0.1 st0.2.1 st0.2.2
    hst0.1 hst0.2.1 hst0.2.2.1 hst0.2.2.2.1 hst0.2.2.2.2 h

private theorem bfsGenPair_complete {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t)
    (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true) {t₁ t₂ : Fin t}
    (hgen : let _ := sdGroupOfTable t ht0 mulT invT hchk
      Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) = ⊤) :
    bfsGenPair t ht0 mulT t₁ t₂ = true := by
  let _ := sdGroupOfTable t ht0 mulT invT hchk
  let e0 : Fin t := ⟨0, ht0⟩
  let st0 := [e0, t₁, t₂].foldl (fun (st : Array Bool × List (Fin t) × List (Fin t)) z =>
    if st.1.getD z.1 false then st
    else (st.1.set! z.1 true, z :: st.2.1, z :: st.2.2)) (Array.replicate t false, [], [])
  have hst0_props : st0.1.size = t ∧ st0.2.1.Nodup ∧
      (∀ w : Fin t, st0.1.getD w.1 false = true ↔ w ∈ st0.2.1) ∧
      e0 ∈ st0.2.1 ∧ t₁ ∈ st0.2.1 ∧ t₂ ∈ st0.2.1 ∧
      (∀ w ∈ st0.2.2, w ∈ st0.2.1) ∧
      (∀ a ∈ st0.2.1, a ∉ st0.2.2 →
        mulT t₁ a ∈ st0.2.1 ∧ mulT a t₁ ∈ st0.2.1 ∧ mulT t₂ a ∈ st0.2.1 ∧ mulT a t₂ ∈ st0.2.1) := by
    have hinv : ∀ (l : List (Fin t)) (st : Array Bool × List (Fin t) × List (Fin t)),
        st.1.size = t → st.2.1.Nodup →
        (∀ w : Fin t, st.1.getD w.1 false = true ↔ w ∈ st.2.1) →
        (∀ w ∈ st.2.2, w ∈ st.2.1) →
        (∀ a ∈ st.2.1, a ∉ st.2.2 → False) →
        let res := l.foldl (fun (st : Array Bool × List (Fin t) × List (Fin t)) z =>
          if st.1.getD z.1 false then st
          else (st.1.set! z.1 true, z :: st.2.1, z :: st.2.2)) st
        res.1.size = t ∧ res.2.1.Nodup ∧
        (∀ w : Fin t, res.1.getD w.1 false = true ↔ w ∈ res.2.1) ∧
        (∀ z ∈ l, z ∈ res.2.1) ∧ (∀ w ∈ st.2.1, w ∈ res.2.1) ∧
        (∀ w ∈ res.2.2, w ∈ res.2.1) ∧
        (∀ a ∈ res.2.1, a ∈ res.2.2) := by
      intro l
      induction l with
      | nil =>
        intro st h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, fun _ h => absurd h List.not_mem_nil, fun _ h => h, h4,
          fun a ha => by_contra fun hn => h5 a ha hn⟩
      | cons z zs ih =>
        intro st h1 h2 h3 h4 h5
        rw [List.foldl_cons]
        split_ifs with hget
        · obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih st h1 h2 h3 h4 h5
          refine ⟨r1, r2, r3, fun x hx => ?_, r5, r6, r7⟩
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact r5 x ((h3 x).1 hget)
          · exact r4 x hx'
        · have hz_not : z ∉ st.2.1 := fun hm => hget ((h3 z).2 hm)
          have hltz : z.1 < st.1.size := h1.symm ▸ z.2
          have hst' : (st.1.set! z.1 true).size = t ∧ (z :: st.2.1).Nodup ∧
              (∀ w : Fin t, (st.1.set! z.1 true).getD w.1 false = true ↔ w ∈ z :: st.2.1) ∧
              (∀ w ∈ z :: st.2.2, w ∈ z :: st.2.1) ∧
              (∀ a ∈ z :: st.2.1, a ∈ z :: st.2.2) := by
            refine ⟨by simp [h1], List.nodup_cons.2 ⟨hz_not, h2⟩, fun w => ?_,
              fun w hw => (List.mem_cons.1 hw).elim (fun h => h ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem z (h4 w h),
              fun a ha => (List.mem_cons.1 ha).elim (fun h => h ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem z (by_contra fun hn => h5 a h hn)⟩
            by_cases hwz : w = z
            · subst hwz
              rw [aut_array_getD_set!_self st.1 w.1 true false hltz]
              simp
            · have hne : z.1 ≠ w.1 := fun h => hwz (Fin.ext h.symm)
              rw [aut_array_getD_set!_ne st.1 z.1 w.1 true false hltz (h1.symm ▸ w.2) hne, h3 w]
              simp [hwz]
          obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih (st.1.set! z.1 true, z :: st.2.1, z :: st.2.2)
            hst'.1 hst'.2.1 hst'.2.2.1 hst'.2.2.2.1
            fun a ha hanf => absurd (hst'.2.2.2.2 a ha) hanf
          refine ⟨r1, r2, r3, fun x hx => ?_, fun w hw => r5 w (List.mem_cons_of_mem z hw), r6, r7⟩
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact r5 x List.mem_cons_self
          · exact r4 x hx'
    obtain ⟨r1, r2, r3, r4, -, r6, r7⟩ := hinv [e0, t₁, t₂] (Array.replicate t false, [], [])
      (by simp) List.nodup_nil (fun w => by simp) (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil)
    exact ⟨r1, r2, r3, r4 e0 (by simp), r4 t₁ (by simp), r4 t₂ (by simp), r6,
      fun a ha hanf => absurd (r7 a ha) hanf⟩
  have hgo : ∀ fuel seen all frontier,
      seen.size = t → all.Nodup →
      (∀ w : Fin t, seen.getD w.1 false = true ↔ w ∈ all) →
      e0 ∈ all → t₁ ∈ all → t₂ ∈ all →
      (∀ w ∈ frontier, w ∈ all) →
      (∀ a ∈ all, a ∉ frontier →
        mulT t₁ a ∈ all ∧ mulT a t₁ ∈ all ∧ mulT t₂ a ∈ all ∧ mulT a t₂ ∈ all) →
      t ≤ all.length + fuel →
      bfsGenPair.go t mulT t₁ t₂ fuel seen all frontier = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro seen all frontier _ hnd _ _ _ _ _ _ hle
      have hcard : all.length ≤ t := calc
        all.length = all.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ _
        _ = t := Fintype.card_fin t
      simp only [bfsGenPair.go, beq_iff_eq]; omega
    | succ fuel ih =>
      intro seen all frontier hsz hnd hseen he0 ht1 ht2 hsub hcl hlen
      cases frontier with
      | nil =>
        have hall_eq : all.length = t := by
          have hall_S : ∀ z : SDCarrier t, z ∈ Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) →
              z.1 ∈ all :=
            sdCarrier_genPair_subset ht0 mulT invT hchk t₁ t₂ (fun a => a ∈ all) he0 fun a ha =>
              have hc := hcl a ha List.not_mem_nil
              ⟨hc.1, hc.2.2.1⟩
          have huniv : all.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun z => by
            have hz_mem : (⟨z⟩ : SDCarrier t) ∈ Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) := by
              rw [hgen]; exact Subgroup.mem_top _
            exact List.mem_toFinset.2 (hall_S ⟨z⟩ hz_mem)
          rw [← List.toFinset_card_of_nodup hnd, huniv, Finset.card_univ, Fintype.card_fin]
        exact beq_iff_eq.2 hall_eq
      | cons a0 as =>
        unfold bfsGenPair.go
        dsimp only
        let Inv (st : Array Bool × List (Fin t) × List (Fin t)) : Prop :=
          st.1.size = t ∧ st.2.1.Nodup ∧ (∀ w : Fin t, st.1.getD w.1 false = true ↔ w ∈ st.2.1) ∧
          (∀ w ∈ all, w ∈ st.2.1) ∧ (∀ w ∈ st.2.2, w ∈ st.2.1) ∧
          (∀ w ∈ st.2.1, w ∈ all ∨ w ∈ st.2.2) ∧ (∀ w ∈ st.2.2, w ∉ all)
        have hpush : ∀ z st, Inv st → Inv (pushIfUnseen z st) ∧ z ∈ (pushIfUnseen z st).2.1 ∧
            (∀ w ∈ st.2.1, w ∈ (pushIfUnseen z st).2.1) := by
          intro z st hst
          have hp := pushIfUnseen_complete_inv z st hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.2.1
          refine ⟨⟨hp.1, hp.2.1, hp.2.2.1, fun w hw => hp.2.2.2.2.1 w (hst.2.2.2.1 w hw),
            hp.2.2.2.2.2.1, fun w hw => ?_, fun w hw => ?_⟩, hp.2.2.2.1, hp.2.2.2.2.1⟩
          · rcases hp.2.2.2.2.2.2.1 w hw with h1 | h2
            · rcases hst.2.2.2.2.2.1 w h1 with ha | hb
              · exact Or.inl ha
              · exact Or.inr (hp.2.2.2.2.2.2.2 w hb)
            · exact Or.inr h2
          · unfold pushIfUnseen at hw
            split_ifs at hw with hget
            · exact hst.2.2.2.2.2.2 w hw
            · rcases List.mem_cons.1 hw with rfl | hw'
              · intro hwa; exact hget ((hst.2.2.1 w).2 (hst.2.2.2.1 w hwa))
              · exact hst.2.2.2.2.2.2 w hw'
        let stepFn := fun (st : Array Bool × List (Fin t) × List (Fin t)) (a : Fin t) =>
          pushIfUnseen (mulT t₁ a) (pushIfUnseen (mulT a t₁)
            (pushIfUnseen (mulT t₂ a) (pushIfUnseen (mulT a t₂) st)))
        have hf : ∀ a st, Inv st → Inv (stepFn st a) ∧ ∀ w ∈ st.2.1, w ∈ (stepFn st a).2.1 := by
          intro a st hs
          have h1 := hpush (mulT a t₂) st hs
          have h2 := hpush (mulT t₂ a) _ h1.1
          have h3 := hpush (mulT a t₁) _ h2.1
          have h4 := hpush (mulT t₁ a) _ h3.1
          exact ⟨h4.1, fun w hw => h4.2.2 _ (h3.2.2 _ (h2.2.2 _ (h1.2.2 _ hw)))⟩
        have hst0' : Inv (seen, all, []) :=
          ⟨hsz, hnd, hseen, fun _ h => h, fun _ h => absurd h List.not_mem_nil,
           fun _ h => Or.inl h, fun _ h => absurd h List.not_mem_nil⟩
        let st1 := (a0 :: as).foldl stepFn (seen, all, [])
        have hst1 : Inv st1 := (foldl_mem_all Inv (a0 :: as) stepFn (seen, all, []) hf hst0').1
        have ha_mem : ∀ a ∈ (a0 :: as),
            mulT t₁ a ∈ st1.2.1 ∧ mulT a t₁ ∈ st1.2.1 ∧ mulT t₂ a ∈ st1.2.1 ∧ mulT a t₂ ∈ st1.2.1 := by
          intro a ha
          refine ⟨foldl_step_mem Inv (a0 :: as) stepFn _ hf hst0' ha (fun s hs => (hpush _ _ (hpush _ _ (hpush _ _ (hpush _ s hs).1).1).1).2.1),
            foldl_step_mem Inv (a0 :: as) stepFn _ hf hst0' ha (fun s hs =>
              (hpush _ _ (hpush _ _ (hpush _ _ (hpush _ s hs).1).1).1).2.2 _ (hpush _ _ (hpush _ _ (hpush _ s hs).1).1).2.1),
            foldl_step_mem Inv (a0 :: as) stepFn _ hf hst0' ha (fun s hs =>
              (hpush _ _ (hpush _ _ (hpush _ _ (hpush _ s hs).1).1).1).2.2 _
                ((hpush _ _ (hpush _ _ (hpush _ s hs).1).1).2.2 _ (hpush _ _ (hpush _ s hs).1).2.1)),
            foldl_step_mem Inv (a0 :: as) stepFn _ hf hst0' ha (fun s hs =>
              (hpush _ _ (hpush _ _ (hpush _ _ (hpush _ s hs).1).1).1).2.2 _
                ((hpush _ _ (hpush _ _ (hpush _ s hs).1).1).2.2 _
                  ((hpush _ _ (hpush _ s hs).1).2.2 _ (hpush _ s hs).2.1)))⟩
        split_ifs with heq
        · rfl
        · have hne : st1.2.1.length ≠ t := fun h => heq (beq_iff_eq.2 h)
          have hcl1 : ∀ a ∈ st1.2.1, a ∉ st1.2.2 →
              mulT t₁ a ∈ st1.2.1 ∧ mulT a t₁ ∈ st1.2.1 ∧ mulT t₂ a ∈ st1.2.1 ∧ mulT a t₂ ∈ st1.2.1 := by
            intro a ha1 hanf
            have ha0 : a ∈ all := (hst1.2.2.2.2.2.1 a ha1).resolve_right hanf
            by_cases haf : a ∈ (a0 :: as)
            · exact ha_mem a haf
            · have hc := hcl a ha0 haf
              exact ⟨hst1.2.2.2.1 _ hc.1, hst1.2.2.2.1 _ hc.2.1, hst1.2.2.2.1 _ hc.2.2.1,
                hst1.2.2.2.1 _ hc.2.2.2⟩
          have hfr_ne : st1.2.2 ≠ [] := by
            intro hnil
            -- if st1.2.2 = [], st1.2.1 has size t (contradicting hne) by same subgroup argument!
            have hst_all : ∀ z : SDCarrier t, z ∈ Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) →
                z.1 ∈ st1.2.1 :=
              sdCarrier_genPair_subset ht0 mulT invT hchk t₁ t₂ (fun a => a ∈ st1.2.1)
                (hst1.2.2.2.1 _ he0) fun a ha =>
                have hc := hcl1 a ha (by rw [hnil]; exact List.not_mem_nil)
                ⟨hc.1, hc.2.2.1⟩
            have huniv : st1.2.1.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun z => by
              have hz_mem : (⟨z⟩ : SDCarrier t) ∈ Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) := by
                rw [hgen]; exact Subgroup.mem_top _
              exact List.mem_toFinset.2 (hst_all ⟨z⟩ hz_mem)
            apply hne
            rw [← List.toFinset_card_of_nodup hst1.2.1, huniv, Finset.card_univ, Fintype.card_fin]
          obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hfr_ne
          have hlt_len : all.length < st1.2.1.length := by
            rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hst1.2.1]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset (fun w hw => List.mem_toFinset.2 (hst1.2.2.2.1 w (List.mem_toFinset.1 hw)))]
            exact ⟨u, List.mem_toFinset.2 (hst1.2.2.2.2.1 u hu),
              fun h => hst1.2.2.2.2.2.2 u hu (List.mem_toFinset.1 h)⟩
          exact ih st1.1 st1.2.1 st1.2.2 hst1.1 hst1.2.1 hst1.2.2.1
            (hst1.2.2.2.1 _ he0) (hst1.2.2.2.1 _ ht1) (hst1.2.2.2.1 _ ht2)
            hst1.2.2.2.2.1 hcl1 (by omega)
  exact hgo t st0.1 st0.2.1 st0.2.2 hst0_props.1 hst0_props.2.1 hst0_props.2.2.1
    hst0_props.2.2.2.1 hst0_props.2.2.2.2.1 hst0_props.2.2.2.2.2.1 hst0_props.2.2.2.2.2.2.1
    hst0_props.2.2.2.2.2.2.2 (by omega)
theorem extendAutMap_sound {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true) (t₁ t₂ y₁ y₂ : Fin t)
    {arr : Array (Fin t)} (h : extendAutMap t ht0 mulT t₁ t₂ y₁ y₂ = some arr) :
    let _ := sdGroupOfTable t ht0 mulT invT hchk
    arr.size = t ∧
    (∀ a b : Fin t, arr.getD (mulT a b).1 ⟨0, ht0⟩ =
      mulT (arr.getD a.1 ⟨0, ht0⟩) (arr.getD b.1 ⟨0, ht0⟩)) ∧
    (∀ y : Fin t, ∃ x : Fin t, arr.getD x.1 ⟨0, ht0⟩ = y) := by
  unfold extendAutMap at h
  dsimp only at h
  cases hgo : extendAutMap.go t mulT t₁ t₂ y₁ y₂ ⟨0, ht0⟩ _ t _ with
  | none => rw [hgo] at h; cases h
  | some arr0 =>
    rw [hgo] at h
    dsimp only at h
    split_ifs at h with hok
    injection h with harr
    subst harr
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
      List.mem_finRange, true_imp_iff, true_and] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩

private theorem extendAutMap_complete {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t)
    (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true) {t₁ t₂ : Fin t}
    (hgen : let _ := sdGroupOfTable t ht0 mulT invT hchk
      Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) = ⊤)
    (α : let _ := sdGroupOfTable t ht0 mulT invT hchk; MulAut (SDCarrier t)) :
    ∃ arr : Array (Fin t),
      extendAutMap t ht0 mulT t₁ t₂ (α ⟨t₁⟩).1 (α ⟨t₂⟩).1 = some arr ∧
      (∀ x : Fin t, arr.getD x.1 ⟨0, ht0⟩ = (α ⟨x⟩).1) := by
  let _ := sdGroupOfTable t ht0 mulT invT hchk
  let e0 : Fin t := ⟨0, ht0⟩
  let y₁ := (α ⟨t₁⟩).1
  let y₂ := (α ⟨t₂⟩).1
  let stepIns (st : Option (Array Bool × Array (Fin t) × List (Fin t))) (a fa : Fin t) :
      Option (Array Bool × Array (Fin t) × List (Fin t)) :=
    match st with
    | none => none
    | some (seen, mapArr, q) =>
      if seen.getD a.1 false then
        if mapArr.getD a.1 e0 == fa then some (seen, mapArr, q) else none
      else
        some (seen.set! a.1 true, mapArr.set! a.1 fa, a :: q)
  let Inv (st : Option (Array Bool × Array (Fin t) × List (Fin t))) : Prop :=
    ∃ seen mapArr q, st = some (seen, mapArr, q) ∧ seen.size = t ∧ mapArr.size = t ∧
      (∀ w : Fin t, seen.getD w.1 false = true → mapArr.getD w.1 e0 = (α ⟨w⟩).1) ∧
      (∀ w ∈ q, seen.getD w.1 false = true) ∧
      seen.getD e0.1 false = true
  have hstepIns : ∀ st a, Inv st →
      Inv (stepIns st a (α ⟨a⟩).1) ∧
      (∀ seen mapArr q, stepIns st a (α ⟨a⟩).1 = some (seen, mapArr, q) →
        seen.getD a.1 false = true ∧
        (∀ w : Fin t, (∀ s m₀ q₀, st = some (s, m₀, q₀) → s.getD w.1 false = true) →
          seen.getD w.1 false = true)) := by
    intro st a ⟨s, m₀, q, hst, hs, hm, hmap, hq, he⟩
    subst hst
    dsimp only [stepIns]
    by_cases hsa : s.getD a.1 false = true
    · have hfa : (m₀.getD a.1 e0 == (α ⟨a⟩).1) = true := beq_iff_eq.2 (hmap a hsa)
      simp only [hsa, ↓reduceIte, hfa]
      refine ⟨⟨s, m₀, q, rfl, hs, hm, hmap, hq, he⟩, ?_⟩
      rintro s' m' q' h
      injection h with h'; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h'
      exact ⟨hsa, fun w hw => hw s m₀ q rfl⟩
    · have hfl : s.getD a.1 false = false := Bool.eq_false_iff.2 hsa
      simp only [hsa, Bool.false_eq_true, ↓reduceIte]
      have hlta1 : a.1 < s.size := hs.symm ▸ a.2
      have hlta2 : a.1 < m₀.size := hm.symm ▸ a.2
      have hset_s : ∀ w : Fin t, (s.set! a.1 true).getD w.1 false =
          (if w = a then true else s.getD w.1 false) := fun w => by
        by_cases hwa : w = a
        · subst hwa; simp only [↓reduceIte]; exact aut_array_getD_set!_self s w.1 true false hlta1
        · have hne : a.1 ≠ w.1 := fun h => hwa (Fin.ext h.symm)
          simp only [hwa, ↓reduceIte]
          exact aut_array_getD_set!_ne s a.1 w.1 true false hlta1 (hs.symm ▸ w.2) hne
      have hset_m : ∀ w : Fin t, (m₀.set! a.1 (α ⟨a⟩).1).getD w.1 e0 =
          (if w = a then (α ⟨a⟩).1 else m₀.getD w.1 e0) := fun w => by
        by_cases hwa : w = a
        · subst hwa; simp only [↓reduceIte]; exact aut_array_getD_set!_self m₀ w.1 (α ⟨w⟩).1 e0 hlta2
        · have hne : a.1 ≠ w.1 := fun h => hwa (Fin.ext h.symm)
          simp only [hwa, ↓reduceIte]
          exact aut_array_getD_set!_ne m₀ a.1 w.1 (α ⟨a⟩).1 e0 hlta2 (hm.symm ▸ w.2) hne
      refine ⟨⟨s.set! a.1 true, m₀.set! a.1 (α ⟨a⟩).1, a :: q, rfl, by simp [hs], by simp [hm],
        fun w hw => ?_, fun w hw => ?_, ?_⟩, ?_⟩
      · rw [hset_s] at hw; rw [hset_m]
        split_ifs at hw ⊢ with hwa
        · subst hwa; rfl
        · exact hmap w hw
      · rw [hset_s]
        rcases List.mem_cons.1 hw with rfl | hw'
        · simp
        · split_ifs; rfl; exact hq w hw'
      · rw [hset_s]; split_ifs; rfl; exact he
      · rintro s' m' q' h
        injection h with h'; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h'
        exact ⟨by rw [hset_s]; simp, fun w hw => by rw [hset_s]; split_ifs; rfl; exact hw s m₀ q rfl⟩
  have hinit : Inv (some ((Array.replicate t false).set! e0.1 true,
      (Array.replicate t e0).set! e0.1 e0, [e0])) := by
    refine ⟨_, _, _, rfl, by simp, by simp, fun w hw => ?_, fun w hw => ?_, ?_⟩
    · by_cases hwe : w = e0
      · subst hwe
        have hmap1 : (α ⟨e0⟩).1 = e0 := congrArg SDCarrier.val (map_one α)
        rw [hmap1]
        exact aut_array_getD_set!_self (Array.replicate t e0) e0.1 e0 e0 (by simp [e0.2])
      · have hne : e0.1 ≠ w.1 := fun h => hwe (Fin.ext h.symm)
        exfalso
        rw [aut_array_getD_set!_ne (Array.replicate t false) e0.1 w.1 true false
          (by simp [e0.2]) (by simp [w.2]) hne] at hw
        simp at hw
    · rw [List.mem_singleton.1 hw]
      exact aut_array_getD_set!_self (Array.replicate t false) e0.1 true false (by simp [e0.2])
    · exact aut_array_getD_set!_self (Array.replicate t false) e0.1 true false (by simp [e0.2])
  have hst0_inv := (hstepIns _ t₂ (hstepIns _ t₁ hinit).1).1
  have hst0_mem : ∀ seen m₀ q, stepIns (stepIns (some ((Array.replicate t false).set! e0.1 true,
      (Array.replicate t e0).set! e0.1 e0, [e0])) t₁ y₁) t₂ y₂ = some (seen, m₀, q) →
      seen.getD e0.1 false = true ∧ seen.getD t₁.1 false = true ∧ seen.getD t₂.1 false = true := by
    intro seen m₀ q h
    obtain ⟨s1, m1, q1, hs1, _, _, _, _, he1⟩ := (hstepIns _ t₁ hinit).1
    have ht1_1 : s1.getD t₁.1 false = true :=
      ((hstepIns _ t₁ hinit).2 s1 m1 q1 hs1).1
    dsimp only [y₁, y₂] at h
    obtain ⟨ht2, hm⟩ := (hstepIns _ t₂ (hstepIns _ t₁ hinit).1).2 seen m₀ q h
    refine ⟨hm e0 fun s' m' q' h' => ?_, hm t₁ fun s' m' q' h' => ?_, ht2⟩
    · rw [hs1] at h'; injection h' with h''; obtain ⟨rfl, -⟩ := Prod.mk.inj h''; exact he1
    · rw [hs1] at h'; injection h' with h''; obtain ⟨rfl, -⟩ := Prod.mk.inj h''; exact ht1_1
  -- Induction on `go`
  have hgo : ∀ fuel st, Inv st →
      (∀ seen m₀ q, st = some (seen, m₀, q) →
        seen.getD e0.1 false = true ∧ seen.getD t₁.1 false = true ∧ seen.getD t₂.1 false = true ∧
        (∀ a : Fin t, seen.getD a.1 false = true → a ∉ q →
          seen.getD (mulT a t₁).1 false = true ∧ seen.getD (mulT t₁ a).1 false = true ∧
          seen.getD (mulT a t₂).1 false = true ∧ seen.getD (mulT t₂ a).1 false = true) ∧
        t ≤ (Finset.univ.filter fun w : Fin t => seen.getD w.1 false = true).card + fuel) →
      ∃ arr, extendAutMap.go t mulT t₁ t₂ y₁ y₂ e0 stepIns fuel st = some arr ∧
        arr.size = t ∧ ∀ x : Fin t, arr.getD x.1 e0 = (α ⟨x⟩).1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro st hInv hcond
      obtain ⟨seen, m₀, q, rfl, hsz, hm, hmap, hq, he⟩ := hInv
      obtain ⟨-, -, -, -, hle⟩ := hcond seen m₀ q rfl
      let s_seen := Finset.univ.filter (fun w : Fin t => seen.getD w.1 false = true)
      have hcard_le : s_seen.card ≤ Fintype.card (Fin t) := Finset.card_le_univ s_seen
      have hcard_eq : s_seen.card = Fintype.card (Fin t) := by
        have hlt : t ≤ s_seen.card := hle
        rw [Fintype.card_fin] at hcard_le ⊢
        omega
      have huniv : s_seen = Finset.univ := Finset.eq_univ_of_card s_seen hcard_eq
      refine ⟨m₀, rfl, hm, fun x => hmap x ?_⟩
      have hx : x ∈ s_seen := huniv ▸ Finset.mem_univ x
      exact (Finset.mem_filter.1 hx).2
    | succ fuel ih =>
      intro st hInv hcond
      obtain ⟨seen, m₀, q, rfl, hsz, hm, hmap, hq, he⟩ := hInv
      obtain ⟨he0', ht1', ht2', hcl, hlen⟩ := hcond seen m₀ q rfl
      cases q with
      | nil =>
        have hS_univ : ∀ z : SDCarrier t, z ∈ Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) →
            seen.getD z.1.1 false = true :=
          sdCarrier_genPair_subset ht0 mulT invT hchk t₁ t₂
            (fun a => seen.getD a.1 false = true) he0' fun a ha =>
            have hc := hcl a ha List.not_mem_nil
            ⟨hc.2.1, hc.2.2.2⟩
        refine ⟨m₀, rfl, hm, fun x => hmap x (hS_univ ⟨x⟩ (by rw [hgen]; exact Subgroup.mem_top _))⟩
      | cons a0 as =>
        simp only [extendAutMap.go]
        let stepBody := fun (acc : Option (Array Bool × Array (Fin t) × List (Fin t))) (a : Fin t) =>
          match acc with
          | none => none
          | some s =>
            let fa := m₀.getD a.1 e0
            let s1 := stepIns (some s) (mulT a t₁) (mulT fa y₁)
            let s2 := stepIns s1 (mulT t₁ a) (mulT y₁ fa)
            let s3 := stepIns s2 (mulT a t₂) (mulT fa y₂)
            stepIns s3 (mulT t₂ a) (mulT y₂ fa)
        have hfold_inv : ∀ (l : List (Fin t)) (acc : Option (Array Bool × Array (Fin t) × List (Fin t))),
            (∀ a ∈ l, m₀.getD a.1 e0 = (α ⟨a⟩).1) →
            Inv acc →
            ∃ s1 m1 q1, l.foldl stepBody acc = some (s1, m1, q1) ∧
              Inv (some (s1, m1, q1)) ∧
              (∀ w : Fin t, (∀ s m' q', acc = some (s, m', q') → s.getD w.1 false = true) →
                s1.getD w.1 false = true) ∧
              (∀ a ∈ l, s1.getD (mulT a t₁).1 false = true ∧ s1.getD (mulT t₁ a).1 false = true ∧
                s1.getD (mulT a t₂).1 false = true ∧ s1.getD (mulT t₂ a).1 false = true) := by
          intro l
          induction l with
          | nil =>
            intro acc _ ⟨s, m', q', hacc, hs, hm', hmap', hq', he'⟩
            subst hacc
            exact ⟨s, m', q', rfl, ⟨s, m', q', rfl, hs, hm', hmap', hq', he'⟩,
              fun w hw => hw s m' q' rfl, fun _ h => absurd h List.not_mem_nil⟩
          | cons a l ih_l =>
            intro acc ha_l hI
            obtain ⟨s, m', q', rfl, hs, hm', hmap', hq', he'⟩ := hI
            have hfa : m₀.getD a.1 e0 = (α ⟨a⟩).1 := ha_l a List.mem_cons_self
            have hm1 : mulT (m₀.getD a.1 e0) y₁ = (α ⟨mulT a t₁⟩).1 := by
              rw [hfa]; exact congrArg SDCarrier.val (map_mul α ⟨a⟩ ⟨t₁⟩).symm
            have hm2 : mulT y₁ (m₀.getD a.1 e0) = (α ⟨mulT t₁ a⟩).1 := by
              rw [hfa]; exact congrArg SDCarrier.val (map_mul α ⟨t₁⟩ ⟨a⟩).symm
            have hm3 : mulT (m₀.getD a.1 e0) y₂ = (α ⟨mulT a t₂⟩).1 := by
              rw [hfa]; exact congrArg SDCarrier.val (map_mul α ⟨a⟩ ⟨t₂⟩).symm
            have hm4 : mulT y₂ (m₀.getD a.1 e0) = (α ⟨mulT t₂ a⟩).1 := by
              rw [hfa]; exact congrArg SDCarrier.val (map_mul α ⟨t₂⟩ ⟨a⟩).symm
            have hbody_eq : stepBody (some (s, m', q')) a =
                stepIns (stepIns (stepIns (stepIns (some (s, m', q'))
                  (mulT a t₁) (α ⟨mulT a t₁⟩).1) (mulT t₁ a) (α ⟨mulT t₁ a⟩).1)
                  (mulT a t₂) (α ⟨mulT a t₂⟩).1) (mulT t₂ a) (α ⟨mulT t₂ a⟩).1 := by
              simp only [stepBody, hm1, hm2, hm3, hm4]
            have hs0 : Inv (some (s, m', q')) := ⟨s, m', q', rfl, hs, hm', hmap', hq', he'⟩
            have hi1 := (hstepIns _ (mulT a t₁) hs0).1
            have hi2 := (hstepIns _ (mulT t₁ a) hi1).1
            have hi3 := (hstepIns _ (mulT a t₂) hi2).1
            have hi4 := (hstepIns _ (mulT t₂ a) hi3).1
            obtain ⟨s4, m4, q4, hs4⟩ := id hi4
            have ha_mem4 : s4.getD (mulT a t₁).1 false = true ∧ s4.getD (mulT t₁ a).1 false = true ∧
                s4.getD (mulT a t₂).1 false = true ∧ s4.getD (mulT t₂ a).1 false = true ∧
                ∀ w : Fin t, s.getD w.1 false = true → s4.getD w.1 false = true := by
              obtain ⟨s1, m1, q1, h1⟩ := id hi1
              obtain ⟨s2, m2, q2, h2⟩ := id hi2
              obtain ⟨s3, m3, q3, h3⟩ := id hi3
              have hs1' : stepIns (some (s, m', q')) (mulT a t₁) (α ⟨mulT a t₁⟩).1 = some (s1, m1, q1) := by
                rw [h1.1]
              have p1 := (hstepIns _ (mulT a t₁) hs0).2 s1 m1 q1 hs1'
              have p2 := (hstepIns _ (mulT t₁ a) hi1).2 s2 m2 q2 (by rw [h2.1])
              have p3 := (hstepIns _ (mulT a t₂) hi2).2 s3 m3 q3 (by rw [h3.1])
              have p4 := (hstepIns _ (mulT t₂ a) hi3).2 s4 m4 q4 (by rw [hs4.1])
              refine ⟨p4.2 _ (fun u1 v1 w1 hu1 => by
                  rw [h3.1] at hu1; injection hu1 with e1; obtain ⟨rfl, -⟩ := Prod.mk.inj e1
                  exact p3.2 _ (fun u2 v2 w2 hu2 => by
                    rw [h2.1] at hu2; injection hu2 with e2; obtain ⟨rfl, -⟩ := Prod.mk.inj e2
                    exact p2.2 _ (fun u3 v3 w3 hu3 => by
                      rw [hs1'] at hu3; injection hu3 with e3; obtain ⟨rfl, -⟩ := Prod.mk.inj e3
                      exact p1.1))),
                p4.2 _ (fun u1 v1 w1 hu1 => by
                  rw [h3.1] at hu1; injection hu1 with e1; obtain ⟨rfl, -⟩ := Prod.mk.inj e1
                  exact p3.2 _ (fun u2 v2 w2 hu2 => by
                    rw [h2.1] at hu2; injection hu2 with e2; obtain ⟨rfl, -⟩ := Prod.mk.inj e2
                    exact p2.1)),
                p4.2 _ (fun u1 v1 w1 hu1 => by
                  rw [h3.1] at hu1; injection hu1 with e1; obtain ⟨rfl, -⟩ := Prod.mk.inj e1
                  exact p3.1),
                p4.1, fun w hw => p4.2 w (fun u1 v1 w1 hu1 => by
                  rw [h3.1] at hu1; injection hu1 with e1; obtain ⟨rfl, -⟩ := Prod.mk.inj e1
                  exact p3.2 w (fun u2 v2 w2 hu2 => by
                    rw [h2.1] at hu2; injection hu2 with e2; obtain ⟨rfl, -⟩ := Prod.mk.inj e2
                    exact p2.2 w (fun u3 v3 w3 hu3 => by
                      rw [hs1'] at hu3; injection hu3 with e3; obtain ⟨rfl, -⟩ := Prod.mk.inj e3
                      exact p1.2 w (fun u4 v4 w4 hu4 => by
                        injection hu4 with e4; obtain ⟨rfl, -⟩ := Prod.mk.inj e4; exact hw))))⟩
            rw [List.foldl_cons, hbody_eq, hs4.1]
            have hi4' : Inv (some (s4, m4, q4)) := hs4.1 ▸ hi4
            obtain ⟨sf, mf, qf, hfold_eq, hI_f, hmono_f, hal_f⟩ := ih_l (some (s4, m4, q4))
              (fun a' ha' => ha_l a' (List.mem_cons_of_mem a ha'))
              hi4'
            refine ⟨sf, mf, qf, hfold_eq, hI_f, fun w hw => hmono_f w (fun u v w' hu => by
                injection hu with eu; obtain ⟨rfl, -⟩ := Prod.mk.inj eu
                exact ha_mem4.2.2.2.2 w (hw s m' q' rfl)), fun x hx => ?_⟩
            rcases List.mem_cons.1 hx with rfl | hx'
            · exact ⟨hmono_f _ (fun u v w' hu => by injection hu with eu; obtain ⟨rfl, -⟩ := Prod.mk.inj eu; exact ha_mem4.1),
                hmono_f _ (fun u v w' hu => by injection hu with eu; obtain ⟨rfl, -⟩ := Prod.mk.inj eu; exact ha_mem4.2.1),
                hmono_f _ (fun u v w' hu => by injection hu with eu; obtain ⟨rfl, -⟩ := Prod.mk.inj eu; exact ha_mem4.2.2.1),
                hmono_f _ (fun u v w' hu => by injection hu with eu; obtain ⟨rfl, -⟩ := Prod.mk.inj eu; exact ha_mem4.2.2.2.1)⟩
            · exact hal_f x hx'
        obtain ⟨s1, m1, q1, hfold_eq, hI1, hmono1, ha1⟩ :=
          hfold_inv (a0 :: as) (some (seen, m₀, []))
            (fun a ha => hmap a (hq a ha))
            ⟨seen, m₀, [], rfl, hsz, hm, hmap, fun _ h => absurd h List.not_mem_nil, he⟩
        have hstep_eq : (a0 :: as).foldl stepBody (some (seen, m₀, [])) = some (s1, m1, q1) := hfold_eq
        -- Now either `q1 = []` (next step returns `m1`) or `∃ u ∈ q1, seen.getD u.1 false = false`, increasing seen count!
        have hcond1 : ∀ seen' m' q', some (s1, m1, q1) = some (seen', m', q') →
            seen'.getD e0.1 false = true ∧ seen'.getD t₁.1 false = true ∧ seen'.getD t₂.1 false = true ∧
            (∀ a : Fin t, seen'.getD a.1 false = true → a ∉ q' →
              seen'.getD (mulT a t₁).1 false = true ∧ seen'.getD (mulT t₁ a).1 false = true ∧
              seen'.getD (mulT a t₂).1 false = true ∧ seen'.getD (mulT t₂ a).1 false = true) ∧
            t ≤ (Finset.univ.filter fun w : Fin t => seen'.getD w.1 false = true).card + fuel := by
          intro seen' m' q' h
          injection h with h'; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h'
          have hsub_seen : ∀ w : Fin t, seen.getD w.1 false = true → s1.getD w.1 false = true :=
            fun w hw => hmono1 w (fun u v w' hu => by injection hu with eu; obtain ⟨rfl, -⟩ := Prod.mk.inj eu; exact hw)
          have hstepIns_q : ∀ st b fb s_out m_out q_out,
              (∀ s_in m_in q_in, st = some (s_in, m_in, q_in) → s_in.size = t ∧
                (∀ v ∈ q_in, seen.getD v.1 false = false) ∧
                (∀ v : Fin t, seen.getD v.1 false = true → s_in.getD v.1 false = true) ∧
                (∀ v : Fin t, s_in.getD v.1 false = true → seen.getD v.1 false = true ∨ v ∈ q_in)) →
              stepIns st b fb = some (s_out, m_out, q_out) →
              s_out.size = t ∧
              (∀ v ∈ q_out, seen.getD v.1 false = false) ∧
              (∀ v : Fin t, seen.getD v.1 false = true → s_out.getD v.1 false = true) ∧
              (∀ v : Fin t, s_out.getD v.1 false = true → seen.getD v.1 false = true ∨ v ∈ q_out) := by
            intro st b fb s_out m_out q_out hin hst
            cases st with
            | none => cases hst
            | some p' =>
              obtain ⟨s_in, m_in, q_in⟩ := p'
              obtain ⟨hsz_in, hqn_in, hmon_in, hor_in⟩ := hin s_in m_in q_in rfl
              dsimp only [stepIns] at hst
              split_ifs at hst with hsb hfb
              · injection hst with e; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj e
                exact ⟨hsz_in, hqn_in, hmon_in, hor_in⟩
              · injection hst with e; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj e
                have hltb : b.1 < s_in.size := hsz_in.symm ▸ b.2
                have hset_s : ∀ v : Fin t, (s_in.set! b.1 true).getD v.1 false =
                    (if v = b then true else s_in.getD v.1 false) := fun v => by
                  by_cases hvb : v = b
                  · subst hvb; simp only [↓reduceIte]; exact aut_array_getD_set!_self s_in v.1 true false hltb
                  · have hne : b.1 ≠ v.1 := fun h => hvb (Fin.ext h.symm)
                    simp only [hvb, ↓reduceIte]
                    exact aut_array_getD_set!_ne s_in b.1 v.1 true false hltb (hsz_in.symm ▸ v.2) hne
                refine ⟨by simp [hsz_in], fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
                · rcases List.mem_cons.1 hv with rfl | hv'
                  · by_contra hnt
                    have ht' : seen.getD v.1 false = true := Bool.eq_true_of_not_eq_false hnt
                    exact hsb (hmon_in v ht')
                  · exact hqn_in v hv'
                · rw [hset_s]; split_ifs; rfl; exact hmon_in v hv
                · rw [hset_s] at hv
                  by_cases hvb : v = b
                  · subst hvb; exact Or.inr List.mem_cons_self
                  · simp only [hvb, ↓reduceIte] at hv
                    rcases hor_in v hv with h1 | h2
                    · exact Or.inl h1
                    · exact Or.inr (List.mem_cons_of_mem b h2)
          have hfold_q : ∀ (l : List (Fin t)) (acc : Option (Array Bool × Array (Fin t) × List (Fin t))),
              (∀ s_in m_in q_in, acc = some (s_in, m_in, q_in) → s_in.size = t ∧
                (∀ v ∈ q_in, seen.getD v.1 false = false) ∧
                (∀ v : Fin t, seen.getD v.1 false = true → s_in.getD v.1 false = true) ∧
                (∀ v : Fin t, s_in.getD v.1 false = true → seen.getD v.1 false = true ∨ v ∈ q_in)) →
              ∀ s_out m_out q_out, l.foldl stepBody acc = some (s_out, m_out, q_out) →
                (∀ v ∈ q_out, seen.getD v.1 false = false) ∧
                (∀ v : Fin t, s_out.getD v.1 false = true → seen.getD v.1 false = true ∨ v ∈ q_out) := by
            intro l
            induction l with
            | nil =>
              intro acc hin s_out m_out q_out heq
              obtain ⟨-, h2, -, h4⟩ := hin s_out m_out q_out heq
              exact ⟨h2, h4⟩
            | cons a l ih_l =>
              intro acc hin s_out m_out q_out heq
              rw [List.foldl_cons] at heq
              refine ih_l (stepBody acc a) (fun s_x m_x q_x hx => ?_) s_out m_out q_out heq
              cases acc with
              | none => cases hx
              | some p' =>
                obtain ⟨s_in, m_in, q_in⟩ := p'
                dsimp only [stepBody] at hx
                have hi1' := fun u1 v1 w1 h1 => hstepIns_q (some (s_in, m_in, q_in))
                  (mulT a t₁) (mulT (m₀.getD a.1 e0) y₁) u1 v1 w1 hin h1
                have hi2' := fun u2 v2 w2 h2 => hstepIns_q _
                  (mulT t₁ a) (mulT y₁ (m₀.getD a.1 e0)) u2 v2 w2 hi1' h2
                have hi3' := fun u3 v3 w3 h3 => hstepIns_q _
                  (mulT a t₂) (mulT (m₀.getD a.1 e0) y₂) u3 v3 w3 hi2' h3
                exact hstepIns_q _ (mulT t₂ a) (mulT y₂ (m₀.getD a.1 e0)) s_x m_x q_x hi3' hx
          have hq1_props := hfold_q (a0 :: as) (some (seen, m₀, [])) (fun s_in m_in q_in he => by
            injection he with e; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj e
            exact ⟨hsz, fun _ h => absurd h List.not_mem_nil, fun _ h => h, fun _ h => Or.inl h⟩) s1 m1 q1 hfold_eq
          refine ⟨hsub_seen e0 he0', hsub_seen t₁ ht1', hsub_seen t₂ ht2', fun a ha hanq => ?_, ?_⟩
          · have ha0 : seen.getD a.1 false = true := (hq1_props.2 a ha).resolve_right hanq
            by_cases haf : a ∈ (a0 :: as)
            · exact ha1 a haf
            · have hc := hcl a ha0 haf
              exact ⟨hsub_seen _ hc.1, hsub_seen _ hc.2.1, hsub_seen _ hc.2.2.1, hsub_seen _ hc.2.2.2⟩
          · cases hq1 : q1 with
            | nil =>
              have hS_univ : ∀ z : SDCarrier t, z ∈ Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) →
                  s1.getD z.1.1 false = true :=
                sdCarrier_genPair_subset ht0 mulT invT hchk t₁ t₂
                  (fun a => s1.getD a.1 false = true) (hsub_seen e0 he0') fun a ha => by
                have ha0 : seen.getD a.1 false = true :=
                  (hq1_props.2 a ha).resolve_right (by rw [hq1]; exact List.not_mem_nil)
                by_cases haf : a ∈ (a0 :: as)
                · have hc := ha1 a haf
                  exact ⟨hc.2.1, hc.2.2.2⟩
                · have hc := hcl a ha0 haf
                  exact ⟨hsub_seen _ hc.2.1, hsub_seen _ hc.2.2.2⟩
              have huniv : Finset.univ.filter (fun w : Fin t => s1.getD w.1 false = true) = Finset.univ :=
                Finset.eq_univ_iff_forall.2 fun w => Finset.mem_filter.2 ⟨Finset.mem_univ w,
                  hS_univ ⟨w⟩ (by rw [hgen]; exact Subgroup.mem_top _)⟩
              rw [huniv, Finset.card_univ, Fintype.card_fin]; omega
            | cons u us =>
              have hu_s1 : s1.getD u.1 false = true := by
                obtain ⟨_, _, _, heq1, _, _, _, hqI1, _⟩ := id hI1
                injection heq1 with e1; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj e1
                exact hqI1 u (hq1 ▸ List.mem_cons_self)
              have hu_seen : seen.getD u.1 false = false := hq1_props.1 u (hq1 ▸ List.mem_cons_self)
              have hlt_card : (Finset.univ.filter fun w : Fin t => seen.getD w.1 false = true).card <
                  (Finset.univ.filter fun w : Fin t => s1.getD w.1 false = true).card := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_of_subset (fun w hw => Finset.mem_filter.2
                  ⟨Finset.mem_univ w, hsub_seen w (Finset.mem_filter.1 hw).2⟩)]
                exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu_s1⟩,
                  fun h => by have := (Finset.mem_filter.1 h).2; rw [hu_seen] at this; cases this⟩
              omega
        change ∃ arr, extendAutMap.go t mulT t₁ t₂ y₁ y₂ e0 stepIns fuel
            ((a0 :: as).foldl stepBody (some (seen, m₀, []))) = some arr ∧
          arr.size = t ∧ ∀ x : Fin t, arr.getD x.1 e0 = (α ⟨x⟩).1
        rw [hstep_eq]
        exact ih (some (s1, m1, q1)) hI1 hcond1
  let st0 := stepIns (stepIns (some ((Array.replicate t false).set! e0.1 true,
    (Array.replicate t e0).set! e0.1 e0, [e0])) t₁ y₁) t₂ y₂
  have hst0_cond : ∀ seen m₀ q, st0 = some (seen, m₀, q) →
      seen.getD e0.1 false = true ∧ seen.getD t₁.1 false = true ∧ seen.getD t₂.1 false = true ∧
      (∀ a : Fin t, seen.getD a.1 false = true → a ∉ q →
        seen.getD (mulT a t₁).1 false = true ∧ seen.getD (mulT t₁ a).1 false = true ∧
        seen.getD (mulT a t₂).1 false = true ∧ seen.getD (mulT t₂ a).1 false = true) ∧
      t ≤ (Finset.univ.filter fun w : Fin t => seen.getD w.1 false = true).card + t := by
    intro seen m₀ q h
    obtain ⟨h1, h2, h3⟩ := hst0_mem seen m₀ q h
    refine ⟨h1, h2, h3, fun a ha hanq => ?_, by omega⟩
    -- Any `a` with `seen.getD a = true` and `a ∉ q` must be `e0`,Wait: what if `t₁` or `t₂` wasn't added to `q`?
    -- Actually at init `q₀ = [e0]`, then `stepIns` adds `t₁` (if `≠ e0`) and `t₂` (if `∉ {e0, t₁}`) to `q`,
    -- so EVERY element with `seen.getD a = true` IS IN `q`!
    exfalso; apply hanq
    obtain ⟨s1, m1, q1, hs1, -, -, -, hq1, -⟩ := (hstepIns _ t₁ hinit).1
    have hq_all : ∀ w : Fin t, seen.getD w.1 false = true → w ∈ q := by
      have h0 : ∀ w : Fin t, ((Array.replicate t false).set! e0.1 true).getD w.1 false = true → w ∈ [e0] := by
        intro w hw; by_cases hwe : w = e0; subst hwe; simp
        exfalso
        have hne : e0.1 ≠ w.1 := fun h' => hwe (Fin.ext h'.symm)
        rw [aut_array_getD_set!_ne (Array.replicate t false) e0.1 w.1 true false
          (by simp [e0.2]) (by simp [w.2]) hne] at hw
        simp at hw
      have hstep_all : ∀ st a s' m' q',
          (∀ s0 m0 q0, st = some (s0, m0, q0) → s0.size = t ∧ ∀ w : Fin t, s0.getD w.1 false = true → w ∈ q0) →
          stepIns st a (α ⟨a⟩).1 = some (s', m', q') →
          s'.size = t ∧ ∀ w : Fin t, s'.getD w.1 false = true → w ∈ q' := by
        intro st b s' m' q' hin hst
        cases st with
        | none => cases hst
        | some p' =>
          obtain ⟨s0, m0, q0⟩ := p'
          obtain ⟨hs0, hq0⟩ := hin s0 m0 q0 rfl
          dsimp only [stepIns] at hst
          split_ifs at hst with hsb hfb
          · injection hst with e; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj e; exact ⟨hs0, hq0⟩
          · injection hst with e; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj e
            have hltb : b.1 < s0.size := hs0.symm ▸ b.2
            refine ⟨by simp [hs0], fun w hw => ?_⟩
            by_cases hwb : w = b
            · subst hwb; exact List.mem_cons_self
            · have hne : b.1 ≠ w.1 := fun h' => hwb (Fin.ext h'.symm)
              rw [aut_array_getD_set!_ne s0 b.1 w.1 true false hltb (hs0.symm ▸ w.2) hne] at hw
              exact List.mem_cons_of_mem b (hq0 w hw)
      dsimp only [st0, y₁, y₂] at h
      exact (hstep_all _ t₂ seen m₀ q (fun u v w hu =>
        hstep_all (some ((Array.replicate t false).set! e0.1 true,
          (Array.replicate t e0).set! e0.1 e0, [e0])) t₁ u v w (fun u0 v0 w0 h0' => by
          injection h0' with e'; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj e'; exact ⟨by simp, h0⟩) hu) h).2
    exact hq_all a ha
  obtain ⟨arr, hgo_eq, harr_sz, harr_spec⟩ := hgo t st0 hst0_inv hst0_cond
  refine ⟨arr, ?_, harr_spec⟩
  unfold extendAutMap
  dsimp only
  change (match extendAutMap.go t mulT t₁ t₂ y₁ y₂ e0 stepIns t st0 with
    | none => none
    | some arr0 =>
      let okHom := (List.finRange t).all fun a =>
        (List.finRange t).all fun b =>
          arr0.getD (mulT a b).1 e0 == mulT (arr0.getD a.1 e0) (arr0.getD b.1 e0)
      let okBij := (List.finRange t).all fun y =>
        (List.finRange t).any fun x => arr0.getD x.1 e0 == y
      if arr0.size == t && okHom && okBij then some arr0 else none) = some arr
  rw [hgo_eq]
  dsimp only
  have hhom : ((List.finRange t).all fun a => (List.finRange t).all fun b =>
      arr.getD (mulT a b).1 e0 == mulT (arr.getD a.1 e0) (arr.getD b.1 e0)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_imp_iff, beq_iff_eq, harr_spec]
    intro a b; exact congrArg SDCarrier.val (map_mul α ⟨a⟩ ⟨b⟩)
  have hbij : ((List.finRange t).all fun y => (List.finRange t).any fun x => arr.getD x.1 e0 == y) = true := by
    simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, true_imp_iff, beq_iff_eq, harr_spec]
    intro y; obtain ⟨⟨x⟩, hx⟩ := α.surjective ⟨y⟩
    exact ⟨x, trivial, congrArg SDCarrier.val hx⟩
  split_ifs with h
  · rfl
  · exfalso; apply h
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨harr_sz, hhom⟩, hbij⟩
theorem sameOutCoset_iff {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true) {t₁ t₂ : Fin t}
    (hgen : let _ := sdGroupOfTable t ht0 mulT invT hchk
      Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) = ⊤)
    (α β : let _ := sdGroupOfTable t ht0 mulT invT hchk; MulAut (SDCarrier t))
    (arrA arrB : Array (Fin t))
    (hA : ∀ x : Fin t, arrA.getD x.1 ⟨0, ht0⟩ = (α ⟨x⟩).1)
    (hB : ∀ x : Fin t, arrB.getD x.1 ⟨0, ht0⟩ = (β ⟨x⟩).1) :
    let _ := sdGroupOfTable t ht0 mulT invT hchk
    sameOutCoset t ht0 mulT invT t₁ t₂ arrA arrB = true ↔
      (QuotientGroup.mk α : MulAut (SDCarrier t) ⧸ innAut (SDCarrier t)) = QuotientGroup.mk β := by
  let _ := sdGroupOfTable t ht0 mulT invT hchk
  simp only [sameOutCoset, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_finRange,
    true_and, hA, hB]
  constructor
  · rintro ⟨d, h1, h2⟩
    have heq_hom : ∀ x : SDCarrier t, α x = innAutHom (SDCarrier t) ⟨d⟩ (β x) := by
      let S : Subgroup (SDCarrier t) :=
        { carrier := {x : SDCarrier t | α x = innAutHom (SDCarrier t) ⟨d⟩ (β x)}
          mul_mem' := fun {x y} hx hy => by
            simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢
            rw [hx, hy]
          one_mem' := by simp
          inv_mem' := fun {x} hx => by
            simp only [Set.mem_ofPred_eq, map_inv] at hx ⊢
            rw [hx] }
      have hsub : Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) ≤ S := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact SDCarrier.ext h1
        · exact SDCarrier.ext h2
      intro x
      have hx_cl : x ∈ Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier t)) := by
        rw [hgen]; exact Subgroup.mem_top _
      exact hsub hx_cl
    have hmem : α * β⁻¹ ∈ innAut (SDCarrier t) := ⟨⟨d⟩, MulEquiv.ext fun x => by
      simpa using (heq_hom (β⁻¹ x)).symm⟩
    have hq : (QuotientGroup.mk (α * β⁻¹) : MulAut (SDCarrier t) ⧸ innAut (SDCarrier t)) = 1 :=
      (QuotientGroup.eq_one_iff _).2 hmem
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at hq
    exact hq
  · intro hq
    have hq' : (QuotientGroup.mk (α * β⁻¹) : MulAut (SDCarrier t) ⧸ innAut (SDCarrier t)) = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]; exact hq
    obtain ⟨⟨d⟩, hd⟩ := (QuotientGroup.eq_one_iff _).1 hq'
    have hval : ∀ d' x' : SDCarrier t,
        (innAutHom (SDCarrier t) d' x').1 = mulT (mulT d'.1 x'.1) (invT d'.1) := fun _ _ => rfl
    refine ⟨d, ?_, ?_⟩
    · have := congrArg (· (β ⟨t₁⟩)) hd
      have h1 : α ⟨t₁⟩ = innAutHom (SDCarrier t) ⟨d⟩ (β ⟨t₁⟩) := by simpa using this.symm
      rw [← hval ⟨d⟩ (β ⟨t₁⟩)]
      exact congrArg SDCarrier.val h1
    · have := congrArg (· (β ⟨t₂⟩)) hd
      have h2 : α ⟨t₂⟩ = innAutHom (SDCarrier t) ⟨d⟩ (β ⟨t₂⟩) := by simpa using this.symm
      rw [← hval ⟨d⟩ (β ⟨t₂⟩)]
      exact congrArg SDCarrier.val h2

/-- Predicate asserting that `arr` represents a valid `MulAut (SDCarrier t)`. -/
def IsAutArray {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) (arr : Array (Fin t)) : Prop :=
  arr.size = t ∧
  (∀ a b : Fin t, arr.getD (mulT a b).1 ⟨0, ht0⟩ =
    mulT (arr.getD a.1 ⟨0, ht0⟩) (arr.getD b.1 ⟨0, ht0⟩)) ∧
  (∀ y : Fin t, ∃ x : Fin t, arr.getD x.1 ⟨0, ht0⟩ = y)

/-- Convert an `IsAutArray` table into `MulAut (SDCarrier t)`. -/
def IsAutArray.toMulAut {t : ℕ} {ht0 : 0 < t} {mulT : Fin t → Fin t → Fin t} {invT : Fin t → Fin t}
    (hchk : checkGroupTable t ht0 mulT invT = true) {arr : Array (Fin t)}
    (h : IsAutArray ht0 mulT arr) :
    let _ := sdGroupOfTable t ht0 mulT invT hchk
    MulAut (SDCarrier t) :=
  autOfArr ht0 mulT invT hchk arr h.1 h.2.1 h.2.2

theorem IsAutArray.toMulAut_apply {t : ℕ} {ht0 : 0 < t} {mulT : Fin t → Fin t → Fin t} {invT : Fin t → Fin t}
    (hchk : checkGroupTable t ht0 mulT invT = true) {arr : Array (Fin t)}
    (h : IsAutArray ht0 mulT arr) (x : Fin t) :
    let _ := sdGroupOfTable t ht0 mulT invT hchk
    (h.toMulAut hchk ⟨x⟩).1 = arr.getD x.1 ⟨0, ht0⟩ := rfl

theorem idArr_isAutArray {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) :
    let idArr : Array (Fin t) := ((List.finRange t).map id).toArray
    IsAutArray ht0 mulT idArr ∧
    (∀ x : Fin t, idArr.getD x.1 ⟨0, ht0⟩ = x) := by
  intro idArr
  have hget : ∀ x : Fin t, idArr.getD x.1 ⟨0, ht0⟩ = x := fun x => by
    have hsz : idArr.size = t := by simp [idArr]
    rw [array_getD_eq_getElem_of_lt _ _ (by rw [hsz]; exact x.2)]
    simp [idArr]
  refine ⟨⟨by simp [idArr], fun a b => by simp [hget], fun y => ⟨y, hget y⟩⟩, hget⟩

/-- **Specification of `sdAutP`**: soundness and completeness for any verified `SDRecovery m`. -/
theorem sdAutP_spec (O : GOracle) {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true) :
    let ht0 : 0 < rec.t := by have := rec.ht; omega
    let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
    (∀ aut : SDAutData rec.t, (sdAutP rec).run O = some aut →
      Subgroup.closure ({⟨aut.t₁⟩, ⟨aut.t₂⟩} : Set (SDCarrier rec.t)) = ⊤ ∧
      0 < aut.outReps.length ∧
      aut.outReps.head? = some (((List.finRange rec.t).map id).toArray) ∧
      (∀ arr ∈ aut.autReps, IsAutArray ht0 rec.mulT arr) ∧
      (∀ arr ∈ aut.outReps, ∃ h : IsAutArray ht0 rec.mulT arr, True) ∧
      (∀ β : MulAut (SDCarrier rec.t), ∃ arr ∈ aut.outReps, ∃ h : IsAutArray ht0 rec.mulT arr,
        (QuotientGroup.mk (h.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) =
          QuotientGroup.mk β) ∧
      (∀ i j : Fin aut.outReps.length, i ≠ j →
        ∀ (hi : IsAutArray ht0 rec.mulT (aut.outReps.get i))
          (hj : IsAutArray ht0 rec.mulT (aut.outReps.get j)),
          (QuotientGroup.mk (hi.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) ≠
            QuotientGroup.mk (hj.toMulAut htab))) ∧
    ((IsSimpleGroup (SDCarrier rec.t) → PrimitiveLiterature →
      ∃ aut, (sdAutP rec).run O = some aut)) := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let idArr : Array (Fin rec.t) := ((List.finRange rec.t).map id).toArray
  have hid := idArr_isAutArray ht0 rec.mulT
  constructor
  · intro aut haut
    unfold sdAutP at haut
    simp only [Prog.run_bind] at haut
    cases hf : findGenPair rec.t ht0 rec.mulT with
    | none => rw [hf] at haut; cases haut
    | some p =>
      rw [hf] at haut
      simp only [Prog.run_pure', Option.some.injEq] at haut
      subst haut
      obtain ⟨t₁, t₂⟩ := p
      have hbfs : bfsGenPair rec.t ht0 rec.mulT t₁ t₂ = true := by
        unfold findGenPair at hf
        rw [List.findSome?_eq_some_iff] at hf
        obtain ⟨_, a, _, -, hb, -⟩ := hf
        rw [List.findSome?_eq_some_iff] at hb
        obtain ⟨_, b, _, -, hsome, -⟩ := hb
        split_ifs at hsome with hok
        injection hsome with hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact hok
      have hgen := bfsGenPair_sound ht0 rec.mulT rec.invT htab hbfs
      let rawAuts : List (Array (Fin rec.t)) :=
        (List.finRange rec.t).flatMap fun y₁ =>
          (List.finRange rec.t).filterMap fun y₂ =>
            extendAutMap rec.t ht0 rec.mulT t₁ t₂ y₁ y₂
      have hraw_aut : ∀ arr ∈ rawAuts, IsAutArray ht0 rec.mulT arr := by
        intro arr harr
        simp only [rawAuts, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at harr
        obtain ⟨y₁, y₂, hext⟩ := harr
        exact extendAutMap_sound ht0 rec.mulT rec.invT htab t₁ t₂ y₁ y₂ hext
      let stepOut := fun (reps : List (Array (Fin rec.t))) (α : Array (Fin rec.t)) =>
        if reps.any (sameOutCoset rec.t ht0 rec.mulT rec.invT t₁ t₂ α) then reps else reps ++ [α]
      have hout_inv : ∀ (l : List (Array (Fin rec.t))) (reps0 : List (Array (Fin rec.t))),
          (∀ arr ∈ l, IsAutArray ht0 rec.mulT arr) →
          reps0 ≠ [] → reps0.head? = some idArr →
          (∀ arr ∈ reps0, IsAutArray ht0 rec.mulT arr) →
          (∀ i j : Fin reps0.length, i ≠ j →
            ∀ (hi : IsAutArray ht0 rec.mulT (reps0.get i))
              (hj : IsAutArray ht0 rec.mulT (reps0.get j)),
              (QuotientGroup.mk (hi.toMulAut htab) :
                MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) ≠
              QuotientGroup.mk (hj.toMulAut htab)) →
          let res := l.foldl stepOut reps0
          res ≠ [] ∧ res.head? = some idArr ∧
          (∀ arr ∈ res, IsAutArray ht0 rec.mulT arr) ∧
          (∀ arr ∈ l, ∃ rep ∈ res, ∃ hr : IsAutArray ht0 rec.mulT rep, ∃ ha : IsAutArray ht0 rec.mulT arr,
            (QuotientGroup.mk (hr.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) =
              QuotientGroup.mk (ha.toMulAut htab)) ∧
          (∀ arr ∈ reps0, arr ∈ res) ∧
          (∀ i j : Fin res.length, i ≠ j →
            ∀ (hi : IsAutArray ht0 rec.mulT (res.get i))
              (hj : IsAutArray ht0 rec.mulT (res.get j)),
              (QuotientGroup.mk (hi.toMulAut htab) :
                MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) ≠
              QuotientGroup.mk (hj.toMulAut htab)) := by
        intro l
        induction l with
        | nil =>
          intro reps0 _ hne hhd haut hdist
          exact ⟨hne, hhd, haut, fun _ h => absurd h List.not_mem_nil, fun _ h => h, hdist⟩
        | cons α l ih =>
          intro reps0 hl hne hhd haut hdist
          have hα : IsAutArray ht0 rec.mulT α := hl α List.mem_cons_self
          have hl' : ∀ arr ∈ l, IsAutArray ht0 rec.mulT arr := fun arr h => hl arr (List.mem_cons_of_mem α h)
          rw [List.foldl_cons]
          by_cases hany : reps0.any (sameOutCoset rec.t ht0 rec.mulT rec.invT t₁ t₂ α) = true
          · rw [show stepOut reps0 α = reps0 from by dsimp only [stepOut]; split_ifs; rfl]
            obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ih reps0 hl' hne hhd haut hdist
            refine ⟨r1, r2, r3, fun arr harr => ?_, r5, r6⟩
            rcases List.mem_cons.1 harr with h_eq | harr'
            · subst arr
              rw [List.any_eq_true] at hany
              obtain ⟨rep, hrep, hsame⟩ := hany
              have hr := haut rep hrep
              have hq := (sameOutCoset_iff ht0 rec.mulT rec.invT htab hgen
                (hα.toMulAut htab) (hr.toMulAut htab) α rep
                (hα.toMulAut_apply htab) (hr.toMulAut_apply htab)).1 hsame
              exact ⟨rep, r5 rep hrep, hr, hα, hq.symm⟩
            · exact r4 arr harr'
          · rw [show stepOut reps0 α = reps0 ++ [α] from by dsimp only [stepOut]; split_ifs; rfl]
            have hne' : reps0 ++ [α] ≠ [] := by simp
            have hhd' : (reps0 ++ [α]).head? = some idArr := by
              cases reps0 with | nil => exact absurd rfl hne | cons x xs => exact hhd
            have haut' : ∀ arr ∈ reps0 ++ [α], IsAutArray ht0 rec.mulT arr := by
              intro arr harr
              rcases List.mem_append.1 harr with h1 | h2
              · exact haut arr h1
              · rw [List.mem_singleton.1 h2]; exact hα
            have hdist' : ∀ i j : Fin (reps0 ++ [α]).length, i ≠ j →
                ∀ (hi : IsAutArray ht0 rec.mulT ((reps0 ++ [α]).get i))
                  (hj : IsAutArray ht0 rec.mulT ((reps0 ++ [α]).get j)),
                  (QuotientGroup.mk (hi.toMulAut htab) :
                    MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) ≠
                  QuotientGroup.mk (hj.toMulAut htab) := by
              intro i j hij hi hj
              have hlen : (reps0 ++ [α]).length = reps0.length + 1 := by simp
              have hne_last : ∀ (k : Fin (reps0 ++ [α]).length) (hk : k.1 < reps0.length),
                  (reps0 ++ [α]).get k = reps0.get ⟨k.1, hk⟩ := fun k hk => by
                simp [List.get_eq_getElem, List.getElem_append_left hk]
              have h_last : ∀ (k : Fin (reps0 ++ [α]).length), k.1 = reps0.length →
                  (reps0 ++ [α]).get k = α := fun k hk => by
                simp [List.get_eq_getElem, hk]
              by_cases hi_lt : i.1 < reps0.length <;> by_cases hj_lt : j.1 < reps0.length
              · have hi' : IsAutArray ht0 rec.mulT (reps0.get ⟨i.1, hi_lt⟩) := by
                  rw [← hne_last i hi_lt]; exact hi
                have hj' : IsAutArray ht0 rec.mulT (reps0.get ⟨j.1, hj_lt⟩) := by
                  rw [← hne_last j hj_lt]; exact hj
                have hne_ij : (⟨i.1, hi_lt⟩ : Fin reps0.length) ≠ ⟨j.1, hj_lt⟩ := fun h =>
                  hij (Fin.ext (Fin.mk.inj h))
                convert hdist ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hne_ij hi' hj' using 2 <;>
                  simp [hi_lt, hj_lt]
              · have hj2 : j.1 < reps0.length + 1 := hlen ▸ j.2
                have hj_eq : j.1 = reps0.length := by omega
                have hi' : IsAutArray ht0 rec.mulT (reps0.get ⟨i.1, hi_lt⟩) := by
                  rw [← hne_last i hi_lt]; exact hi
                have hj' : IsAutArray ht0 rec.mulT α := by rw [← h_last j hj_eq]; exact hj
                intro heq
                have hsame := (sameOutCoset_iff ht0 rec.mulT rec.invT htab hgen
                  (hj'.toMulAut htab) (hi'.toMulAut htab) α (reps0.get ⟨i.1, hi_lt⟩)
                  (hj'.toMulAut_apply htab) (hi'.toMulAut_apply htab)).2 ?_
                · exact hany (List.any_eq_true.2 ⟨reps0.get ⟨i.1, hi_lt⟩, List.get_mem _ _, hsame⟩)
                · convert heq.symm using 2 <;> simp [hi_lt, hj_eq]
              · have hi2 : i.1 < reps0.length + 1 := hlen ▸ i.2
                have hi_eq : i.1 = reps0.length := by omega
                have hj' : IsAutArray ht0 rec.mulT (reps0.get ⟨j.1, hj_lt⟩) := by
                  rw [← hne_last j hj_lt]; exact hj
                have hi' : IsAutArray ht0 rec.mulT α := by rw [← h_last i hi_eq]; exact hi
                intro heq
                have hsame := (sameOutCoset_iff ht0 rec.mulT rec.invT htab hgen
                  (hi'.toMulAut htab) (hj'.toMulAut htab) α (reps0.get ⟨j.1, hj_lt⟩)
                  (hi'.toMulAut_apply htab) (hj'.toMulAut_apply htab)).2 ?_
                · exact hany (List.any_eq_true.2 ⟨reps0.get ⟨j.1, hj_lt⟩, List.get_mem _ _, hsame⟩)
                · convert heq using 2 <;> simp [hi_eq, hj_lt]
              · have hi2 : i.1 < reps0.length + 1 := hlen ▸ i.2
                have hj2 : j.1 < reps0.length + 1 := hlen ▸ j.2
                have hi_eq : i.1 = reps0.length := by omega
                have hj_eq : j.1 = reps0.length := by omega
                exact absurd (Fin.ext (hi_eq.trans hj_eq.symm)) hij
            obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ih (reps0 ++ [α]) hl' hne' hhd' haut' hdist'
            refine ⟨r1, r2, r3, fun arr harr => ?_, fun arr ha => r5 arr (List.mem_append_left [α] ha), r6⟩
            rcases List.mem_cons.1 harr with h_eq | harr'
            · subst arr; exact ⟨α, r5 α (by simp), hα, hα, rfl⟩
            · exact r4 arr harr'
      obtain ⟨hne, hhd, hout_aut, hout_cov, _, hout_dist⟩ := hout_inv rawAuts [idArr] hraw_aut
        (by simp) rfl (fun arr h => by rw [List.mem_singleton.1 h]; exact hid.1)
        (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
      refine ⟨hgen, List.length_pos_of_ne_nil hne, hhd, hraw_aut, fun arr h => ⟨hout_aut arr h, trivial⟩,
        fun β => ?_, hout_dist⟩
      obtain ⟨arr, hext, harr_eq⟩ := extendAutMap_complete ht0 rec.mulT rec.invT htab hgen β
      have harr_mem : arr ∈ rawAuts := by
        simp only [rawAuts, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨(β ⟨t₁⟩).1, (β ⟨t₂⟩).1, hext⟩
      obtain ⟨rep, hrep, hr, ha, hq⟩ := hout_cov arr harr_mem
      have hβ_eq : ha.toMulAut htab = β :=
        MulEquiv.ext fun x => SDCarrier.ext (by
          change arr.getD x.1.1 ⟨0, ht0⟩ = (β x).1
          exact harr_eq x.1)
      exact ⟨rep, hrep, hr, hq.trans (congrArg QuotientGroup.mk hβ_eq)⟩
  · intro hSimp hPrimLit
    obtain ⟨x, y, hxy⟩ := hPrimLit.aschbacherGuralnick (SDCarrier rec.t) (Or.inl hSimp)
    have hbfs := bfsGenPair_complete ht0 rec.mulT rec.invT htab (t₁ := x.1) (t₂ := y.1) (by
      simpa using hxy)
    have hex : ∃ p, findGenPair rec.t ht0 rec.mulT = some p := by
      cases hf : findGenPair rec.t ht0 rec.mulT with
      | none =>
        exfalso
        unfold findGenPair at hf
        rw [List.findSome?_eq_none_iff] at hf
        have ha := hf x.1 (List.mem_finRange _)
        rw [List.findSome?_eq_none_iff] at ha
        have hb := ha y.1 (List.mem_finRange _)
        simp [hbfs] at hb
      | some p => exact ⟨p, rfl⟩
    obtain ⟨p, hp⟩ := hex
    unfold sdAutP
    simp only [Prog.run_bind, hp, Prog.run_pure']
    exact ⟨_, rfl⟩

/-- **Polynomial cost of `sdAutP`**: at most `K * (rec.t + 2) ^ K` under `Level0Spec O`. -/
theorem sdAutP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ {m : ℕ} (rec : SDRecovery m), (sdAutP rec).cost O ≤ K * (rec.t + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Cstep := K₀ * 3 ^ K₀
  refine ⟨4 + Cstep + 4, fun {m} rec => ?_⟩
  unfold sdAutP
  dsimp only
  have hc : (stepsLinP (rec.t ^ 4 + rec.t ^ 2 + 1)).cost O ≤
      (rec.t ^ 4 + rec.t ^ 2 + 1) * Cstep := cost_stepsLinP hK₀ _
  rw [Prog.cost_bind]
  refine (Nat.add_le_add hc (le_of_eq (show _ = (0 : ℕ) by
    cases findGenPair rec.t (by have := rec.ht; omega) rec.mulT <;> simp))).trans ?_
  rw [add_zero]
  let X := rec.t + 2
  have hle1 : rec.t ^ 4 + rec.t ^ 2 + 1 ≤ X ^ 4 := by
    have hX : X = rec.t + 2 := rfl
    rw [hX]
    calc rec.t ^ 4 + rec.t ^ 2 + 1
        ≤ rec.t ^ 4 + 24 * rec.t ^ 2 + 16 := by omega
      _ ≤ rec.t ^ 4 + 8 * rec.t ^ 3 + 24 * rec.t ^ 2 + 32 * rec.t + 16 := by omega
      _ = (rec.t + 2) ^ 4 := by ring
  calc (rec.t ^ 4 + rec.t ^ 2 + 1) * Cstep
      ≤ X ^ 4 * Cstep := Nat.mul_le_mul_right Cstep hle1
    _ = Cstep * X ^ 4 := by ring
    _ ≤ (4 + Cstep + 4) * X ^ (4 + Cstep + 4) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

end SDAutSpec
/-! ## 3. Permutation Transport, Normal Core Generators, and Tuple Invariants -/

section SDPermAndInvariantSpecs

theorem sdPermFin_eq_sdPerm {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    (tVec : Fin rec.k → Fin rec.t) (α : Array (Fin rec.t))
    (hα : IsAutArray (by have := rec.ht; omega) rec.mulT α)
    (τ : Perm (Fin rec.k)) :
    let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
    let ι := rec.diagEquiv htab hbij
    ι.permCongr (sdPermFin rec tVec α τ) =
      sdPerm (fun u => ⟨tVec u⟩) (hα.toMulAut htab) τ := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let hm0 : 0 < m := rec.hm ▸ Nat.pow_pos ht0
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let φ := hα.toMulAut htab
  let σ : Perm (DiagSpace (SDCarrier rec.t) rec.k) := sdPerm (fun u => ⟨tVec u⟩) φ τ
  have hvec_eq : ∀ x : Fin m, ι (rec.phi (sdPermVec rec tVec α τ (rec.phiInv x))) = σ (ι x) := by
    intro x
    let vx := rec.phiInv x
    have hk : 5 ≤ rec.k := rec.hk
    have hιx : ι x = (⟦fun u : Fin rec.k => if h : u.1 = 0 then (1 : SDCarrier rec.t)
        else ⟨vx ⟨u.1 - 1, by omega⟩⟩⟧ : DiagSpace (SDCarrier rec.t) rec.k) := rfl
    have hιp : ∀ w : Fin (rec.k - 1) → Fin rec.t,
        ι (rec.phi w) = ⟦fun u : Fin rec.k => if h : u.1 = 0 then (1 : SDCarrier rec.t)
          else ⟨w ⟨u.1 - 1, by omega⟩⟩⟧ := fun w => by
      change (diagSpaceEquiv (SDCarrier rec.t) rec.k (by omega)).symm
        (fun j => ⟨(rec.vecEquiv hbij) (rec.phi w) j⟩) = _
      have hr : (rec.vecEquiv hbij) (rec.phi w) = w := (rec.vecEquiv hbij).right_inv w
      rw [hr]; rfl
    rw [hιp, hιx]
    change _ = sdPerm (fun u => ⟨tVec u⟩) φ τ _
    rw [sdPerm_mk, Quotient.eq, QuotientGroup.leftRel_apply]
    let e0 : Fin rec.t := ⟨0, ht0⟩
    let xv : Fin rec.k → Fin rec.t := fun u => if h : u.1 = 0 then e0 else vx ⟨u.1 - 1, by omega⟩
    let y0 : SDCarrier rec.t := ⟨rec.mulT (tVec ⟨0, by omega⟩) (α.getD (xv (τ⁻¹ ⟨0, by omega⟩)).1 e0)⟩
    refine ⟨y0, funext fun u => ?_⟩
    simp only [Pi.mul_apply, Pi.inv_apply]
    by_cases hu0 : u.1 = 0
    · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
      rw [hu_eq]
      simp only [↓reduceDIte]
      have hφ : ∀ w : Fin rec.t, φ ⟨w⟩ = ⟨α.getD w.1 e0⟩ := fun _ => rfl
      have hx_eq : (if h : (τ⁻¹ ⟨0, by omega⟩).1 = 0 then (1 : SDCarrier rec.t)
          else ⟨vx ⟨(τ⁻¹ ⟨0, by omega⟩).1 - 1, by omega⟩⟩) = ⟨xv (τ⁻¹ ⟨0, by omega⟩)⟩ := by
        dsimp only [xv]; split_ifs with h0 <;> rfl
      rw [hx_eq, hφ]
      change (1 : SDCarrier rec.t)⁻¹ * y0 = y0
      simp
    · have hu_eq : (⟨u.1 - 1 + 1, by omega⟩ : Fin rec.k) = u := Fin.ext (by simp; omega)
      simp only [hu0, ↓reduceDIte]
      have hx_eq : (if h : (τ⁻¹ u).1 = 0 then (1 : SDCarrier rec.t)
          else ⟨vx ⟨(τ⁻¹ u).1 - 1, by omega⟩⟩) = ⟨xv (τ⁻¹ u)⟩ := by
        dsimp only [xv]; split_ifs with h0 <;> rfl
      rw [hx_eq]
      change (⟨rec.mulT (rec.mulT (tVec ⟨(u.1 - 1) + 1, _⟩)
          (α.getD (xv (τ⁻¹ ⟨(u.1 - 1) + 1, _⟩)).1 e0)) (rec.invT y0.1)⟩ : SDCarrier rec.t)⁻¹ *
        (⟨tVec u⟩ * φ ⟨xv (τ⁻¹ u)⟩) = y0
      have hφ : φ ⟨xv (τ⁻¹ u)⟩ = ⟨α.getD (xv (τ⁻¹ u)).1 e0⟩ := rfl
      rw [hφ, hu_eq]
      let z : SDCarrier rec.t := ⟨tVec u⟩ * ⟨α.getD (xv (τ⁻¹ u)).1 e0⟩
      change (z * y0⁻¹)⁻¹ * z = y0
      group
  let x₀ : Fin m := ⟨0, hm0⟩
  let fwdArr : Array (Fin m) :=
    ((List.finRange m).map fun x => rec.phi (sdPermVec rec tVec α τ (rec.phiInv x))).toArray
  let invArr := invertFinArr m x₀ fwdArr
  have hfwd_sz : fwdArr.size = m := by simp [fwdArr]
  have hfwd_get : ∀ x : Fin m, fwdArr.getD x.1 x₀ = rec.phi (sdPermVec rec tVec α τ (rec.phiInv x)) := fun x => by
    rw [array_getD_eq_getElem_of_lt _ _ (by rw [hfwd_sz]; exact x.2)]
    simp [fwdArr]
  have hfwd_inj : Function.Injective fun x : Fin m => fwdArr.getD x.1 x₀ := by
    intro x₁ x₂ h
    dsimp only at h
    rw [hfwd_get, hfwd_get] at h
    exact ι.injective (σ.injective ((hvec_eq x₁).symm.trans ((congrArg ι h).trans (hvec_eq x₂))))
  have hfwd_bij := (Finite.injective_iff_bijective).1 hfwd_inj
  have hinv := invertFinArr_spec x₀ fwdArr hfwd_inj
  have hchk_bij : checkBij m hm0 fwdArr invArr = true := by
    simp only [checkBij, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
      true_imp_iff, hfwd_sz, true_and]
    refine ⟨hinv.1, fun x => ?_⟩
    obtain ⟨y, hy⟩ := hfwd_bij.2 x
    exact ⟨by rw [← hy, hinv.2 y], hinv.2 x⟩
  have hsd_apply : ∀ x : Fin m, sdPermFin rec tVec α τ x = fwdArr.getD x.1 x₀ := fun x => by
    unfold sdPermFin
    dsimp only
    split_ifs with h
    · rfl
    · exact absurd hchk_bij h
  ext q
  obtain ⟨x, rfl⟩ := ι.surjective q
  dsimp only [ι] at hvec_eq ⊢
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, hsd_apply, hfwd_get]
  exact hvec_eq x

theorem sdNormalCoreGens_eq {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    {t₁ t₂ : Fin rec.t}
    (hgen : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier rec.t)) = ⊤) :
    let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
    let ι := rec.diagEquiv htab hbij
    (genGroup (sdNormalCoreGens rec t₁ t₂)).map (permCongrHom ι).toMonoidHom =
      sdNormalCore (SDCarrier rec.t) rec.k := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let idArr : Array (Fin rec.t) := ((List.finRange rec.t).map id).toArray
  have hid := (idArr_isAutArray ht0 rec.mulT).1
  have hid_aut : hid.toMulAut htab = MulEquiv.refl (SDCarrier rec.t) :=
    MulEquiv.ext fun x => SDCarrier.ext ((idArr_isAutArray ht0 rec.mulT).2 x.1)
  change (genGroup (sdNormalCoreGens rec t₁ t₂)).map (permCongrHom ι).toMonoidHom =
    sdNormalCore (SDCarrier rec.t) rec.k
  rw [sd_normalCore_eq_closure (⟨t₁⟩ : SDCarrier rec.t) ⟨t₂⟩ hgen]
  have hgen_map : (genGroup (sdNormalCoreGens rec t₁ t₂)).map (permCongrHom ι).toMonoidHom =
      Subgroup.closure ((permCongrHom ι) '' {g | g ∈ sdNormalCoreGens rec t₁ t₂}) := by
    simp only [genGroup, MonoidHom.map_closure]; rfl
  rw [hgen_map]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [sdNormalCoreGens, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨i, rfl | rfl⟩ | ⟨τ, hτ, rfl⟩
    · left; left; refine ⟨i, ?_⟩
      change ι.permCongr (sdPermFin rec _ idArr 1) = _
      rw [sdPermFin_eq_sdPerm rec htab hbij _ idArr hid 1, hid_aut]
      have he01 : ({ val := (⟨0, ht0⟩ : Fin rec.t) } : SDCarrier rec.t) = 1 := rfl
      congr 1; funext u; by_cases hu : u = i <;> simp [coordElem, hu, he01]
    · left; right; refine ⟨i, ?_⟩
      change ι.permCongr (sdPermFin rec _ idArr 1) = _
      rw [sdPermFin_eq_sdPerm rec htab hbij _ idArr hid 1, hid_aut]
      have he01 : ({ val := (⟨0, ht0⟩ : Fin rec.t) } : SDCarrier rec.t) = 1 := rfl
      congr 1; funext u; by_cases hu : u = i <;> simp [coordElem, hu, he01]
    · right; refine ⟨τ, hτ, ?_⟩
      change ι.permCongr (sdPermFin rec _ idArr τ) = _
      rw [sdPermFin_eq_sdPerm rec htab hbij _ idArr hid τ, hid_aut]
      congr 1
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨τ, hτ, rfl⟩)
    · let e0 : Fin rec.t := ⟨0, ht0⟩
      refine ⟨sdPermFin rec (fun u => if u == i then t₁ else e0) idArr 1, ?_, ?_⟩
      · simp only [sdNormalCoreGens, List.mem_append, List.mem_flatMap, List.mem_finRange,
          true_and, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl ⟨i, Or.inl rfl⟩
      · change ι.permCongr _ = _
        rw [sdPermFin_eq_sdPerm rec htab hbij _ idArr hid 1, hid_aut]
        have he01 : ({ val := e0 } : SDCarrier rec.t) = 1 := rfl
        congr 1; funext u; by_cases hu : u = i <;> simp [coordElem, hu, e0, he01]
    · let e0 : Fin rec.t := ⟨0, ht0⟩
      refine ⟨sdPermFin rec (fun u => if u == i then t₂ else e0) idArr 1, ?_, ?_⟩
      · simp only [sdNormalCoreGens, List.mem_append, List.mem_flatMap, List.mem_finRange,
          true_and, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl ⟨i, Or.inr rfl⟩
      · change ι.permCongr _ = _
        rw [sdPermFin_eq_sdPerm rec htab hbij _ idArr hid 1, hid_aut]
        have he01 : ({ val := e0 } : SDCarrier rec.t) = 1 := rfl
        congr 1; funext u; by_cases hu : u = i <;> simp [coordElem, hu, e0, he01]
    · let e0 : Fin rec.t := ⟨0, ht0⟩
      refine ⟨sdPermFin rec (fun _ => e0) idArr τ, ?_, ?_⟩
      · simp only [sdNormalCoreGens, List.mem_append, List.mem_map]
        exact Or.inr ⟨τ, hτ, rfl⟩
      · change ι.permCongr _ = _
        rw [sdPermFin_eq_sdPerm rec htab hbij _ idArr hid τ, hid_aut]
        congr 1

private theorem rightCoordStep_spec {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    (x : Fin m) (i : Fin rec.k) (c : Fin rec.t) :
    let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
    let ι := rec.diagEquiv htab hbij
    let x_vec : Fin rec.k → SDCarrier rec.t := fun u =>
      if h : u.1 = 0 then 1 else ⟨rec.phiInv x ⟨u.1 - 1, by omega⟩⟩
    ι x = ⟦x_vec⟧ ∧
    ι (rightCoordStep rec x i c) = ⟦fun u => x_vec u * coordElem i ⟨c⟩ u⟧ := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  have hk : 5 ≤ rec.k := rec.hk
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  refine ⟨rfl, ?_⟩
  have hιp : ∀ w : Fin (rec.k - 1) → Fin rec.t,
      ι (rec.phi w) = ⟦fun u : Fin rec.k => if h : u.1 = 0 then (1 : SDCarrier rec.t)
        else ⟨w ⟨u.1 - 1, by omega⟩⟩⟧ := fun w => by
    change (diagSpaceEquiv (SDCarrier rec.t) rec.k (by omega)).symm
      (fun j => ⟨(rec.vecEquiv hbij) (rec.phi w) j⟩) = _
    have hr : (rec.vecEquiv hbij) (rec.phi w) = w := (rec.vecEquiv hbij).right_inv w
    rw [hr]; rfl
  unfold rightCoordStep
  dsimp only
  rw [hιp, Quotient.eq, QuotientGroup.leftRel_apply]
  let e0 : Fin rec.t := ⟨0, ht0⟩
  let xv : Fin rec.k → Fin rec.t := fun u => if h : u.1 = 0 then e0 else rec.phiInv x ⟨u.1 - 1, by omega⟩
  let y : Fin rec.k → Fin rec.t := fun u => rec.mulT (xv u) (if u == i then c else e0)
  let y0 : SDCarrier rec.t := ⟨y ⟨0, by omega⟩⟩
  refine ⟨y0, funext fun u => ?_⟩
  simp only [Pi.mul_apply, Pi.inv_apply]
  by_cases hu0 : u.1 = 0
  · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
    rw [hu_eq]
    simp only [↓reduceDIte]
    have h1 : (1 : SDCarrier rec.t) * coordElem i ⟨c⟩ ⟨0, by omega⟩ = y0 := by
      have hx0 : (1 : SDCarrier rec.t) = ⟨xv ⟨0, by omega⟩⟩ := rfl
      rw [hx0]
      by_cases hi0 : (⟨0, by omega⟩ : Fin rec.k) = i
      · simp only [hi0, coordElem_apply_self, y0, y, ↓reduceIte, beq_self_eq_true]; rfl
      · simp only [coordElem_apply_ne hi0, y0, y, beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte]
        exact rfl
    rw [h1]
    simp
  · have hu_eq : (⟨u.1 - 1 + 1, by omega⟩ : Fin rec.k) = u := Fin.ext (by simp; omega)
    simp only [hu0, ↓reduceDIte]
    have h2 : (⟨rec.phiInv x ⟨u.1 - 1, by omega⟩⟩ : SDCarrier rec.t) * coordElem i ⟨c⟩ u = ⟨y u⟩ := by
      have hxvu : (⟨rec.phiInv x ⟨u.1 - 1, by omega⟩⟩ : SDCarrier rec.t) = ⟨xv u⟩ := by
        simp only [xv, hu0, ↓reduceDIte]
      rw [hxvu]
      by_cases hui : u = i
      · simp only [hui, coordElem_apply_self, y, ↓reduceIte, beq_self_eq_true]; rfl
      · simp only [coordElem_apply_ne hui, y, beq_false_of_ne hui, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [h2]
    change (⟨rec.mulT (y ⟨(u.1 - 1) + 1, _⟩) (rec.invT y0.1)⟩ : SDCarrier rec.t)⁻¹ * ⟨y u⟩ = y0
    rw [hu_eq]
    change ((⟨y u⟩ : SDCarrier rec.t) * y0⁻¹)⁻¹ * ⟨y u⟩ = y0
    group

theorem sdOGenOfAut_spec {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    (t₁ t₂ : Fin rec.t) (α : Array (Fin rec.t))
    (hα : IsAutArray (by have := rec.ht; omega) rec.mulT α) :
    let ht0 : 0 < rec.t := by have := rec.ht; omega
    let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
    let ι := rec.diagEquiv htab hbij
    (sdOGenOfAut rec t₁ t₂ α).Nodup ∧
    (sdOGenOfAut rec t₁ t₂ α).length ≤ m * rec.k * rec.t ∧
    ∀ v : Fin 3 → Fin m,
      v ∈ sdOGenOfAut rec t₁ t₂ α ↔
        (fun r => ι (v r)) ∈ sdOGenSet (SDCarrier rec.t) rec.k ⟨t₁⟩ ⟨t₂⟩ (hα.toMulAut htab) := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let φ := hα.toMulAut htab
  dsimp only [sdOGenOfAut]
  refine ⟨nodup_dedupFirst _, (length_dedupFirst_le _).trans ?_, fun v => ?_⟩
  · exact (aut_length_flatMap_le _ _ (rec.k * rec.t) fun _ _ =>
      (aut_length_flatMap_le _ _ rec.t fun _ _ => by simp).trans (by simp)).trans
      (by simp [mul_assoc])
  · rw [mem_dedupFirst]
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨x, i, a, rfl⟩
      obtain ⟨hx_eq, hc1⟩ := rightCoordStep_spec rec htab hbij x i
        (α.getD (rec.mulT (rec.mulT (rec.invT a) t₁) a).1 ⟨0, ht0⟩)
      obtain ⟨-, hc2⟩ := rightCoordStep_spec rec htab hbij x i
        (α.getD (rec.mulT (rec.mulT (rec.invT a) t₂) a).1 ⟨0, ht0⟩)
      let x_vec : Fin rec.k → SDCarrier rec.t := fun u =>
        if h : u.1 = 0 then 1 else ⟨rec.phiInv x ⟨u.1 - 1, by omega⟩⟩
      refine ⟨x_vec, i, ⟨a⟩, hx_eq, ?_, ?_⟩
      · have hφ1 : φ ((⟨a⟩ : SDCarrier rec.t)⁻¹ * ⟨t₁⟩ * ⟨a⟩) =
            ⟨α.getD (rec.mulT (rec.mulT (rec.invT a) t₁) a).1 ⟨0, ht0⟩⟩ := rfl
        change ι (rightCoordStep rec x i (α.getD (rec.mulT (rec.mulT (rec.invT a) t₁) a).1 ⟨0, ht0⟩)) = _
        rw [hc1, hφ1]
      · have hφ2 : φ ((⟨a⟩ : SDCarrier rec.t)⁻¹ * ⟨t₂⟩ * ⟨a⟩) =
            ⟨α.getD (rec.mulT (rec.mulT (rec.invT a) t₂) a).1 ⟨0, ht0⟩⟩ := rfl
        change ι (rightCoordStep rec x i (α.getD (rec.mulT (rec.mulT (rec.invT a) t₂) a).1 ⟨0, ht0⟩)) = _
        rw [hc2, hφ2]
    · rintro ⟨x_vec, i, ⟨a⟩, hv0, hv1, hv2⟩
      obtain ⟨x, hx⟩ := ι.surjective (⟦x_vec⟧)
      have hx_diag : (⟦x_vec⟧ : DiagSpace (SDCarrier rec.t) rec.k) =
          ⟦fun u : Fin rec.k => if h : u.1 = 0 then (1 : SDCarrier rec.t)
            else ⟨rec.phiInv x ⟨u.1 - 1, by omega⟩⟩⟧ := hx.symm
      rw [diagSpace_mk_eq_mk_iff] at hx_diag
      obtain ⟨d, hd⟩ := hx_diag
      let x_norm : Fin rec.k → SDCarrier rec.t := fun u =>
        if h : u.1 = 0 then (1 : SDCarrier rec.t) else ⟨rec.phiInv x ⟨u.1 - 1, by omega⟩⟩
      let a' : SDCarrier rec.t := ⟨a⟩ * φ.symm d
      refine ⟨x, i, a'.1, funext fun r => ι.injective ?_⟩
      have ha_conj : ∀ t₀ : SDCarrier rec.t, d⁻¹ * φ ((⟨a⟩ : SDCarrier rec.t)⁻¹ * t₀ * ⟨a⟩) * d =
          φ (a'⁻¹ * t₀ * a') := fun t₀ => by
        simp only [a', map_mul, map_inv, φ.apply_symm_apply]; group
      obtain ⟨-, hc1⟩ := rightCoordStep_spec rec htab hbij x i (α.getD (rec.mulT (rec.mulT (rec.invT a'.1) t₁) a'.1).1 ⟨0, ht0⟩)
      obtain ⟨-, hc2⟩ := rightCoordStep_spec rec htab hbij x i (α.getD (rec.mulT (rec.mulT (rec.invT a'.1) t₂) a'.1).1 ⟨0, ht0⟩)
      have hv_norm : ∀ (c : SDCarrier rec.t),
          (⟦fun u => x_vec u * coordElem i c u⟧ : DiagSpace (SDCarrier rec.t) rec.k) =
          ⟦fun u => x_norm u * coordElem i (d⁻¹ * c * d) u⟧ := fun c => by
        rw [diagSpace_mk_eq_mk_iff]
        refine ⟨d, fun u => ?_⟩
        by_cases hu : u = i
        · rw [hu]; simp only [coordElem_apply_self, x_norm, hd i]; group
        · simp only [coordElem_apply_ne hu, mul_one, x_norm, hd u]
      dsimp only at hv0 hv1 hv2
      fin_cases r
      · exact hx.trans hv0.symm
      · change ι (rightCoordStep rec x i _) = ι (v 1)
        have hφ1 : φ (a'⁻¹ * ⟨t₁⟩ * a') =
            ⟨α.getD (rec.mulT (rec.mulT (rec.invT a'.1) t₁) a'.1).1 ⟨0, ht0⟩⟩ := rfl
        rw [hc1, ← hφ1, ← ha_conj, ← hv_norm, ← hv1]
      · change ι (rightCoordStep rec x i _) = ι (v 2)
        have hφ2 : φ (a'⁻¹ * ⟨t₂⟩ * a') =
            ⟨α.getD (rec.mulT (rec.mulT (rec.invT a'.1) t₂) a'.1).1 ⟨0, ht0⟩⟩ := rfl
        rw [hc2, ← hφ2, ← ha_conj, ← hv_norm, ← hv2]

theorem sdFoliationList_spec {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    (i : Fin rec.k) :
    let ht0 : 0 < rec.t := by have := rec.ht; omega
    let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
    let ι := rec.diagEquiv htab hbij
    (sdFoliationList rec i).Nodup ∧
    (sdFoliationList rec i).length = m * (rec.t - 1) ∧
    ∀ v : Fin 2 → Fin m,
      v ∈ sdFoliationList rec i ↔
        (fun r => ι (v r)) ∈ sdFoliationSet (SDCarrier rec.t) rec.k i := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let e0 : Fin rec.t := ⟨0, ht0⟩
  have hrc_inj : ∀ x : Fin m, Function.Injective (fun c : Fin rec.t => rightCoordStep rec x i c) := by
    intro x c₁ c₂ heq
    obtain ⟨hx_eq, hc1⟩ := rightCoordStep_spec rec htab hbij x i c₁
    obtain ⟨-, hc2⟩ := rightCoordStep_spec rec htab hbij x i c₂
    have hq := hc1.symm.trans ((congrArg ι heq).trans hc2)
    rw [diagSpace_mk_eq_mk_iff] at hq
    obtain ⟨d, hd⟩ := hq
    have hk := rec.hk
    let u0 : Fin rec.k := if hi0 : i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hu0 : u0 ≠ i := fun h => by
      have := congrArg Fin.val h
      by_cases hi0 : i.1 = 0 <;> simp only [u0, hi0, ↓reduceDIte] at this <;> omega
    have hd0 : d = 1 := by
      have h := hd u0
      simp only [coordElem_apply_ne hu0, mul_one] at h
      by_cases hu0z : u0.1 = 0
      · simp only [hu0z, ↓reduceDIte] at h
        exact (one_mul d ▸ h).symm
      · simp only [hu0z, ↓reduceDIte] at h
        have h' : (⟨rec.phiInv x ⟨u0.1 - 1, by omega⟩⟩ : SDCarrier rec.t) * 1 =
            ⟨rec.phiInv x ⟨u0.1 - 1, by omega⟩⟩ * d :=
          (mul_one (⟨rec.phiInv x ⟨u0.1 - 1, by omega⟩⟩ : SDCarrier rec.t)).symm ▸ h
        exact (mul_left_cancel h').symm
    have hdi := hd i
    simp only [coordElem_apply_self, hd0, mul_one] at hdi
    exact congrArg SDCarrier.val (mul_left_cancel hdi.symm)
  have hnd : (sdFoliationList rec i).Nodup := by
    unfold sdFoliationList
    refine aut_nodup_flatMap (List.nodup_finRange m) (fun x _ => ?_) (fun x₁ _ x₂ _ hne v hv1 hv2 => ?_)
    · refine ((List.nodup_finRange rec.t).filter _).map fun c₁ c₂ heq => ?_
      have h1 : rightCoordStep rec x i c₁ = rightCoordStep rec x i c₂ :=
        congrArg (fun f : Fin 2 → Fin m => f 1) heq
      exact hrc_inj x h1
    · simp only [List.mem_map] at hv1 hv2
      obtain ⟨c₁, -, rfl⟩ := hv1
      obtain ⟨c₂, -, heq⟩ := hv2
      exact hne (congrArg (fun f : Fin 2 → Fin m => f 0) heq).symm
  have hlen : (sdFoliationList rec i).length = m * (rec.t - 1) := by
    unfold sdFoliationList
    have hfilt : ((List.finRange rec.t).filter (· != (⟨0, by have := rec.ht; omega⟩ : Fin rec.t))).length = rec.t - 1 := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      have heq : ((List.finRange rec.t).filter (· != (⟨0, by have := rec.ht; omega⟩ : Fin rec.t))).toFinset =
          Finset.univ.erase (⟨0, by have := rec.ht; omega⟩ : Fin rec.t) := by
        ext c; simp [bne_iff_ne]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp [List.length_flatMap, hfilt]
  refine ⟨hnd, hlen, fun v => ?_⟩
  unfold sdFoliationList
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    bne_iff_ne]
  constructor
  · rintro ⟨x, c, hc, rfl⟩
    obtain ⟨hx_eq, hc_eq⟩ := rightCoordStep_spec rec htab hbij x i c
    simp only [sdFoliationSet, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · intro heq
      have h0 : x = rightCoordStep rec x i e0 := by
        apply ι.injective
        obtain ⟨hx0, hc0⟩ := rightCoordStep_spec rec htab hbij x i e0
        rw [hx0, hc0]
        have he01 : ({ val := e0 } : SDCarrier rec.t) = 1 := rfl
        congr 1; funext u; by_cases hu : u = i <;> simp [coordElem, hu, he01]
      have heq' : x = rightCoordStep rec x i c := ι.injective heq
      have hrc := hrc_inj x (heq'.symm.trans h0)
      exact hc hrc
    · change ι (rightCoordStep rec x i c) ∈ sdLine (ι x) i
      rw [hc_eq, hx_eq, sdLine_mk]
      exact ⟨⟨c⟩, rfl⟩
  · rintro ⟨hne, hline⟩
    dsimp only at hne hline
    let x_vec : Fin rec.k → SDCarrier rec.t := fun u =>
      if h : u.1 = 0 then (1 : SDCarrier rec.t) else ⟨rec.phiInv (v 0) ⟨u.1 - 1, by omega⟩⟩
    have hx_eq : ι (v 0) = ⟦x_vec⟧ := rfl
    rw [hx_eq, sdLine_mk] at hline
    obtain ⟨⟨c⟩, hc⟩ := hline
    obtain ⟨_, hrc⟩ := rightCoordStep_spec rec htab hbij (v 0) i c
    have hc_ne : c ≠ e0 := by
      rintro rfl
      apply hne
      have h1 : ι (v 1) = ι (v 0) := by
        have he01 : ({ val := e0 } : SDCarrier rec.t) = 1 := rfl
        rw [hc, hx_eq]; congr 1; funext u; by_cases hu : u = i <;> simp [coordElem, hu, he01]
      exact h1.symm
    refine ⟨v 0, c, hc_ne, funext fun r => ?_⟩
    fin_cases r
    · rfl
    · apply ι.injective
      change ι (rightCoordStep rec (v 0) i c) = ι (v 1)
      exact hrc.trans hc.symm

end SDPermAndInvariantSpecs

end

end GaloisGroups.E2E.Primitive
