import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.SliceRecog

set_option autoImplicit false

/-!
# `F3.alt` `b = 1` Graph Recognition (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.B1Recog`)

Single-slice parallelogram transport (`stepSameSlice`), coordinate-tree expansion
(`expandSliceTree`), and full `b = 1` model recognition (`reconPGe5B1`, uniform for all
primes `p ≥ 2`).
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Parallelogram slice transport & coordinate-tree expansion -/

/-- Candidate fourth parallelogram vertices for `(x, y, u)` outside `{x} ∪ N(x)`. -/
def paraUniqueCand (Γ : GraphData) (x y u : Fin Γ.N) : List (Fin Γ.N) :=
  (commonNbrs Γ y u).filter fun z => z != x && !gAdj Γ x z

/-- Transport a local slice `Sx` around `x` by one root step `y := Sx a b` to the local slice `Sy`
around `y` (uniform for all `p ≥ 2` and all `b ≥ 1`). -/
def stepSameSlice (Γ : GraphData) (p c : ℕ) (x : Fin Γ.N)
    (Sx : Fin c → Fin c → Fin Γ.N) (a b : Fin c) : Option (Fin c → Fin c → Fin Γ.N) :=
  if hc : 5 ≤ c then
    if hab : a ≠ b then
      let y := Sx a b
      let disjOk := (List.finRange c).all fun i => (List.finRange c).all fun j =>
        if i = j ∨ i = a ∨ i = b ∨ j = a ∨ j = b then true
        else (paraUniqueCand Γ x y (Sx i j)).length == 1
      if !disjOk then none
      else
        let disj (i j : Fin c) : Fin Γ.N := (paraUniqueCand Γ x y (Sx i j)).headD y
        if p = 2 then
          let Sy (i j : Fin c) : Fin Γ.N :=
            if i = j then y
            else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then x
            else if i = a then Sx j b
            else if j = a then Sx i b
            else if i = b then Sx a j
            else if j = b then Sx a i
            else disj i j
          some Sy
        else
          let knownBase (i j : Fin c) : Fin Γ.N :=
            if i = j then y
            else if i = b ∧ j = a then x
            else if j = a ∧ i ≠ a ∧ i ≠ b then Sx i b
            else if i = b ∧ j ≠ a ∧ j ≠ b then Sx a j
            else disj i j
          let Ny := nbrList Γ y
          let findRowA (j : Fin c) : Option (Fin Γ.N) :=
            let (k1, k2) := twoOther c hc a b j
            let excl := knownBase b j ::
              ((List.finRange c).filter fun i => i != a && i != b && i != j).map fun i => knownBase i j
            Ny.find? fun z =>
              heavyAdj Γ y c z (knownBase k1 j) && heavyAdj Γ y c z (knownBase k2 j) && !(z ∈ excl)
          let findColB (i : Fin c) : Option (Fin Γ.N) :=
            let (k1, k2) := twoOther c hc a b i
            let excl := knownBase i a ::
              ((List.finRange c).filter fun j => j != a && j != b && j != i).map fun j => knownBase i j
            Ny.find? fun z =>
              heavyAdj Γ y c z (knownBase i k1) && heavyAdj Γ y c z (knownBase i k2) && !(z ∈ excl)
          let rowAOk := (List.finRange c).all fun j =>
            if j = a ∨ j = b then true else (findRowA j).isSome
          let colBOk := (List.finRange c).all fun i =>
            if i = a ∨ i = b then true else (findColB i).isSome
          let k0 := oneOther c (by omega) a b
          let findAB : Option (Fin Γ.N) :=
            match findRowA k0, findColB k0 with
            | some ra, some cb => Ny.find? fun z => heavyAdj Γ y c z ra && heavyAdj Γ y c z cb
            | _, _ => none
          if rowAOk && colBOk && findAB.isSome then
            let Sy (i j : Fin c) : Fin Γ.N :=
              if i = j then y
              else if i = a ∧ j = b then findAB.getD y
              else if i = a then (findRowA j).getD y
              else if j = b then (findColB i).getD y
              else knownBase i j
            some Sy
          else none
    else none
  else none

/-- Coordinate-tree expansion of a base slice `(x, Sx)` over coordinates `0, …, k - 1`, outputting
the exact `p ^ k`-element list indexed by `digitsToNat p k`. -/
def expandSliceTree (Γ : GraphData) (p c : ℕ) (hc : 3 ≤ c) :
    (k : ℕ) → k ≤ altDim p c → Fin Γ.N → (Fin c → Fin c → Fin Γ.N) → Option (List (Fin Γ.N))
  | 0, _, x, _ => some [x]
  | k + 1, hk, x, Sx =>
    let pair := basisPair p c hc ⟨k, by omega⟩
    let rec loop (rem : ℕ) (curX : Fin Γ.N) (curSx : Fin c → Fin c → Fin Γ.N)
        (acc : List (Fin Γ.N)) : Option (List (Fin Γ.N)) :=
      match rem with
      | 0 => some acc
      | rem' + 1 =>
        match expandSliceTree Γ p c hc k (by omega) curX curSx with
        | none => none
        | some chunk =>
          let acc' := acc ++ chunk
          if rem' = 0 then some acc'
          else
            match stepSameSlice Γ p c curX curSx pair.1 pair.2 with
            | none => none
            | some nextSx => loop rem' (curSx pair.1 pair.2) nextSx acc'
    loop p x Sx []

/-- Inverse lookup for an injective map `f : Fin M → Fin N` (`0 < M`). -/
def invTableFin {N M : ℕ} (hM : 0 < M) (f : Fin M → Fin N) (u : Fin N) : Fin M :=
  ((List.finRange M).find? fun idx => decide (f idx = u)).getD ⟨0, hM⟩

/-- Full `b = 1` model recognizer from a recognized base slice `S₀`: expands to all `p ^ altDim p c`
vertices, recovers the nonzero scalar subset `OB ⊆ (Fin 1 → ZMod p) \ {0}`, and verifies
`checkGraphIso Γ Γ_model φ φ_inv = true`. -/
def reconB1FromSlice (Γ : GraphData) (p c : ℕ) (hp : 2 ≤ p) (hc : 10 ≤ c)
    (hN : Γ.N = p ^ (altDim p c * 1)) (base : Fin Γ.N) (S₀ : Fin c → Fin c → Fin Γ.N) :
    Option (List (Fin 1 → ZMod p) ×
      (Fin Γ.N → Fin (p ^ (altDim p c * 1))) ×
      (Fin (p ^ (altDim p c * 1)) → Fin Γ.N)) :=
  match expandSliceTree Γ p c (by omega) (altDim p c) le_rfl base S₀ with
  | none => none
  | some invList =>
    if hlen : invList.length = p ^ (altDim p c * 1) then
      let φ_inv : Fin (p ^ (altDim p c * 1)) → Fin Γ.N := fun idx =>
        invList.get (finCongr hlen.symm idx)
      let φ : Fin Γ.N → Fin (p ^ (altDim p c * 1)) := fun u =>
        invTableFin (Nat.pow_pos (by omega)) φ_inv u
      let e1 := zvecEquivFin p (altDim p c * 1) hp
      let i0 : Fin c := ⟨0, by omega⟩
      let i1 : Fin c := ⟨1, by omega⟩
      let OB : List (Fin 1 → ZMod p) :=
        ((List.finRange p).filter fun k =>
          k.1 != 0 &&
          gAdj Γ (φ_inv (e1 0))
            (φ_inv (e1 (tensorVec p (altDim p c) 1 (rootVecA p c i0 i1) (fun _ => (k.1 : ZMod p)))))).map
          fun k => fun _ => (k.1 : ZMod p)
      let Γm := modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)
      if OB.isEmpty then none
      else if checkGraphIso Γ Γm φ φ_inv then some (OB, φ, φ_inv)
      else none
    else none

/-- Full `b = 1` orbital-graph recognizer (`p ≥ 2`, `10 ≤ c`, `Γ.N = p ^ (altDim p c * 1)`).
Picks a neighbour `u ∈ N_Γ(0)`, extracts its 3-hop heavy slice `heavyCompOf`, runs `reconSliceCore`,
and expands to a verified isomorphism `Γ ≃g Γ_model(OB)`. -/
def reconPGe5B1 (Γ : GraphData) (p c : ℕ) (hp : 2 ≤ p) (hc : 10 ≤ c)
    (hN : Γ.N = p ^ (altDim p c * 1)) :
    Option (List (Fin 1 → ZMod p) ×
      (Fin Γ.N → Fin (p ^ (altDim p c * 1))) ×
      (Fin (p ^ (altDim p c * 1)) → Fin Γ.N)) :=
  let base : Fin Γ.N := ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩
  let N0 := nbrList Γ base
  match N0 with
  | [] => none
  | u :: _ =>
    let S := heavyCompOf Γ base c N0 u
    (reconSliceCore Γ base p c S).bind (reconB1FromSlice Γ p c hp hc hN base)


section B1ComputabilityChecks
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.paraUniqueCand
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.stepSameSlice
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.expandSliceTree
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.invTableFin
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.reconB1FromSlice
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.reconPGe5B1
end B1ComputabilityChecks

/-! ### Section 2: Soundness & completeness proofs -/

noncomputable section B1RecogProofs

/-- Soundness of `reconPGe5B1` (direct corollary of `checkGraphIso_spec`). -/
theorem reconPGe5B1_sound {Γ : GraphData} {p c : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hN : Γ.N = p ^ (altDim p c * 1))
    {OB : List (Fin 1 → ZMod p)} {φ : Fin Γ.N → Fin (p ^ (altDim p c * 1))}
    {φ_inv : Fin (p ^ (altDim p c * 1)) → Fin Γ.N}
    (hres : reconPGe5B1 Γ p c hp hc hN = some (OB, φ, φ_inv)) :
    OB ≠ [] ∧ (∀ w ∈ OB, w ≠ 0) ∧
      (∀ u, φ_inv (φ u) = u) ∧ (∀ x, φ (φ_inv x) = x) ∧
      (∀ u v, gAdj Γ u v =
        gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) (φ u) (φ v)) := by
  unfold reconPGe5B1 at hres
  dsimp only at hres
  let base : Fin Γ.N := ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩
  cases hN0 : nbrList Γ base with
  | nil => rw [hN0] at hres; dsimp only at hres; cases hres
  | cons u us =>
    rw [hN0] at hres; dsimp only at hres
    cases hsc : reconSliceCore Γ base p c (heavyCompOf Γ base c (u :: us) u) with
    | none => rw [hsc] at hres; cases hres
    | some S₀ =>
      rw [hsc, Option.bind_some] at hres
      unfold reconB1FromSlice at hres
      cases hexp : expandSliceTree Γ p c (by omega) (altDim p c) le_rfl base S₀ with
      | none => rw [hexp] at hres; cases hres
      | some invList =>
        rw [hexp] at hres; dsimp only at hres
        split_ifs at hres with hlen hemp hiso
        obtain ⟨rfl, h23⟩ := Prod.mk.inj (Option.some.inj hres)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
        obtain ⟨hb1, hb2, hadj⟩ := checkGraphIso_spec hiso
        refine ⟨fun h => by rw [h] at hemp; simp at hemp, fun w hw h0 => ?_, hb1, hb2, hadj⟩
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, bne_iff_ne] at hw
        obtain ⟨k, ⟨hk0, _⟩, rfl⟩ := hw
        have hkz : ((k.1 : ℕ) : ZMod p) = 0 := congrFun h0 0
        have hdvd := (ZMod.natCast_eq_zero_iff k.1 p).1 hkz
        have := Nat.le_of_dvd (by omega) hdvd
        have := k.isLt; omega

/-- Single-step slice transport specification (`stepSameSlice_spec`): works for ALL `p ≥ 2` and
ALL `b ≥ 1`! -/
lemma stepSameSlice_spec {Γ : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpb : p ^ b + 3 < c)
    {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * b)))
    (hψ : ∀ u v, gAdj Γ u v =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψ u) (ψ v))
    (x₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
    {w' : Fin b → ZMod p} (hw' : w' ∈ OB ∨ -w' ∈ OB)
    (Sx : Fin c → Fin c → Fin Γ.N)
    (hSx : ∀ i j : Fin c, i ≠ j →
      Sx i j = ψ.symm (zvecEquivFin p (altDim p c * b) hp
        (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w')))
    {a b' : Fin c} (hab : a ≠ b') :
    let e := zvecEquivFin p (altDim p c * b) hp
    let y₀ := x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ a) (σ b')) w'
    ∃ Sy : Fin c → Fin c → Fin Γ.N,
      stepSameSlice Γ p c (ψ.symm (e x₀)) Sx a b' = some Sy ∧
      ∀ i j : Fin c, i ≠ j →
        Sy i j = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w')) := by
  classical
  intro e y₀
  let m := altDim p c * b
  let Γm := modelGraphOfGenList p c b hp (genW2Tensor p c b OB)
  let x := ψ.symm (e x₀)
  let y := Sx a b'
  have hy_eq : y = ψ.symm (e y₀) := hSx a b' hab
  -- Obtain a canonical `(w₀ ∈ OB, flip)` witness so `w' = w₀` or `w' = -w₀`!
  have hw'0 : w' ≠ 0 := by rcases hw' with h | h; exact hOB0 _ h; exact neg_ne_zero.1 (hOB0 _ h)
  have hmem_W_r : ∀ i j : Fin c, i ≠ j →
      tensorVec p (altDim p c) b (rootVecA p c i j) w' ∈ genW2Tensor p c b OB := by
    intro i j hij
    simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    rcases hw' with h | h
    · exact ⟨w', h, i, j, by simp [hij]⟩
    · exact ⟨-w', h, j, i, by simp [hij.symm, tensorVec_rootVecA_neg_neg i j w']⟩
  have htr_adj : ∀ (base_v u v : Fin m → ZMod p),
      gAdj Γ (ψ.symm (e (base_v + u))) (ψ.symm (e (base_v + v))) = gAdj Γm (e u) (e v) := fun base_v u v => by
    rw [hψ, ψ.apply_symm_apply, ψ.apply_symm_apply]
    apply Bool.eq_iff_iff.2; rw [modelGraphOfGenList_adj_iff, modelGraphOfGenList_adj_iff]
    simp only [e, m, Equiv.symm_apply_apply, ne_eq, Equiv.apply_eq_iff_eq, add_right_inj, add_sub_add_left_eq_sub]
  -- Disjoint parallelogram uniqueness for every `(i, j)` disjoint from `{a, b'}`!
  have hdisj_cand : ∀ i j : Fin c, i ≠ j → i ≠ a → i ≠ b' → j ≠ a → j ≠ b' →
      paraUniqueCand Γ x y (Sx i j) =
        [ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w'))] := by
    intro i j hij hia hib hja hjb
    have hnd : (paraUniqueCand Γ x y (Sx i j)).Nodup := ((List.nodup_finRange Γ.N).filter _).filter _
    set z₀ := ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w'))
    have hmem_iff : ∀ z : Fin Γ.N, z ∈ paraUniqueCand Γ x y (Sx i j) ↔ z = z₀ := by
      intro z
      obtain ⟨zv, rfl⟩ : ∃ zv, z = ψ.symm (e (x₀ + zv)) := ⟨e.symm (ψ z) - x₀, by simp [e]⟩
      simp only [paraUniqueCand, commonNbrs, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
      rw [hy_eq, hSx i j hij]
      have hx0 : x = ψ.symm (e (x₀ + 0)) := by simp [x]
      have h1 : gAdj Γ (ψ.symm (e y₀)) (ψ.symm (e (x₀ + zv))) =
          gAdj Γm (e (tensorVec p (altDim p c) b (rootVecA p c (σ a) (σ b')) w')) (e zv) := htr_adj x₀ _ zv
      have h2 : gAdj Γ (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w'))) (ψ.symm (e (x₀ + zv))) =
          gAdj Γm (e (tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w')) (e zv) := htr_adj x₀ _ zv
      have h3 : gAdj Γ x (ψ.symm (e (x₀ + zv))) = gAdj Γm (e 0) (e zv) := by
        rw [hx0]; exact htr_adj x₀ 0 zv
      have hne_iff : ψ.symm (e (x₀ + zv)) ≠ x ↔ zv ≠ 0 := by
        rw [hx0, ne_eq, ψ.symm.injective.eq_iff, e.injective.eq_iff, add_right_inj]
      rw [h1, h2, h3, hne_iff]
      have hpa : (gAdj Γm (e (tensorVec p (altDim p c) b (rootVecA p c (σ a) (σ b')) w')) (e zv) = true ∧
          gAdj Γm (e (tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w')) (e zv) = true ∧
          zv ≠ 0 ∧ gAdj Γm (e 0) (e zv) = false) ↔
          zv = tensorVec p (altDim p c) b (rootVecA p c (σ a) (σ b')) w' +
               tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w' := by
        rcases hw' with h | h
        · exact para_unique_model hp hc hb hOB0 (σ.injective.ne hab) (σ.injective.ne hij)
            ⟨σ.injective.ne hia.symm, σ.injective.ne hja.symm, σ.injective.ne hib.symm, σ.injective.ne hjb.symm⟩
            h h zv
        · have hpu := para_unique_model hp hc hb hOB0 (σ.injective.ne hab.symm) (σ.injective.ne hij.symm)
            ⟨σ.injective.ne hjb.symm, σ.injective.ne hib.symm, σ.injective.ne hja.symm, σ.injective.ne hia.symm⟩
            h h zv
          rw [tensorVec_rootVecA_neg_neg (σ a) (σ b') w', tensorVec_rootVecA_neg_neg (σ i) (σ j) w'] at hpu
          exact hpu
      rw [and_assoc, hpa]
      constructor
      · intro hv; simp only [z₀, y₀, hv, add_assoc]
      · intro hv
        dsimp only [z₀, y₀] at hv
        rw [add_assoc] at hv
        exact add_left_cancel (e.injective (ψ.symm.injective hv))
    cases hl : paraUniqueCand Γ x y (Sx i j) with
    | nil => exact absurd ((hmem_iff z₀).2 rfl) (by rw [hl]; simp)
    | cons u rest =>
      have hu : u = z₀ := (hmem_iff u).1 (by rw [hl]; exact List.mem_cons_self)
      subst hu
      cases rest with
      | nil => rfl
      | cons u₂ rest₂ =>
        have hu₂ : u₂ = z₀ := (hmem_iff u₂).1 (by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hl, hu₂] at hnd; simp at hnd
  have hdisjOk : ((List.finRange c).all fun i => (List.finRange c).all fun j =>
      if i = j ∨ i = a ∨ i = b' ∨ j = a ∨ j = b' then true
      else (paraUniqueCand Γ x y (Sx i j)).length == 1) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_imp_iff]
    intro i j; split_ifs with h
    · rfl
    · push_neg at h; obtain ⟨h1, h2, h3, h4, h5⟩ := h
      rw [hdisj_cand i j h1 h2 h3 h4 h5]; rfl
  -- Chain-rule identities for the zero-search entries!
  have hba_eq : x = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ b') (σ a)) w')) := by
    dsimp only [x, y₀]; congr 2
    rw [add_assoc, ← tensorVec_add_left, rootVecA_add_chain,
      show rootVecA p c (σ a) (σ a) = 0 by funext k; simp [rootVecA, projAltVec]]
    have : tensorVec p (altDim p c) b 0 w' = 0 := by funext k; simp [tensorVec, matToVec]
    rw [this, add_zero]
  have hia_eq : ∀ i : Fin c, i ≠ a → i ≠ b' →
      Sx i b' = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ a)) w')) := by
    intro i hia hib; rw [hSx i b' hib]; dsimp only [y₀]; congr 2
    rw [add_assoc, add_comm (tensorVec _ _ _ (rootVecA p c (σ a) (σ b')) w'),
      ← tensorVec_add_left, rootVecA_add_chain]
  have hbj_eq : ∀ j : Fin c, j ≠ a → j ≠ b' →
      Sx a j = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ b') (σ j)) w')) := by
    intro j hja hjb; rw [hSx a j hja.symm]; dsimp only [y₀]; congr 2
    rw [add_assoc, ← tensorVec_add_left, rootVecA_add_chain]
  unfold stepSameSlice
  rw [dif_pos (by omega), dif_pos hab]; dsimp only
  have hcond : (!(List.finRange c).all fun i => (List.finRange c).all fun j =>
      if i = j ∨ i = a ∨ i = b' ∨ j = a ∨ j = b' then true
      else (paraUniqueCand Γ (ψ.symm (e x₀)) (Sx a b') (Sx i j)).length == 1) = false := by
    simpa [x, y] using congrArg (! ·) hdisjOk
  rw [if_neg (by rw [hcond]; decide)]
  by_cases hp2 : p = 2
  · rw [if_pos hp2]
    have hneg2 : ∀ i j : Fin c,
        tensorVec p (altDim p c) b (rootVecA p c j i) w' =
        tensorVec p (altDim p c) b (rootVecA p c i j) w' := fun i j => by
      rw [tensorVec_rootVecA_neg i j w']; funext k; subst hp2; exact CharTwo.neg_eq _
    refine ⟨_, rfl, fun i j hij => ?_⟩
    rw [if_neg hij]
    by_cases hab_or : (i = a ∧ j = b') ∨ (i = b' ∧ j = a)
    · rw [if_pos hab_or]; rcases hab_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show ψ.symm (e x₀) = x from rfl, hba_eq, hneg2]
      · exact hba_eq
    · rw [if_neg hab_or]
      by_cases hia : i = a
      · subst hia; rw [if_pos rfl]
        have hjb : j ≠ b' := fun h => hab_or (Or.inl ⟨rfl, h⟩)
        rw [hia_eq j hij.symm hjb, hneg2]
      · rw [if_neg hia]
        by_cases hja : j = a
        · subst hja; rw [if_pos rfl]
          have hib : i ≠ b' := fun h => hab_or (Or.inr ⟨h, rfl⟩)
          exact hia_eq i hij hib
        · rw [if_neg hja]
          by_cases hib : i = b'
          · subst hib; rw [if_pos rfl]; exact hbj_eq j hja hij.symm
          · rw [if_neg hib]
            by_cases hjb : j = b'
            · subst hjb; rw [if_pos rfl]; rw [hbj_eq i hia hij, hneg2]
            · rw [if_neg hjb]; rw [hdisj_cand i j hij hia hib hja hjb]; rfl
  · rw [if_neg hp2]
    have hp3 : 3 ≤ p := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro h; have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)); omega
    have hne_neg : ∀ u : Fin b → ZMod p, u ≠ 0 → u ≠ -u := fun u hu h => by
      have h2u : (2 : ZMod p) • u = 0 := by
        funext k; have := congrFun h k; simp only [Pi.neg_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination this
      exact hu (funext fun k => by
        have := congrFun h2u k; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this).resolve_left h2ne0)
    -- Heavy adjacency at `y`!
    have htr_hv_y : ∀ u v : Fin m → ZMod p,
        heavyAdj Γ y c (ψ.symm (e (y₀ + u))) (ψ.symm (e (y₀ + v))) =
          heavyAdj Γm (e 0) c (e u) (e v) := fun u v => by
      let ψt : Fin Γ.N ≃ Fin Γm.N :=
        ψ.trans ((zvecEquivFin p m hp).symm.trans ((Equiv.addLeft (-y₀)).trans (zvecEquivFin p m hp)))
      have hψt_eq : ∀ z : Fin m → ZMod p, ψt (ψ.symm (e (y₀ + z))) = e z := fun z => by
        dsimp only [ψt, Equiv.trans_apply]
        rw [ψ.apply_symm_apply]
        change e (-y₀ + (zvecEquivFin p m hp).symm (e (y₀ + z))) = e z
        rw [show (zvecEquivFin p m hp).symm (e (y₀ + z)) = y₀ + z from e.symm_apply_apply _, neg_add_cancel_left]
      have hψt_adj : ∀ u₁ v₁ : Fin Γ.N, gAdj Γ u₁ v₁ = gAdj Γm (ψt u₁) (ψt v₁) := fun u₁ v₁ => by
        obtain ⟨yu, rfl⟩ : ∃ yu, u₁ = ψ.symm (e (y₀ + yu)) := ⟨e.symm (ψ u₁) - y₀, by simp [e]⟩
        obtain ⟨yv, rfl⟩ : ∃ yv, v₁ = ψ.symm (e (y₀ + yv)) := ⟨e.symm (ψ v₁) - y₀, by simp [e]⟩
        rw [hψt_eq, hψt_eq, htr_adj y₀]
      rw [heavyAdj_iso ψt hψt_adj, show ψt y = e 0 by rw [hy_eq]; simpa using hψt_eq 0, hψt_eq, hψt_eq]
    have hhv_y : ∀ {i₁ j₁ i₂ j₂ : Fin c} (_ : i₁ ≠ j₁) (_ : i₂ ≠ j₂) {w₂ : Fin b → ZMod p} (_ : w₂ ∈ OB),
        heavyAdj Γ y c (ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c i₁ j₁) w')))
          (ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w₂))) = true ↔
          ∃ t : Fin c, t ≠ i₁ ∧ t ≠ j₁ ∧
            (tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w₂ = tensorVec p (altDim p c) b (rootVecA p c i₁ t) w' ∨
             tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w₂ = tensorVec p (altDim p c) b (rootVecA p c t j₁) w') := by
      intro i₁ j₁ i₂ j₂ h1 h2 w₂ hw₂; rw [htr_hv_y]
      rcases hw' with hw | hw
      · exact heavyAdj_model_iff hp hc hb hpb hOB0 h1 h2 hw hw₂
      · have h := heavyAdj_model_iff hp hc hb hpb hOB0 h1.symm h2 hw hw₂
        dsimp only at h
        rw [tensorVec_rootVecA_neg_neg i₁ j₁ w'] at h
        rw [h]; constructor
        · rintro ⟨t, h1', h2', hL | hR⟩
          · exact ⟨t, h2', h1', Or.inr (by rw [hL, tensorVec_rootVecA_neg_neg])⟩
          · exact ⟨t, h2', h1', Or.inl (by rw [hR, tensorVec_rootVecA_neg_neg])⟩
        · rintro ⟨t, h1', h2', hL | hR⟩
          · exact ⟨t, h2', h1', Or.inr (by rw [hL, ← tensorVec_rootVecA_neg_neg i₁ t w'])⟩
          · exact ⟨t, h2', h1', Or.inl (by rw [hR, ← tensorVec_rootVecA_neg_neg t j₁ w'])⟩
    have hhv_y_same : ∀ {i₁ j₁ i₂ j₂ : Fin c} (_ : i₁ ≠ j₁) (_ : i₂ ≠ j₂),
        heavyAdj Γ y c (ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c i₁ j₁) w')))
          (ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w'))) = true ↔
          (i₁ = i₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ i₁ ≠ i₂) := by
      intro i₁ j₁ i₂ j₂ h1 h2
      have h : heavyAdj Γ y c (ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c i₁ j₁) w')))
          (ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w'))) = true ↔
          ∃ t : Fin c, t ≠ i₁ ∧ t ≠ j₁ ∧
            (tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w' = tensorVec p (altDim p c) b (rootVecA p c i₁ t) w' ∨
             tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w' = tensorVec p (altDim p c) b (rootVecA p c t j₁) w') := by
        rcases hw' with hw | hw
        · exact hhv_y h1 h2 hw
        · have h' := hhv_y h1 h2.symm hw
          rwa [tensorVec_rootVecA_neg_neg i₂ j₂ w'] at h'
      rw [h]; constructor
      · rintro ⟨t, hti, htj, hL | hR⟩
        · rcases (tensorVec_rootVecA_eq_iff (by omega) hb h2 hti.symm hw'0 hw'0).1 hL with
            ⟨rfl, rfl, _⟩ | ⟨_, _, hn⟩
          · exact Or.inl ⟨rfl, htj.symm⟩
          · exact absurd hn (hne_neg w' hw'0)
        · rcases (tensorVec_rootVecA_eq_iff (by omega) hb h2 htj hw'0 hw'0).1 hR with
            ⟨rfl, rfl, _⟩ | ⟨_, _, hn⟩
          · exact Or.inr ⟨rfl, hti.symm⟩
          · exact absurd hn (hne_neg w' hw'0)
      · rintro (⟨rfl, hjl⟩ | ⟨rfl, hik⟩)
        · exact ⟨j₂, h2.symm, hjl.symm, Or.inl rfl⟩
        · exact ⟨i₂, hik.symm, h2, Or.inr rfl⟩
    let mkY (i j : Fin c) : Fin Γ.N :=
      ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w'))
    have hmkY_inj : ∀ i₁ j₁ i₂ j₂ : Fin c, i₁ ≠ j₁ → i₂ ≠ j₂ → mkY i₁ j₁ = mkY i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ h1 h2 heq
      have h := add_left_cancel (e.injective (ψ.symm.injective heq))
      rcases (tensorVec_rootVecA_eq_iff (by omega) hb (σ.injective.ne h1) (σ.injective.ne h2) hw'0 hw'0).1 h with
        ⟨hA, hB, _⟩ | ⟨_, _, hn⟩
      · exact ⟨σ.injective hA, σ.injective hB⟩
      · exact absurd hn (hne_neg w' hw'0)
    have hNy_mem : ∀ z : Fin Γ.N, z ∈ nbrList Γ y ↔
        ∃ w₂ ∈ OB, ∃ u₁ u₂ : Fin c, u₁ ≠ u₂ ∧
          z = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c u₁ u₂) w₂)) := by
      intro z
      obtain ⟨zv, rfl⟩ : ∃ zv, z = ψ.symm (e (y₀ + zv)) := ⟨e.symm (ψ z) - y₀, by simp [e]⟩
      simp only [nbrList, List.mem_filter, List.mem_finRange, true_and]
      have hy0 : y = ψ.symm (e (y₀ + 0)) := by rw [hy_eq]; simp
      rw [hy0, htr_adj y₀, modelGraphOfGenList_adj_iff]
      simp only [e, m, Equiv.symm_apply_apply, sub_zero, zero_sub, ne_eq, Equiv.apply_eq_iff_eq]
      have hmem_W : ∀ u : Fin m → ZMod p, u ∈ genW2Tensor p c b OB ↔
          ∃ w ∈ OB, ∃ u₁ u₂ : Fin c, u₁ ≠ u₂ ∧ u = tensorVec p (altDim p c) b (rootVecA p c u₁ u₂) w := by
        intro u; simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨fun ⟨w, hw, u₁, u₂, h⟩ => by split_ifs at h with h12; exact ⟨w, hw, u₁, u₂, h12, (Option.some.inj h).symm⟩,
               fun ⟨w, hw, u₁, u₂, h12, h⟩ => ⟨w, hw, u₁, u₂, by simp [h12, h]⟩⟩
      constructor
      · rintro ⟨_, h1 | h2⟩
        · obtain ⟨w, hw, u₁, u₂, h12, rfl⟩ := (hmem_W zv).1 h1; exact ⟨w, hw, u₁, u₂, h12, rfl⟩
        · obtain ⟨w, hw, u₁, u₂, h12, heq⟩ := (hmem_W (-zv)).1 h2
          exact ⟨w, hw, u₂, u₁, h12.symm, by rw [tensorVec_rootVecA_neg u₁ u₂ w, ← heq, neg_neg]⟩
      · rintro ⟨w, hw, u₁, u₂, h12, heq⟩
        have hzv : zv = tensorVec p (altDim p c) b (rootVecA p c u₁ u₂) w :=
          add_left_cancel heq
        subst hzv
        exact ⟨(tensorVec_rootVecA_ne_zero (by omega) hb h12 (hOB0 w hw)).symm,
          Or.inl ((hmem_W _).2 ⟨w, hw, u₁, u₂, h12, rfl⟩)⟩
    have hmkY_mem_Ny : ∀ i j : Fin c, i ≠ j → mkY i j ∈ nbrList Γ y := fun i j hij => by
      rcases hw' with hw | hw
      · exact (hNy_mem _).2 ⟨w', hw, σ i, σ j, σ.injective.ne hij, rfl⟩
      · exact (hNy_mem _).2 ⟨-w', hw, σ j, σ i, (σ.injective.ne hij).symm, by
          dsimp only [mkY]; rw [tensorVec_rootVecA_neg_neg (σ i) (σ j) w']⟩
    -- Uniqueness lemma for `List.find?` on `nbrList Γ y`!
    have hfind_some : ∀ (P : Fin Γ.N → Bool) (z₀ : Fin Γ.N),
        z₀ ∈ nbrList Γ y → P z₀ = true → (∀ z ∈ nbrList Γ y, P z = true → z = z₀) →
        (nbrList Γ y).find? P = some z₀ := by
      intro P z₀ hz hP huniq
      cases hf : (nbrList Γ y).find? P with
      | none => exact absurd hP (by simpa using List.find?_eq_none.1 hf z₀ hz)
      | some z =>
        rw [huniq z (List.mem_of_find?_eq_some hf) (List.find?_some hf)]
    let knownBase (i j : Fin c) : Fin Γ.N :=
      if i = j then y
      else if i = b' ∧ j = a then x
      else if j = a ∧ i ≠ a ∧ i ≠ b' then Sx i b'
      else if i = b' ∧ j ≠ a ∧ j ≠ b' then Sx a j
      else (paraUniqueCand Γ x y (Sx i j)).headD y
    have hkb : ∀ i j : Fin c, i ≠ j → i ≠ a → j ≠ b' → knownBase i j = mkY i j := by
      intro i j hij hia hjb; dsimp only [knownBase]; rw [if_neg hij]
      by_cases hba : i = b' ∧ j = a
      · rw [if_pos hba, hba.1, hba.2]; exact hba_eq
      · rw [if_neg hba]
        by_cases hja : j = a
        · have hib : i ≠ b' := fun h => hba ⟨h, hja⟩
          rw [if_pos ⟨hja, hia, hib⟩, hja]; exact hia_eq i hia hib
        · rw [if_neg (fun h => hja h.1)]
          by_cases hib : i = b'
          · rw [if_pos ⟨hib, hja, hjb⟩, hib]; exact hbj_eq j hja hjb
          · rw [if_neg (fun h => hib h.1)]; rw [hdisj_cand i j hij hia hib hja hjb]; rfl
    let Ny := nbrList Γ y
    let findRowA (j : Fin c) : Option (Fin Γ.N) :=
      let (k1, k2) := twoOther c (by omega) a b' j
      let excl := knownBase b' j ::
        ((List.finRange c).filter fun i => i != a && i != b' && i != j).map fun i => knownBase i j
      Ny.find? fun z =>
        heavyAdj Γ y c z (knownBase k1 j) && heavyAdj Γ y c z (knownBase k2 j) && !(z ∈ excl)
    let findColB (i : Fin c) : Option (Fin Γ.N) :=
      let (k1, k2) := twoOther c (by omega) a b' i
      let excl := knownBase i a ::
        ((List.finRange c).filter fun j => j != a && j != b' && j != i).map fun j => knownBase i j
      Ny.find? fun z =>
        heavyAdj Γ y c z (knownBase i k1) && heavyAdj Γ y c z (knownBase i k2) && !(z ∈ excl)
    have hfindRowA : ∀ j : Fin c, j ≠ a → j ≠ b' → findRowA j = some (mkY a j) := by
      intro j hja hjb; dsimp only [findRowA]
      have h2 := twoOther_spec (by omega : 5 ≤ c) a b' j
      set k1 := (twoOther c (by omega) a b' j).1; set k2 := (twoOther c (by omega) a b' j).2
      obtain ⟨hk12, hk1a, hk1b, hk1j, hk2a, hk2b, hk2j⟩ := h2
      have hkb1 : knownBase k1 j = mkY k1 j := hkb k1 j hk1j hk1a hjb
      have hkb2 : knownBase k2 j = mkY k2 j := hkb k2 j hk2j hk2a hjb
      have hkbb : knownBase b' j = mkY b' j := hkb b' j hjb.symm hab.symm hjb
      refine hfind_some _ (mkY a j) (hmkY_mem_Ny a j hja.symm) ?_ ?_
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hkb1, hkb2, hkbb,
          List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]
        refine ⟨⟨(hhv_y_same (σ.injective.ne hja.symm) (σ.injective.ne hk1j)).2 (Or.inr ⟨rfl, σ.injective.ne hk1a.symm⟩),
                 (hhv_y_same (σ.injective.ne hja.symm) (σ.injective.ne hk2j)).2 (Or.inr ⟨rfl, σ.injective.ne hk2a.symm⟩)⟩, ?_⟩
        rintro (h1 | ⟨i, ⟨⟨hia, hib⟩, hij⟩, h1⟩)
        · exact hab (hmkY_inj a j b' j hja.symm hjb.symm h1).1
        · rw [hkb i j hij hia hjb] at h1
          exact hia (hmkY_inj i j a j hij hja.symm h1).1
      · intro z hz hp
        obtain ⟨w₂, hw₂, u₁, u₂, hu12, rfl⟩ := (hNy_mem z).1 hz
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hkb1, hkb2, hkbb,
          List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne] at hp
        rw [heavyAdj_symm Γ y c _ (mkY k1 j), heavyAdj_symm Γ y c _ (mkY k2 j)] at hp
        have h1 := (hhv_y (σ.injective.ne hk1j) hu12 hw₂).1 hp.1.1
        have h2' := (hhv_y (σ.injective.ne hk2j) hu12 hw₂).1 hp.1.2
        -- Both `h1` and `h2'` show `r_{u₁ u₂} ⊗ w₂` equals a vector in `w'`-slice; since `k1 ≠ k2`, it must be in column `σ j`!
        obtain ⟨t₁, ht1a, ht1b, h1L | h1R⟩ := h1
        · exfalso
          obtain ⟨t₂, ht2a, ht2b, h2L | h2R⟩ := h2'
          · rcases (tensorVec_rootVecA_eq_iff (by omega) hb ht1a.symm ht2a.symm hw'0 hw'0).1 (h1L.symm.trans h2L) with
              ⟨heq, _, _⟩ | ⟨_, _, hn⟩
            · exact hk12 (σ.injective heq)
            · exact absurd hn (hne_neg w' hw'0)
          · rcases (tensorVec_rootVecA_eq_iff (by omega) hb ht1a.symm ht2b hw'0 hw'0).1 (h1L.symm.trans h2R) with
              ⟨rfl, rfl, _⟩ | ⟨_, _, hn⟩
            · exact absurd rfl ht1b
            · exact absurd hn (hne_neg w' hw'0)
        · obtain ⟨i, rfl⟩ : ∃ i : Fin c, t₁ = σ i := ⟨σ.symm t₁, (σ.apply_symm_apply t₁).symm⟩
          have hij : i ≠ j := fun h => ht1b (by rw [h])
          have hz_eq : ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c u₁ u₂) w₂)) = mkY i j := by
            dsimp only [mkY]; rw [h1R]
          by_contra hne_a
          have hia : i ≠ a := fun h => hne_a (hz_eq.trans (by rw [h]))
          have hib : i ≠ b' := fun h => hp.2 (Or.inl (hz_eq.trans (by rw [h])))
          exact hp.2 (Or.inr ⟨i, ⟨⟨hia, hib⟩, hij⟩, (hkb i j hij hia hjb).trans hz_eq.symm⟩)
    have hfindColB : ∀ i : Fin c, i ≠ a → i ≠ b' → findColB i = some (mkY i b') := by
      intro i hia hib; dsimp only [findColB]
      have h2 := twoOther_spec (by omega : 5 ≤ c) a b' i
      set k1 := (twoOther c (by omega) a b' i).1; set k2 := (twoOther c (by omega) a b' i).2
      obtain ⟨hk12, hk1a, hk1b, hk1i, hk2a, hk2b, hk2i⟩ := h2
      have hkb1 : knownBase i k1 = mkY i k1 := hkb i k1 hk1i.symm hia hk1b
      have hkb2 : knownBase i k2 = mkY i k2 := hkb i k2 hk2i.symm hia hk2b
      have hkba : knownBase i a = mkY i a := hkb i a hia hia hab
      refine hfind_some _ (mkY i b') (hmkY_mem_Ny i b' hib) ?_ ?_
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hkb1, hkb2, hkba,
          List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]
        refine ⟨⟨(hhv_y_same (σ.injective.ne hib) (σ.injective.ne hk1i.symm)).2 (Or.inl ⟨rfl, σ.injective.ne hk1b.symm⟩),
                 (hhv_y_same (σ.injective.ne hib) (σ.injective.ne hk2i.symm)).2 (Or.inl ⟨rfl, σ.injective.ne hk2b.symm⟩)⟩, ?_⟩
        rintro (h1 | ⟨j, ⟨⟨hja, hjb⟩, hji⟩, h1⟩)
        · exact hab.symm (hmkY_inj i b' i a hib hia h1).2
        · rw [hkb i j hji.symm hia hjb] at h1
          exact hjb (hmkY_inj i j i b' hji.symm hib h1).2
      · intro z hz hp
        obtain ⟨w₂, hw₂, u₁, u₂, hu12, rfl⟩ := (hNy_mem z).1 hz
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hkb1, hkb2, hkba,
          List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne] at hp
        rw [heavyAdj_symm Γ y c _ (mkY i k1), heavyAdj_symm Γ y c _ (mkY i k2)] at hp
        have h1 := (hhv_y (σ.injective.ne hk1i.symm) hu12 hw₂).1 hp.1.1
        have h2' := (hhv_y (σ.injective.ne hk2i.symm) hu12 hw₂).1 hp.1.2
        obtain ⟨t₁, ht1a, ht1b, h1L | h1R⟩ := h1
        · obtain ⟨j, rfl⟩ : ∃ j : Fin c, t₁ = σ j := ⟨σ.symm t₁, (σ.apply_symm_apply t₁).symm⟩
          have hij : i ≠ j := fun h => ht1a (by rw [h])
          have hz_eq : ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c u₁ u₂) w₂)) = mkY i j := by
            dsimp only [mkY]; rw [h1L]
          by_contra hne_b
          have hjb : j ≠ b' := fun h => hne_b (hz_eq.trans (by rw [h]))
          have hja : j ≠ a := fun h => hp.2 (Or.inl (hz_eq.trans (by rw [h])))
          exact hp.2 (Or.inr ⟨j, ⟨⟨hja, hjb⟩, hij.symm⟩, (hkb i j hij hia hjb).trans hz_eq.symm⟩)
        · exfalso
          obtain ⟨t₂, ht2a, ht2b, h2L | h2R⟩ := h2'
          · rcases (tensorVec_rootVecA_eq_iff (by omega) hb ht1b ht2a.symm hw'0 hw'0).1 (h1R.symm.trans h2L) with
              ⟨rfl, rfl, _⟩ | ⟨_, _, hn⟩
            · exact absurd rfl ht1a
            · exact absurd hn (hne_neg w' hw'0)
          · rcases (tensorVec_rootVecA_eq_iff (by omega) hb ht1b ht2b hw'0 hw'0).1 (h1R.symm.trans h2R) with
              ⟨_, heq, _⟩ | ⟨_, _, hn⟩
            · exact hk12 (σ.injective heq)
            · exact absurd hn (hne_neg w' hw'0)
    let k0 := oneOther c (by omega) a b'
    have hk0 := oneOther_spec (by omega : 3 ≤ c) a b'
    have hfindAB : (match findRowA k0, findColB k0 with
        | some ra, some cb => Ny.find? fun z => heavyAdj Γ y c z ra && heavyAdj Γ y c z cb
        | _, _ => none) = some (mkY a b') := by
      rw [hfindRowA k0 hk0.1 hk0.2, hfindColB k0 hk0.1 hk0.2]; dsimp only
      refine hfind_some _ (mkY a b') (hmkY_mem_Ny a b' hab) ?_ ?_
      · simp only [Bool.and_eq_true]
        exact ⟨(hhv_y_same (σ.injective.ne hab) (σ.injective.ne hk0.1.symm)).2 (Or.inl ⟨rfl, σ.injective.ne hk0.2.symm⟩),
               (hhv_y_same (σ.injective.ne hab) (σ.injective.ne hk0.2)).2 (Or.inr ⟨rfl, σ.injective.ne hk0.1.symm⟩)⟩
      · intro z hz hp
        obtain ⟨w₂, hw₂, u₁, u₂, hu12, rfl⟩ := (hNy_mem z).1 hz
        simp only [Bool.and_eq_true] at hp
        rw [heavyAdj_symm Γ y c _ (mkY a k0), heavyAdj_symm Γ y c _ (mkY k0 b')] at hp
        obtain ⟨t₁, ht1a, ht1b, h1L | h1R⟩ := (hhv_y (σ.injective.ne hk0.1.symm) hu12 hw₂).1 hp.1
        · obtain ⟨t₂, ht2a, ht2b, h2L | h2R⟩ := (hhv_y (σ.injective.ne hk0.2) hu12 hw₂).1 hp.2
          · rcases (tensorVec_rootVecA_eq_iff (by omega) hb ht1a.symm ht2a.symm hw'0 hw'0).1 (h1L.symm.trans h2L) with
              ⟨heq, _, _⟩ | ⟨_, _, hn⟩
            · exact absurd (σ.injective heq) hk0.1.symm
            · exact absurd hn (hne_neg w' hw'0)
          · rcases (tensorVec_rootVecA_eq_iff (by omega) hb ht1a.symm ht2b hw'0 hw'0).1 (h1L.symm.trans h2R) with
              ⟨_, rfl, _⟩ | ⟨_, _, hn⟩
            · dsimp only [mkY]; rw [h1L]
            · exact absurd hn (hne_neg w' hw'0)
        · exfalso
          obtain ⟨t₂, ht2a, ht2b, h2L | h2R⟩ := (hhv_y (σ.injective.ne hk0.2) hu12 hw₂).1 hp.2
          · rcases (tensorVec_rootVecA_eq_iff (by omega) hb ht1b ht2a.symm hw'0 hw'0).1 (h1R.symm.trans h2L) with
              ⟨rfl, _, _⟩ | ⟨_, _, hn⟩
            · exact ht1b rfl
            · exact absurd hn (hne_neg w' hw'0)
          · rcases (tensorVec_rootVecA_eq_iff (by omega) hb ht1b ht2b hw'0 hw'0).1 (h1R.symm.trans h2R) with
              ⟨_, heq, _⟩ | ⟨_, _, hn⟩
            · exact hk0.2 (σ.injective heq)
            · exact absurd hn (hne_neg w' hw'0)
    have hrowAOk : ((List.finRange c).all fun j => if j = a ∨ j = b' then true else (findRowA j).isSome) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_imp_iff]
      intro j; split_ifs with h; · rfl
      · push_neg at h; rw [hfindRowA j h.1 h.2]; rfl
    have hcolBOk : ((List.finRange c).all fun i => if i = a ∨ i = b' then true else (findColB i).isSome) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_imp_iff]
      intro i; split_ifs with h; · rfl
      · push_neg at h; rw [hfindColB i h.1 h.2]; rfl
    let abCell : Option (Fin Γ.N) :=
      match findRowA k0, findColB k0 with
      | some ra, some cb => Ny.find? fun z => heavyAdj Γ y c z ra && heavyAdj Γ y c z cb
      | _, _ => none
    let SyVal : Fin c → Fin c → Fin Γ.N := fun i j =>
      if i = j then y
      else if i = a ∧ j = b' then abCell.getD y
      else if i = a then (findRowA j).getD y
      else if j = b' then (findColB i).getD y
      else knownBase i j
    have hcond_eq : (if ((List.finRange c).all fun j => if j = a ∨ j = b' then true else (findRowA j).isSome) &&
        ((List.finRange c).all fun i => if i = a ∨ i = b' then true else (findColB i).isSome) &&
        abCell.isSome then some SyVal else none) = some SyVal := by
      rw [hrowAOk, hcolBOk, show abCell = some (mkY a b') from hfindAB]; rfl
    refine ⟨SyVal, hcond_eq, fun i j hij => ?_⟩
    dsimp only [SyVal]; rw [if_neg hij]
    by_cases hab_eq : i = a ∧ j = b'
    · rw [if_pos hab_eq, hab_eq.1, hab_eq.2, show abCell = some (mkY a b') from hfindAB]; rfl
    · rw [if_neg hab_eq]
      by_cases hia : i = a
      · subst hia; rw [if_pos rfl]
        have hjb : j ≠ b' := fun h => hab_eq ⟨rfl, h⟩
        rw [hfindRowA j hij.symm hjb]; rfl
      · rw [if_neg hia]
        by_cases hjb : j = b'
        · subst hjb; rw [if_pos rfl]; rw [hfindColB i hia hij]; rfl
        · rw [if_neg hjb]; exact hkb i j hij hia hjb

/-- Specification of `expandSliceTree` on any slice of `Γ_model` (`p ≥ 2`, `10 ≤ c`, `p^b + 3 < c`). -/
lemma expandSliceTree_spec {Γ : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpb : p ^ b + 3 < c)
    {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * b)))
    (hψ : ∀ u v, gAdj Γ u v =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψ u) (ψ v))
    (σ : Perm (Fin c)) {w' : Fin b → ZMod p} (hw' : w' ∈ OB ∨ -w' ∈ OB) :
    ∀ (k : ℕ) (hk : k ≤ altDim p c) (x₀ : Fin (altDim p c * b) → ZMod p)
      (Sx : Fin c → Fin c → Fin Γ.N),
      (∀ i j : Fin c, i ≠ j →
        Sx i j = ψ.symm (zvecEquivFin p (altDim p c * b) hp
          (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w'))) →
      ∃ L : List (Fin Γ.N),
        expandSliceTree Γ p c (by omega) k hk (ψ.symm (zvecEquivFin p (altDim p c * b) hp x₀)) Sx = some L ∧
        ∃ hlen : L.length = p ^ k,
        ∀ v : Fin k → ZMod p,
          L.get (finCongr hlen.symm (zvecEquivFin p k hp v)) =
            ψ.symm (zvecEquivFin p (altDim p c * b) hp
              (x₀ + tensorVec p (altDim p c) b
                (permActA p c σ (fun t => if ht : t.1 < k then v ⟨t.1, ht⟩ else 0)) w')) := by
  classical
  let e := zvecEquivFin p (altDim p c * b) hp
  intro k
  induction k with
  | zero =>
    intro hk x₀ Sx _
    refine ⟨[ψ.symm (e x₀)], by simp [expandSliceTree, e], rfl, fun v => ?_⟩
    have h0 : (fun t : Fin (altDim p c) => if ht : t.1 < 0 then v ⟨t.1, ht⟩ else 0) = 0 := by
      funext t; simp
    have hp0 : permActA p c σ 0 = 0 := by
      apply (altVecEquivDeletedPerm p c (by omega)).injective
      rw [permActA_eq_equiv, map_zero, map_zero]
    have htz : tensorVec p (altDim p c) b 0 w' = 0 := by funext t; simp [tensorVec, matToVec]
    rw [h0, hp0, htz, add_zero]; rfl
  | succ k ih =>
    intro hk x₀ Sx hSx
    let pair := basisPair p c (by omega) ⟨k, by omega⟩
    have hpair_ne : pair.1 ≠ pair.2 := basisPair_ne (by omega) ⟨k, by omega⟩
    have hpair_root : rootVecA p c (σ pair.1) (σ pair.2) =
        permActA p c σ (Pi.single ⟨k, by omega⟩ (1 : ZMod p)) := by
      rw [← rootVecA_basisPair (by omega) ⟨k, by omega⟩, permActA_rootVecA (by omega)]
    -- Prove loop invariant by induction on `rem` (`rem ≤ p`)!
    have hloop : ∀ (rem : ℕ) (hrem : rem ≤ p) (base_d : ℕ) (curX₀ : Fin (altDim p c * b) → ZMod p)
        (curSx : Fin c → Fin c → Fin Γ.N) (acc : List (Fin Γ.N)),
        curX₀ = x₀ + tensorVec p (altDim p c) b
          (permActA p c σ ((base_d : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p))) w' →
        (∀ i j : Fin c, i ≠ j → curSx i j = ψ.symm (e (curX₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w'))) →
        (∃ hacc : acc.length = base_d * p ^ k,
          ∀ (d : ℕ) (hd : d < base_d) (u : Fin k → ZMod p),
            acc.get ⟨(zvecEquivFin p k hp u).1 + d * p ^ k, by
              have hu := (zvecEquivFin p k hp u).isLt
              have : (d + 1) * p ^ k ≤ base_d * p ^ k := Nat.mul_le_mul_right _ hd
              rw [hacc]; nlinarith⟩ =
              ψ.symm (e (x₀ + tensorVec p (altDim p c) b
                (permActA p c σ ((d : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p) +
                  fun t => if ht : t.1 < k then u ⟨t.1, ht⟩ else 0)) w'))) →
        ∃ L : List (Fin Γ.N),
          expandSliceTree.loop Γ p c (by omega) k hk pair rem (ψ.symm (e curX₀)) curSx acc = some L ∧
          ∃ hlen : L.length = (base_d + rem) * p ^ k,
          ∀ (d : ℕ) (hd : d < base_d + rem) (u : Fin k → ZMod p),
            L.get ⟨(zvecEquivFin p k hp u).1 + d * p ^ k, by
              have hu := (zvecEquivFin p k hp u).isLt
              have : (d + 1) * p ^ k ≤ (base_d + rem) * p ^ k := Nat.mul_le_mul_right _ hd
              rw [hlen]; nlinarith⟩ =
              ψ.symm (e (x₀ + tensorVec p (altDim p c) b
                (permActA p c σ ((d : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p) +
                  fun t => if ht : t.1 < k then u ⟨t.1, ht⟩ else 0)) w')) := by
      intro rem
      induction rem with
      | zero =>
        intro _ base_d curX₀ curSx acc _ _ ⟨hacc, hacc_get⟩
        exact ⟨acc, by simp [expandSliceTree.loop], by simpa using hacc, fun d hd u => hacc_get d (by omega) u⟩
      | succ rem' ih_r =>
        intro hrem base_d curX₀ curSx acc hcur hcurSx ⟨hacc, hacc_get⟩
        obtain ⟨chunk, hchunk, hchunk_len, hchunk_get⟩ := ih (by omega) curX₀ curSx hcurSx
        let acc' := acc ++ chunk
        have hacc'_len : acc'.length = (base_d + 1) * p ^ k := by
          rw [List.length_append, hacc, hchunk_len]; ring
        have hacc'_get : ∀ (d : ℕ) (hd : d < base_d + 1) (u : Fin k → ZMod p),
            acc'.get ⟨(zvecEquivFin p k hp u).1 + d * p ^ k, by
              have hu := (zvecEquivFin p k hp u).isLt
              have : (d + 1) * p ^ k ≤ (base_d + 1) * p ^ k := Nat.mul_le_mul_right _ hd
              rw [hacc'_len]; nlinarith⟩ =
              ψ.symm (e (x₀ + tensorVec p (altDim p c) b
                (permActA p c σ ((d : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p) +
                  fun t => if ht : t.1 < k then u ⟨t.1, ht⟩ else 0)) w')) := by
          intro d hd u
          by_cases hlt : d < base_d
          · have hlt_idx : (zvecEquivFin p k hp u).1 + d * p ^ k < acc.length := by
              have hu := (zvecEquivFin p k hp u).isLt
              have : (d + 1) * p ^ k ≤ base_d * p ^ k := Nat.mul_le_mul_right _ hlt
              rw [hacc]; nlinarith
            simpa [acc', List.get_eq_getElem, List.getElem_append_left hlt_idx] using hacc_get d hlt u
          · have hdeq : d = base_d := by omega
            subst hdeq
            have hge_idx : acc.length ≤ (zvecEquivFin p k hp u).1 + d * p ^ k := by rw [hacc]; omega
            have hsub_idx : (zvecEquivFin p k hp u).1 + d * p ^ k - acc.length = (zvecEquivFin p k hp u).1 := by
              rw [hacc]; omega
            have hget_c : acc'.get ⟨(zvecEquivFin p k hp u).1 + d * p ^ k, by
                have hu := (zvecEquivFin p k hp u).isLt; rw [hacc'_len]; nlinarith⟩ =
                chunk.get (finCongr hchunk_len.symm (zvecEquivFin p k hp u)) := by
              simp only [acc', List.get_eq_getElem, List.getElem_append_right hge_idx, finCongr_apply, Fin.val_cast]
              congr 1
            rw [hget_c, hchunk_get u, hcur, add_assoc, ← tensorVec_add_left, ← permActA_add (by omega)]
        unfold expandSliceTree.loop; rw [hchunk]; dsimp only
        by_cases hr0 : rem' = 0
        · subst hr0; rw [if_pos rfl]; exact ⟨acc', rfl, hacc'_len, hacc'_get⟩
        · rw [if_neg hr0]
          obtain ⟨nextSx, hstep, hnextSx⟩ := stepSameSlice_spec hp hc hb hpb hOB0 ψ hψ curX₀ σ hw' curSx hcurSx hpair_ne
          rw [hstep]; dsimp only
          have hnextX : curSx pair.1 pair.2 = ψ.symm (e (curX₀ + tensorVec p (altDim p c) b (rootVecA p c (σ pair.1) (σ pair.2)) w')) :=
            hcurSx pair.1 pair.2 hpair_ne
          rw [hnextX]
          have hnextX₀ : curX₀ + tensorVec p (altDim p c) b (rootVecA p c (σ pair.1) (σ pair.2)) w' =
              x₀ + tensorVec p (altDim p c) b
                (permActA p c σ (((base_d + 1 : ℕ) : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p))) w' := by
            rw [hcur, add_assoc, ← tensorVec_add_left, hpair_root, ← permActA_add (by omega)]
            push_cast; rw [add_smul, one_smul]
          obtain ⟨L, hL, hLlen, hLget⟩ := ih_r (by omega) (base_d + 1) _ nextSx acc' hnextX₀ hnextSx ⟨hacc'_len, hacc'_get⟩
          refine ⟨L, hL, by rw [hLlen]; ring, fun d hd u => hLget d (by omega) u⟩
    obtain ⟨L, hL, hlen, hget⟩ := hloop p le_rfl 0 x₀ Sx []
      (by
        have hp0 : permActA p c σ 0 = 0 := by
          apply (altVecEquivDeletedPerm p c (by omega)).injective
          rw [permActA_eq_equiv, map_zero, map_zero]
        have htz : tensorVec p (altDim p c) b 0 w' = 0 := by funext t; simp [tensorVec, matToVec]
        simp [hp0, htz])
      hSx ⟨by simp, fun d hd => by omega⟩
    have hlen' : L.length = p ^ (k + 1) := by rw [hlen, zero_add, pow_succ']
    refine ⟨L, by simp only [expandSliceTree]; exact hL, hlen', fun v => ?_⟩
    let u : Fin k → ZMod p := fun i => v i.castSucc
    let d : ℕ := (v ⟨k, Nat.lt_succ_self k⟩).val
    have hd : d < p := by
      have : NeZero p := ⟨by omega⟩; exact ZMod.val_lt _
    have hidx : (zvecEquivFin p (k + 1) hp v).1 = (zvecEquivFin p k hp u).1 + d * p ^ k := by
      simp only [zvecEquivFin, Equiv.coe_fn_mk, zvecToFin]
      rw [digitsToNat_snoc p k]; dsimp only [u, d]; ring
    have hvec_eq : (fun t : Fin (altDim p c) => if ht : t.1 < k + 1 then v ⟨t.1, ht⟩ else 0) =
        (d : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p) +
        fun t : Fin (altDim p c) => if ht : t.1 < k then u ⟨t.1, ht⟩ else 0 := by
      funext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hlt : t.1 < k
      · have hne : t ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [hlt, show t.1 < k + 1 by omega, hne, u]
      · by_cases heq : t.1 = k
        · have ht_eq : t = ⟨k, by omega⟩ := Fin.ext heq
          have : NeZero p := ⟨by omega⟩
          simp [ht_eq, d]
        · have hne : t ≠ ⟨k, by omega⟩ := fun h => heq (congrArg Fin.val h)
          have hge : ¬ t.1 < k + 1 := by omega
          simp [hlt, hge, hne]
    rw [hvec_eq, ← hget d (by omega) u]
    congr 1; apply Fin.ext; simp [hidx]

/-- Completeness of `reconPGe5B1` on any graph isomorphic to `Γ_model(OB₀)` (`p ≥ 2`, `10 ≤ c`,
`p + 3 < c`, `OB₀ ≠ []`, `∀ w ∈ OB₀, w ≠ 0`). -/
theorem reconPGe5B1_complete {Γ : GraphData} {p c : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hpc : p + 3 < c)
    (hN : Γ.N = p ^ (altDim p c * 1))
    {OB₀ : List (Fin 1 → ZMod p)} (hOBne : OB₀ ≠ []) (hOB0 : ∀ w ∈ OB₀, w ≠ 0)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * 1)))
    (hψ : ∀ u v, gAdj Γ u v =
      gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB₀)) (ψ u) (ψ v)) :
    (reconPGe5B1 Γ p c hp hc hN).isSome = true := by
  classical
  let m := altDim p c * 1
  let e1 := zvecEquivFin p m hp
  let base : Fin Γ.N := ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩
  let x₀ := e1.symm (ψ base)
  have hbase_eq : base = ψ.symm (e1 x₀) := by simp [x₀]
  obtain ⟨w₁, hw₁⟩ := List.exists_mem_of_ne_nil OB₀ hOBne
  have hN0_ne : nbrList Γ base ≠ [] := by
    let v1 := ψ.symm (e1 (x₀ + tensorVec p (altDim p c) 1 (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w₁))
    have hv1 : v1 ∈ nbrList Γ base := by
      simp only [nbrList, List.mem_filter, List.mem_finRange, true_and]
      rw [hbase_eq, hψ, ψ.apply_symm_apply, ψ.apply_symm_apply, modelGraphOfGenList_adj_iff]
      simp only [e1, m, Equiv.symm_apply_apply, add_sub_cancel_left, ne_eq, Equiv.apply_eq_iff_eq]
      have h01ne : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      refine ⟨fun h => tensorVec_rootVecA_ne_zero (by omega) le_rfl h01ne (hOB0 w₁ hw₁)
        (by linear_combination -h), Or.inl ?_⟩
      simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨w₁, hw₁, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    exact List.ne_nil_of_mem hv1
  cases hN0_eq : nbrList Γ base with
  | nil => exact absurd hN0_eq hN0_ne
  | cons u us =>
    have hu_mem : u ∈ nbrList Γ base := by rw [hN0_eq]; exact List.mem_cons_self
    -- `u` is a neighbour of `base`, so `u = ψ.symm (e1 (x₀ + r_{i₀ j₀} ⊗ w₀))` for some `w₀ ∈ OB₀`, `i₀ ≠ j₀`!
    obtain ⟨w₀, hw₀, i₀, j₀, h0, hu_eq⟩ :
        ∃ w₀ ∈ OB₀, ∃ i₀ j₀ : Fin c, i₀ ≠ j₀ ∧
          u = ψ.symm (e1 (x₀ + tensorVec p (altDim p c) 1 (rootVecA p c i₀ j₀) w₀)) := by
      simp only [nbrList, List.mem_filter, List.mem_finRange, true_and] at hu_mem
      obtain ⟨yv, rfl⟩ : ∃ yv, u = ψ.symm (e1 (x₀ + yv)) := ⟨e1.symm (ψ u) - x₀, by simp [e1]⟩
      rw [hbase_eq, hψ, ψ.apply_symm_apply, ψ.apply_symm_apply, modelGraphOfGenList_adj_iff] at hu_mem
      simp only [e1, m, Equiv.symm_apply_apply, add_sub_cancel_left, sub_add_cancel_left] at hu_mem
      have hmem_W : ∀ z : Fin m → ZMod p, z ∈ genW2Tensor p c 1 OB₀ ↔
          ∃ w ∈ OB₀, ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧ z = tensorVec p (altDim p c) 1 (rootVecA p c a₁ a₂) w := by
        intro z; simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨fun ⟨w, hw, a₁, a₂, h⟩ => by split_ifs at h with h12; exact ⟨w, hw, a₁, a₂, h12, (Option.some.inj h).symm⟩,
               fun ⟨w, hw, a₁, a₂, h12, h⟩ => ⟨w, hw, a₁, a₂, by simp [h12, h]⟩⟩
      rcases hu_mem.2 with h1 | h2
      · obtain ⟨w, hw, a₁, a₂, h12, rfl⟩ := (hmem_W yv).1 h1; exact ⟨w, hw, a₁, a₂, h12, rfl⟩
      · obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := (hmem_W (-yv)).1 h2
        exact ⟨w, hw, a₂, a₁, h12.symm, by rw [tensorVec_rootVecA_neg a₁ a₂ w, ← heq, neg_neg]⟩
    have hpb : p ^ 1 + 3 < c := by simpa using hpc
    obtain ⟨hS_nd, hS_mem⟩ := heavyCompOf_model_eq hp hc le_rfl hpb hOB0 ψ hψ x₀ hw₀ h0
    rw [← hbase_eq, ← hu_eq, hN0_eq] at hS_nd hS_mem
    obtain ⟨S₀, σ, w', hw', hreconS, hS₀_eq⟩ :=
      reconSliceCore_complete hp hc le_rfl hpb hOB0 ψ hψ x₀ hw₀ hS_nd hS_mem
    rw [← hbase_eq] at hreconS
    obtain ⟨invList, hexp, hlen, hget⟩ :=
      expandSliceTree_spec hp hc le_rfl hpb hOB0 ψ hψ σ (by rcases hw' with rfl | rfl; exact Or.inl hw₀; exact Or.inr (by simpa using hw₀))
        (altDim p c) le_rfl x₀ S₀ hS₀_eq
    rw [← hbase_eq] at hexp
    have hlen1 : invList.length = p ^ (altDim p c * 1) := by simpa using hlen
    let φ_inv : Fin (p ^ (altDim p c * 1)) → Fin Γ.N := fun idx => invList.get (finCongr hlen1.symm idx)
    let φ : Fin Γ.N → Fin (p ^ (altDim p c * 1)) := fun u =>
      invTableFin (Nat.pow_pos (by omega)) φ_inv u
    have hw'0 : w' 0 ≠ 0 := by
      have hne : w' ≠ 0 := by rcases hw' with rfl | rfl; exact hOB0 _ hw₀; exact neg_ne_zero.2 (hOB0 _ hw₀)
      intro h; exact hne (funext fun k => by fin_cases k; exact h)
    -- Closed-form formula for `φ_inv (e1 v)`: it equals `ψ.symm (e1 (x₀ + r • permActA σ v))` (`r = w' 0 ≠ 0`)!
    have hφinv_vec : ∀ v : Fin (altDim p c * 1) → ZMod p,
        φ_inv (e1 v) = ψ.symm (e1 (x₀ + tensorVec p (altDim p c) 1
          (permActA p c σ (fun t => v ⟨t.1, by have := t.isLt; omega⟩)) w')) := by
      intro v
      let v0 : Fin (altDim p c) → ZMod p := fun t => v ⟨t.1, by have := t.isLt; omega⟩
      have hidx : (e1 v).1 = (zvecEquivFin p (altDim p c) hp v0).1 := by
        simp only [e1, zvecEquivFin, Equiv.coe_fn_mk, zvecToFin]
        exact digitsToNat_eq_of_eq (mul_one (altDim p c)) _ _ fun _ => rfl
      have hget_eq : φ_inv (e1 v) = invList.get (finCongr hlen.symm (zvecEquivFin p (altDim p c) hp v0)) := by
        dsimp only [φ_inv]; congr 1; apply Fin.ext; simp [hidx]
      rw [hget_eq, hget v0]
      have hfun : (fun t : Fin (altDim p c) => if ht : t.1 < altDim p c then v0 ⟨t.1, ht⟩ else 0) = v0 := by
        funext t; simp [t.isLt, v0]
      rw [hfun]
    have hφinv_inj : Function.Injective φ_inv := by
      intro x₁ x₂ h12
      obtain ⟨v₁, rfl⟩ := e1.surjective x₁; obtain ⟨v₂, rfl⟩ := e1.surjective x₂
      rw [hφinv_vec v₁, hφinv_vec v₂] at h12
      have hten := add_left_cancel (e1.injective (ψ.symm.injective h12))
      have hpa : permActA p c σ (fun t => v₁ ⟨t.1, by have := t.isLt; omega⟩) =
          permActA p c σ (fun t => v₂ ⟨t.1, by have := t.isLt; omega⟩) := by
        funext t
        have ht := congrFun hten ⟨t.1, by have := t.isLt; omega⟩
        simp only [tensorVec, matToVec] at ht
        have hdiv : (⟨t.1 / 1, Nat.div_lt_of_lt_mul (by have := t.isLt; omega)⟩ : Fin (altDim p c)) = t :=
          Fin.ext (Nat.div_one t.1)
        have hmod : (⟨t.1 % 1, Nat.mod_lt t.1 Nat.one_pos⟩ : Fin 1) = 0 := Fin.ext (Nat.mod_one t.1)
        rw [hdiv, hmod] at ht
        exact mul_right_cancel₀ hw'0 ht
      have hlin : (fun t : Fin (altDim p c) => v₁ ⟨t.1, by have := t.isLt; omega⟩) =
          (fun t : Fin (altDim p c) => v₂ ⟨t.1, by have := t.isLt; omega⟩) :=
        (altVecEquivDeletedPerm p c (by omega)).injective
          ((deletedPermLinear (ZMod p) c σ).injective (by
            have h1 := permActA_eq_equiv (p := p) (c := c) (by omega) σ (fun t => v₁ ⟨t.1, by have := t.isLt; omega⟩)
            have h2 := permActA_eq_equiv (p := p) (c := c) (by omega) σ (fun t => v₂ ⟨t.1, by have := t.isLt; omega⟩)
            rw [← h1, ← h2]; exact congrArg _ hpa))
      congr 1; funext k; exact congrFun hlin ⟨k.1, by have := k.isLt; dsimp only [m] at this; omega⟩
    have hφinv_bij : Function.Bijective φ_inv :=
      (Fintype.bijective_iff_injective_and_card φ_inv).2 ⟨hφinv_inj, by simp [hN]⟩
    have hinv_spec : ∀ idx, φ (φ_inv idx) = idx := fun idx => by
      dsimp only [φ, invTableFin]
      cases hf : (List.finRange (p ^ (altDim p c * 1))).find? fun j => decide (φ_inv j = φ_inv idx) with
      | none =>
        have := List.find?_eq_none.1 hf idx (List.mem_finRange idx)
        simp at this
      | some j =>
        simp only [Option.getD_some]
        exact hφinv_inj (by simpa using List.find?_some hf)
    have hbij1 : ∀ u, φ_inv (φ u) = u := fun u => by
      obtain ⟨idx, rfl⟩ := hφinv_bij.2 u
      exact congrArg φ_inv (hinv_spec idx)
    have hbij2 : ∀ idx, φ (φ_inv idx) = idx := hinv_spec
    -- Now characterize the recovered `OB` and prove `checkGraphIso = true`!
    let i0' : Fin c := ⟨0, by omega⟩; let i1' : Fin c := ⟨1, by omega⟩
    have h01' : i0' ≠ i1' := by simp [Fin.ext_iff, i0', i1']
    let OB : List (Fin 1 → ZMod p) :=
      ((List.finRange p).filter fun k =>
        k.1 != 0 &&
        gAdj Γ (φ_inv (e1 0))
          (φ_inv (e1 (tensorVec p (altDim p c) 1 (rootVecA p c i0' i1') (fun _ => (k.1 : ZMod p)))))).map
        fun k => fun _ => (k.1 : ZMod p)
    have hOB_iff : ∀ s : ZMod p, (fun _ : Fin 1 => s) ∈ OB ↔
        s ≠ 0 ∧ (s • w' ∈ OB₀ ∨ -(s • w') ∈ OB₀) := by
      intro s
      have : NeZero p := ⟨by omega⟩
      have hmem_W : ∀ z : Fin m → ZMod p, z ∈ genW2Tensor p c 1 OB₀ ↔
          ∃ w ∈ OB₀, ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧ z = tensorVec p (altDim p c) 1 (rootVecA p c a₁ a₂) w := by
        intro z; simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨fun ⟨w, hw, a₁, a₂, h⟩ => by split_ifs at h with h12; exact ⟨w, hw, a₁, a₂, h12, (Option.some.inj h).symm⟩,
               fun ⟨w, hw, a₁, a₂, h12, h⟩ => ⟨w, hw, a₁, a₂, by simp [h12, h]⟩⟩
      have hten_s : tensorVec p (altDim p c) 1
          (permActA p c σ (fun t => tensorVec p (altDim p c) 1 (rootVecA p c i0' i1') (fun _ => s) ⟨t.1, by have := t.isLt; omega⟩)) w' =
          tensorVec p (altDim p c) 1 (rootVecA p c (σ i0') (σ i1')) (s • w') := by
        have harg : (fun t : Fin (altDim p c) => tensorVec p (altDim p c) 1 (rootVecA p c i0' i1') (fun _ => s) ⟨t.1, by have := t.isLt; omega⟩) =
            s • rootVecA p c i0' i1' := by
          funext t; simp only [tensorVec, matToVec, Pi.smul_apply, smul_eq_mul]
          have hdiv : (⟨t.1 / 1, Nat.div_lt_of_lt_mul (by have := t.isLt; omega)⟩ : Fin (altDim p c)) = t := Fin.ext (Nat.div_one t.1)
          rw [hdiv, mul_comm]
        rw [harg, permActA_smul (by omega), permActA_rootVecA (by omega), tensorVec_smul_left, ← tensorVec_smul_right]
      have h0_eq : φ_inv (e1 0) = ψ.symm (e1 x₀) := by
        rw [hφinv_vec 0]
        have hp0 : permActA p c σ 0 = 0 := by
          apply (altVecEquivDeletedPerm p c (by omega)).injective
          rw [permActA_eq_equiv, map_zero, map_zero]
        have htz : tensorVec p (altDim p c) 1 0 w' = 0 := by funext t; simp [tensorVec, matToVec]
        change ψ.symm (e1 (x₀ + tensorVec p (altDim p c) 1 (permActA p c σ 0) w')) = _
        rw [hp0, htz, add_zero]
      simp only [OB, List.mem_map, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne]
      constructor
      · rintro ⟨k, ⟨hk0, hadj⟩, hfun⟩
        have hks : (k.1 : ZMod p) = s := congrFun hfun 0
        rw [hks] at hadj
        have hs0 : s ≠ 0 := fun h0 => by
          rw [← hks] at h0
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k.1 p).1 h0)
          have := k.isLt; omega
        rw [h0_eq, hφinv_vec, hten_s, hψ, ψ.apply_symm_apply, ψ.apply_symm_apply, modelGraphOfGenList_adj_iff] at hadj
        simp only [e1, m, Equiv.symm_apply_apply, add_sub_cancel_left, sub_add_cancel_left] at hadj
        refine ⟨hs0, ?_⟩
        rcases hadj.2 with h1 | h2
        · obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := (hmem_W _).1 h1
          rcases (tensorVec_rootVecA_eq_iff (by omega) le_rfl (σ.injective.ne h01') h12
            (smul_ne_zero hs0 (by intro h; exact hw'0 (congrFun h 0))) (hOB0 w hw)).1 heq with
            ⟨_, _, rfl⟩ | ⟨_, _, he⟩
          · exact Or.inl hw
          · exact Or.inr (by rw [he, neg_neg]; exact hw)
        · obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := (hmem_W _).1 h2
          rw [← tensorVec_neg_right] at heq
          rcases (tensorVec_rootVecA_eq_iff (by omega) le_rfl (σ.injective.ne h01') h12
            (neg_ne_zero.2 (smul_ne_zero hs0 (by intro h; exact hw'0 (congrFun h 0)))) (hOB0 w hw)).1 heq with
            ⟨_, _, rfl⟩ | ⟨_, _, he⟩
          · exact Or.inr hw
          · exact Or.inl (by rw [← neg_neg (s • w'), he, neg_neg]; exact hw)
      · rintro ⟨hs0, hmem⟩
        refine ⟨⟨s.val, ZMod.val_lt s⟩, ⟨fun h0 => hs0 (by have hv : s.val = 0 := h0; rw [← ZMod.natCast_zmod_val s, hv]; simp), ?_⟩,
          funext fun _ => ZMod.natCast_zmod_val s⟩
        simp only [ZMod.natCast_zmod_val]
        rw [h0_eq, hφinv_vec, hten_s, hψ, ψ.apply_symm_apply, ψ.apply_symm_apply, modelGraphOfGenList_adj_iff]
        simp only [e1, m, Equiv.symm_apply_apply, add_sub_cancel_left, sub_add_cancel_left, ne_eq, Equiv.apply_eq_iff_eq]
        refine ⟨fun h => tensorVec_rootVecA_ne_zero (by omega) le_rfl (σ.injective.ne h01')
          (smul_ne_zero hs0 (by intro h0; exact hw'0 (congrFun h0 0))) (by linear_combination -h), ?_⟩
        rcases hmem with h1 | h2
        · exact Or.inl ((hmem_W _).2 ⟨s • w', h1, σ i0', σ i1', σ.injective.ne h01', rfl⟩)
        · exact Or.inr ((hmem_W _).2 ⟨-(s • w'), h2, σ i0', σ i1', σ.injective.ne h01', (tensorVec_neg_right _ _).symm⟩)
    have hOB_ne : OB.isEmpty = false := by
      have h1 : (fun _ : Fin 1 => (1 : ZMod p)) ∈ OB := (hOB_iff 1).2 ⟨one_ne_zero, by
        rw [one_smul]; rcases hw' with rfl | rfl; exact Or.inl hw₀; exact Or.inr (by simpa using hw₀)⟩
      cases h : OB with | nil => rw [h] at h1; cases h1 | cons _ _ => rfl
    have hadj_ok : ∀ u₁ u₂ : Fin Γ.N,
        gAdj Γ u₁ u₂ = gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) (φ u₁) (φ u₂) := by
      intro u₁ u₂
      obtain ⟨x₁, rfl⟩ := hφinv_bij.2 u₁; obtain ⟨x₂, rfl⟩ := hφinv_bij.2 u₂
      rw [hbij2 x₁, hbij2 x₂]
      obtain ⟨v₁, rfl⟩ := e1.surjective x₁; obtain ⟨v₂, rfl⟩ := e1.surjective x₂
      rw [hφinv_vec v₁, hφinv_vec v₂, hψ, ψ.apply_symm_apply, ψ.apply_symm_apply]
      apply Bool.eq_iff_iff.2; rw [modelGraphOfGenList_adj_iff, modelGraphOfGenList_adj_iff]
      simp only [e1, m, Equiv.symm_apply_apply, ne_eq, Equiv.apply_eq_iff_eq, add_right_inj, add_sub_add_left_eq_sub]
      have hdiff : tensorVec p (altDim p c) 1 (permActA p c σ fun t => v₂ ⟨t.1, by have := t.isLt; omega⟩) w' -
          tensorVec p (altDim p c) 1 (permActA p c σ fun t => v₁ ⟨t.1, by have := t.isLt; omega⟩) w' =
          tensorVec p (altDim p c) 1 (permActA p c σ fun t => (v₂ - v₁) ⟨t.1, by have := t.isLt; omega⟩) w' := by
        funext k; simp only [Pi.sub_apply, tensorVec, matToVec]
        have hpa : permActA p c σ (fun t => (v₂ - v₁) ⟨t.1, by have := t.isLt; omega⟩) =
            permActA p c σ (fun t => v₂ ⟨t.1, by have := t.isLt; omega⟩) -
            permActA p c σ (fun t => v₁ ⟨t.1, by have := t.isLt; omega⟩) := by
          apply (altVecEquivDeletedPerm p c (by omega)).injective
          rw [map_sub, permActA_eq_equiv, permActA_eq_equiv, permActA_eq_equiv, ← map_sub]
          congr 1
          exact map_sub (altVecEquivDeletedPerm p c (by omega))
            (fun t => v₂ ⟨t.1, by have := t.isLt; omega⟩) (fun t => v₁ ⟨t.1, by have := t.isLt; omega⟩)
        have hsub_fn : (fun t : Fin (altDim p c) => v₂ ⟨t.1, by have := t.isLt; omega⟩ - v₁ ⟨t.1, by have := t.isLt; omega⟩) =
            (fun t => (v₂ - v₁) ⟨t.1, by have := t.isLt; omega⟩) := rfl
        rw [hsub_fn, hpa, Pi.sub_apply, sub_mul]
      have hdiff_rev : tensorVec p (altDim p c) 1 (permActA p c σ fun t => v₁ ⟨t.1, by have := t.isLt; omega⟩) w' -
          tensorVec p (altDim p c) 1 (permActA p c σ fun t => v₂ ⟨t.1, by have := t.isLt; omega⟩) w' =
          -(tensorVec p (altDim p c) 1 (permActA p c σ fun t => (v₂ - v₁) ⟨t.1, by have := t.isLt; omega⟩) w') := by
        rw [← hdiff, neg_sub]
      have hmem_iff_W : ∀ (d : Fin m → ZMod p),
          (tensorVec p (altDim p c) 1 (permActA p c σ fun t => d ⟨t.1, by have := t.isLt; dsimp only [m]; omega⟩) w' ∈ genW2Tensor p c 1 OB₀ ∨
           -(tensorVec p (altDim p c) 1 (permActA p c σ fun t => d ⟨t.1, by have := t.isLt; dsimp only [m]; omega⟩) w') ∈ genW2Tensor p c 1 OB₀) ↔
          (d ∈ genW2Tensor p c 1 OB ∨ -d ∈ genW2Tensor p c 1 OB) := by
        intro d
        have hW_mem : ∀ (L : List (Fin 1 → ZMod p)) (z : Fin m → ZMod p), z ∈ genW2Tensor p c 1 L ↔
            ∃ w ∈ L, ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧ z = tensorVec p (altDim p c) 1 (rootVecA p c a₁ a₂) w := fun L z => by
          simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
          exact ⟨fun ⟨w, hw, a₁, a₂, h⟩ => by split_ifs at h with h12; exact ⟨w, hw, a₁, a₂, h12, (Option.some.inj h).symm⟩,
                 fun ⟨w, hw, a₁, a₂, h12, h⟩ => ⟨w, hw, a₁, a₂, by simp [h12, h]⟩⟩
        constructor
        · intro h
          have h1 : ∃ w ∈ OB₀, ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧
              tensorVec p (altDim p c) 1 (permActA p c σ fun t => d ⟨t.1, by have := t.isLt; dsimp only [m]; omega⟩) w' =
                tensorVec p (altDim p c) 1 (rootVecA p c a₁ a₂) w := by
            rcases h with hL | hR
            · exact (hW_mem OB₀ _).1 hL
            · obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := (hW_mem OB₀ _).1 hR
              exact ⟨w, hw, a₂, a₁, h12.symm, by rw [tensorVec_rootVecA_neg a₁ a₂ w, ← heq, neg_neg]⟩
          obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := h1
          let s : ZMod p := w 0 * (w' 0)⁻¹
          have hs0 : s ≠ 0 := mul_ne_zero (fun h0 => hOB0 w hw (funext fun k => by fin_cases k; exact h0)) (inv_ne_zero hw'0)
          have hsw : s • w' = w := funext fun k => by fin_cases k; simp [s, mul_assoc, inv_mul_cancel₀ hw'0]
          have hs_mem : (fun _ : Fin 1 => s) ∈ OB := (hOB_iff s).2 ⟨hs0, Or.inl (hsw ▸ hw)⟩
          have hd_eq : d = tensorVec p (altDim p c) 1 (rootVecA p c (σ⁻¹ a₁) (σ⁻¹ a₂)) (fun _ => s) := by
            have hpa : permActA p c σ (fun t => d ⟨t.1, by have := t.isLt; dsimp only [m]; omega⟩) = s • rootVecA p c a₁ a₂ := by
              funext t
              have ht := congrFun heq ⟨t.1, by have := t.isLt; omega⟩
              simp only [tensorVec, matToVec] at ht
              have hdiv : (⟨t.1 / 1, Nat.div_lt_of_lt_mul (by have := t.isLt; omega)⟩ : Fin (altDim p c)) = t := Fin.ext (Nat.div_one t.1)
              have hmod : (⟨t.1 % 1, Nat.mod_lt t.1 Nat.one_pos⟩ : Fin 1) = 0 := Fin.ext (Nat.mod_one t.1)
              rw [hdiv, hmod] at ht
              simp only [Pi.smul_apply, smul_eq_mul, s]
              calc permActA p c σ (fun t => d ⟨t.1, by have := t.isLt; dsimp only [m]; omega⟩) t
                  = (permActA p c σ (fun t => d ⟨t.1, by have := t.isLt; dsimp only [m]; omega⟩) t * w' 0) * (w' 0)⁻¹ :=
                      (mul_inv_cancel_right₀ hw'0 _).symm
                _ = (rootVecA p c a₁ a₂ t * w 0) * (w' 0)⁻¹ := by rw [ht]
                _ = w 0 * (w' 0)⁻¹ * rootVecA p c a₁ a₂ t := by ring
            have hact_inv : (fun t : Fin (altDim p c) => d ⟨t.1, by have := t.isLt; dsimp only [m]; omega⟩) =
                s • rootVecA p c (σ⁻¹ a₁) (σ⁻¹ a₂) := by
              rw [← permActA_one (by omega) (fun t => d ⟨t.1, by have := t.isLt; dsimp only [m]; omega⟩),
                ← inv_mul_cancel σ, permActA_mul (by omega), hpa,
                permActA_smul (by omega), permActA_rootVecA (by omega)]
            funext k
            have hk := congrFun hact_inv ⟨k.1, by have := k.isLt; dsimp only [m] at this; omega⟩
            simp only [tensorVec, matToVec, Pi.smul_apply, smul_eq_mul] at hk ⊢
            have hdiv : (⟨k.1 / 1, Nat.div_lt_of_lt_mul (by have := k.isLt; dsimp only [m] at this; omega)⟩ : Fin (altDim p c)) =
                ⟨k.1, by have := k.isLt; dsimp only [m] at this; omega⟩ :=
              Fin.ext (Nat.div_one k.1)
            rw [hdiv, mul_comm]; exact hk
          exact Or.inl ((hW_mem OB _).2 ⟨fun _ => s, hs_mem, σ⁻¹ a₁, σ⁻¹ a₂, σ⁻¹.injective.ne h12, hd_eq⟩)
        · intro h
          have h1 : ∃ w ∈ OB, ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧ d = tensorVec p (altDim p c) 1 (rootVecA p c a₁ a₂) w := by
            rcases h with hL | hR
            · exact (hW_mem OB _).1 hL
            · obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := (hW_mem OB _).1 hR
              exact ⟨w, hw, a₂, a₁, h12.symm, by rw [tensorVec_rootVecA_neg a₁ a₂ w, ← heq, neg_neg]⟩
          obtain ⟨w, hw, a₁, a₂, h12, rfl⟩ := h1
          have hwe : w = fun _ => w 0 := funext fun k => by fin_cases k; rfl
          rw [hwe] at hw ⊢
          obtain ⟨_, hsw⟩ := (hOB_iff (w 0)).1 hw
          have hten_eq : tensorVec p (altDim p c) 1
              (permActA p c σ fun t => tensorVec p (altDim p c) 1 (rootVecA p c a₁ a₂) (fun _ => w 0) ⟨t.1, by have := t.isLt; omega⟩) w' =
              tensorVec p (altDim p c) 1 (rootVecA p c (σ a₁) (σ a₂)) (w 0 • w') := by
            have harg : (fun t : Fin (altDim p c) => tensorVec p (altDim p c) 1 (rootVecA p c a₁ a₂) (fun _ => w 0) ⟨t.1, by have := t.isLt; omega⟩) =
                w 0 • rootVecA p c a₁ a₂ := by
              funext t; simp only [tensorVec, matToVec, Pi.smul_apply, smul_eq_mul]
              have hdiv : (⟨t.1 / 1, Nat.div_lt_of_lt_mul (by have := t.isLt; omega)⟩ : Fin (altDim p c)) = t := Fin.ext (Nat.div_one t.1)
              rw [hdiv, mul_comm]
            rw [harg, permActA_smul (by omega), permActA_rootVecA (by omega), tensorVec_smul_left, ← tensorVec_smul_right]
          rw [hten_eq]
          rcases hsw with hL | hR
          · exact Or.inl ((hW_mem OB₀ _).2 ⟨w 0 • w', hL, σ a₁, σ a₂, σ.injective.ne h12, rfl⟩)
          · exact Or.inr ((hW_mem OB₀ _).2 ⟨-(w 0 • w'), hR, σ a₁, σ a₂, σ.injective.ne h12, (tensorVec_neg_right _ _).symm⟩)
      rw [hdiff, hdiff_rev]
      have hne_iff : ¬ tensorVec p (altDim p c) 1 (permActA p c σ fun t => v₁ ⟨t.1, by have := t.isLt; omega⟩) w' =
          tensorVec p (altDim p c) 1 (permActA p c σ fun t => v₂ ⟨t.1, by have := t.isLt; omega⟩) w' ↔ ¬ v₁ = v₂ := by
        rw [not_iff_not]; constructor
        · intro heq; apply e1.injective; apply hφinv_inj
          rw [hφinv_vec v₁, hφinv_vec v₂, heq]
        · intro h; rw [h]
      rw [hne_iff, hmem_iff_W (v₂ - v₁), show v₁ - v₂ = -(v₂ - v₁) by abel]
    have hchk_iso : checkGraphIso Γ (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) φ φ_inv = true := by
      unfold checkGraphIso; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff,
        decide_eq_true_eq]
      exact ⟨⟨hbij1, hbij2⟩, hadj_ok⟩
    unfold reconPGe5B1; dsimp only
    -- Directly evaluate `reconPGe5B1` on `u :: us`!
    show ((match nbrList Γ base with
      | [] => none
      | u :: _ => (reconSliceCore Γ base p c (heavyCompOf Γ base c (nbrList Γ base) u)).bind
          (reconB1FromSlice Γ p c hp hc hN base)).isSome = true)
    rw [hN0_eq]; dsimp only
    rw [hreconS, Option.bind_some]
    unfold reconB1FromSlice
    rw [hexp]; dsimp only
    rw [dif_pos hlen1]
    show (if OB.isEmpty then none else if checkGraphIso Γ (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) φ φ_inv then some (OB, φ, φ_inv) else none).isSome = true
    simp only [hOB_ne, Bool.false_eq_true, ↓reduceIte, hchk_iso]; rfl

end B1RecogProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA
