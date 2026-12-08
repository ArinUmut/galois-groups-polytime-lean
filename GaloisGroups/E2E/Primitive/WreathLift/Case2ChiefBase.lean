import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers

/-!
# Explicit Finite-Group Chief Series for Case 2 (`Case2ChiefSeries`)

Computes a descending chief series `H₀ = N₀ > N₁ > ... > N_s = 1` directly from the complete
element list `H_els : List (Perm (Fin m))` (`|H₀| ≤ baseCap`) returned by Landau's algorithm in
Case 2 (`Full_B_Algorithm.md` §3.0):

1. `explicitSubgroupClosure`: BFS subgroup closure inside `Perm (Fin m)` bounded by `fuel`.
2. `explicitNormalClosure`: normal closure of `seeds` under `H_els`.
3. `explicitChiefSeriesP`: bottom-up minimal normal refinement, outputting each layer
   `N_{j-1} / N_j` tagged with either:
   * `.abelian p basis` (`p.Prime`, `[N_{j-1}, N_{j-1}] ≤ N_j`, `∀ x ∈ N_{j-1}, x ^ p ∈ N_j`,
     greedy `𝔽_p`-basis `basis` of length `d` with `|N_{j-1}| = p^d |N_j|`), or
   * `.nonabelian simpleFactors` (`[N_{j-1}, N_{j-1}] ≰ N_j`, pairwise `H₀`-conjugate factors
     `T₀, ..., T_{e-1}` with `N_{j-1} / N_j ≃ ∏ a, T_a / N_j`, each `T_a / N_j` nonabelian simple).
4. Polynomial cost bound `cost_explicitChiefSeriesP` (`poly(H_els.length, m)`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E
open scoped commutatorElement

section Defs

/-- Classification of a chief factor `N_{j-1} / N_j` of `H₀`. -/
inductive ExplicitFactorKind (m : ℕ) : Type
  | abelian (p : ℕ) (basis : List (Perm (Fin m)))
  | nonabelian (simpleFactors : List (List (Perm (Fin m))))

/-- One step `N_{j-1} > N_j` in a descending chief series of `H₀`. -/
structure ExplicitChiefStep (m : ℕ) : Type where
  topEls : List (Perm (Fin m))
  botEls : List (Perm (Fin m))
  kind : ExplicitFactorKind m

/-- Append elements of `cand` not yet present in `acc`. -/
def addUniquePerm {m : ℕ} (acc cand : List (Perm (Fin m))) : List (Perm (Fin m)) :=
  cand.foldl (fun cur y => if y ∈ cur then cur else cur ++ [y]) acc

/-- Fueled BFS subgroup closure starting from `visited`. -/
def explicitClosureLoop {m : ℕ} :
    ℕ → List (Perm (Fin m)) → List (Perm (Fin m)) → List (Perm (Fin m))
  | 0, _, visited => visited
  | fuel + 1, seeds, visited =>
    let cand := visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹]
    let next := addUniquePerm visited cand
    if next.length == visited.length then visited
    else explicitClosureLoop fuel seeds next

/-- Explicit subgroup closure of `seeds` with fuel bound `cap`. -/
def explicitClosure {m : ℕ} (cap : ℕ) (seeds : List (Perm (Fin m))) : List (Perm (Fin m)) :=
  explicitClosureLoop cap seeds [1]

/-- Normal closure of `seeds` under conjugation by `ambEls`, bounded by `ambEls.length`. -/
def explicitNormalClosure {m : ℕ} (ambEls seeds : List (Perm (Fin m))) : List (Perm (Fin m)) :=
  let conjSeeds := ambEls.flatMap fun h => seeds.map fun s => h * s * h⁻¹
  explicitClosure ambEls.length conjSeeds

/-- Check whether two lists represent the same finite set. -/
def permListSetEq {m : ℕ} (L₁ L₂ : List (Perm (Fin m))) : Bool :=
  L₁.all (fun x => decide (x ∈ L₂)) && L₂.all (fun x => decide (x ∈ L₁))

/-- Deduplicate a list of element lists by set equality, preserving the first occurrence. -/
def dedupPermListSets {m : ℕ} (ls : List (List (Perm (Fin m)))) : List (List (Perm (Fin m))) :=
  ls.foldl (fun acc L => if acc.any (fun prev => permListSetEq prev L) then acc else acc ++ [L]) []

/-- Greedy `𝔽_p`-basis of `topEls` modulo `botEls`. -/
def greedyModBasis {m : ℕ} (cap : ℕ) (topEls botEls : List (Perm (Fin m))) :
    List (Perm (Fin m)) :=
  (topEls.foldl (fun (st : List (Perm (Fin m)) × List (Perm (Fin m))) x =>
    if x ∈ st.2 then st
    else (st.1 ++ [x], explicitClosure cap (x :: st.2))) ([], botEls)).1

/-- Select the list of minimal length from a nonempty list of candidate `(x, closure)` pairs,
falling back to `botEls` if empty. -/
def pickMinClosure {m : ℕ} (botEls : List (Perm (Fin m))) :
    List (List (Perm (Fin m))) → List (Perm (Fin m))
  | [] => botEls
  | c :: cs => cs.foldl (fun best cand => if cand.length < best.length then cand else best) c

/-- One bottom-up chief refinement step above `botEls` inside `H_els`. -/
def explicitChiefStep {m : ℕ} (H_els botEls : List (Perm (Fin m))) : ExplicitChiefStep m :=
  let outside := H_els.filter fun x => !(decide (x ∈ botEls))
  let cands := outside.map fun x => explicitNormalClosure H_els (x :: botEls)
  let topEls := pickMinClosure botEls cands
  let isAb := topEls.all fun a => topEls.all fun b => decide (a * b * a⁻¹ * b⁻¹ ∈ botEls)
  if isAb then
    let p := (topEls.length / botEls.length).minFac
    let basis := greedyModBasis H_els.length topEls botEls
    ⟨topEls, botEls, .abelian p basis⟩
  else
    let topOut := topEls.filter fun y => !(decide (y ∈ botEls))
    let tCands := topOut.map fun y => explicitNormalClosure topEls (y :: botEls)
    let T1 := pickMinClosure topEls tCands
    let conjs := H_els.map fun h => T1.map fun t => h * t * h⁻¹
    ⟨topEls, botEls, .nonabelian (dedupPermListSets conjs)⟩

/-- Descending chief series loop building upward from `[1]` to `H_els` and reversing. -/
def explicitChiefLoop {m : ℕ} :
    ℕ → List (Perm (Fin m)) → List (Perm (Fin m)) → List (ExplicitChiefStep m) →
    List (ExplicitChiefStep m)
  | 0, _, _, acc => acc
  | fuel + 1, H_els, botEls, acc =>
    if H_els.length ≤ botEls.length then acc
    else
      let st := explicitChiefStep H_els botEls
      if st.topEls.length ≤ botEls.length then acc
      else explicitChiefLoop fuel H_els st.topEls (st :: acc)

/-- Compute the descending chief series `H₀ = N₀ > N₁ > ... > N_s = 1` of the explicit finite
group `H_els` (`1 ∈ H_els`, `H_els.Nodup`), charging polynomial steps in `|H_els|` and `m`.

Uncharged local steps: BFS closures and minimal-normal scans bounded by `(|H_els| + 1)^5 · (m + 1)`. -/
def explicitChiefSeriesP (m : ℕ) (H_els : List (Perm (Fin m))) :
    GProg (List (ExplicitChiefStep m)) := do
  stepsLinP ((H_els.length + 1) ^ 5 * (m + 1) + 1)
  pure (explicitChiefLoop H_els.length H_els [1] [])

/-- Extract the descending chain `[N₀, N₁, ..., N_s]` of element lists from a chief series; when
`chain` is empty (`|H₀| = 1`), returns `[[1]]`. -/
def chiefSubgroups {m : ℕ} (chain : List (ExplicitChiefStep m)) : List (List (Perm (Fin m))) :=
  match chain with
  | [] => [[1]]
  | st :: _ => st.topEls :: chain.map ExplicitChiefStep.botEls

#assert_computable GaloisGroups.E2E.Primitive.explicitChiefSeriesP

end Defs

section ClosureTheory

/-- Predicate expressing that `L` is the exact duplicate-free element list of a subgroup of
`genGroup H_els`. -/
def ExplicitSubgroup {m : ℕ} (H_els L : List (Perm (Fin m))) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∈ H_els) ∧ (1 ∈ L) ∧ ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L ∧ x⁻¹ ∈ L

theorem ExplicitSubgroup.mem_genGroup_iff {m : ℕ} {H_els L : List (Perm (Fin m))}
    (hL : ExplicitSubgroup H_els L) (g : Perm (Fin m)) : g ∈ genGroup L ↔ g ∈ L := by
  constructor
  · intro hg
    unfold genGroup at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact hL.2.2.1
    | mul _ _ _ _ hx hy => exact (hL.2.2.2 _ hx _ hy).1
    | inv _ _ hx => exact (hL.2.2.2 _ hx _ hx).2
  · intro hg
    exact mem_genGroup_of_mem hg

theorem ExplicitSubgroup.card_eq {m : ℕ} {H_els L : List (Perm (Fin m))}
    (hL : ExplicitSubgroup H_els L) : Nat.card (genGroup L) = L.length := by
  have hmem : ∀ g : Perm (Fin m), g ∈ L ↔ g ∈ genGroup L := fun g => (hL.mem_genGroup_iff g).symm
  exact (genGroup_eq_and_card_of_elements hL.1 hmem).2

theorem addUniquePerm_mem {m : ℕ} (acc cand : List (Perm (Fin m))) (x : Perm (Fin m)) :
    x ∈ addUniquePerm acc cand ↔ x ∈ acc ∨ x ∈ cand := by
  unfold addUniquePerm
  induction cand generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split_ifs with hy
    · rw [ih]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      · rintro (h | rfl | h); exact Or.inl h; exact Or.inl hy; exact Or.inr h
    · rw [ih, List.mem_append, List.mem_singleton]
      tauto

theorem addUniquePerm_nodup {m : ℕ} {acc : List (Perm (Fin m))} (hnd : acc.Nodup)
    (cand : List (Perm (Fin m))) : (addUniquePerm acc cand).Nodup := by
  unfold addUniquePerm
  induction cand generalizing acc with
  | nil => exact hnd
  | cons y ys ih =>
    simp only [List.foldl_cons]
    split_ifs with hy
    · exact ih hnd
    · exact ih (hnd.append (List.nodup_singleton y) (fun z hz hy' => by
        rw [List.mem_singleton] at hy'; subst hy'; exact hy hz))

theorem addUniquePerm_length_ge {m : ℕ} (acc cand : List (Perm (Fin m))) :
    acc.length ≤ (addUniquePerm acc cand).length := by
  unfold addUniquePerm
  induction cand generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih acc
    · exact (by simp : acc.length ≤ (acc ++ [y]).length).trans (ih _)

theorem addUniquePerm_subset_of_eq_length {m : ℕ} {acc : List (Perm (Fin m))}
    (hnd : acc.Nodup) (cand : List (Perm (Fin m)))
    (hlen : (addUniquePerm acc cand).length = acc.length) :
    ∀ x ∈ cand, x ∈ acc := by
  unfold addUniquePerm at hlen
  induction cand generalizing acc with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons] at hlen
    split_ifs at hlen with hy
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hy
      · exact ih hnd hlen x hx
    · have hgt : (acc ++ [y]).length ≤ (addUniquePerm (acc ++ [y]) ys).length :=
        addUniquePerm_length_ge _ ys
      simp only [List.length_append, List.length_singleton] at hgt
      change (addUniquePerm (acc ++ [y]) ys).length = acc.length at hlen
      omega

theorem explicitClosureLoop_nodup {m : ℕ} (fuel : ℕ) (seeds visited : List (Perm (Fin m)))
    (hnd : visited.Nodup) : (explicitClosureLoop fuel seeds visited).Nodup := by
  induction fuel generalizing visited with
  | zero => exact hnd
  | succ f ih =>
    simp only [explicitClosureLoop]
    split_ifs
    · exact hnd
    · exact ih _ (addUniquePerm_nodup hnd _)

theorem explicitClosureLoop_mem_genGroup {m : ℕ} (fuel : ℕ) {G : Subgroup (Perm (Fin m))}
    (seeds visited : List (Perm (Fin m))) (hs : ∀ s ∈ seeds, s ∈ G)
    (hv : ∀ v ∈ visited, v ∈ G) :
    ∀ x ∈ explicitClosureLoop fuel seeds visited, x ∈ G := by
  induction fuel generalizing visited with
  | zero => exact hv
  | succ f ih =>
    simp only [explicitClosureLoop]
    split_ifs
    · exact hv
    · refine ih _ fun y hy => ?_
      rw [addUniquePerm_mem] at hy
      rcases hy with hy | hy
      · exact hv y hy
      · simp only [List.mem_flatMap, List.mem_cons] at hy
        obtain ⟨u, hu, s, hsm, hys⟩ := hy
        rcases hys with rfl | rfl | h0
        · exact G.mul_mem (hv u hu) (hs s hsm)
        · exact G.mul_mem (hv u hu) (G.inv_mem (hs s hsm))
        · cases h0

theorem explicitClosureLoop_subset_visited {m : ℕ} (fuel : ℕ) (seeds visited : List (Perm (Fin m))) :
    ∀ x ∈ visited, x ∈ explicitClosureLoop fuel seeds visited := by
  induction fuel generalizing visited with
  | zero => intro x hx; exact hx
  | succ f ih =>
    intro x hx
    simp only [explicitClosureLoop]
    split_ifs
    · exact hx
    · exact ih _ x ((addUniquePerm_mem _ _ _).2 (Or.inl hx))

theorem explicitClosureLoop_closed {m : ℕ} (fuel : ℕ) {H_els : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H_els H_els) (seeds visited : List (Perm (Fin m)))
    (hnd : visited.Nodup) (hs : ∀ s ∈ seeds, s ∈ H_els) (hv : ∀ v ∈ visited, v ∈ H_els)
    (hfuel : H_els.length ≤ visited.length + fuel) :
    let res := explicitClosureLoop fuel seeds visited
    ∀ x ∈ res, ∀ s ∈ seeds, x * s ∈ res ∧ x * s⁻¹ ∈ res := by
  induction fuel generalizing visited with
  | zero =>
    intro res x hx s hs_mem
    have hlen_le : visited.length ≤ H_els.length := by
      have hin : visited.toFinset ⊆ H_els.toFinset := fun z hz =>
        List.mem_toFinset.2 (hv z (List.mem_toFinset.1 hz))
      have hcard := Finset.card_le_card hin
      rwa [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hH.1] at hcard
    have hlen_eq : visited.length = H_els.length := by omega
    have hsub_eq : ∀ z ∈ H_els, z ∈ visited := by
      have hin : visited.toFinset ⊆ H_els.toFinset := fun z hz =>
        List.mem_toFinset.2 (hv z (List.mem_toFinset.1 hz))
      have hcard_eq : visited.toFinset.card = H_els.toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hH.1, hlen_eq]
      have hfs_eq := Finset.eq_of_subset_of_card_le hin hcard_eq.ge
      intro z hz; exact List.mem_toFinset.1 (hfs_eq.symm ▸ List.mem_toFinset.2 hz)
    simp only [res, explicitClosureLoop] at hx ⊢
    exact ⟨hsub_eq _ (hH.2.2.2 x (hv x hx) s (hs s hs_mem)).1,
      hsub_eq _ (hH.2.2.2 x (hv x hx) s⁻¹ (hH.2.2.2 s (hs s hs_mem) s (hs s hs_mem)).2).1⟩
  | succ f ih =>
    intro res
    simp only [res, explicitClosureLoop]
    split_ifs with heq
    · have hlen : (addUniquePerm visited (visited.flatMap fun x =>
          seeds.flatMap fun s => [x * s, x * s⁻¹])).length = visited.length := by
        simpa using heq
      have hsub := addUniquePerm_subset_of_eq_length hnd _ hlen
      intro x hx s hs_mem
      refine ⟨hsub (x * s) ?_, hsub (x * s⁻¹) ?_⟩
      · exact List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨s, hs_mem, by simp⟩⟩
      · exact List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨s, hs_mem, by simp⟩⟩
    · have hnext_nd := addUniquePerm_nodup hnd
        (visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹])
      have hnext_sub : ∀ v ∈ addUniquePerm visited
          (visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹]), v ∈ H_els := by
        intro v hv'
        rw [addUniquePerm_mem] at hv'
        rcases hv' with hv' | hv'
        · exact hv v hv'
        · simp only [List.mem_flatMap, List.mem_cons] at hv'
          obtain ⟨u, hu, s, hs_mem, hvs⟩ := hv'
          have huH := hv u hu
          have hsH := hs s hs_mem
          rcases hvs with rfl | rfl | h0
          · exact (hH.2.2.2 u huH s hsH).1
          · exact (hH.2.2.2 u huH s⁻¹ (hH.2.2.2 s hsH s hsH).2).1
          · cases h0
      have hge := addUniquePerm_length_ge visited
        (visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹])
      have hne : (addUniquePerm visited
          (visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹])).length ≠ visited.length :=
        fun h => heq (by simpa using h)
      have hlt : visited.length < (addUniquePerm visited
          (visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹])).length := by omega
      exact ih _ hnext_nd hnext_sub (by omega)

theorem explicitClosure_spec {m : ℕ} {H_els seeds : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H_els H_els) (hs : ∀ s ∈ seeds, s ∈ H_els) :
    let res := explicitClosure H_els.length seeds
    ExplicitSubgroup H_els res ∧ ∀ g, g ∈ res ↔ g ∈ genGroup seeds := by
  intro res
  have h1 : ∀ v ∈ ([1] : List (Perm (Fin m))), v ∈ genGroup seeds := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact (genGroup seeds).one_mem
  have h1H : ∀ v ∈ ([1] : List (Perm (Fin m))), v ∈ H_els := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hH.2.2.1
  have hnd : res.Nodup := explicitClosureLoop_nodup _ _ _ (List.nodup_singleton 1)
  have hsub_gen : ∀ x ∈ res, x ∈ genGroup seeds :=
    explicitClosureLoop_mem_genGroup H_els.length seeds [1] (fun s hs' => mem_genGroup_of_mem hs') h1
  have hsub_H' : ∀ x ∈ res, x ∈ H_els := fun x hx =>
    (hH.mem_genGroup_iff x).1 (explicitClosureLoop_mem_genGroup (G := genGroup H_els)
      H_els.length seeds [1] (fun s hs' => mem_genGroup_of_mem (hs s hs'))
      (fun v hv => by rw [List.mem_singleton.1 hv]; exact (genGroup H_els).one_mem) x hx)
  have hclosed : ∀ x ∈ res, ∀ s ∈ seeds, x * s ∈ res ∧ x * s⁻¹ ∈ res :=
    explicitClosureLoop_closed H_els.length hH seeds [1] (List.nodup_singleton 1) hs h1H (by simp)
  have hone : (1 : Perm (Fin m)) ∈ res :=
    explicitClosureLoop_subset_visited _ _ _ 1 List.mem_cons_self
  have keyboth : ∀ w ∈ genGroup seeds, ∀ z ∈ res, z * w ∈ res ∧ z * w⁻¹ ∈ res := by
    intro w hw
    unfold genGroup at hw
    induction hw using Subgroup.closure_induction with
    | mem s hs' => intro z hz; exact hclosed z hz s hs'
    | one => intro z hz; simpa using hz
    | mul u v _ _ ihu ihv =>
      intro z hz
      constructor
      · rw [← mul_assoc]; exact (ihv _ (ihu z hz).1).1
      · rw [mul_inv_rev, ← mul_assoc]; exact (ihu _ (ihv z hz).2).2
    | inv u _ ihu =>
      intro z hz
      have h := ihu z hz
      exact ⟨h.2, by simpa only [inv_inv] using h.1⟩
  have hgen_sub : ∀ g ∈ genGroup seeds, g ∈ res := fun g hg => by
    simpa using (keyboth g hg 1 hone).1
  refine ⟨⟨hnd, hsub_H', hone, fun x hx y hy => ?_⟩, fun g => ⟨hsub_gen g, hgen_sub g⟩⟩
  exact ⟨hgen_sub _ ((genGroup seeds).mul_mem (hsub_gen x hx) (hsub_gen y hy)),
    hgen_sub _ ((genGroup seeds).inv_mem (hsub_gen x hx))⟩

theorem ExplicitSubgroup.le_of_subset {m : ℕ} {H_els L₁ L₂ : List (Perm (Fin m))}
    (h1 : ExplicitSubgroup H_els L₁) (h2 : ExplicitSubgroup H_els L₂)
    (hsub : ∀ x ∈ L₁, x ∈ L₂) : genGroup L₁ ≤ genGroup L₂ := by
  intro g hg
  rw [h2.mem_genGroup_iff]
  exact hsub g ((h1.mem_genGroup_iff g).1 hg)

theorem ExplicitSubgroup.card_dvd {m : ℕ} {H_els L₁ L₂ : List (Perm (Fin m))}
    (h1 : ExplicitSubgroup H_els L₁) (h2 : ExplicitSubgroup H_els L₂)
    (hsub : ∀ x ∈ L₁, x ∈ L₂) : L₁.length ∣ L₂.length := by
  rw [← h1.card_eq, ← h2.card_eq]
  exact Subgroup.card_dvd_of_le (h1.le_of_subset h2 hsub)

theorem ExplicitSubgroup.eq_of_subset_of_card_le {m : ℕ} {H_els L₁ L₂ : List (Perm (Fin m))}
    (h1 : ExplicitSubgroup H_els L₁) (h2 : ExplicitSubgroup H_els L₂)
    (hsub : ∀ x ∈ L₁, x ∈ L₂) (hlen : L₂.length ≤ L₁.length) :
    genGroup L₁ = genGroup L₂ ∧ ∀ x, x ∈ L₁ ↔ x ∈ L₂ := by
  have hfs : L₁.toFinset = L₂.toFinset := Finset.eq_of_subset_of_card_le
    (fun x hx => List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx)))
    (by rwa [List.toFinset_card_of_nodup h1.1, List.toFinset_card_of_nodup h2.1])
  have hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂ := fun x => by
    have := Finset.ext_iff.1 hfs x
    simpa [List.mem_toFinset] using this
  have hG : genGroup L₁ = genGroup L₂ := by
    ext g; rw [h1.mem_genGroup_iff, h2.mem_genGroup_iff, hiff]
  exact ⟨hG, hiff⟩

theorem explicitNormalClosure_spec {m : ℕ} {H_els seeds : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H_els H_els) (hs : ∀ s ∈ seeds, s ∈ H_els) :
    let res := explicitNormalClosure H_els seeds
    ExplicitSubgroup H_els res ∧
    (∀ s ∈ seeds, s ∈ res) ∧
    (∀ h ∈ H_els, ∀ x ∈ res, h * x * h⁻¹ ∈ res) ∧
    (∀ K : Subgroup (Perm (Fin m)),
      (∀ s ∈ seeds, s ∈ K) → (∀ h ∈ H_els, ∀ k ∈ K, h * k * h⁻¹ ∈ K) → genGroup res ≤ K) := by
  intro res
  set conjSeeds := H_els.flatMap fun h => seeds.map fun s => h * s * h⁻¹
  have hcs : ∀ c ∈ conjSeeds, c ∈ H_els := by
    intro c hc
    simp only [conjSeeds, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨h, hh, s, hsm, rfl⟩ := hc
    exact (hH.2.2.2 _ (hH.2.2.2 h hh s (hs s hsm)).1 h⁻¹ (hH.2.2.2 h hh h hh).2).1
  have hcl := explicitClosure_spec hH hcs
  have hres_eq : res = explicitClosure H_els.length conjSeeds := rfl
  rw [← hres_eq] at hcl
  have hs_sub : ∀ s ∈ seeds, s ∈ res := fun s hsm => by
    rw [hcl.2]
    exact mem_genGroup_of_mem (List.mem_flatMap.2
      ⟨1, hH.2.2.1, List.mem_map.2 ⟨s, hsm, by simp⟩⟩)
  have hnorm : ∀ h ∈ H_els, ∀ x ∈ res, h * x * h⁻¹ ∈ res := by
    intro h hh x hx
    rw [hcl.2] at hx ⊢
    unfold genGroup at hx
    induction hx using Subgroup.closure_induction with
    | mem c hc =>
      simp only [conjSeeds, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨h₀, hh₀, s, hsm, rfl⟩ := hc
      have hmul : h * (h₀ * s * h₀⁻¹) * h⁻¹ = (h * h₀) * s * (h * h₀)⁻¹ := by group
      rw [hmul]
      exact mem_genGroup_of_mem (List.mem_flatMap.2
        ⟨h * h₀, (hH.2.2.2 h hh h₀ hh₀).1, List.mem_map.2 ⟨s, hsm, rfl⟩⟩)
    | one => simp [(genGroup conjSeeds).one_mem]
    | mul a b _ _ iha ihb =>
      have hmul : h * (a * b) * h⁻¹ = (h * a * h⁻¹) * (h * b * h⁻¹) := by group
      rw [hmul]; exact (genGroup conjSeeds).mul_mem iha ihb
    | inv a _ iha =>
      have hinv : h * a⁻¹ * h⁻¹ = (h * a * h⁻¹)⁻¹ := by group
      rw [hinv]; exact (genGroup conjSeeds).inv_mem iha
  refine ⟨hcl.1, hs_sub, hnorm, fun K hKs hKnorm => ?_⟩
  rw [genGroup_le_iff]
  intro c hc
  rw [hcl.2] at hc
  unfold genGroup at hc
  induction hc using Subgroup.closure_induction with
  | mem y hy =>
    simp only [conjSeeds, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨h, hh, s, hsm, rfl⟩ := hy
    exact hKnorm h hh s (hKs s hsm)
  | one => exact K.one_mem
  | mul _ _ _ _ ha hb => exact K.mul_mem ha hb
  | inv _ _ ha => exact K.inv_mem ha

end ClosureTheory

section ChiefStepTheory

theorem pickMinClosure_spec {m : ℕ} (botEls : List (Perm (Fin m)))
    (cands : List (List (Perm (Fin m)))) (hcands : cands ≠ []) :
    pickMinClosure botEls cands ∈ cands ∧
    ∀ c ∈ cands, (pickMinClosure botEls cands).length ≤ c.length := by
  cases cands with
  | nil => exact absurd rfl hcands
  | cons a cs =>
    change cs.foldl (fun best cand => if cand.length < best.length then cand else best) a ∈ a :: cs ∧
      ∀ c ∈ a :: cs, (cs.foldl (fun best cand => if cand.length < best.length then cand else best) a).length ≤ c.length
    have hfold : ∀ (l : List (List (Perm (Fin m)))) (init : List (Perm (Fin m))),
        init ∈ a :: cs → (∀ z ∈ l, z ∈ a :: cs) →
        (l.foldl (fun best cand => if cand.length < best.length then cand else best) init ∈ a :: cs) ∧
        (l.foldl (fun best cand => if cand.length < best.length then cand else best) init).length ≤ init.length ∧
        (∀ z ∈ l, (l.foldl (fun best cand => if cand.length < best.length then cand else best) init).length ≤ z.length) := by
      intro l
      induction l with
      | nil => intro init hi _; exact ⟨hi, le_rfl, fun _ hz => by cases hz⟩
      | cons z zs ih =>
        intro init hi hzl
        simp only [List.foldl_cons]
        have hz_mem : z ∈ a :: cs := hzl z List.mem_cons_self
        have hzs_mem : ∀ w ∈ zs, w ∈ a :: cs := fun w hw => hzl w (List.mem_cons_of_mem _ hw)
        split_ifs with hlt
        · obtain ⟨h1, h2, h3⟩ := ih z hz_mem hzs_mem
          refine ⟨h1, h2.trans hlt.le, fun w hw => ?_⟩
          rcases List.mem_cons.1 hw with rfl | hw
          · exact h2
          · exact h3 w hw
        · obtain ⟨h1, h2, h3⟩ := ih init hi hzs_mem
          refine ⟨h1, h2, fun w hw => ?_⟩
          rcases List.mem_cons.1 hw with rfl | hw
          · omega
          · exact h3 w hw
    obtain ⟨h1, h2, h3⟩ := hfold cs a List.mem_cons_self (fun z hz => List.mem_cons_of_mem _ hz)
    refine ⟨h1, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h2
    · exact h3 c hc

private lemma coset_decomp_step {m : ℕ} {H_els curEls : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H_els H_els) (hcur : ExplicitSubgroup H_els curEls)
    {p : ℕ} (hp : p.Prime) {v : Perm (Fin m)} (hvH : v ∈ H_els) (hv_not : v ∉ curEls)
    (hvp : v ^ p ∈ curEls) (hcomm : ∀ u ∈ curEls, v * u * v⁻¹ ∈ curEls) :
    let nextEls := explicitClosure H_els.length (v :: curEls)
    ExplicitSubgroup H_els nextEls ∧
    (∀ u ∈ curEls, u ∈ nextEls) ∧ v ∈ nextEls ∧
    nextEls.length = p * curEls.length ∧
    ∀ g ∈ nextEls, ∃ (k : Fin p) (u : Perm (Fin m)), u ∈ curEls ∧ g = v ^ (k : ℕ) * u := by
  intro nextEls
  have hs : ∀ s ∈ (v :: curEls), s ∈ H_els := fun s hsm => by
    rcases List.mem_cons.1 hsm with rfl | hsm
    · exact hvH
    · exact hcur.2.1 s hsm
  have hcl := explicitClosure_spec hH hs
  have hnext_sub : ExplicitSubgroup H_els nextEls := hcl.1
  have hcur_sub : ∀ u ∈ curEls, u ∈ nextEls := fun u hu =>
    (hcl.2 u).2 (mem_genGroup_of_mem (List.mem_cons_of_mem _ hu))
  have hv_mem : v ∈ nextEls := (hcl.2 v).2 (mem_genGroup_of_mem List.mem_cons_self)
  have hvinv_conj : ∀ u ∈ curEls, v⁻¹ * u * v ∈ curEls := by
    intro u hu
    -- Use `v ^ p ∈ curEls` so `v⁻¹ = (v ^ (p - 1)) * (v ^ p)⁻¹`
    have hconj_pow : ∀ k : ℕ, ∀ w ∈ curEls, v ^ k * w * (v ^ k)⁻¹ ∈ curEls := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih =>
        intro w hw
        have hstep : v ^ (k + 1) * w * (v ^ (k + 1))⁻¹ =
            v * (v ^ k * w * (v ^ k)⁻¹) * v⁻¹ := by
          rw [pow_succ', mul_inv_rev]; group
        rw [hstep]
        exact hcomm _ (ih w hw)
    have hp1 : 1 ≤ p := hp.one_lt.le
    have h1 : v ^ p = v ^ (p - 1) * v := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ]
    have hvinv_eq : v⁻¹ = (v ^ p)⁻¹ * v ^ (p - 1) := by
      calc v⁻¹ = (v ^ (p - 1) * v)⁻¹ * v ^ (p - 1) := by rw [mul_inv_rev]; group
        _ = (v ^ p)⁻¹ * v ^ (p - 1) := by rw [h1]
    have h1p : v ^ (p - 1) * u * (v ^ (p - 1))⁻¹ ∈ curEls := hconj_pow (p - 1) u hu
    have h2 : (v ^ p)⁻¹ * (v ^ (p - 1) * u * (v ^ (p - 1))⁻¹) * v ^ p ∈ curEls :=
      (hcur.2.2.2 _ (hcur.2.2.2 _ (hcur.2.2.2 _ hvp _ hvp).2 _ h1p).1 _ hvp).1
    have h3 : v⁻¹ * u * v = (v ^ p)⁻¹ * (v ^ (p - 1) * u * (v ^ (p - 1))⁻¹) * v ^ p := by
      calc v⁻¹ * u * v = ((v ^ p)⁻¹ * v ^ (p - 1)) * u * v := by rw [hvinv_eq]
        _ = (v ^ p)⁻¹ * (v ^ (p - 1) * u * (v ^ (p - 1))⁻¹) * (v ^ (p - 1) * v) := by group
        _ = (v ^ p)⁻¹ * (v ^ (p - 1) * u * (v ^ (p - 1))⁻¹) * v ^ p := by rw [← h1]
    rwa [h3]
  have hpow_not : ∀ {d : ℕ}, 0 < d → d < p → v ^ d ∉ curEls := by
    intro d hd0 hdp hvd
    have hcop : Nat.Coprime d p := ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hd0 hdp)).symm
    have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p := by
      have h := Nat.gcd_eq_gcd_ab d p
      rw [hcop] at h
      simpa using h
    have hv_eq : v = (v ^ d) ^ Nat.gcdA d p * (v ^ p) ^ Nat.gcdB d p := by
      calc v = v ^ (1 : ℤ) := (zpow_one v).symm
        _ = v ^ ((d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p) := by rw [← hbez]
        _ = v ^ ((d : ℤ) * Nat.gcdA d p) * v ^ ((p : ℤ) * Nat.gcdB d p) := zpow_add _ _ _
        _ = (v ^ (d : ℤ)) ^ Nat.gcdA d p * (v ^ (p : ℤ)) ^ Nat.gcdB d p := by
            rw [zpow_mul, zpow_mul]
        _ = (v ^ d) ^ Nat.gcdA d p * (v ^ p) ^ Nat.gcdB d p := by rw [zpow_natCast, zpow_natCast]
    have hv_mem_cur : v ∈ genGroup curEls := by
      rw [hv_eq]
      exact (genGroup curEls).mul_mem
        ((genGroup curEls).zpow_mem ((hcur.mem_genGroup_iff _).2 hvd) _)
        ((genGroup curEls).zpow_mem ((hcur.mem_genGroup_iff _).2 hvp) _)
    exact hv_not ((hcur.mem_genGroup_iff v).1 hv_mem_cur)
  let S : Subgroup (Perm (Fin m)) :=
    { carrier := { g | ∃ (k : Fin p) (u : Perm (Fin m)), u ∈ curEls ∧ g = v ^ (k : ℕ) * u }
      one_mem' := ⟨⟨0, hp.pos⟩, 1, hcur.2.2.1, by simp⟩
      mul_mem' := by
        rintro a b ⟨ka, ua, hua, rfl⟩ ⟨kb, ub, hub, rfl⟩
        have hkb_conj : ∀ k : ℕ, ∀ w ∈ curEls, ∃ w' ∈ curEls, w * v ^ k = v ^ k * w' := by
          intro k
          induction k with
          | zero => intro w hw; exact ⟨w, hw, by simp⟩
          | succ k ih =>
            intro w hw
            obtain ⟨w', hw', hstep⟩ := ih w hw
            have hw'' : v⁻¹ * w' * v ∈ curEls := hvinv_conj w' hw'
            refine ⟨v⁻¹ * w' * v, hw'', ?_⟩
            calc w * v ^ (k + 1) = (w * v ^ k) * v := by rw [pow_succ, ← mul_assoc]
              _ = (v ^ k * w') * v := by rw [hstep]
              _ = v ^ k * v * (v⁻¹ * w' * v) := by group
              _ = v ^ (k + 1) * (v⁻¹ * w' * v) := by rw [pow_succ]
        obtain ⟨ua', hua', heq_swap⟩ := hkb_conj (kb : ℕ) ua hua
        have hsum : (ka : ℕ) + (kb : ℕ) = (ka + kb : ℕ) := rfl
        by_cases hlt : (ka : ℕ) + (kb : ℕ) < p
        · refine ⟨⟨ka + kb, hlt⟩, ua' * ub, (hcur.2.2.2 _ hua' _ hub).1, ?_⟩
          calc (v ^ (ka : ℕ) * ua) * (v ^ (kb : ℕ) * ub)
              = v ^ (ka : ℕ) * (ua * v ^ (kb : ℕ)) * ub := by group
            _ = v ^ (ka : ℕ) * (v ^ (kb : ℕ) * ua') * ub := by rw [heq_swap]
            _ = v ^ ((ka : ℕ) + (kb : ℕ)) * (ua' * ub) := by rw [pow_add]; group
        · have hsub_lt : (ka : ℕ) + (kb : ℕ) - p < p := by omega
          have hadd : (ka : ℕ) + (kb : ℕ) = p + ((ka : ℕ) + (kb : ℕ) - p) := by omega
          have hconj_r : ∀ k : ℕ, ∀ w ∈ curEls, ∃ w' ∈ curEls, w * v ^ k = v ^ k * w' := hkb_conj
          obtain ⟨w_p, hwp, heq_p⟩ := hconj_r ((ka : ℕ) + (kb : ℕ) - p) (v ^ p) hvp
          refine ⟨⟨(ka : ℕ) + (kb : ℕ) - p, hsub_lt⟩, w_p * (ua' * ub),
            (hcur.2.2.2 _ hwp _ (hcur.2.2.2 _ hua' _ hub).1).1, ?_⟩
          calc (v ^ (ka : ℕ) * ua) * (v ^ (kb : ℕ) * ub)
              = v ^ (ka : ℕ) * (v ^ (kb : ℕ) * ua') * ub := by
                  calc (v ^ (ka : ℕ) * ua) * (v ^ (kb : ℕ) * ub)
                      = v ^ (ka : ℕ) * (ua * v ^ (kb : ℕ)) * ub := by group
                    _ = v ^ (ka : ℕ) * (v ^ (kb : ℕ) * ua') * ub := by rw [heq_swap]
            _ = v ^ ((ka : ℕ) + (kb : ℕ)) * (ua' * ub) := by rw [pow_add]; group
            _ = (v ^ p * v ^ ((ka : ℕ) + (kb : ℕ) - p)) * (ua' * ub) := by
                conv_lhs => rw [hadd, pow_add]
            _ = (v ^ ((ka : ℕ) + (kb : ℕ) - p) * w_p) * (ua' * ub) := by rw [heq_p]
            _ = v ^ ((ka : ℕ) + (kb : ℕ) - p) * (w_p * (ua' * ub)) := by group
      inv_mem' := by
        rintro a ⟨ka, ua, hua, rfl⟩
        by_cases hk0 : (ka : ℕ) = 0
        · refine ⟨⟨0, hp.pos⟩, ua⁻¹, (hcur.2.2.2 _ hua _ hua).2, ?_⟩
          simp [hk0]
        · have hklt : p - (ka : ℕ) < p := by omega
          have hadd : (ka : ℕ) + (p - (ka : ℕ)) = p := by omega
          have hvk_eq : (v ^ (ka : ℕ))⁻¹ = v ^ (p - (ka : ℕ)) * (v ^ p)⁻¹ := by
            have hmul : v ^ (ka : ℕ) * v ^ (p - (ka : ℕ)) = v ^ p := by rw [← pow_add, hadd]
            calc (v ^ (ka : ℕ))⁻¹ = (v ^ (ka : ℕ))⁻¹ * (v ^ (ka : ℕ) * v ^ (p - (ka : ℕ))) * (v ^ p)⁻¹ := by
                  rw [hmul]; group
              _ = v ^ (p - (ka : ℕ)) * (v ^ p)⁻¹ := by group
          set hw_elt := ua⁻¹ * (v ^ p)⁻¹
          have hw : hw_elt ∈ curEls :=
            (hcur.2.2.2 _ (hcur.2.2.2 _ hua _ hua).2 _ (hcur.2.2.2 _ hvp _ hvp).2).1
          obtain ⟨w', hw', heq⟩ := by
            have hstep := fun (k : ℕ) => fun (w : Perm (Fin m)) (hwm : w ∈ curEls) =>
              show ∃ w' ∈ curEls, w * v ^ k = v ^ k * w' from by
                induction k with
                | zero => exact ⟨w, hwm, by simp⟩
                | succ k ih =>
                  have _ := ih
                  have hki : ∀ j : ℕ, ∀ z ∈ curEls, (v ^ j)⁻¹ * z * v ^ j ∈ curEls := by
                    intro j
                    induction j with
                    | zero => intro z hz; simpa using hz
                    | succ j ihj =>
                      intro z hz
                      have hs : (v ^ (j + 1))⁻¹ * z * v ^ (j + 1) =
                          v⁻¹ * ((v ^ j)⁻¹ * z * v ^ j) * v := by
                        rw [pow_succ, mul_inv_rev]; group
                      rw [hs]; exact hvinv_conj _ (ihj z hz)
                  exact ⟨(v ^ (k + 1))⁻¹ * w * v ^ (k + 1), hki (k + 1) w hwm, by group⟩
            exact hstep (p - (ka : ℕ)) hw_elt hw
          refine ⟨⟨p - (ka : ℕ), hklt⟩, w', hw', ?_⟩
          calc (v ^ (ka : ℕ) * ua)⁻¹ = ua⁻¹ * (v ^ (ka : ℕ))⁻¹ := mul_inv_rev _ _
            _ = (ua⁻¹ * (v ^ p)⁻¹) * (v ^ p * v ^ (p - (ka : ℕ)) * (v ^ p)⁻¹) := by
                rw [hvk_eq]; group
            _ = hw_elt * v ^ (p - (ka : ℕ)) := by simp only [hw_elt]; group
            _ = v ^ (p - (ka : ℕ)) * w' := heq }
  have hS_eq : genGroup nextEls = S := by
    apply le_antisymm
    · rw [genGroup_le_iff]
      intro g hg
      have hg' : g ∈ genGroup (v :: curEls) := (hcl.2 g).1 hg
      clear hg
      unfold genGroup at hg'
      induction hg' using Subgroup.closure_induction with
      | mem s hs' =>
        rcases List.mem_cons.1 hs' with rfl | hs'
        · exact ⟨⟨1 % p, Nat.mod_lt 1 hp.pos⟩, 1, hcur.2.2.1, by
            simp [Nat.mod_eq_of_lt hp.one_lt]⟩
        · exact ⟨⟨0, hp.pos⟩, s, hs', by simp⟩
      | one => exact S.one_mem
      | mul _ _ _ _ ha hb => exact S.mul_mem ha hb
      | inv _ _ ha => exact S.inv_mem ha
    · rintro g ⟨k, u, hu, rfl⟩
      exact (hnext_sub.mem_genGroup_iff _).2 ((hcl.2 _).2 ((genGroup (v :: curEls)).mul_mem
        ((genGroup (v :: curEls)).pow_mem (mem_genGroup_of_mem List.mem_cons_self) _)
        (mem_genGroup_of_mem (List.mem_cons_of_mem _ hu))))
  have hbij : Function.Bijective (fun pr : Fin p × { u : Perm (Fin m) // u ∈ curEls } =>
      (⟨v ^ (pr.1 : ℕ) * pr.2.1, by
        have hgS : v ^ (pr.1 : ℕ) * pr.2.1 ∈ S := ⟨pr.1, pr.2.1, pr.2.2, rfl⟩
        rw [← hS_eq, hnext_sub.mem_genGroup_iff] at hgS
        exact hgS⟩ : { g : Perm (Fin m) // g ∈ nextEls })) := by
    constructor
    · rintro ⟨k₁, u₁, hu₁⟩ ⟨k₂, u₂, hu₂⟩ heq
      have hval : v ^ (k₁ : ℕ) * u₁ = v ^ (k₂ : ℕ) * u₂ := congrArg Subtype.val heq
      by_cases hk : (k₁ : ℕ) = (k₂ : ℕ)
      · have hk' : k₁ = k₂ := Fin.ext hk
        subst hk'
        have hu' : u₁ = u₂ := mul_left_cancel hval
        exact Prod.ext rfl (Subtype.ext hu')
      · exfalso
        rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq' | hgt
        · have hsub : v ^ ((k₂ : ℕ) - (k₁ : ℕ)) ∈ curEls := by
            have heq2 : v ^ ((k₂ : ℕ) - (k₁ : ℕ)) = u₁ * u₂⁻¹ := by
              have ha : (k₁ : ℕ) + ((k₂ : ℕ) - (k₁ : ℕ)) = (k₂ : ℕ) := by omega
              calc v ^ ((k₂ : ℕ) - (k₁ : ℕ))
                  = (v ^ (k₁ : ℕ))⁻¹ * v ^ ((k₁ : ℕ) + ((k₂ : ℕ) - (k₁ : ℕ))) := by
                      rw [pow_add]; group
                _ = (v ^ (k₁ : ℕ))⁻¹ * (v ^ (k₂ : ℕ) * u₂) * u₂⁻¹ := by rw [ha]; group
                _ = (v ^ (k₁ : ℕ))⁻¹ * (v ^ (k₁ : ℕ) * u₁) * u₂⁻¹ := by rw [hval]
                _ = u₁ * u₂⁻¹ := by group
            rw [heq2]
            exact (hcur.2.2.2 _ hu₁ _ (hcur.2.2.2 _ hu₂ _ hu₂).2).1
          exact hpow_not (by omega) (by omega) hsub
        · exact hk heq'
        · have hsub : v ^ ((k₁ : ℕ) - (k₂ : ℕ)) ∈ curEls := by
            have heq2 : v ^ ((k₁ : ℕ) - (k₂ : ℕ)) = u₂ * u₁⁻¹ := by
              have ha : (k₂ : ℕ) + ((k₁ : ℕ) - (k₂ : ℕ)) = (k₁ : ℕ) := by omega
              calc v ^ ((k₁ : ℕ) - (k₂ : ℕ))
                  = (v ^ (k₂ : ℕ))⁻¹ * v ^ ((k₂ : ℕ) + ((k₁ : ℕ) - (k₂ : ℕ))) := by
                      rw [pow_add]; group
                _ = (v ^ (k₂ : ℕ))⁻¹ * (v ^ (k₁ : ℕ) * u₁) * u₁⁻¹ := by rw [ha]; group
                _ = (v ^ (k₂ : ℕ))⁻¹ * (v ^ (k₂ : ℕ) * u₂) * u₁⁻¹ := by rw [hval]
                _ = u₂ * u₁⁻¹ := by group
            rw [heq2]
            exact (hcur.2.2.2 _ hu₂ _ (hcur.2.2.2 _ hu₁ _ hu₁).2).1
          exact hpow_not (by omega) (by omega) hsub
    · rintro ⟨g, hg⟩
      have hgS : g ∈ genGroup nextEls := (hnext_sub.mem_genGroup_iff g).2 hg
      rw [hS_eq] at hgS
      obtain ⟨k, u, hu, rfl⟩ := hgS
      exact ⟨(k, ⟨u, hu⟩), rfl⟩
  have hcard_eq : p * curEls.length = nextEls.length := by
    have hc := Fintype.card_of_bijective hbij
    rw [Fintype.card_prod, Fintype.card_fin] at hc
    have hcur_c : Fintype.card { u : Perm (Fin m) // u ∈ curEls } = curEls.length := by
      have h1 : Fintype.card { u : Perm (Fin m) // u ∈ curEls } = Nat.card (genGroup curEls) := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (hcur.mem_genGroup_iff x).symm)
      rw [h1, hcur.card_eq]
    have hnext_c : Fintype.card { g : Perm (Fin m) // g ∈ nextEls } = nextEls.length := by
      have h1 : Fintype.card { g : Perm (Fin m) // g ∈ nextEls } = Nat.card (genGroup nextEls) := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (hnext_sub.mem_genGroup_iff x).symm)
      rw [h1, hnext_sub.card_eq]
    rw [hcur_c, hnext_c] at hc
    exact hc
  refine ⟨hnext_sub, hcur_sub, hv_mem, hcard_eq.symm, fun g hg => ?_⟩
  have hgS : g ∈ genGroup nextEls := (hnext_sub.mem_genGroup_iff g).2 hg
  rw [hS_eq] at hgS
  exact hgS

/-- Full specification of an explicit abelian chief factor `N_{j-1} / N_j`. -/
def ExplicitAbelianStepSpec {m : ℕ} (_H_els : List (Perm (Fin m)))
    (topEls botEls : List (Perm (Fin m))) (p : ℕ) (basis : List (Perm (Fin m))) : Prop :=
  p.Prime ∧
  p ≤ topEls.length ∧
  basis ≠ [] ∧
  basis.Nodup ∧
  (∀ v ∈ basis, v ∈ topEls) ∧
  (∀ a ∈ topEls, ∀ b ∈ topEls, a * b * a⁻¹ * b⁻¹ ∈ botEls) ∧
  (∀ a ∈ topEls, a ^ p ∈ botEls) ∧
  topEls.length = p ^ basis.length * botEls.length ∧
  genGroup (basis ++ botEls) = genGroup topEls ∧
  (∀ g ∈ genGroup topEls, ∃ (cs : List ℕ) (u : Perm (Fin m)), u ∈ botEls ∧
    cs.length = basis.length ∧ (∀ c ∈ cs, c < p) ∧
    g = (basis.zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u) ∧
  (∀ (cs : List ℕ) (u : Perm (Fin m)), u ∈ botEls → cs.length = basis.length → (∀ c ∈ cs, c < p) →
    ((basis.zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u ∈ botEls ↔
      ∀ c ∈ cs, c = 0))

/-- Full specification of an explicit nonabelian chief factor `N_{j-1} / N_j ≃ T^e`. -/
def ExplicitNonabelianStepSpec {m : ℕ} (H_els : List (Perm (Fin m)))
    (topEls botEls : List (Perm (Fin m))) (simpleFactors : List (List (Perm (Fin m)))) : Prop :=
  (∃ a ∈ topEls, ∃ b ∈ topEls, a * b * a⁻¹ * b⁻¹ ∉ botEls) ∧
  simpleFactors ≠ [] ∧
  (∀ T_a ∈ simpleFactors, ExplicitSubgroup H_els T_a ∧
    (∀ b ∈ botEls, b ∈ T_a) ∧ (∀ t ∈ T_a, t ∈ topEls) ∧
    botEls.length < T_a.length ∧
    (∀ g ∈ topEls, ∀ t ∈ T_a, g * t * g⁻¹ ∈ T_a)) ∧
  (∀ (a b : Fin simpleFactors.length), a ≠ b →
    ∀ x ∈ simpleFactors[a], ∀ y ∈ simpleFactors[b], x * y * x⁻¹ * y⁻¹ ∈ botEls) ∧
  (∀ (a b : Fin simpleFactors.length), a ≠ b →
    ∀ x ∈ simpleFactors[a], x ∈ simpleFactors[b] → x ∈ botEls) ∧
  (∀ (h : Perm (Fin m)), h ∈ H_els → ∀ a : Fin simpleFactors.length,
    ∃ b : Fin simpleFactors.length, ∀ t, h * t * h⁻¹ ∈ simpleFactors[b] ↔ t ∈ simpleFactors[a]) ∧
  (∀ b : Fin simpleFactors.length, ∃ h ∈ H_els,
    ∀ t, h * t * h⁻¹ ∈ simpleFactors[b] ↔ t ∈ simpleFactors[0]'(Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)) ∧
  (∀ (K : Subgroup (Perm (Fin m))) (a : Fin simpleFactors.length),
    genGroup botEls ≤ K → K ≤ genGroup simpleFactors[a] →
    (∀ t ∈ simpleFactors[a], ∀ k ∈ K, t * k * t⁻¹ ∈ K) →
    K = genGroup botEls ∨ K = genGroup simpleFactors[a]) ∧
  (⨆ a : Fin simpleFactors.length, genGroup simpleFactors[a] = genGroup topEls) ∧
  (∀ a : Fin simpleFactors.length,
    genGroup simpleFactors[a] ⊓ (genGroup botEls ⊔ ⨆ b : { b : Fin simpleFactors.length // b ≠ a },
      genGroup simpleFactors[b.1]) = genGroup botEls) ∧
  (⨅ a : Fin simpleFactors.length, (genGroup botEls ⊔ ⨆ b : { b : Fin simpleFactors.length // b ≠ a },
      genGroup simpleFactors[b.1]) = genGroup botEls)

/-- Full invariant of a single chief step `(topEls, botEls, kind)`. -/
def ExplicitChiefStepSpec {m : ℕ} (H_els : List (Perm (Fin m))) (st : ExplicitChiefStep m) : Prop :=
  ExplicitSubgroup H_els st.topEls ∧
  ExplicitSubgroup H_els st.botEls ∧
  (∀ b ∈ st.botEls, b ∈ st.topEls) ∧
  st.botEls.length < st.topEls.length ∧
  (∀ h ∈ H_els, ∀ g ∈ st.topEls, h * g * h⁻¹ ∈ st.topEls) ∧
  (∀ h ∈ H_els, ∀ g ∈ st.botEls, h * g * h⁻¹ ∈ st.botEls) ∧
  (∀ K : Subgroup (Perm (Fin m)),
    genGroup st.botEls ≤ K → K ≤ genGroup st.topEls →
    (∀ h ∈ H_els, ∀ k ∈ K, h * k * h⁻¹ ∈ K) →
    K = genGroup st.botEls ∨ K = genGroup st.topEls) ∧
  match st.kind with
  | .abelian p basis => ExplicitAbelianStepSpec H_els st.topEls st.botEls p basis
  | .nonabelian simpleFactors =>
    ExplicitNonabelianStepSpec H_els st.topEls st.botEls simpleFactors

theorem normal_of_list_comm {m : ℕ} {H_els T_els : List (Perm (Fin m))}
    (hT : ExplicitSubgroup H_els T_els) (hnorm : ∀ h ∈ H_els, ∀ t ∈ T_els, h * t * h⁻¹ ∈ T_els) :
    ∀ h ∈ genGroup H_els, ∀ t ∈ genGroup T_els, h * t * h⁻¹ ∈ genGroup T_els := by
  intro h hh t ht
  rw [hT.mem_genGroup_iff] at ht ⊢
  unfold genGroup at hh
  induction hh using Subgroup.closure_induction generalizing t with
  | mem x hx => exact hnorm x hx t ht
  | one => simpa using ht
  | mul a b _ _ iha ihb =>
    have hm : a * b * t * (a * b)⁻¹ = a * (b * t * b⁻¹) * a⁻¹ := by group
    rw [hm]; exact iha _ (ihb t ht)
  | inv a ha iha =>
    -- Prove conjugation invariance for `a⁻¹` directly by finite order of `a`
    have hpow : ∀ k : ℕ, a ^ k * t * (a ^ k)⁻¹ ∈ genGroup T_els := by
      intro k
      induction k with
      | zero => simpa using (hT.mem_genGroup_iff _).2 ht
      | succ k ihk =>
        have hstep : a ^ (k + 1) * t * (a ^ (k + 1))⁻¹ = a * (a ^ k * t * (a ^ k)⁻¹) * a⁻¹ := by
          rw [pow_succ', mul_inv_rev]; group
        rw [hstep]
        exact (hT.mem_genGroup_iff _).2 (iha _ ((hT.mem_genGroup_iff _).1 ihk))
    have hord : 0 < orderOf a := orderOf_pos a
    have ha_inv : a⁻¹ = a ^ (orderOf a - 1) := by
      have h1 := pow_orderOf_eq_one a
      rw [← Nat.sub_add_cancel hord, pow_succ'] at h1
      exact inv_eq_of_mul_eq_one_right h1
    have ht_res := hpow (orderOf a - 1)
    rw [← ha_inv, inv_inv] at ht_res
    exact (hT.mem_genGroup_iff _).1 ht_res

theorem perm_conj_subgroup {m : ℕ} (h : Perm (Fin m)) {H_els L : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H_els H_els) (hh : h ∈ H_els)
    (hL : ExplicitSubgroup H_els L) :
    ExplicitSubgroup H_els (L.map fun t => h * t * h⁻¹) ∧
    (∀ t, h * t * h⁻¹ ∈ (L.map fun t => h * t * h⁻¹) ↔ t ∈ L) := by
  have hinj : Function.Injective (fun t : Perm (Fin m) => h * t * h⁻¹) := fun t₁ t₂ heq => by
    have h1 := congrArg (fun x => h⁻¹ * x * h) heq
    simpa [mul_assoc] using h1
  have hiff : ∀ t, h * t * h⁻¹ ∈ (L.map fun t => h * t * h⁻¹) ↔ t ∈ L := fun t => by
    rw [List.mem_map]
    exact ⟨fun ⟨s, hs, hst⟩ => hinj hst ▸ hs, fun ht => ⟨t, ht, rfl⟩⟩
  refine ⟨⟨hL.1.map hinj, ?_, ?_, ?_⟩, hiff⟩
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact (hH.2.2.2 _ (hH.2.2.2 h hh t (hL.2.1 t ht)).1 _ (hH.2.2.2 h hh h hh).2).1
  · rw [List.mem_map]; exact ⟨1, hL.2.2.1, by simp⟩
  · intro x hx y hy
    rw [List.mem_map] at hx hy
    obtain ⟨t₁, ht₁, rfl⟩ := hx
    obtain ⟨t₂, ht₂, rfl⟩ := hy
    have hmul : (h * t₁ * h⁻¹) * (h * t₂ * h⁻¹) = h * (t₁ * t₂) * h⁻¹ := by group
    have hinv : (h * t₁ * h⁻¹)⁻¹ = h * t₁⁻¹ * h⁻¹ := by group
    exact ⟨hmul ▸ List.mem_map.2 ⟨_, (hL.2.2.2 t₁ ht₁ t₂ ht₂).1, rfl⟩,
      hinv ▸ List.mem_map.2 ⟨_, (hL.2.2.2 t₁ ht₁ t₁ ht₁).2, rfl⟩⟩

private lemma greedyModBasis_monotone {m : ℕ} {H_els : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H_els H_els) (xs : List (Perm (Fin m)))
    (hxs : ∀ x ∈ xs, x ∈ H_els) (basis curEls : List (Perm (Fin m)))
    (hcur : ExplicitSubgroup H_els curEls) :
    ∀ u ∈ curEls, u ∈ (xs.foldl (fun (st : List (Perm (Fin m)) × List (Perm (Fin m))) x =>
      if x ∈ st.2 then st
      else (st.1 ++ [x], explicitClosure H_els.length (x :: st.2))) (basis, curEls)).2 := by
  induction xs generalizing basis curEls with
  | nil => intro u hu; exact hu
  | cons x xs ih =>
    intro u hu
    have hxH : x ∈ H_els := hxs x List.mem_cons_self
    have hxsH : ∀ y ∈ xs, y ∈ H_els := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons]
    split_ifs
    · exact ih hxsH basis curEls hcur u hu
    · have hs : ∀ s ∈ x :: curEls, s ∈ H_els := fun s hm => by
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hxH
        · exact hcur.2.1 s hm
      have hcl := explicitClosure_spec hH hs
      have hu' : u ∈ explicitClosure H_els.length (x :: curEls) :=
        (hcl.2 u).2 (mem_genGroup_of_mem (List.mem_cons_of_mem _ hu))
      exact ih hxsH _ _ hcl.1 u hu'

private lemma basisZip_append_snoc {m : ℕ} (basis : List (Perm (Fin m))) (v : Perm (Fin m))
    (cs : List ℕ) (k : ℕ) (hlen : cs.length = basis.length) :
    ((basis ++ [v]).zip (cs ++ [k])).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 =
      (basis.zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * v ^ k := by
  rw [List.zip_append hlen.symm, List.foldl_append, List.zip_cons_cons, List.zip_nil_left,
    List.foldl_cons, List.foldl_nil]

private lemma basisZip_mem_genGroup {m : ℕ} (basis botEls : List (Perm (Fin m)))
    (cs : List ℕ) (u : Perm (Fin m)) (hu : u ∈ botEls) :
    (basis.zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u ∈ genGroup (basis ++ botEls) := by
  have hfold : ∀ (l : List (Perm (Fin m) × ℕ)) (init : Perm (Fin m)),
      init ∈ genGroup (basis ++ botEls) →
      (∀ pr ∈ l, pr.1 ∈ basis) →
      l.foldl (fun acc pr => acc * pr.1 ^ pr.2) init ∈ genGroup (basis ++ botEls) := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons pr l ih =>
      intro init hi hl
      simp only [List.foldl_cons]
      refine ih _ ((genGroup (basis ++ botEls)).mul_mem hi
        ((genGroup (basis ++ botEls)).pow_mem
          (mem_genGroup_of_mem (List.mem_append_left _ (hl pr List.mem_cons_self))) _))
        fun q hq => hl q (List.mem_cons_of_mem _ hq)
  refine (genGroup (basis ++ botEls)).mul_mem ?_ (mem_genGroup_of_mem (List.mem_append_right _ hu))
  exact hfold (basis.zip cs) 1 (genGroup (basis ++ botEls)).one_mem fun pr hpr =>
    (List.of_mem_zip hpr).1

theorem greedyModBasis_spec {m : ℕ} {H_els topEls botEls : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H_els H_els)
    (htop : ExplicitSubgroup H_els topEls) (hbot : ExplicitSubgroup H_els botEls)
    (hbsub : ∀ b ∈ botEls, b ∈ topEls) (hblt : botEls.length < topEls.length)
    {p : ℕ} (hp : p.Prime)
    (hab : ∀ a ∈ topEls, ∀ b ∈ topEls, a * b * a⁻¹ * b⁻¹ ∈ botEls)
    (hpow : ∀ a ∈ topEls, a ^ p ∈ botEls) :
    let basis := greedyModBasis H_els.length topEls botEls
    basis ≠ [] ∧ basis.Nodup ∧ (∀ v ∈ basis, v ∈ topEls) ∧
    topEls.length = p ^ basis.length * botEls.length ∧
    genGroup (basis ++ botEls) = genGroup topEls ∧
    (∀ g ∈ genGroup topEls, ∃ (cs : List ℕ) (u : Perm (Fin m)), u ∈ botEls ∧
      cs.length = basis.length ∧ (∀ c ∈ cs, c < p) ∧
      g = (basis.zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u) ∧
    (∀ (cs : List ℕ) (u : Perm (Fin m)), u ∈ botEls → cs.length = basis.length → (∀ c ∈ cs, c < p) →
      ((basis.zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u ∈ botEls ↔
        ∀ c ∈ cs, c = 0)) := by
  have hfold : ∀ (xs : List (Perm (Fin m))) (basis curEls : List (Perm (Fin m))),
      (∀ x ∈ xs, x ∈ topEls) →
      basis.Nodup → (∀ v ∈ basis, v ∈ topEls) →
      ExplicitSubgroup H_els curEls →
      (∀ b ∈ botEls, b ∈ curEls) → (∀ c ∈ curEls, c ∈ topEls) →
      curEls.length = p ^ basis.length * botEls.length →
      genGroup (basis ++ botEls) = genGroup curEls →
      (∀ g ∈ curEls, ∃ (cs : List ℕ) (u : Perm (Fin m)), u ∈ botEls ∧
        cs.length = basis.length ∧ (∀ c ∈ cs, c < p) ∧
        g = (basis.zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u) →
      (∀ (cs : List ℕ) (u : Perm (Fin m)), u ∈ botEls → cs.length = basis.length → (∀ c ∈ cs, c < p) →
        ((basis.zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u ∈ botEls ↔
          ∀ c ∈ cs, c = 0)) →
      let res := xs.foldl (fun (st : List (Perm (Fin m)) × List (Perm (Fin m))) x =>
        if x ∈ st.2 then st
        else (st.1 ++ [x], explicitClosure H_els.length (x :: st.2))) (basis, curEls)
      res.1.Nodup ∧ (∀ v ∈ res.1, v ∈ topEls) ∧
      ExplicitSubgroup H_els res.2 ∧
      (∀ b ∈ botEls, b ∈ res.2) ∧ (∀ c ∈ res.2, c ∈ topEls) ∧
      (∀ x ∈ xs, x ∈ res.2) ∧
      res.2.length = p ^ res.1.length * botEls.length ∧
      genGroup (res.1 ++ botEls) = genGroup res.2 ∧
      (∀ g ∈ res.2, ∃ (cs : List ℕ) (u : Perm (Fin m)), u ∈ botEls ∧
        cs.length = res.1.length ∧ (∀ c ∈ cs, c < p) ∧
        g = (res.1.zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u) ∧
      (∀ (cs : List ℕ) (u : Perm (Fin m)), u ∈ botEls → cs.length = res.1.length → (∀ c ∈ cs, c < p) →
        ((res.1.zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u ∈ botEls ↔
          ∀ c ∈ cs, c = 0)) := by
    intro xs
    induction xs with
    | nil =>
      intro basis curEls _ hnd hbtop hcur hbc hct hlen hgen hrep huniq
      refine ⟨hnd, hbtop, hcur, hbc, hct, (fun _ hx => by cases hx), hlen, hgen, hrep, huniq⟩
    | cons x xs ih =>
      intro basis curEls hxs hnd hbtop hcur hbc hct hlen hgen hrep huniq
      have hx_top : x ∈ topEls := hxs x List.mem_cons_self
      have hxs_top : ∀ y ∈ xs, y ∈ topEls := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hxs_H : ∀ y ∈ xs, y ∈ H_els := fun y hy => htop.2.1 y (hxs_top y hy)
      simp only [List.foldl_cons]
      split_ifs with hxin
      · obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ :=
          ih basis curEls hxs_top hnd hbtop hcur hbc hct hlen hgen hrep huniq
        refine ⟨o1, o2, o3, o4, o5, fun y hy => ?_, o7, o8, o9, o10⟩
        rcases List.mem_cons.1 hy with hxy | hy
        · rw [hxy]; exact greedyModBasis_monotone hH xs hxs_H basis curEls hcur x hxin
        · exact o6 y hy
      · have hxH : x ∈ H_els := htop.2.1 x hx_top
        have hx_p : x ^ p ∈ curEls := hbc _ (hpow x hx_top)
        have hcomm : ∀ u ∈ curEls, x * u * x⁻¹ ∈ curEls := fun u hu => by
          have hu_top : u ∈ topEls := hct u hu
          have hcm : x * u * x⁻¹ * u⁻¹ ∈ botEls := hab x hx_top u hu_top
          have hcm' : x * u * x⁻¹ * u⁻¹ ∈ curEls := hbc _ hcm
          have heq : x * u * x⁻¹ = (x * u * x⁻¹ * u⁻¹) * u := by group
          rw [heq]; exact (hcur.2.2.2 _ hcm' _ hu).1
        obtain ⟨hnext_sub, hcur_next, hx_next, hnext_len, hnext_decomp⟩ :=
          coset_decomp_step hH hcur hp hxH hxin hx_p hcomm
        have hbx_not : x ∉ basis := fun hxb =>
          hxin ((hcur.mem_genGroup_iff x).1 (hgen ▸ mem_genGroup_of_mem (List.mem_append_left _ hxb)))
        have hnd' : (basis ++ [x]).Nodup :=
          hnd.append (List.nodup_singleton x) (fun z hz hzx => by
            rw [List.mem_singleton] at hzx; subst hzx; exact hbx_not hz)
        have hbtop' : ∀ v ∈ basis ++ [x], v ∈ topEls := fun v hv => by
          rw [List.mem_append, List.mem_singleton] at hv
          rcases hv with hv | rfl <;> [exact hbtop v hv; exact hx_top]
        have hbc' : ∀ b ∈ botEls, b ∈ explicitClosure H_els.length (x :: curEls) :=
          fun b hb => hcur_next b (hbc b hb)
        have hct' : ∀ c ∈ explicitClosure H_els.length (x :: curEls), c ∈ topEls := by
          intro c hc
          have hcl := explicitClosure_spec hH (fun s hs => by
            rcases List.mem_cons.1 hs with rfl | hs <;> [exact hxH; exact htop.2.1 s (hct s hs)])
          have hcG : c ∈ genGroup (x :: curEls) := (hcl.2 c).1 hc
          have hle : genGroup (x :: curEls) ≤ genGroup topEls := by
            rw [genGroup_le_iff]; intro s hs
            rcases List.mem_cons.1 hs with rfl | hs
            · exact (htop.mem_genGroup_iff _).2 hx_top
            · exact (htop.mem_genGroup_iff _).2 (hct s hs)
          exact (htop.mem_genGroup_iff c).1 (hle hcG)
        have hlen' : (explicitClosure H_els.length (x :: curEls)).length =
            p ^ (basis ++ [x]).length * botEls.length := by
          rw [hnext_len, hlen, List.length_append, List.length_singleton, pow_succ']
          ring
        have hgen' : genGroup ((basis ++ [x]) ++ botEls) =
            genGroup (explicitClosure H_els.length (x :: curEls)) := by
          have hs : ∀ s ∈ x :: curEls, s ∈ H_els := fun s hm => by
            rcases List.mem_cons.1 hm with rfl | hm <;> [exact hxH; exact htop.2.1 s (hct s hm)]
          have hcl := explicitClosure_spec hH hs
          apply le_antisymm
          · rw [genGroup_le_iff]; intro s hm
            rw [hcl.1.mem_genGroup_iff s, hcl.2 s]
            rcases List.mem_append.1 hm with hm | hm
            · rcases List.mem_append.1 hm with hm | hm
              · have hs1 : s ∈ genGroup (basis ++ botEls) :=
                  mem_genGroup_of_mem (List.mem_append_left _ hm)
                rw [hgen, hcur.mem_genGroup_iff] at hs1
                exact mem_genGroup_of_mem (List.mem_cons_of_mem _ hs1)
              · rw [List.mem_singleton.1 hm]; exact mem_genGroup_of_mem List.mem_cons_self
            · exact mem_genGroup_of_mem (List.mem_cons_of_mem _ (hbc s hm))
          · rw [genGroup_le_iff]; intro s hm
            have hsG : s ∈ genGroup (x :: curEls) := (hcl.2 s).1 hm
            have hle : genGroup (x :: curEls) ≤ genGroup ((basis ++ [x]) ++ botEls) := by
              rw [genGroup_le_iff]; intro t htm
              rcases List.mem_cons.1 htm with rfl | htm
              · exact mem_genGroup_of_mem (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
              · have htG : t ∈ genGroup curEls := (hcur.mem_genGroup_iff t).2 htm
                rw [← hgen] at htG
                have hle2 : genGroup (basis ++ botEls) ≤ genGroup ((basis ++ [x]) ++ botEls) := by
                  rw [genGroup_le_iff]; intro z hz
                  rcases List.mem_append.1 hz with hz | hz
                  · exact mem_genGroup_of_mem (List.mem_append_left _ (List.mem_append_left _ hz))
                  · exact mem_genGroup_of_mem (List.mem_append_right _ hz)
                exact hle2 htG
            exact hle hsG
        have hrep' : ∀ g ∈ explicitClosure H_els.length (x :: curEls),
            ∃ (cs : List ℕ) (u : Perm (Fin m)), u ∈ botEls ∧ cs.length = (basis ++ [x]).length ∧ (∀ c ∈ cs, c < p) ∧
            g = ((basis ++ [x]).zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u := by
          intro g hg
          obtain ⟨k, u_cur, hu_cur, rfl⟩ := hnext_decomp g hg
          obtain ⟨cs₀, u, hu, hcs₀_len, hcs₀_lt, rfl⟩ := hrep u_cur hu_cur
          set P := (basis.zip cs₀).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1
          have hP_cur : P ∈ curEls := by
            have h1 : P * 1 ∈ genGroup (basis ++ botEls) :=
              basisZip_mem_genGroup basis botEls cs₀ 1 hbot.2.2.1
            rw [mul_one, hgen, hcur.mem_genGroup_iff] at h1
            exact h1
          -- `x^k * P * u = P * x^k * w` since `[x^k, P] ∈ botEls`
          have hxk_top : x ^ (k : ℕ) ∈ topEls :=
            (htop.mem_genGroup_iff _).1 ((htop.mem_genGroup_iff x).2 hx_top |> fun hxG =>
              (genGroup topEls).pow_mem hxG _)
          have hP_top : P ∈ topEls := hct P hP_cur
          have hcomm_xkP : (x ^ (k : ℕ))⁻¹ * P⁻¹ * x ^ (k : ℕ) * P ∈ botEls :=
            hab _ ((htop.mem_genGroup_iff _).1 ((htop.mem_genGroup_iff _).2 hxk_top |> (genGroup topEls).inv_mem))
              _ ((htop.mem_genGroup_iff _).1 ((htop.mem_genGroup_iff _).2 hP_top |> (genGroup topEls).inv_mem))
          have hxkP_bot : P⁻¹ * (x ^ (k : ℕ))⁻¹ * x ^ (k : ℕ) * P = 1 := by group
          -- Better: `(x^k) * P = P * (x^k) * c` where `c = (x^k)⁻¹ * P⁻¹ * x^k * P ∈ botEls`!
          have heq_mul : x ^ (k : ℕ) * (P * u) = (P * x ^ (k : ℕ)) * (((x ^ (k : ℕ))⁻¹ * P⁻¹ * x ^ (k : ℕ) * P) * u) := by
            group
          refine ⟨cs₀ ++ [k.1], ((x ^ (k : ℕ))⁻¹ * P⁻¹ * x ^ (k : ℕ) * P) * u,
            (hbot.2.2.2 _ hcomm_xkP _ hu).1, by simp [hcs₀_len], fun c hc => ?_, ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl <;> [exact hcs₀_lt c hc; exact k.isLt]
          · rw [basisZip_append_snoc basis x cs₀ k.1 hcs₀_len, heq_mul]
        have huniq' : ∀ (cs : List ℕ) (u : Perm (Fin m)), u ∈ botEls → cs.length = (basis ++ [x]).length → (∀ c ∈ cs, c < p) →
            (((basis ++ [x]).zip cs).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1 * u ∈ botEls ↔
              ∀ c ∈ cs, c = 0) := by
          intro cs u hu hcs_len hcs_lt
          have hcs_ne : cs ≠ [] := by intro h; simp [h] at hcs_len
          obtain ⟨cs₀, k, hcs_eq⟩ : ∃ cs₀ k, cs = cs₀ ++ [k] :=
            ⟨cs.dropLast, cs.getLast hcs_ne, (List.dropLast_append_getLast hcs_ne).symm⟩
          subst hcs_eq
          have hcs₀_len : cs₀.length = basis.length := by simp at hcs_len; exact hcs_len
          have hk_lt : k < p := hcs_lt k (by simp)
          have hcs₀_lt : ∀ c ∈ cs₀, c < p := fun c hc => hcs_lt c (List.mem_append_left _ hc)
          rw [basisZip_append_snoc basis x cs₀ k hcs₀_len]
          set P := (basis.zip cs₀).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1
          have hP_cur : P ∈ curEls := by
            have h1 : P * 1 ∈ genGroup (basis ++ botEls) :=
              basisZip_mem_genGroup basis botEls cs₀ 1 hbot.2.2.1
            rw [mul_one, hgen, hcur.mem_genGroup_iff] at h1
            exact h1
          constructor
          · intro hmem
            have hxk_cur : x ^ k ∈ curEls := by
              have h1 : P * x ^ k * u ∈ curEls := hbc _ hmem
              have heq : x ^ k = P⁻¹ * (P * x ^ k * u) * u⁻¹ := by group
              rw [heq]
              exact (hcur.2.2.2 _ (hcur.2.2.2 _ (hcur.2.2.2 _ hP_cur _ hP_cur).2 _ h1).1
                _ (hcur.2.2.2 _ (hbc u hu) _ (hbc u hu)).2).1
            have hk0 : k = 0 := by
              by_contra hkne
              -- Reuse Bézout divisibility when `0 < k < p`
              have hcop : Nat.Coprime k p := ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hkne) hk_lt)).symm
              have hbez : (1 : ℤ) = (k : ℤ) * Nat.gcdA k p + (p : ℤ) * Nat.gcdB k p := by
                have h := Nat.gcd_eq_gcd_ab k p; rw [hcop] at h; simpa using h
              have hv_eq : x = (x ^ k) ^ Nat.gcdA k p * (x ^ p) ^ Nat.gcdB k p := by
                calc x = x ^ (1 : ℤ) := (zpow_one x).symm
                  _ = x ^ ((k : ℤ) * Nat.gcdA k p + (p : ℤ) * Nat.gcdB k p) := by rw [← hbez]
                  _ = (x ^ (k : ℤ)) ^ Nat.gcdA k p * (x ^ (p : ℤ)) ^ Nat.gcdB k p := by
                      rw [zpow_add, zpow_mul, zpow_mul]
                  _ = (x ^ k) ^ Nat.gcdA k p * (x ^ p) ^ Nat.gcdB k p := by rw [zpow_natCast, zpow_natCast]
              have hxin' : x ∈ genGroup curEls := by
                rw [hv_eq]
                exact (genGroup curEls).mul_mem
                  ((genGroup curEls).zpow_mem ((hcur.mem_genGroup_iff _).2 hxk_cur) _)
                  ((genGroup curEls).zpow_mem ((hcur.mem_genGroup_iff _).2 hx_p) _)
              exact hxin ((hcur.mem_genGroup_iff x).1 hxin')
            subst hk0
            simp only [pow_zero, mul_one] at hmem
            have h0 := (huniq cs₀ u hu hcs₀_len hcs₀_lt).1 hmem
            intro c hc
            rw [List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact h0 c hc
            · rfl
          · intro hall
            have hk0 : k = 0 := hall k (by simp)
            subst hk0
            simp only [pow_zero, mul_one]
            exact (huniq cs₀ u hu hcs₀_len hcs₀_lt).2 fun c hc => hall c (List.mem_append_left _ hc)
        obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ :=
          ih (basis ++ [x]) (explicitClosure H_els.length (x :: curEls))
            hxs_top hnd' hbtop' hnext_sub hbc' hct' hlen' hgen' hrep' huniq'
        refine ⟨o1, o2, o3, o4, o5, fun y hy => ?_, o7, o8, o9, o10⟩
        rcases List.mem_cons.1 hy with hxy | hy
        · rw [hxy]; exact greedyModBasis_monotone hH xs hxs_H _ _ hnext_sub x hx_next
        · exact o6 y hy
  have hres := hfold topEls [] botEls (fun _ h => h) List.nodup_nil (fun _ h => by cases h)
    hbot (fun _ h => h) hbsub (by simp) (by simp)
    (fun g hg => ⟨[], g, hg, rfl, (fun _ h => by cases h), by simp⟩)
    (fun cs u hu hlen _ => by
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hcs; simp [hu])
  obtain ⟨hnd, hbtop, hcur, hbc, hct, hcov, hlen, hgen, hrep, huniq⟩ := hres
  have heq_sub := hcur.eq_of_subset_of_card_le htop hct
    (by
      have hin : topEls.toFinset ⊆ _ := fun x hx =>
        List.mem_toFinset.2 (hcov x (List.mem_toFinset.1 hx))
      have hc := Finset.card_le_card hin
      rwa [List.toFinset_card_of_nodup htop.1, List.toFinset_card_of_nodup hcur.1] at hc)
  have hlen_top : topEls.length =
      (topEls.foldl (fun (st : List (Perm (Fin m)) × List (Perm (Fin m))) x =>
        if x ∈ st.2 then st else (st.1 ++ [x], explicitClosure H_els.length (x :: st.2)))
        ([], botEls)).2.length := by
    rw [← htop.card_eq, ← hcur.card_eq, heq_sub.1]
  have hne : (greedyModBasis H_els.length topEls botEls) ≠ [] := by
    intro heq
    have h0 : (topEls.foldl (fun (st : List (Perm (Fin m)) × List (Perm (Fin m))) x =>
        if x ∈ st.2 then st else (st.1 ++ [x], explicitClosure H_els.length (x :: st.2)))
        ([], botEls)).1.length = 0 := by
      change (greedyModBasis H_els.length topEls botEls).length = 0
      simp [heq]
    rw [hlen_top, hlen, h0, pow_zero, one_mul] at hblt
    omega
  refine ⟨hne, hnd, hbtop, ?_, ?_, ?_, huniq⟩
  · rw [hlen_top]; exact hlen
  · change genGroup ((topEls.foldl _ ([], botEls)).1 ++ botEls) = genGroup topEls
    rw [hgen, heq_sub.1]
  · intro g hg
    exact hrep g ((heq_sub.2 g).2 ((htop.mem_genGroup_iff g).1 hg))

theorem list_prod_mul_of_comm {G : Type*} [Group G] {e : ℕ}
    (f g : Fin e → G)
    (hcomm : ∀ a b : Fin e, a ≠ b → f a * g b = g b * f a)
    (hcomm_ff : ∀ a b : Fin e, a ≠ b → f a * f b = f b * f a) :
    ∀ l : List (Fin e), l.Nodup →
      (l.map f).prod * (l.map g).prod = (l.map fun a => f a * g a).prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a tl ih =>
    intro hnd
    obtain ⟨ha_not, hnd_tl⟩ := List.nodup_cons.1 hnd
    have hcomm_l : ∀ b ∈ tl, f a * g b = g b * f a := fun b hb =>
      hcomm a b (fun heq => ha_not (heq ▸ hb))
    have hcomm_f_l : ∀ b ∈ tl, f b * f a = f a * f b := fun b hb =>
      hcomm_ff b a (fun heq : b = a => ha_not (heq ▸ hb))
    have hswap1 : (tl.map f).prod * g a = g a * (tl.map f).prod := by
      have aux : ∀ (l' : List (Fin e)), (∀ b ∈ l', f b * g a = g a * f b) →
          (l'.map f).prod * g a = g a * (l'.map f).prod := by
        intro l' hc
        induction l' with
        | nil => simp
        | cons b tl2 ih2 =>
          simp only [List.map_cons, List.prod_cons, mul_assoc]
          rw [ih2 fun c hcm => hc c (List.mem_cons_of_mem _ hcm), ← mul_assoc (f b),
            hc b List.mem_cons_self, mul_assoc]
      exact aux tl fun b hb => hcomm b a (fun heq : b = a => ha_not (heq ▸ hb))
    have hswap2 : (tl.map f).prod * (tl.map g).prod = (tl.map fun b => f b * g b).prod :=
      ih hnd_tl
    simp only [List.map_cons, List.prod_cons]
    calc (f a * (tl.map f).prod) * (g a * (tl.map g).prod)
        = f a * ((tl.map f).prod * g a) * (tl.map g).prod := by group
      _ = f a * (g a * (tl.map f).prod) * (tl.map g).prod := by rw [hswap1]
      _ = (f a * g a) * ((tl.map f).prod * (tl.map g).prod) := by group
      _ = (f a * g a) * (tl.map fun b => f b * g b).prod := by rw [hswap2]

theorem list_prod_erase_eq {G : Type*} [Group G] {e : ℕ} (a : Fin e) (f : Fin e → G)
    (hcomm : ∀ b c : Fin e, b ≠ c → f b * f c = f c * f b) :
    ∀ l : List (Fin e), l.Nodup → a ∈ l →
      (l.map f).prod = f a * ((l.erase a).map f).prod := by
  intro l hnd ha
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    obtain ⟨hb_not, hnd_tl⟩ := List.nodup_cons.1 hnd
    by_cases hba : b = a
    · subst hba; simp [List.erase_cons_head]
    · have ha_tl : a ∈ tl := by rcases List.mem_cons.1 ha with rfl | h <;> [exact absurd rfl hba; exact h]
      have hcomm_ab : f b * f a = f a * f b := hcomm b a hba
      rw [List.erase_cons_tail (fun h => hba (by simpa using h))]
      simp only [List.map_cons, List.prod_cons]
      rw [ih hnd_tl ha_tl, ← mul_assoc, hcomm_ab, mul_assoc]

end ChiefStepTheory

end GaloisGroups.E2E.Primitive
