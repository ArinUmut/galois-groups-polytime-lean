import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.CosetBFS

/-!
# Base Subroutines for `NormalSubgroupInv` and `ConstructInv` (`SubgroupInvBase`)

Re-exports `CosetBFS` and provides the block-coarsening and symmetrization building blocks for
`Full_B_Algorithm.md` Theorems 2.2 and 3.1:
1. `leftTransversal_perm`: left multiplication induces a permutation of any left transversal.
2. `findMaximalBlocksP`: iterated block coarsening returning `none` when `⟨gens⟩` is preprimitive
   or `some B` with `⟨gens.map (induceOnBlocks B)⟩` preprimitive (`MulAction.IsPreprimitive`).
3. `symmetrizeSLPP`: symmetric product-shift invariant `∏_{c ∈ cosets(K, W)} (t - z^c)` lifting
   `Stab_A(z) = W` to `Stab_A(z_sym) = K`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Transversal Permutation Lemma & Iterated Maximal Block System (`findMaximalBlocksP`) -/

section BlocksAndTransversal

/-- Left multiplication by `k ∈ K` induces a permutation of any left transversal `ts` of `W` in `K`. -/
theorem leftTransversal_perm {n : ℕ} {K W : Subgroup (Perm (Fin n))}
    {ts : List (Perm (Fin n))} (htr : IsLeftTransversal K W ts)
    {k : Perm (Fin n)} (hk : k ∈ K) :
    ∃ σ : Perm (Fin ts.length), ∀ j : Fin ts.length, (ts[σ j])⁻¹ * (k * ts[j]) ∈ W := by
  have hex : ∀ j : Fin ts.length, ∃ i : Fin ts.length, (ts[i])⁻¹ * (k * ts[j]) ∈ W := by
    intro j
    obtain ⟨q, hq_mem, hqW⟩ := htr.2.2.2 (k * ts[j]) (K.mul_mem hk (htr.1 ts[j] (List.getElem_mem _)))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq_mem
    exact ⟨⟨i, hi⟩, hqW⟩
  let f : Fin ts.length → Fin ts.length := fun j => (hex j).choose
  have hf_spec : ∀ j : Fin ts.length, (ts[f j])⁻¹ * (k * ts[j]) ∈ W := fun j => (hex j).choose_spec
  have hinj : Function.Injective f := by
    intro j₁ j₂ hj
    by_contra hne
    have h1 := hf_spec j₁
    have h2 := hf_spec j₂
    have hf1 : ts[f j₁] = ts[f j₂] := congrArg (fun idx : Fin ts.length => ts[idx]) hj
    rw [hf1] at h1
    have hinv : (ts[j₁])⁻¹ * ts[j₂] ∈ W := by
      have heq : (ts[j₁])⁻¹ * ts[j₂] =
          ((ts[f j₂])⁻¹ * (k * ts[j₁]))⁻¹ * ((ts[f j₂])⁻¹ * (k * ts[j₂])) := by group
      rw [heq]; exact W.mul_mem (W.inv_mem h1) h2
    have hne_el : ts[j₁] ≠ ts[j₂] := by
      intro he
      exact hne (Fin.ext ((htr.2.1.getElem_inj_iff).1 he))
    exact hne_el (htr.2.2.1 ts[j₁] (List.getElem_mem _) ts[j₂] (List.getElem_mem _) hinv)
  have hbij : Function.Bijective f := (Finite.injective_iff_bijective).1 hinj
  exact ⟨Equiv.ofBijective f hbij, fun j => hf_spec j⟩

/-- Pull back (flatten) an outer block system `B₂` on `Fin B₁.length` along `B₁`. -/
def composeBlocks {n : ℕ} (B₁ : List (List (Fin n))) (B₂ : List (List (Fin B₁.length))) :
    List (List (Fin n)) :=
  B₂.map fun b2 => b2.flatMap fun i => B₁[i]

/-- Iteratively coarsen a nontrivial block system `B` using `findBlockSystemP B.length` until the
top action on blocks is primitive (guaranteed to stop in `≤ B.length ≤ n` steps). -/
def findMaximalBlocksAuxP (n : ℕ) (reds : List (Perm (Fin n))) :
    ℕ → List (List (Fin n)) → GProg (List (List (Fin n)))
  | 0, B => pure B
  | fuel + 1, B => do
    let ind ← induceOnBlocksP B reds
    let b2? ← findBlockSystemP B.length ind
    match b2? with
    | none => pure B
    | some B₂ =>
      if B₂.length < B.length then
        findMaximalBlocksAuxP n reds fuel (composeBlocks B B₂)
      else pure B

/-- Return `none` if `⟨gens⟩` acts primitively on `Fin n` (when transitive and `2 ≤ n`),
or `some B` with `1 < B.length < n`, `IsBlockSystemOf B gens`, and `IsPreprimitive` induced
action `⟨gens.map (induceOnBlocks B)⟩` on `Fin B.length`. -/
def findMaximalBlocksP (n : ℕ) (gens : List (Perm (Fin n))) :
    GProg (Option (List (List (Fin n)))) := do
  let reds ← simsReduceP gens
  let b1? ← findBlockSystemP n reds
  match b1? with
  | none => pure none
  | some B₁ =>
    let B ← findMaximalBlocksAuxP n reds n B₁
    pure (some B)

/-- info: GaloisGroups.E2E.Primitive.findMaximalBlocksAuxP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.findMaximalBlocksAuxP

/-- info: GaloisGroups.E2E.Primitive.findMaximalBlocksP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.findMaximalBlocksP

theorem composeBlocks_spec {n : ℕ} {gens : List (Perm (Fin n))}
    {B₁ : List (List (Fin n))} (hB₁ : IsBlockSystemOf B₁ gens) (hnd₁ : ∀ b ∈ B₁, b.Nodup)
    {B₂ : List (List (Fin B₁.length))} (hB₂ : IsBlockSystemOf B₂ (gens.map (induceOnBlocks B₁)))
    (hnd₂ : ∀ b ∈ B₂, b.Nodup) :
    (composeBlocks B₁ B₂).length = B₂.length ∧
    IsBlockSystemOf (composeBlocks B₁ B₂) gens ∧
    (∀ b ∈ composeBlocks B₁ B₂, b.Nodup) := by
  have hlen : (composeBlocks B₁ B₂).length = B₂.length := List.length_map _
  have helem : ∀ (k : Fin (composeBlocks B₁ B₂).length),
      (composeBlocks B₁ B₂)[k] = B₂[Fin.cast hlen k].flatMap fun i => B₁[i] := by
    intro k
    change (composeBlocks B₁ B₂)[k.1] = _
    simp only [composeBlocks, List.getElem_map]
    rfl
  have hget : ∀ (k : Fin (composeBlocks B₁ B₂).length) (x : Fin n),
      x ∈ (composeBlocks B₁ B₂)[k] ↔
        ∃ i : Fin B₁.length, i ∈ B₂[Fin.cast hlen k] ∧ x ∈ B₁[i] := by
    intro k x
    rw [helem k, List.mem_flatMap]
  have hne : ∀ k : Fin (composeBlocks B₁ B₂).length, (composeBlocks B₁ B₂)[k] ≠ [] := by
    intro k hk
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (hB₂.1 (Fin.cast hlen k))
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hB₁.1 i)
    have hmem := (hget k x).2 ⟨i, hi, hx⟩
    rw [hk] at hmem; cases hmem
  have hpart : ∀ x : Fin n, ∃! k : Fin (composeBlocks B₁ B₂).length, x ∈ (composeBlocks B₁ B₂)[k] := by
    intro x
    obtain ⟨i, hi_mem, -⟩ := hB₁.2.1 x
    obtain ⟨k₂, hk₂_mem, -⟩ := hB₂.2.1 i
    let k : Fin (composeBlocks B₁ B₂).length := Fin.cast hlen.symm k₂
    refine ⟨k, (hget k x).2 ⟨i, by simpa [k] using hk₂_mem, hi_mem⟩, fun k' hk' => ?_⟩
    obtain ⟨i', hi', hxi'⟩ := (hget k' x).1 hk'
    have hii' : i' = i := (hB₁.2.1 x).unique hxi' hi_mem
    rw [hii'] at hi'
    have hkeq : Fin.cast hlen k' = k₂ := (hB₂.2.1 i).unique hi' hk₂_mem
    exact Fin.ext (by simpa [k] using congrArg Fin.val hkeq)
  have hstab : ∀ g ∈ gens, ∀ k : Fin (composeBlocks B₁ B₂).length,
      ∃ k' : Fin (composeBlocks B₁ B₂).length,
        ∀ x ∈ (composeBlocks B₁ B₂)[k], g x ∈ (composeBlocks B₁ B₂)[k'] := by
    intro g hg k
    obtain ⟨j₂, hj₂⟩ := hB₂.2.2 (induceOnBlocks B₁ g) (List.mem_map.2 ⟨g, hg, rfl⟩) (Fin.cast hlen k)
    refine ⟨Fin.cast hlen.symm j₂, fun x hx => ?_⟩
    obtain ⟨i, hi_B2, hxi_B1⟩ := (hget k x).1 hx
    exact (hget (Fin.cast hlen.symm j₂) (g x)).2
      ⟨induceOnBlocks B₁ g i, by simpa using hj₂ i hi_B2, induceOnBlocks_spec hB₁ hg i x hxi_B1⟩
  have hnd : ∀ b ∈ composeBlocks B₁ B₂, b.Nodup := by
    intro b hb
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.1 hb
    have aux : ∀ l : List (Fin B₁.length), l.Nodup → (l.flatMap fun i => B₁[i]).Nodup := by
      intro l hl
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => hnd₁ _ (List.getElem_mem _), ?_⟩
      have hdisj : ∀ (i j : Fin B₁.length), i ≠ j → List.Disjoint B₁[i] B₁[j] := fun i j hne x hxi hxj =>
        hne ((hB₁.2.1 x).unique hxi hxj)
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.pairwise_cons]
        have ha_tl : a ∉ tl := (List.nodup_cons.1 hl).1
        refine ⟨fun b' hb' x hxa hxb' => ?_, ih (List.nodup_cons.1 hl).2⟩
        have hne_ab : a ≠ b' := fun he => ha_tl (he ▸ hb')
        exact hdisj a b' hne_ab hxa hxb'
    exact aux b2 (hnd₂ b2 hb2)
  exact ⟨hlen, ⟨hne, hpart, hstab⟩, hnd⟩

private lemma genGroup_induceOnBlocks_eq_range {n : ℕ}
    {B : List (List (Fin n))} (l : List (Perm (Fin n))) (G : Subgroup (Perm (Fin n)))
    (hB : IsBlockSystemSubgroup B G) (hl_sub : ∀ g ∈ l, g ∈ G) (hl_eq : genGroup l = G) :
    genGroup (l.map (induceOnBlocks B)) = (induceOnBlocksHom B G hB).range := by
  let φ := induceOnBlocksHom B G hB
  apply le_antisymm
  · rw [genGroup_le_iff]
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    exact ⟨⟨r, hl_sub r hr⟩, (induceOnBlocks_eq_hom hB (hl_sub r hr)).symm⟩
  · rintro q ⟨⟨w, hw⟩, rfl⟩
    rw [← hl_eq] at hw
    unfold genGroup at hw
    induction hw using Subgroup.closure_induction with
    | mem s hs =>
      have hsG : s ∈ G := hl_sub s hs
      have heq := (induceOnBlocks_eq_hom hB hsG).symm
      change φ ⟨s, hsG⟩ = induceOnBlocks B s at heq
      rw [heq]
      exact mem_genGroup_of_mem (List.mem_map.2 ⟨s, hs, rfl⟩)
    | one => rw [show φ ⟨1, _⟩ = φ 1 from rfl, map_one]; exact Subgroup.one_mem _
    | mul a b ha hb iha ihb =>
      have haG : a ∈ G := hl_eq ▸ ha
      have hbG : b ∈ G := hl_eq ▸ hb
      have hm := φ.map_mul ⟨a, haG⟩ ⟨b, hbG⟩
      change φ ⟨a * b, G.mul_mem haG hbG⟩ = φ ⟨a, haG⟩ * φ ⟨b, hbG⟩ at hm
      rw [hm]; exact Subgroup.mul_mem _ (iha haG) (ihb hbG)
    | inv a ha iha =>
      have haG : a ∈ G := hl_eq ▸ ha
      have hi := φ.map_inv ⟨a, haG⟩
      change φ ⟨a⁻¹, G.inv_mem haG⟩ = (φ ⟨a, haG⟩)⁻¹ at hi
      rw [hi]; exact Subgroup.inv_mem _ (iha haG)

private lemma findMaximalBlocksAuxP_spec (O : GOracle) {n : ℕ}
    (reds : List (Perm (Fin n))) (htrans : ∀ x y : Fin n, ∃ g ∈ genGroup reds, g x = y) :
    ∀ (fuel : ℕ) (B : List (List (Fin n))),
      1 < B.length → B.length ≤ fuel → IsBlockSystemOf B reds → (∀ b ∈ B, b.Nodup) →
      let res := (findMaximalBlocksAuxP n reds fuel B).run O
      1 < res.length ∧ res.length ≤ B.length ∧ IsBlockSystemOf res reds ∧ (∀ b ∈ res, b.Nodup) ∧
      MulAction.IsPreprimitive (genGroup (reds.map (induceOnBlocks res))) (Fin res.length) := by
  intro fuel
  induction fuel with
  | zero => intro B h1 hle; omega
  | succ fuel ih =>
    intro B h1 hle hB hnd res
    have hind_run : (induceOnBlocksP B reds).run O = reds.map (induceOnBlocks B) :=
      (induceOnBlocksP_spec O B reds hB).1
    cases hb2 : (findBlockSystemP B.length (reds.map (induceOnBlocks B))).run O with
    | none =>
      have hres_eq : res = B := by
        simp only [res, findMaximalBlocksAuxP, Prog.run_bind, hind_run, hb2, Prog.run_pure']
      have htrans_B : ∀ i j : Fin B.length,
          ∃ q ∈ genGroup (reds.map (induceOnBlocks B)), q i = j := by
        intro i j
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hB.1 i)
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hB.1 j)
        obtain ⟨g, hg, hgx⟩ := htrans x y
        have hB_sub := isBlockSystemSubgroup_of_isBlockSystemOf hB
        let φ := induceOnBlocksHom B (genGroup reds) hB_sub
        have hmem_im : φ ⟨g, hg⟩ ∈ φ.range := ⟨⟨g, hg⟩, rfl⟩
        have hrange := genGroup_induceOnBlocks_eq_range reds (genGroup reds) hB_sub
          (fun r hr => mem_genGroup_of_mem hr) rfl
        refine ⟨φ ⟨g, hg⟩, hrange.symm ▸ hmem_im, ?_⟩
        have hbx : g x ∈ B[blockPermOf B g i] := blockPermOf_spec hB_sub hg i x hx
        rw [hgx] at hbx
        exact (hB.2.1 y).unique hbx hy
      have hprim := isPreprimitive_of_findBlockSystemP_none h1 htrans_B hb2
      rw [hres_eq]
      exact ⟨h1, le_rfl, hB, hnd, hprim⟩
    | some B₂ =>
      have hs := findBlockSystemP_sound O hb2
      have hnd₂ := findBlockSystemP_nodup O hb2
      have hlt : B₂.length < B.length := hs.2.1
      have hres_eq : res = (findMaximalBlocksAuxP n reds fuel (composeBlocks B B₂)).run O := by
        simp only [res, findMaximalBlocksAuxP, Prog.run_bind, hind_run, hb2, hlt, ↓reduceIte]
      have hcomp := composeBlocks_spec hB hnd hs.2.2 hnd₂
      have hrec := ih (composeBlocks B B₂) (by omega) (by omega) hcomp.2.1 hcomp.2.2
      rw [hres_eq]
      exact ⟨hrec.1, hrec.2.1.trans (by omega), hrec.2.2⟩

theorem findMaximalBlocksP_spec (O : GOracle) {n : ℕ} (hn : 2 ≤ n)
    {gens : List (Perm (Fin n))} (htrans : ∀ x y : Fin n, ∃ g ∈ genGroup gens, g x = y) :
    match (findMaximalBlocksP n gens).run O with
    | none => MulAction.IsPreprimitive (genGroup gens) (Fin n)
    | some B =>
      1 < B.length ∧ B.length < n ∧ IsBlockSystemOf B gens ∧ (∀ b ∈ B, b.Nodup) ∧
      MulAction.IsPreprimitive (genGroup (gens.map (induceOnBlocks B))) (Fin B.length) := by
  dsimp only [findMaximalBlocksP]
  simp only [Prog.run_bind, run_simsReduceP]
  set reds := tableGens (sims [] gens)
  have hreds : genGroup reds = genGroup gens := by
    simpa [run_simsReduceP] using (simsReduceP_spec O gens).1
  have htrans_reds : ∀ x y : Fin n, ∃ g ∈ genGroup reds, g x = y := fun x y => by
    rw [hreds]; exact htrans x y
  cases hb1 : (findBlockSystemP n reds).run O with
  | none =>
    simp only [Prog.run_pure']
    rw [← hreds]
    exact isPreprimitive_of_findBlockSystemP_none hn htrans_reds hb1
  | some B₁ =>
    have hs1 := findBlockSystemP_sound O hb1
    have hnd1 := findBlockSystemP_nodup O hb1
    have haux := findMaximalBlocksAuxP_spec O reds htrans_reds n B₁ hs1.1 (by omega) hs1.2.2 hnd1
    have hrun_some : (do
        let B ← findMaximalBlocksAuxP n reds n B₁
        pure (some B)).run O = some ((findMaximalBlocksAuxP n reds n B₁).run O) := by
      rw [Prog.run_bind, Prog.run_pure']
    rw [hrun_some]
    dsimp only
    set B := (findMaximalBlocksAuxP n reds n B₁).run O
    have hB_gens : IsBlockSystemOf B gens := by
      refine ⟨haux.2.2.1.1, haux.2.2.1.2.1, fun g hg => ?_⟩
      exact (isBlockSystemSubgroup_of_isBlockSystemOf haux.2.2.1).2.2 g
        (hreds.symm ▸ mem_genGroup_of_mem hg)
    have hB_sub := isBlockSystemSubgroup_of_isBlockSystemOf hB_gens
    have hmap_eq : genGroup (gens.map (induceOnBlocks B)) = genGroup (reds.map (induceOnBlocks B)) := by
      have h1 := genGroup_induceOnBlocks_eq_range gens (genGroup gens) hB_sub
        (fun g hg => mem_genGroup_of_mem hg) rfl
      have h2 := genGroup_induceOnBlocks_eq_range reds (genGroup gens) hB_sub
        (fun r hr => hreds ▸ mem_genGroup_of_mem hr) hreds
      exact h1.trans h2.symm
    refine ⟨haux.1, Nat.lt_of_le_of_lt haux.2.1 hs1.2.1, hB_gens, haux.2.2.2.1, ?_⟩
    rw [hmap_eq]
    exact haux.2.2.2.2

theorem cost_findMaximalBlocksP {O : GOracle} (hO : Level0Spec O) :
    ∃ C : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (findMaximalBlocksP n gens).cost O ≤ C * (n + gens.length + 2) ^ C := by
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Kb, hKb⟩ := cost_findBlockSystemP hO
  obtain ⟨Ki, hKi⟩ := cost_induceOnBlocksP hO
  let C : ℕ := Ks + 3 * Kb + 3 * Ki + 12
  refine ⟨C, fun n gens => ?_⟩
  set X := n + gens.length + 2
  have hX1 : 1 ≤ X := by omega
  dsimp only [findMaximalBlocksP]
  simp only [Prog.cost_bind, run_simsReduceP]
  set reds := tableGens (sims [] gens)
  have hreds_len : reds.length ≤ n * n := by
    simpa [run_simsReduceP] using (simsReduceP_spec O gens).2
  have hreds_X : n + reds.length + 2 ≤ X ^ 3 := by
    have hnX : n ≤ X := by omega
    have hnn : reds.length ≤ X * X := hreds_len.trans (Nat.mul_le_mul hnX hnX)
    have h2 : n + 2 ≤ X := by omega
    have hxx : X ≤ X ^ 2 := le_self_pow₀ hX1 (by omega)
    have h2sq : 2 * X ^ 2 ≤ X ^ 3 := by
      calc 2 * X ^ 2 ≤ X * X ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = X ^ 3 := by ring
    calc n + reds.length + 2 = reds.length + (n + 2) := by omega
      _ ≤ X ^ 2 + X ^ 2 := Nat.add_le_add (hnn.trans_eq (sq X).symm) (h2.trans hxx)
      _ = 2 * X ^ 2 := by ring
      _ ≤ X ^ 3 := h2sq
  have hc_sims : (simsReduceP gens).cost O ≤ Ks * X ^ Ks := hKs n gens
  have hc_b1 : (findBlockSystemP n reds).cost O ≤ Kb * (X ^ 3) ^ Kb :=
    (hKb n reds).trans (Nat.mul_le_mul_left Kb (Nat.pow_le_pow_left hreds_X Kb))
  have haux_cost : ∀ (fuel : ℕ) (B : List (List (Fin n))),
      IsBlockSystemOf B reds → (∀ b ∈ B, b.Nodup) → B.length ≤ n →
      (findMaximalBlocksAuxP n reds fuel B).cost O ≤
        fuel * (Ki * (X ^ 3) ^ Ki + Kb * (X ^ 3) ^ Kb) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _; simp [findMaximalBlocksAuxP]
    | succ fuel ih =>
      intro B hB hnd hBn
      have hsum : (B.map List.length).sum = n := sum_length_eq_of_isBlockSystemOf hB hnd
      have hbind_sz : n + B.length + (B.map List.length).sum + reds.length + 2 ≤ X ^ 3 := by
        have hsub : n + B.length + (B.map List.length).sum + reds.length + 2 ≤ X * X := by
          have hr2 : reds.length ≤ (X - 2) * (X - 2) := by
            have : n ≤ X - 2 := by omega
            exact hreds_len.trans (Nat.mul_le_mul this this)
          have hid : 3 * (X - 2) + 2 + (X - 2) * (X - 2) ≤ X * X := by
            set m := X - 2
            have hmX : X = m + 2 := by omega
            rw [hmX]
            nlinarith only
          rw [hsum]; omega
        have hxx3 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by omega)
        calc n + B.length + (B.map List.length).sum + reds.length + 2
            ≤ X * X := hsub
          _ = X ^ 2 := (sq X).symm
          _ ≤ X ^ 3 := hxx3
      have hc_ind : (induceOnBlocksP B reds).cost O ≤ Ki * (X ^ 3) ^ Ki :=
        (hKi B reds).trans (Nat.mul_le_mul_left Ki (Nat.pow_le_pow_left hbind_sz Ki))
      have hind_run : (induceOnBlocksP B reds).run O = reds.map (induceOnBlocks B) :=
        (induceOnBlocksP_spec O B reds hB).1
      have hB_reds : B.length + (reds.map (induceOnBlocks B)).length + 2 ≤ X ^ 3 := by
        rw [List.length_map]; omega
      have hc_bs : (findBlockSystemP B.length (reds.map (induceOnBlocks B))).cost O ≤ Kb * (X ^ 3) ^ Kb :=
        (hKb B.length (reds.map (induceOnBlocks B))).trans
          (Nat.mul_le_mul_left Kb (Nat.pow_le_pow_left hB_reds Kb))
      simp only [findMaximalBlocksAuxP, Prog.cost_bind, hind_run]
      cases hb2 : (findBlockSystemP B.length (reds.map (induceOnBlocks B))).run O with
      | none =>
        simp only [Prog.cost_pure', add_zero]
        have h1 : 1 ≤ fuel + 1 := Nat.le_add_left 1 fuel
        have hstep : Ki * (X ^ 3) ^ Ki + Kb * (X ^ 3) ^ Kb ≤
            1 * (Ki * (X ^ 3) ^ Ki + Kb * (X ^ 3) ^ Kb) := by omega
        exact (Nat.add_le_add hc_ind hc_bs).trans
          (hstep.trans (Nat.mul_le_mul_right _ h1))
      | some B₂ =>
        have hs2 := findBlockSystemP_sound O hb2
        have hnd₂ := findBlockSystemP_nodup O hb2
        have hcomp := composeBlocks_spec hB hnd hs2.2.2 hnd₂
        have hc_tail : (if B₂.length < B.length then
            findMaximalBlocksAuxP n reds fuel (composeBlocks B B₂) else pure B).cost O ≤
            fuel * (Ki * (X ^ 3) ^ Ki + Kb * (X ^ 3) ^ Kb) := by
          split_ifs with hlt
          · exact ih (composeBlocks B B₂) hcomp.2.1 hcomp.2.2 (by rw [hcomp.1]; omega)
          · simp
        rw [Nat.succ_mul]
        calc (induceOnBlocksP B reds).cost O + ((findBlockSystemP B.length (reds.map (induceOnBlocks B))).cost O +
              (if B₂.length < B.length then findMaximalBlocksAuxP n reds fuel (composeBlocks B B₂) else pure B).cost O)
            ≤ Ki * (X ^ 3) ^ Ki + (Kb * (X ^ 3) ^ Kb + fuel * (Ki * (X ^ 3) ^ Ki + Kb * (X ^ 3) ^ Kb)) :=
                Nat.add_le_add hc_ind (Nat.add_le_add hc_bs hc_tail)
          _ = fuel * (Ki * (X ^ 3) ^ Ki + Kb * (X ^ 3) ^ Kb) + (Ki * (X ^ 3) ^ Ki + Kb * (X ^ 3) ^ Kb) := by omega
  have hc_tail : (match (findBlockSystemP n reds).run O with
      | none => pure none
      | some B₁ => do
        let B ← findMaximalBlocksAuxP n reds n B₁
        pure (some B)).cost O ≤ X * (Ki * (X ^ 3) ^ Ki + Kb * (X ^ 3) ^ Kb) := by
    cases hb1 : (findBlockSystemP n reds).run O with
    | none => simp
    | some B₁ =>
      have hs1 := findBlockSystemP_sound O hb1
      have hnd1 := findBlockSystemP_nodup O hb1
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      exact (haux_cost n B₁ hs1.2.2 hnd1 hs1.2.1.le).trans
        (Nat.mul_le_mul_right _ (by omega : n ≤ X))
  have hpKs : X ^ Ks ≤ X ^ C := Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
  have hpKb : (X ^ 3) ^ Kb ≤ X ^ C := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
  have hpKi : X * (X ^ 3) ^ Ki ≤ X ^ C := by
    rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
  have hpKb' : X * (X ^ 3) ^ Kb ≤ X ^ C := by
    rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
  calc (simsReduceP gens).cost O + ((findBlockSystemP n reds).cost O +
        (match (findBlockSystemP n reds).run O with
          | none => pure none
          | some B₁ => do
            let B ← findMaximalBlocksAuxP n reds n B₁
            pure (some B)).cost O)
      ≤ Ks * X ^ Ks + (Kb * (X ^ 3) ^ Kb + X * (Ki * (X ^ 3) ^ Ki + Kb * (X ^ 3) ^ Kb)) :=
          Nat.add_le_add hc_sims (Nat.add_le_add hc_b1 hc_tail)
    _ ≤ Ks * X ^ C + (Kb * X ^ C + (Ki * X ^ C + Kb * X ^ C)) := by
          have h1 := Nat.mul_le_mul_left Ks hpKs
          have h2 := Nat.mul_le_mul_left Kb hpKb
          have h3 : X * (Ki * (X ^ 3) ^ Ki) = Ki * (X * (X ^ 3) ^ Ki) := by ring
          have h4 : X * (Kb * (X ^ 3) ^ Kb) = Kb * (X * (X ^ 3) ^ Kb) := by ring
          rw [Nat.mul_add, h3, h4]
          exact Nat.add_le_add h1 (Nat.add_le_add h2
            (Nat.add_le_add (Nat.mul_le_mul_left Ki hpKi) (Nat.mul_le_mul_left Kb hpKb')))
    _ = (Ks + Kb + Ki + Kb) * X ^ C := by ring
    _ ≤ C * X ^ C := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)

end BlocksAndTransversal

/-! ## 2. Generic Transversal Symmetrization (`symmetrizeSLPP`) -/

section Symmetrize

/-- Lift an SLP `z` stabilizing `W` to an SLP `prodShiftSLP n t (ts_KW.map (z.relabel ·))`
stabilizing `K` inside `A` (`W ≤ K ≤ A ≤ GalLab f ℓ`), given a left transversal `ts_KW` of `W`
in `K` and a left transversal `ts_AK` of `K` in `A` (`head? = some 1`). -/
def symmetrizeSLPP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (z : SLP f.natDegree) (ts_KW ts_AK : List (Perm (Fin f.natDegree))) :
    GProg (SLP f.natDegree) := do
  stepsLinP (ts_KW.length * (z.size + 1) + 1)
  let zs := ts_KW.map fun (c : Perm (Fin f.natDegree)) => z.relabel (⇑c)
  let t ← findSepIntP 0 (ts_KW.length * ts_AK.tail.length) fun t =>
    sepFromOneP f a M (prodShiftSLP f.natDegree t zs) ts_AK.tail
  pure (prodShiftSLP f.natDegree t zs)

/-- info: GaloisGroups.E2E.Primitive.symmetrizeSLPP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.symmetrizeSLPP

private lemma bitLen_ofNat_le_add_two (k : ℕ) : bitLen (k : ℤ) ≤ k + 2 :=
  (bitLen_le_natAbs_add_one (k : ℤ)).trans (by rw [Int.natAbs_natCast]; omega)

private lemma bitLen_mono_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    bitLen a ≤ bitLen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold bitLen
  have hnat : a.natAbs ≤ b.natAbs := by omega
  exact Nat.add_le_add_right (Nat.size_le_size hnat) 1

theorem symmetrizeSLPP_wellFormed (O : GOracle) {f : ℤ[X]} {a : List (ℚ × ℚ)} {M : ℕ}
    {z : SLP f.natDegree} (hzW : z.WellFormed) (ts_KW ts_AK : List (Perm (Fin f.natDegree))) :
    ((symmetrizeSLPP f a M z ts_KW ts_AK).run O).WellFormed := by
  simp only [symmetrizeSLPP, Prog.run_bind, Prog.run_pure']
  refine (prodShiftSLP_spec.{0} f.natDegree _ _ fun w hw => ?_).1
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hw
  exact slp_wellFormed_relabel hzW c

theorem symmetrizeSLPP_varsIn (O : GOracle) {f : ℤ[X]} {a : List (ℚ × ℚ)} {M : ℕ}
    {z : SLP f.natDegree} {S : List (Fin f.natDegree)} (hzV : z.VarsIn S)
    {ts_KW ts_AK : List (Perm (Fin f.natDegree))}
    (hS : ∀ c ∈ ts_KW, ∀ x ∈ S, c x ∈ S) :
    ((symmetrizeSLPP f a M z ts_KW ts_AK).run O).VarsIn S := by
  simp only [symmetrizeSLPP, Prog.run_bind, Prog.run_pure']
  refine prodShiftSLP_varsIn _ _ S fun w hw => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
  exact SLP.varsIn_mono (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hS c hc x hx) (SLP.varsIn_relabel c hzV)

theorem symmetrizeSLPP_spec {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) {M : ℕ}
    {A K W : Subgroup (Perm (Fin f.natDegree))}
    (hAG : A ≤ GalLab f ℓ) (hKA : K ≤ A) (hWK : W ≤ K)
    (hK_idx : K.relIndex (GalLab f ℓ) ≤ M)
    {ts_KW ts_AK : List (Perm (Fin f.natDegree))}
    (htr_KW : IsLeftTransversal K W ts_KW)
    (htr_AK : IsLeftTransversal A K ts_AK) (hh_AK : ts_AK.head? = some 1)
    {z : SLP f.natDegree} (hzW : z.WellFormed)
    (hz_stab : ∀ g ∈ A, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ W) :
    let z' := (symmetrizeSLPP f a M z ts_KW ts_AK).run O
    z'.WellFormed ∧
    z'.gates.length = 2 + ts_KW.length * (z.gates.length + 2) ∧
    z'.deg ≤ 1 + ts_KW.length * (max z.deg 1 + 1) ∧
    (∀ {B : ℕ}, 2 ≤ B → bitLen ((ts_KW.length * ts_AK.tail.length : ℕ) : ℤ) ≤ B →
      z.ConstBitsLe B → z'.ConstBitsLe B) ∧
    (∀ g ∈ A, slpVal ℓ (z'.relabel g) = slpVal ℓ z' ↔ g ∈ K) := by
  intro z'
  set zs := ts_KW.map fun (c : Perm (Fin f.natDegree)) => z.relabel (⇑c)
  have hzs_len : zs.length = ts_KW.length := List.length_map _
  let test : ℤ → GProg Bool := fun t => sepFromOneP f a M (prodShiftSLP f.natDegree t zs) ts_AK.tail
  set t0 := (findSepIntP 0 (ts_KW.length * ts_AK.tail.length) test).run O
  have hz'_eq : z' = prodShiftSLP f.natDegree t0 zs := by
    simp [z', symmetrizeSLPP, t0, zs, test]
  have hzsW : ∀ w ∈ zs, w.WellFormed := fun w hw => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hw; exact slp_wellFormed_relabel hzW c
  have hz_eval : ∀ (t : ℤ) (g : Perm (Fin f.natDegree)),
      slpVal ℓ ((prodShiftSLP f.natDegree t zs).relabel g) =
        ∏ j : Fin ts_KW.length, ((t : ℂ) - slpVal ℓ (z.relabel ⇑(g * ts_KW[j]))) := by
    intro t g
    change ((prodShiftSLP f.natDegree t zs).relabel g).eval (fun k => (ℓ k : ℂ)) = _
    rw [SLP.eval_relabel, (prodShiftSLP_spec.{0} f.natDegree t zs hzsW).2.1, list_map_prod_eq_fin_prod]
    refine Fintype.prod_equiv (finCongr hzs_len) _ _ fun j => ?_
    simp only [Fin.getElem_fin, finCongr_apply]
    have hj' : j.1 < ts_KW.length := hzs_len ▸ j.isLt
    have hzs_j : zs[j.1]'j.isLt = z.relabel (⇑(ts_KW[j.1]'hj')) := by
      simp [zs]
    congr 1
    rw [hzs_j]
    change (z.relabel (ts_KW[j.1]'hj')).eval ((fun k => (ℓ k : ℂ)) ∘ g) =
      (z.relabel ⇑(g * ts_KW[j.1]'hj')).eval (fun k => (ℓ k : ℂ))
    rw [← SLP.eval_relabel, slp_relabel_comp]
  have hz_fix_W : ∀ w ∈ W, slpVal ℓ (z.relabel w) = slpVal ℓ z := fun w hw =>
    (hz_stab w (hKA (hWK hw))).2 hw
  have hzK_fix : ∀ (t : ℤ) (k : Perm (Fin f.natDegree)), k ∈ K →
      slpVal ℓ ((prodShiftSLP f.natDegree t zs).relabel k) =
        slpVal ℓ (prodShiftSLP f.natDegree t zs) := by
    intro t k hk
    obtain ⟨σ, hσ⟩ := leftTransversal_perm htr_KW hk
    rw [hz_eval t k, show slpVal ℓ (prodShiftSLP f.natDegree t zs) =
        slpVal ℓ ((prodShiftSLP f.natDegree t zs).relabel (1 : Perm (Fin f.natDegree))) by rw [slp_relabel_one],
      hz_eval t 1]
    refine Fintype.prod_equiv σ _ _ fun j => ?_
    simp only [one_mul]; congr 1
    have h1 := hz_fix_W _ (hσ j)
    have hσK : ts_KW[σ j] ∈ K := htr_KW.1 _ (List.getElem_mem _)
    have h2 := slpVal_relabel_eq_of_mem_galLab (hAG (hKA hσK)) h1
    rw [slp_relabel_comp, show ts_KW[σ j] * ((ts_KW[σ j])⁻¹ * (k * ts_KW[j])) = k * ts_KW[j] by group] at h2
    exact h2
  have hAK_tail := isLeftTransversal_tail_spec htr_AK hh_AK
  have hsep_iff : ∀ t : ℤ,
      (test t).run O = true ↔
      ∀ g ∈ ts_AK.tail, slpVal ℓ ((prodShiftSLP f.natDegree t zs).relabel g) ≠
        slpVal ℓ (prodShiftSLP f.natDegree t zs) := by
    intro t
    unfold test sepFromOneP
    have horb := galOrbit_finset_of_stab (hKA.trans hAG) hK_idx (hzK_fix t)
      (pairs := ts_AK.tail.map fun g => (1, g)) (fun p hp => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
        exact ⟨(GalLab f ℓ).one_mem, hAG (hAK_tail.1 g hg).1⟩)
    rw [sepPairsRelabelP_spec hO hg horb]
    constructor
    · intro h g hg heq
      have h1 := h (1, g) (List.mem_map.2 ⟨g, hg, rfl⟩)
      rw [slp_relabel_one] at h1
      exact h1 heq.symm
    · intro h p hp
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
      rw [slp_relabel_one]
      exact (h g hg).symm
  let zBase : Fin ts_KW.length → ℂ := fun j => slpVal ℓ (z.relabel ts_KW[j])
  let wVecs : List (Fin ts_KW.length → ℂ) :=
    ts_AK.tail.map fun g j => slpVal ℓ (z.relabel ⇑(g * ts_KW[j]))
  have hKW_ne : ts_KW ≠ [] := by
    obtain ⟨c, hc, -⟩ := htr_KW.2.2.2 1 K.one_mem
    exact List.ne_nil_of_mem hc
  have hKW_pos : 0 < ts_KW.length := List.length_pos_iff.2 hKW_ne
  have hw_miss : ∀ w ∈ wVecs, ∃ j : Fin ts_KW.length, ∀ k : Fin ts_KW.length, w j ≠ zBase k := by
    intro w hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hw
    have hgA := (hAK_tail.1 g hg).1
    have hgNotK := (hAK_tail.1 g hg).2
    refine ⟨⟨0, hKW_pos⟩, fun k heq => ?_⟩
    dsimp only at heq
    have hkK : ts_KW[k] ∈ K := htr_KW.1 _ (List.getElem_mem _)
    have h0K : ts_KW[0] ∈ K := htr_KW.1 _ (List.getElem_mem _)
    have hback := slpVal_relabel_eq_of_mem_galLab (hAG (hKA (K.inv_mem hkK))) heq
    rw [slp_relabel_comp, slp_relabel_comp, inv_mul_cancel, slp_relabel_one] at hback
    have hconjA : (ts_KW[k])⁻¹ * (g * ts_KW[0]) ∈ A :=
      A.mul_mem (A.inv_mem (hKA hkK)) (A.mul_mem hgA (hKA h0K))
    have hWmem : (ts_KW[k])⁻¹ * (g * ts_KW[0]) ∈ W :=
      (hz_stab _ hconjA).1 (by simpa [mul_assoc] using hback)
    have hgK : g ∈ K := by
      have hcomb : ts_KW[k] * ((ts_KW[k])⁻¹ * (g * ts_KW[0])) * (ts_KW[0])⁻¹ = g := by group
      rw [← hcomb]
      exact K.mul_mem (K.mul_mem hkK (hWK hWmem)) (K.inv_mem h0K)
    exact hgNotK hgK
  obtain ⟨tW, htW_le, htW_ne⟩ := exists_prodShift_sep zBase wVecs hw_miss
  have htW_bnd : tW ≤ ts_KW.length * ts_AK.tail.length := by
    simpa [wVecs] using htW_le
  have hex_t : ∃ k : ℕ, k ≤ ts_KW.length * ts_AK.tail.length ∧
      (test ((0 + k : ℕ) : ℤ)).run O = true := by
    refine ⟨tW, htW_bnd, ?_⟩
    simpa only [Nat.zero_add] using (hsep_iff (tW : ℤ)).2 fun g hg => by
      rw [hz_eval _ g, show slpVal ℓ (prodShiftSLP f.natDegree _ zs) =
          slpVal ℓ ((prodShiftSLP f.natDegree _ zs).relabel (1 : Perm (Fin f.natDegree))) by
          rw [slp_relabel_one], hz_eval _ 1]
      exact htW_ne (fun j => slpVal ℓ (z.relabel ⇑(g * ts_KW[j]))) (List.mem_map.2 ⟨g, hg, rfl⟩)
  have hfind := findSepIntP_spec O 0 (ts_KW.length * ts_AK.tail.length) test hex_t
  have hsp := prodShiftSLP_spec.{0} f.natDegree t0 zs hzsW
  have hsumG : (zs.map fun w => w.gates.length + 2).sum = ts_KW.length * (z.gates.length + 2) := by
    have : zs.map (fun w => w.gates.length + 2) =
        List.replicate ts_KW.length (z.gates.length + 2) := by
      apply List.ext_getElem (by simp [zs]); intro j _ _; simp [zs, SLP.relabel]
    rw [this, List.sum_replicate, smul_eq_mul]
  have hsumD : (zs.map fun w => max w.deg 1 + 1).sum = ts_KW.length * (max z.deg 1 + 1) := by
    have : zs.map (fun w => max w.deg 1 + 1) =
        List.replicate ts_KW.length (max z.deg 1 + 1) := by
      apply List.ext_getElem (by simp [zs]); intro j _ _; simp [zs, slp_deg_relabel]
    rw [this, List.sum_replicate, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hz'_eq]; exact hsp.1
  · rw [hz'_eq, hsp.2.2.1, hsumG]
  · rw [hz'_eq]; exact hsp.2.2.2.1.trans (by rw [hsumD])
  · intro B hB2 hB_bit hzcb
    rw [hz'_eq]
    have ht0_bits : bitLen t0 ≤ B :=
      (bitLen_mono_nonneg hfind.1 hfind.2.1).trans (by simpa only [Nat.zero_add] using hB_bit)
    refine prodShiftSLP_constBitsLe ht0_bits hB2 zs fun w hw => ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hw
    exact (SLP.constBitsLe_relabel c B).2 hzcb
  · rw [hz'_eq]
    exact stab_eq_of_tail_ne hAG hKA htr_AK hh_AK (hzK_fix t0) ((hsep_iff t0).1 hfind.2.2)

theorem cost_symmetrizeSLPP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (z : SLP f.natDegree),
      z.WellFormed →
      ∀ (ts_KW ts_AK : List (Perm (Fin f.natDegree))),
        (symmetrizeSLPP f a M z ts_KW ts_AK).cost O ≤
          C * (M + z.size + z.deg + ts_KW.length + ts_AK.length + inSize f a + 2) ^ C := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  let C : ℕ := K₀ * 3 ^ K₀ + Ksp * 16 ^ Ksp + 2 * Ksp + 8
  refine ⟨C, fun f a M z hzW ts_KW ts_AK => ?_⟩
  set X := M + z.size + z.deg + ts_KW.length + ts_AK.length + inSize f a + 2
  have hX1 : 1 ≤ X := by omega
  simp only [symmetrizeSLPP, Prog.cost_bind, Prog.cost_pure', add_zero]
  set zs := ts_KW.map fun (c : Perm (Fin f.natDegree)) => z.relabel (⇑c)
  have hzsW : ∀ w ∈ zs, w.WellFormed := fun w hw => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hw; exact slp_wellFormed_relabel hzW c
  have hc1 : (stepsLinP (ts_KW.length * (z.size + 1) + 1)).cost O ≤
      X ^ 3 * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have ht : ts_KW.length ≤ X := by omega
    have hz1 : z.size + 1 ≤ X := by omega
    have hmul : ts_KW.length * (z.size + 1) ≤ X * X := Nat.mul_le_mul ht hz1
    have h2 : X ^ 2 + 1 ≤ X ^ 3 := by
      have hx2 : 2 ≤ X := by omega
      have h1x : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX1
      calc X ^ 2 + 1 ≤ X ^ 2 + X ^ 2 := Nat.add_le_add_left h1x _
        _ = 2 * X ^ 2 := by ring
        _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ hx2
        _ = X ^ 3 := by ring
    nlinarith only [hmul, h2]
  have htail_le : ts_AK.tail.length ≤ ts_AK.length := by cases ts_AK <;> simp
  have hbound_le : ts_KW.length * ts_AK.tail.length + 1 ≤ X ^ 3 := by
    have ht1 : ts_KW.length ≤ X := by omega
    have ht2 : ts_AK.tail.length ≤ X := htail_le.trans (by omega)
    have hmul : ts_KW.length * ts_AK.tail.length ≤ X * X := Nat.mul_le_mul ht1 ht2
    have h2 : X ^ 2 + 1 ≤ X ^ 3 := by
      have hx2 : 2 ≤ X := by omega
      have h1x : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX1
      calc X ^ 2 + 1 ≤ X ^ 2 + X ^ 2 := Nat.add_le_add_left h1x _
        _ = 2 * X ^ 2 := by ring
        _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ hx2
        _ = X ^ 3 := by ring
    nlinarith only [hmul, h2]
  have hc_test : ∀ k : ℕ, k ≤ ts_KW.length * ts_AK.tail.length →
      (sepFromOneP f a M (prodShiftSLP f.natDegree ((0 + k : ℕ) : ℤ) zs) ts_AK.tail).cost O ≤
        Ksp * (16 * X ^ 2) ^ Ksp := fun k hk => by
    unfold sepFromOneP
    refine (hKsp f a M _ _).trans (Nat.mul_le_mul_left Ksp (Nat.pow_le_pow_left ?_ Ksp))
    have hsp := prodShiftSLP_spec.{0} f.natDegree ((0 + k : ℕ) : ℤ) zs hzsW
    have hkX : k ≤ X ^ 2 :=
      hk.trans ((Nat.mul_le_mul (by omega) (htail_le.trans (by omega))).trans_eq (sq X).symm)
    have hbk : bitLen ((0 + k : ℕ) : ℤ) ≤ X ^ 2 + 2 := by
      simpa only [Nat.zero_add] using (bitLen_ofNat_le_add_two k).trans (by omega)
    have hsz_sum : (zs.map fun w => w.size + 2).sum = ts_KW.length * (z.size + 2) := by
      have : zs.map (fun w => w.size + 2) = List.replicate ts_KW.length (z.size + 2) := by
        apply List.ext_getElem (by simp [zs]); intro j _ _; simp [zs, slp_size_relabel]
      rw [this, List.sum_replicate, smul_eq_mul]
    have hdeg_sum : (zs.map fun w => max w.deg 1 + 1).sum = ts_KW.length * (max z.deg 1 + 1) := by
      have : zs.map (fun w => max w.deg 1 + 1) = List.replicate ts_KW.length (max z.deg 1 + 1) := by
        apply List.ext_getElem (by simp [zs]); intro j _ _; simp [zs, slp_deg_relabel]
      rw [this, List.sum_replicate, smul_eq_mul]
    have hsz_ps : (prodShiftSLP f.natDegree ((0 + k : ℕ) : ℤ) zs).size ≤ 6 * X ^ 2 := by
      have h1 : bitLen (1 : ℤ) = 2 := by decide
      have hzs_mul : ts_KW.length * (z.size + 2) ≤ X ^ 2 :=
        (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq X).symm
      have hx2_pos : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX1
      have hx2_4 : 4 ≤ X ^ 2 :=
        (by norm_num : 4 ≤ 2 * 2).trans
          ((Nat.mul_le_mul (by omega : 2 ≤ X) (by omega : 2 ≤ X)).trans_eq (sq X).symm)
      rw [hsp.2.2.2.2, hsz_sum, h1]
      omega
    have hdeg_ps : (prodShiftSLP f.natDegree ((0 + k : ℕ) : ℤ) zs).deg ≤ 2 * X ^ 2 := by
      have hzd_mul : ts_KW.length * (max z.deg 1 + 1) ≤ X ^ 2 :=
        (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq X).symm
      have hx2_pos : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX1
      refine hsp.2.2.2.1.trans ?_
      rw [hdeg_sum]
      omega
    have hmeas : slpMeasure (prodShiftSLP f.natDegree ((0 + k : ℕ) : ℤ) zs) ≤ 8 * X ^ 2 := by
      unfold slpMeasure; omega
    have hpairs : (ts_AK.tail.map fun g => ((1 : Perm (Fin f.natDegree)), g)).length ≤ X := by
      rw [List.length_map]; exact htail_le.trans (by omega)
    have hx2_pos : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX1
    have hx_le : X ≤ X ^ 2 := le_self_pow₀ hX1 (by omega)
    omega
  have hc2 := cost_findSepIntP_le O 0 (ts_KW.length * ts_AK.tail.length)
    (Ksp * (16 * X ^ 2) ^ Ksp)
    (fun t => sepFromOneP f a M (prodShiftSLP f.natDegree t zs) ts_AK.tail) hc_test
  have hc2' : (findSepIntP 0 (ts_KW.length * ts_AK.tail.length) fun t =>
      sepFromOneP f a M (prodShiftSLP f.natDegree t zs) ts_AK.tail).cost O ≤
      (Ksp * 16 ^ Ksp) * X ^ (2 * Ksp + 3) := by
    refine hc2.trans ?_
    calc (ts_KW.length * ts_AK.tail.length + 1) * (Ksp * (16 * X ^ 2) ^ Ksp)
        ≤ X ^ 3 * (Ksp * (16 ^ Ksp * X ^ (2 * Ksp))) := by
          rw [mul_pow, ← pow_mul, mul_comm 2 Ksp]
          exact Nat.mul_le_mul_right _ hbound_le
      _ = (Ksp * 16 ^ Ksp) * X ^ (2 * Ksp + 3) := by
          rw [mul_comm (2 : ℕ) Ksp]; ring
  have h3_C : 3 ≤ C := by dsimp only [C]; omega
  have hksp_C : 2 * Ksp + 3 ≤ C := by dsimp only [C]; omega
  calc (stepsLinP (ts_KW.length * (z.size + 1) + 1)).cost O +
        (findSepIntP 0 (ts_KW.length * ts_AK.tail.length) fun t =>
          sepFromOneP f a M (prodShiftSLP f.natDegree t zs) ts_AK.tail).cost O
      ≤ X ^ 3 * (K₀ * 3 ^ K₀) + (Ksp * 16 ^ Ksp) * X ^ (2 * Ksp + 3) := Nat.add_le_add hc1 hc2'
    _ ≤ (K₀ * 3 ^ K₀) * X ^ C + (Ksp * 16 ^ Ksp) * X ^ C := by
        have h1 : X ^ 3 * (K₀ * 3 ^ K₀) ≤ (K₀ * 3 ^ K₀) * X ^ C := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 h3_C)
        have h2 : (Ksp * 16 ^ Ksp) * X ^ (2 * Ksp + 3) ≤ (Ksp * 16 ^ Ksp) * X ^ C :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hksp_C)
        exact Nat.add_le_add h1 h2
    _ = (K₀ * 3 ^ K₀ + Ksp * 16 ^ Ksp) * X ^ C := by rw [← add_mul]
    _ ≤ C * X ^ C := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)

end Symmetrize

end GaloisGroups.E2E.Primitive
