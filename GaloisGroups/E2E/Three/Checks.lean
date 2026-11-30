import Mathlib
import GaloisGroups.E2E.Three.AlgCore

/-!
# Step 4 of Algorithm 4.3: the checks and the `𝔽₂`-space they define

For a table `W : Fin n → Fin n → Fin n → Fin n` (the map `w(a, b, c)`) and the label `o`:

* `addW o W x y`: `x ⊕ y = w(o, x, y)` for `x ≠ y` both different from `o`, `x ⊕ x = o`,
  `x ⊕ o = o ⊕ x = x`.
* `Checks o W`: the five checks of step 4 (for distinct `x, y, z`: `w ∉ {x, y, z}`, `w` symmetric,
  `w(x, y, w(x, y, z)) = z`, `w(x, y, z) = x ⊕ y ⊕ z`; and `⊕` associative and commutative, so that
  with `o` as zero and every element its own inverse it is an elementary abelian `2`-group).
* `LabSp o W h`: the labels with the group law `⊕` (an `AddCommGroup` and a `ZMod 2`-module).
* `aglGens o W`: the output of step 4, the generators `stdGens` of `AGL(V)` in a basis of `V`, as
  permutations of the labels.
* `genGroup_aglGens`: if `w` is the completion map of a `3`-transitive `G` of degree `n > 24` and
  the checks pass, the output generates `G` (`a3_output_eq`, with D.7).
* `completion_of_AGL`, `checks_of_AGL`: if `G = AGL_d(2)` in some coordinates `ι`, the completion
  of `(x, y, z)` is `ι⁻¹(ιx + ιy + ιz)` and the checks pass for every table of completions.
-/

namespace GaloisGroups.E2E

open Equiv MulAction Finset

section Checks

variable {n : ℕ} (o : Fin n) (W : Fin n → Fin n → Fin n → Fin n)

/-- `x ⊕ y = w(o, x, y)` (`x ≠ y`, both `≠ o`), `x ⊕ x = o`, `x ⊕ o = o ⊕ x = x`. -/
def addW (x y : Fin n) : Fin n :=
  if x = y then o else if x = o then y else if y = o then x else W o x y

/-- The check of step 4 at one triple. -/
def CheckAt (x y z : Fin n) : Prop :=
  (x ≠ y → y ≠ z → x ≠ z →
    W x y z ≠ x ∧ W x y z ≠ y ∧ W x y z ≠ z ∧ W x y z = W y x z ∧ W x y z = W x z y ∧
      W x y (W x y z) = z ∧ W x y z = addW o W (addW o W x y) z) ∧
  addW o W (addW o W x y) z = addW o W x (addW o W y z) ∧ addW o W x y = addW o W y x

/-- **The checks of step 4.** -/
def Checks : Prop := ∀ x y z : Fin n, CheckAt o W x y z

instance (x y z : Fin n) : Decidable (CheckAt o W x y z) := by
  unfold CheckAt
  infer_instance

theorem addW_self (x : Fin n) : addW o W x x = o := by simp [addW]

theorem addW_zero (x : Fin n) : addW o W x o = x := by
  unfold addW
  by_cases h : x = o <;> simp [h]

theorem zero_addW (x : Fin n) : addW o W o x = x := by
  unfold addW
  by_cases h : o = x <;> simp [h]

/-- The labels with the group law `⊕`. -/
def LabSp (_h : Checks o W) : Type := Fin n

variable {o W}

instance (h : Checks o W) : Add (LabSp o W h) := ⟨addW o W⟩

instance (h : Checks o W) : Zero (LabSp o W h) := ⟨o⟩

instance (h : Checks o W) : Neg (LabSp o W h) := ⟨id⟩

instance labAddCommGroup (h : Checks o W) : AddCommGroup (LabSp o W h) :=
  { add_assoc := fun x y z => (h x y z).2.1
    zero_add := zero_addW o W
    add_zero := addW_zero o W
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := addW_self o W
    add_comm := fun x y => (h x y x).2.2 }

instance labModule (h : Checks o W) : Module (ZMod 2) (LabSp o W h) :=
  AddCommGroup.zmodModule fun x => by
    rw [two_nsmul]
    exact addW_self o W x

instance (h : Checks o W) : Fintype (LabSp o W h) := inferInstanceAs (Fintype (Fin n))

instance (h : Checks o W) : DecidableEq (LabSp o W h) := inferInstanceAs (DecidableEq (Fin n))

theorem lab_add (h : Checks o W) (x y : LabSp o W h) :
    ((x + y : LabSp o W h) : Fin n) = addW o W (x : Fin n) (y : Fin n) := rfl

/-! ### A basis of `V` by a greedy search -/

variable (o W)

/-- One greedy step: the label `x` joins the basis `st.1` unless it lies in `st.2`, the list of
all sums of subsets of `st.1`; the list of sums becomes `st.2 ∪ (x ⊕ st.2)`. -/
def greedyStep (st : List (Fin n) × List (Fin n)) (x : Fin n) : List (Fin n) × List (Fin n) :=
  if x ∈ st.2 then st else (st.1 ++ [x], st.2 ++ st.2.map (addW o W x))

/-- One greedy pass over the labels, starting from the empty basis with span `{o}`. -/
def greedyRun : List (Fin n) × List (Fin n) := (List.finRange n).foldl (greedyStep o W) ([], [o])

/-- The greedy basis of the labels (an `𝔽₂`-basis of `V` when the checks pass). -/
def greedyBasis : List (Fin n) := (greedyRun o W).1

/-- The label `∑_i c_i b_i` for coefficients `c` in the basis `B`, computed with `⊕`. -/
def encode (B : List (Fin n)) (c : Fin B.length → ZMod 2) : Fin n :=
  (List.finRange B.length).foldl (fun acc i => if c i = 1 then addW o W acc (B.get i) else acc) o

/-- All vectors of `𝔽₂^d`. -/
def allVecs : (d : ℕ) → List (Fin d → ZMod 2)
  | 0 => [0]
  | d + 1 => (allVecs d).flatMap fun c => [Fin.cons 0 c, Fin.cons 1 c]

/-- The coordinates of a label in the basis `B`, by a search over all coefficient vectors. -/
def decode (B : List (Fin n)) (x : Fin n) : Fin B.length → ZMod 2 :=
  ((allVecs B.length).find? fun c => decide (encode o W B c = x)).getD 0

/-- The coordinates as an equivalence, when `encode` and `decode` are checked to be inverse. -/
def encEquiv? (B : List (Fin n)) : Option (Fin n ≃ (Fin B.length → ZMod 2)) :=
  if h : (∀ x, encode o W B (decode o W B x) = x) ∧ (∀ c, decode o W B (encode o W B c) = c) then
    some ⟨decode o W B, encode o W B, h.1, h.2⟩
  else none

/-- **The output of step 4**: `AGL(V)`, generated by the translations and the elementary
transvections in the greedy basis of `V`, as permutations of the labels.

Uncharged local steps:
* `greedyBasis`: one pass over the `n` labels; per label a membership test in a list of at most
  `n` labels and, when the label joins the basis, `≤ n` evaluations of `⊕`; `O(n²)` evaluations of
  `⊕` and comparisons of labels in all.
* `decode` (inside `encEquiv?`): per label a search over the `2^d = n` coefficient vectors, each
  `encode` costing `d` evaluations of `⊕`; the check of `encEquiv?` decodes every label and every
  vector, `O(n³ d)` evaluations of `⊕` in all.
* forming the `d + d(d-1)` generators as permutations of the labels.
Each evaluation of `⊕` is one evaluation of `w` (`complTable` in `algA3`). -/
def aglGens : List (Perm (Fin n)) :=
  match encEquiv? o W (greedyBasis o W) with
  | some e => (stdGens (greedyBasis o W).length).map fun σ => e.symm.permCongr σ
  | none => []

variable {o W}

/-! ### Correctness of the greedy basis -/

section Greedy

variable (h : Checks o W)

/-- A label as an element of `V`. -/
def toLab (x : Fin n) : LabSp o W h := x

theorem toLab_addW (x y : Fin n) : toLab h (addW o W x y) = toLab h x + toLab h y := rfl

theorem toLab_o : toLab h o = 0 := rfl

theorem toLab_injective : Function.Injective (toLab h) := fun _ _ e => e

/-- The span of the labels of `B` in `V`. -/
def spanOf (B : List (Fin n)) : Submodule (ZMod 2) (LabSp o W h) :=
  Submodule.span (ZMod 2) {v | ∃ b ∈ B, v = toLab h b}

/-- The greedy invariant: `st.2` lists the span of `st.1` without repetition, `2^|st.1|` elements. -/
def GreedyInv (st : List (Fin n) × List (Fin n)) : Prop :=
  st.2.Nodup ∧ (∀ v : Fin n, v ∈ st.2 ↔ toLab h v ∈ spanOf h st.1) ∧
    st.2.length = 2 ^ st.1.length

theorem greedyInv_init : GreedyInv h ([], [o]) := by
  refine ⟨List.nodup_singleton o, fun v => ?_, rfl⟩
  have : {v : LabSp o W h | ∃ b ∈ ([] : List (Fin n)), v = toLab h b} = ∅ := by
    ext v
    simp
  rw [List.mem_singleton, spanOf, this, Submodule.span_empty, Submodule.mem_bot]
  exact ⟨fun e => by rw [e]; rfl, fun e => toLab_injective h (e.trans (toLab_o h).symm)⟩

theorem lab_add_self (v : LabSp o W h) : v + v = 0 := addW_self o W v

theorem greedyInv_step {st : List (Fin n) × List (Fin n)} (hs : GreedyInv h st) (x : Fin n) :
    GreedyInv h (greedyStep o W st x) ∧ x ∈ (greedyStep o W st x).2 ∧
      st.2 ⊆ (greedyStep o W st x).2 := by
  obtain ⟨hnd, hmem, hlen⟩ := hs
  unfold greedyStep
  split_ifs with hx
  · exact ⟨⟨hnd, hmem, hlen⟩, hx, fun _ h' => h'⟩
  have ho : o ∈ st.2 := (hmem o).2 (by rw [toLab_o]; exact Submodule.zero_mem _)
  have hinj : Function.Injective (addW o W x) := fun a b e => by
    have e' := congrArg (toLab h) e
    rw [toLab_addW, toLab_addW] at e'
    exact toLab_injective h (add_left_cancel e')
  have hset : {v : LabSp o W h | ∃ b ∈ st.1 ++ [x], v = toLab h b} =
      insert (toLab h x) {v | ∃ b ∈ st.1, v = toLab h b} := by
    ext v
    simp only [List.mem_append, List.mem_singleton, Set.mem_insert_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨b, hb, hv⟩
      rcases hb with hb | hb
      · exact Or.inr ⟨b, hb, hv⟩
      · left
        rw [hv, hb]
    · rintro (hv | ⟨b, hb, hv⟩)
      · exact ⟨x, Or.inr rfl, hv⟩
      · exact ⟨b, Or.inl hb, hv⟩
  refine ⟨⟨?_, fun v => ?_, ?_⟩, ?_, List.subset_append_left _ _⟩
  · refine List.Nodup.append hnd (hnd.map hinj) fun v hv hv' => ?_
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hv'
    apply hx
    rw [hmem] at hv hs' ⊢
    have : toLab h x = toLab h (addW o W x s) + toLab h s := by
      rw [toLab_addW, add_assoc, lab_add_self, add_zero]
    rw [this]
    exact Submodule.add_mem _ hv hs'
  · rw [spanOf, hset, Submodule.mem_span_insert, List.mem_append]
    constructor
    · rintro (hv | hv)
      · exact ⟨0, toLab h v, (hmem v).1 hv, by rw [zero_smul, zero_add]⟩
      · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hv
        exact ⟨1, toLab h s, (hmem s).1 hs', by rw [one_smul, toLab_addW]⟩
    · rintro ⟨a, z, hz, hv⟩
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · left
        rw [zero_smul, zero_add] at hv
        rw [hmem, hv]
        exact hz
      · right
        rw [one_smul] at hv
        exact List.mem_map.2 ⟨z, (hmem z).2 hz, toLab_injective h ((toLab_addW h x z).trans hv.symm)⟩
  · rw [List.length_append, List.length_map, hlen, List.length_append, List.length_singleton,
      pow_succ]
    ring
  · exact List.mem_append_right _ (List.mem_map.2 ⟨o, ho, addW_zero o W x⟩)

theorem greedy_fold (l : List (Fin n)) {st : List (Fin n) × List (Fin n)} (hs : GreedyInv h st) :
    GreedyInv h (l.foldl (greedyStep o W) st) ∧ (∀ x ∈ l, x ∈ (l.foldl (greedyStep o W) st).2) ∧
      st.2 ⊆ (l.foldl (greedyStep o W) st).2 := by
  induction l generalizing st with
  | nil => exact ⟨hs, fun _ h' => by simp at h', fun _ h' => h'⟩
  | cons x l ih =>
    obtain ⟨h1, h2, h3⟩ := greedyInv_step h hs x
    obtain ⟨k1, k2, k3⟩ := ih h1
    refine ⟨k1, fun y hy => ?_, fun y hy => k3 (h3 hy)⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact k3 h2
    · exact k2 y hy

/-- The greedy basis spans `V`, and `n = 2^d` for its length `d`. -/
theorem greedyBasis_spec :
    spanOf h (greedyBasis o W) = ⊤ ∧ n = 2 ^ (greedyBasis o W).length := by
  obtain ⟨⟨hnd, hmem, hlen⟩, hall, -⟩ := greedy_fold h (List.finRange n) (greedyInv_init h)
  refine ⟨eq_top_iff.2 fun v _ => (hmem v).1 (hall v (List.mem_finRange v)), ?_⟩
  have hfin : (greedyRun o W).2.toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hall v (List.mem_finRange v)
  have := List.toFinset_card_of_nodup hnd
  change (greedyRun o W).2.toFinset.card = (greedyRun o W).2.length at this
  rw [hfin, Finset.card_univ, Fintype.card_fin] at this
  exact this.trans hlen

/-- `encode` is the linear combination `∑_i c_i b_i` in `V`. -/
theorem toLab_encode (B : List (Fin n)) (c : Fin B.length → ZMod 2) :
    toLab h (encode o W B c) = ∑ i, c i • toLab h (B.get i) := by
  have key : ∀ (l : List (Fin B.length)) (acc : Fin n),
      toLab h (l.foldl (fun acc i => if c i = 1 then addW o W acc (B.get i) else acc) acc) =
        toLab h acc + (l.map fun i => c i • toLab h (B.get i)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
      congr 1
      rcases zmod2_eq_zero_or_one (c i) with hc | hc
      · rw [if_neg (by rw [hc]; decide), hc, zero_smul, add_zero]
      · rw [if_pos hc, hc, one_smul, toLab_addW]
  unfold encode
  rw [key, toLab_o, zero_add, Fin.sum_univ_def]

include h in
/-- `encode` in the greedy basis is a bijection from `𝔽₂^d` onto the labels. -/
theorem encode_bijective : Function.Bijective (encode o W (greedyBasis o W)) := by
  obtain ⟨hspan, hcard⟩ := greedyBasis_spec h
  set B := greedyBasis o W
  let L := Fintype.linearCombination (ZMod 2) fun i : Fin B.length => toLab h (B.get i)
  have hL : ∀ c, toLab h (encode o W B c) = L c := fun c => by
    rw [toLab_encode, Fintype.linearCombination_apply]
  have hrange : Set.range (fun i : Fin B.length => toLab h (B.get i)) =
      {v | ∃ b ∈ B, v = toLab h b} := by
    ext v
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨B.get i, List.get_mem B i, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hb
      exact ⟨i, rfl⟩
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hrange]
    exact hspan
  have hsurj' : Function.Surjective (encode o W B) := fun x => by
    obtain ⟨c, hc⟩ := hsurj (toLab h x)
    exact ⟨c, toLab_injective h ((hL c).trans hc)⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨hsurj', ?_⟩
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact hcard.symm

theorem mem_allVecs : ∀ {d : ℕ} (c : Fin d → ZMod 2), c ∈ allVecs d
  | 0, c => by
    rw [allVecs, List.mem_singleton]
    funext i
    exact i.elim0
  | d + 1, c => by
    rw [allVecs, List.mem_flatMap]
    refine ⟨Fin.tail c, mem_allVecs _, ?_⟩
    rcases zmod2_eq_zero_or_one (c 0) with hc | hc
    · exact List.mem_cons.2 (Or.inl (by rw [← hc]; exact (Fin.cons_self_tail c).symm))
    · exact List.mem_cons.2 (Or.inr (List.mem_singleton.2
        (by rw [← hc]; exact (Fin.cons_self_tail c).symm)))

include h in
/-- The coordinates in the greedy basis form an equivalence, found by `encEquiv?`. -/
theorem encEquiv?_spec :
    ∃ e : Fin n ≃ (Fin (greedyBasis o W).length → ZMod 2),
      encEquiv? o W (greedyBasis o W) = some e ∧ ⇑e.symm = encode o W (greedyBasis o W) := by
  set B := greedyBasis o W
  have hb := encode_bijective h
  have hdec : ∀ x, encode o W B (decode o W B x) = x := by
    intro x
    obtain ⟨c₀, hc₀⟩ := hb.2 x
    unfold decode
    cases hf : (allVecs B.length).find? (fun c => decide (encode o W B c = x)) with
    | none =>
      have := List.find?_eq_none.1 hf c₀ (mem_allVecs c₀)
      simp only [decide_eq_true_eq] at this
      exact absurd hc₀ this
    | some c =>
      have := List.find?_some hf
      simpa using this
  have hdec' : ∀ c, decode o W B (encode o W B c) = c := fun c => hb.1 (hdec _)
  refine ⟨⟨decode o W B, encode o W B, hdec, hdec'⟩, ?_, rfl⟩
  unfold encEquiv?
  rw [dif_pos ⟨hdec, hdec'⟩]

end Greedy

/-- **Correctness of the output of step 4**: if `w` is the completion map of a `3`-transitive `G` of
degree `n > 24` and the checks pass, the output generates `G` (`a3_output_eq` with D.7). -/
theorem genGroup_aglGens (hB : BurnsideTwoTransitive) (hH : HeringEven)
    (h3AS : ThreeTransitiveAlmostSimple) (G : Subgroup (Perm (Fin n)))
    (h3 : IsMultiplyPretransitive G (Fin n) 3) (hn : 24 < n)
    (hW : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      IsCompletion (G : Set (Perm (Fin n))) x y z (W x y z))
    (h : Checks o W) : genGroup (aglGens o W) = G := by
  set d := (greedyBasis o W).length
  obtain ⟨ι, hE, hι⟩ := encEquiv?_spec h
  have hcard : n = 2 ^ d := (greedyBasis_spec h).2
  have hd5 : 5 ≤ d := by
    by_contra hd
    have : 2 ^ d ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hD7 := affineThreeTransitiveIsFull_of_five_le hB hH h3AS (Fin d → ZMod 2)
    (by rw [Module.finrank_fin_fun]; exact hd5)
  have h3' : ∀ x y z x' y' z' : Fin n, x ≠ y → y ≠ z → x ≠ z → x' ≠ y' → y' ≠ z' → x' ≠ z' →
      ∃ g ∈ G, g x = x' ∧ g y = y' ∧ g z = z' := fun x y z x' y' z' a b c a' b' c' =>
    three_trans_apply h3 a b c a' b' c'
  have hadd : ∀ u v : Fin d → ZMod 2, ι.symm (u + v) = addW o W (ι.symm u) (ι.symm v) := by
    intro u v
    apply toLab_injective h
    rw [toLab_addW, hι, toLab_encode, toLab_encode, toLab_encode, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_smul]
  have hφ : ∀ x y z : Fin d → ZMod 2, x ≠ y → y ≠ z → x ≠ z →
      IsCompletion (G : Set (Perm (Fin n))) (ι.symm x) (ι.symm y) (ι.symm z)
        (ι.symm (x + y + z)) := by
    intro x y z hxy hyz hxz
    have i1 : ι.symm x ≠ ι.symm y := fun e' => hxy (ι.symm.injective e')
    have i2 : ι.symm y ≠ ι.symm z := fun e' => hyz (ι.symm.injective e')
    have i3 : ι.symm x ≠ ι.symm z := fun e' => hxz (ι.symm.injective e')
    have hsum : ι.symm (x + y + z) = W (ι.symm x) (ι.symm y) (ι.symm z) := by
      rw [hadd, hadd]
      exact ((h _ _ _).1 i1 i2 i3).2.2.2.2.2.2.symm
    rw [hsum]
    exact hW _ _ _ i1 i2 i3
  have hout := a3_output_eq hD7 G ι h3' hφ
  -- the output generates `G`
  let T : Perm (Fin d → ZMod 2) →* Perm (Fin n) := (permCongrHom ι.symm).toMonoidHom
  have hTt : T.comp (transport ι) = MonoidHom.id _ := by
    ext g u
    simp [T, transport_apply, permCongrHom, permCongr_apply]
  have hgens : aglGens o W = (stdGens d).map T := by
    unfold aglGens
    rw [hE]
    rfl
  have hset : {g | g ∈ (stdGens d).map T} = T '' {g | g ∈ stdGens d} := by
    ext g
    simp [List.mem_map]
  unfold genGroup
  rw [hgens, hset, ← MonoidHom.map_closure, closure_stdGens (by omega), ← hout, Subgroup.map_map,
    hTt, Subgroup.map_id]
/-- If `G = AGL_d(2)` in coordinates `ι`, the completion of a triple is `ι⁻¹(ιx + ιy + ιz)`. -/
theorem completion_of_AGL {d : ℕ} (G : Subgroup (Perm (Fin n))) (ι : Fin n ≃ (Fin d → ZMod 2))
    (hι : G.map (permCongrHom ι).toMonoidHom = AGL (ZMod 2) (Fin d → ZMod 2)) {x y z : Fin n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    IsCompletion (G : Set (Perm (Fin n))) x y z (ι.symm (ι x + ι y + ι z)) := by
  rw [isCompletion_map_iff G ι, hι, AGL_eq_repo, Equiv.apply_symm_apply]
  exact AGL_completion _ _ _ (fun e => hxy (ι.injective e)) (fun e => hyz (ι.injective e))
    (fun e => hxz (ι.injective e))

/-- **Completeness of step 4**: if `G = AGL_d(2)` in some coordinates and `W` is a table of
completions, the checks pass (for every choice of `o`). -/
theorem checks_of_AGL {d : ℕ} (G : Subgroup (Perm (Fin n))) (ι : Fin n ≃ (Fin d → ZMod 2))
    (hι : G.map (permCongrHom ι).toMonoidHom = AGL (ZMod 2) (Fin d → ZMod 2)) (o : Fin n)
    (W : Fin n → Fin n → Fin n → Fin n)
    (hW : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      IsCompletion (G : Set (Perm (Fin n))) x y z (W x y z)) : Checks o W := by
  classical
  have h2 : ∀ u : Fin d → ZMod 2, u + u = 0 := fun u => add_self_zmod2 u
  let F : Fin n → Fin n → Fin n → Fin n := fun x y z => ι.symm (ι x + ι y + ι z)
  have hWF : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → W x y z = F x y z := fun x y z a b c =>
    (completion_of_AGL G ι hι a b c).unique (hW x y z a b c)
  have hadd : ∀ x y : Fin n, addW o W x y = F o x y := by
    intro x y
    unfold addW
    by_cases hxy : x = y
    · subst hxy
      simp only [if_true, F]
      rw [add_assoc, h2, add_zero, Equiv.symm_apply_apply]
    by_cases hxo : x = o
    · subst hxo
      simp only [hxy, if_false, if_true, F]
      rw [h2, zero_add, Equiv.symm_apply_apply]
    by_cases hyo : y = o
    · subst hyo
      simp only [hxy, hxo, if_false, if_true, F]
      rw [show ι y + ι x + ι y = ι x + (ι y + ι y) by abel, h2, add_zero, Equiv.symm_apply_apply]
    simp only [hxy, hxo, hyo, if_false]
    exact hWF o x y (Ne.symm hxo) hxy (Ne.symm hyo)
  have hassoc : ∀ x y z : Fin n, addW o W (addW o W x y) z = F x y z := by
    intro x y z
    rw [hadd, hadd]
    simp only [F, Equiv.apply_symm_apply]
    congr 1
    rw [show ι o + (ι o + ι x + ι y) + ι z = (ι o + ι o) + (ι x + ι y + ι z) by abel, h2,
      zero_add]
  intro x y z
  refine ⟨fun hxy hyz hxz => ?_, ?_, ?_⟩
  · obtain ⟨c1, c2, c3, -, -⟩ := hW x y z hxy hyz hxz
    refine ⟨c1, c2, c3, ?_, ?_, ?_, ?_⟩
    · rw [hWF x y z hxy hyz hxz, hWF y x z (Ne.symm hxy) hxz hyz]
      simp only [F]
      rw [add_comm (ι x) (ι y)]
    · rw [hWF x y z hxy hyz hxz, hWF x z y hxz (Ne.symm hyz) hxy]
      simp only [F]
      rw [add_assoc, add_comm (ι y), ← add_assoc]
    · rw [hWF x y (W x y z) hxy (Ne.symm c2) (Ne.symm c1), hWF x y z hxy hyz hxz]
      simp only [F, Equiv.apply_symm_apply]
      rw [show ι x + ι y + (ι x + ι y + ι z) = (ι x + ι x) + (ι y + ι y) + ι z by abel, h2, h2,
        zero_add, zero_add, Equiv.symm_apply_apply]
    · rw [hassoc, hWF x y z hxy hyz hxz]
  · rw [hassoc, hadd, hadd]
    simp only [F, Equiv.apply_symm_apply]
    congr 1
    rw [show ι o + ι x + (ι o + ι y + ι z) = (ι o + ι o) + (ι x + ι y + ι z) by abel, h2, zero_add]
  · rw [hadd, hadd]
    simp only [F]
    rw [add_assoc, add_comm (ι x), ← add_assoc]

end Checks

end GaloisGroups.E2E
