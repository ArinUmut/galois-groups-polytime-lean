import Mathlib

/-!
# Primitivity of product actions (Lemma 5.1)

Let `A` be a 2-transitive group of permutations of a finite set `Δ` with at least three points, and
let `G` be a group of permutations of `Δ^k` (functions `Fin k → Δ`) such that

* `G` contains the base group `A^k`, acting coordinatewise (`baseElt`), and
* for all coordinates `i` and `j`, some element `g ∈ G` acts in product form, `g z (τ l) = σ l (z l)`
  for all `z` and `l`, with `τ i = j`.

Then `G` is primitive (`productAction_isPreprimitive`). When `G ≤ Sym(Δ) ≀ S_k` in product action,
the second condition says that `G` acts transitively on the `k` coordinates. Elements of `G` outside
the wreath product are allowed, since the argument only uses the elements named in the hypotheses.

The blocks containing a point `x` are determined explicitly: such a block is the set of points that
agree with `x` outside the set `I` of coordinates in which the block varies (`block_eq_box`), and
`I` is invariant under the coordinate action (`blockCoords_closed`), hence empty or everything.

`lemma51` is the case `Δ = Fin 5` and `A = A₅`; `alternatingGroup_two_transitive` shows that the
alternating group on at least four points is 2-transitive.
-/

namespace GaloisGroups

open Equiv

open scoped Pointwise

variable {Δ : Type*} [DecidableEq Δ] {k : ℕ}

/-- The element of the base group that acts by `σ j` on coordinate `j`. -/
def baseElt (σ : Fin k → Perm Δ) : Perm (Fin k → Δ) := Equiv.piCongrRight σ

omit [DecidableEq Δ] in
@[simp] theorem baseElt_apply (σ : Fin k → Perm Δ) (z : Fin k → Δ) (j : Fin k) :
    baseElt σ z j = σ j (z j) := rfl

omit [DecidableEq Δ] in
/-- The base element acting by `h` on coordinate `i` and trivially elsewhere. -/
theorem baseElt_update_apply (i : Fin k) (h : Perm Δ) (z : Fin k → Δ) :
    baseElt (Function.update (1 : Fin k → Perm Δ) i h) z = Function.update z i (h (z i)) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

omit [DecidableEq Δ] in
/-- For any two points of a set with at least three points there is a third. -/
theorem exists_ne_ne [Fintype Δ] (h3 : 2 < Fintype.card Δ) (a b : Δ) : ∃ c, c ≠ a ∧ c ≠ b := by
  classical
  have h : ({a, b} : Finset Δ).card < (Finset.univ : Finset Δ).card := by
    calc ({a, b} : Finset Δ).card ≤ 2 := Finset.card_le_two
      _ < _ := by rw [Finset.card_univ]; exact h3
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨c, hc.1, hc.2⟩

section Primitive

variable [Fintype Δ] {A : Subgroup (Perm Δ)} {G : Subgroup (Perm (Fin k → Δ))}

/-- The coordinates in which a set `B` of points varies, relative to the point `x`. -/
def blockCoords (B : Set (Fin k → Δ)) (x : Fin k → Δ) : Set (Fin k) := {i | ∃ z ∈ B, z i ≠ x i}

omit [DecidableEq Δ] [Fintype Δ] in
theorem mem_box_of_mem {B : Set (Fin k → Δ)} {x z : Fin k → Δ} (hz : z ∈ B) :
    ∀ j, j ∉ blockCoords B x → z j = x j := by
  intro j hj
  by_contra hne
  exact hj ⟨z, hz, hne⟩

omit [DecidableEq Δ] [Fintype Δ] in
/-- Base elements as elements of `G`. -/
theorem baseElt_update_mem (hbase : ∀ σ : Fin k → Perm Δ, (∀ j, σ j ∈ A) → baseElt σ ∈ G)
    (i : Fin k) {h : Perm Δ} (hh : h ∈ A) :
    baseElt (Function.update (1 : Fin k → Perm Δ) i h) ∈ G := by
  apply hbase
  intro j
  by_cases hj : j = i
  · subst hj
    simpa using hh
  · simp [Function.update_of_ne hj]

omit [DecidableEq Δ] [Fintype Δ] in
theorem block_smul_eq {B : Set (Fin k → Δ)} (hB : MulAction.IsBlock G B) {g : Perm (Fin k → Δ)}
    (hg : g ∈ G) {z : Fin k → Δ} (hz : z ∈ B) (hgz : g z ∈ B) :
    ∀ w ∈ B, g w ∈ B := by
  have hgB : (⟨g, hg⟩ : G) • B = B := hB.smul_eq_of_mem (g := ⟨g, hg⟩) hz hgz
  intro w hw
  have : (⟨g, hg⟩ : G) • w ∈ (⟨g, hg⟩ : G) • B := Set.smul_mem_smul_set hw
  rw [hgB] at this
  exact this

/-- **Lines.** If the block `B` contains `x` and varies in coordinate `i`, then it contains every
point that differs from `x` only in coordinate `i`. -/
theorem block_line (h3 : 2 < Fintype.card Δ)
    (hA : ∀ a b c d : Δ, a ≠ b → c ≠ d → ∃ h ∈ A, h a = c ∧ h b = d)
    (hbase : ∀ σ : Fin k → Perm Δ, (∀ j, σ j ∈ A) → baseElt σ ∈ G)
    {B : Set (Fin k → Δ)} (hB : MulAction.IsBlock G B) {x : Fin k → Δ} (hx : x ∈ B)
    {i : Fin k} (hi : i ∈ blockCoords B x) (c : Δ) : Function.update x i c ∈ B := by
  obtain ⟨z, hz, hzi⟩ := hi
  -- an element fixing `z i` and moving `x i`
  obtain ⟨c₁, hc₁x, hc₁z⟩ := exists_ne_ne h3 (x i) (z i)
  obtain ⟨h, hhA, hhx, hhz⟩ := hA (x i) (z i) c₁ (z i) (Ne.symm hzi) hc₁z
  have hmem := baseElt_update_mem hbase i hhA
  have hfix : baseElt (Function.update (1 : Fin k → Perm Δ) i h) z = z := by
    rw [baseElt_update_apply, hhz, Function.update_eq_self]
  have hw := block_smul_eq hB hmem hz (by rw [hfix]; exact hz) x hx
  rw [baseElt_update_apply, hhx] at hw
  -- `w = x[i := c₁] ∈ B`; move `c₁` to `c` by an element fixing `x i`
  by_cases hc : c = x i
  · rw [hc, Function.update_eq_self]
    exact hx
  obtain ⟨h', hh'A, hh'c, hh'x⟩ := hA c₁ (x i) c (x i) hc₁x hc
  have hmem' := baseElt_update_mem hbase i hh'A
  have hfix' : baseElt (Function.update (1 : Fin k → Perm Δ) i h') x = x := by
    rw [baseElt_update_apply, hh'x, Function.update_eq_self]
  have hw' := block_smul_eq hB hmem' hx (by rw [hfix']; exact hx) _ hw
  rw [baseElt_update_apply, Function.update_self, hh'c, Function.update_idem] at hw'
  exact hw'

/-- **Blocks are boxes.** A block `B` containing `x` consists of exactly the points that agree with
`x` outside `blockCoords B x`. -/
theorem block_eq_box (h3 : 2 < Fintype.card Δ)
    (hA : ∀ a b c d : Δ, a ≠ b → c ≠ d → ∃ h ∈ A, h a = c ∧ h b = d)
    (hbase : ∀ σ : Fin k → Perm Δ, (∀ j, σ j ∈ A) → baseElt σ ∈ G)
    {B : Set (Fin k → Δ)} (hB : MulAction.IsBlock G B) {x : Fin k → Δ} (hx : x ∈ B) :
    B = {z | ∀ j, j ∉ blockCoords B x → z j = x j} := by
  apply Set.Subset.antisymm
  · intro z hz
    exact mem_box_of_mem hz
  · -- induction on the set of coordinates in which `z` may differ from `x`
    suffices H : ∀ S : Finset (Fin k), ∀ z : Fin k → Δ, (∀ j, j ∉ S → z j = x j) →
        (∀ j, j ∉ blockCoords B x → z j = x j) → z ∈ B by
      intro z hz
      exact H Finset.univ z (fun j hj => absurd (Finset.mem_univ j) hj) hz
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro z hz _
      have : z = x := funext fun j => hz j (Finset.notMem_empty j)
      rw [this]
      exact hx
    | insert i S hiS ih =>
      intro z hzS hzI
      set z' := Function.update z i (x i) with hz'
      have hz'S : ∀ j, j ∉ S → z' j = x j := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          simp [z']
        · rw [hz', Function.update_of_ne hji]
          exact hzS j (by simp [hji, hj])
      have hz'I : ∀ j, j ∉ blockCoords B x → z' j = x j := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          simp [z']
        · rw [hz', Function.update_of_ne hji]
          exact hzI j hj
      have hz'B := ih z' hz'S hz'I
      by_cases hiI : i ∈ blockCoords B x
      · -- move coordinate `i` from `x i` to `z i`
        obtain ⟨b, hbx⟩ := exists_ne_ne h3 (x i) (x i)
        obtain ⟨d, hdz⟩ := exists_ne_ne h3 (z i) (z i)
        obtain ⟨h, hhA, hhx, -⟩ := hA (x i) b (z i) d (Ne.symm hbx.1) (Ne.symm hdz.1)
        have hmem := baseElt_update_mem hbase i hhA
        have hxB : baseElt (Function.update (1 : Fin k → Perm Δ) i h) x ∈ B := by
          rw [baseElt_update_apply]
          exact block_line h3 hA hbase hB hx hiI _
        have hzB := block_smul_eq hB hmem hx hxB z' hz'B
        have hz'i : z' i = x i := by simp [z']
        rw [baseElt_update_apply, hz'i, hhx, hz', Function.update_idem,
          Function.update_eq_self] at hzB
        exact hzB
      · have hzi : z i = x i := hzI i hiI
        have : z' = z := by rw [hz', ← hzi, Function.update_eq_self]
        rw [← this]
        exact hz'B

/-- **The coordinate set of a block is invariant under the coordinate action.** -/
theorem blockCoords_closed (h3 : 2 < Fintype.card Δ)
    (hA : ∀ a b c d : Δ, a ≠ b → c ≠ d → ∃ h ∈ A, h a = c ∧ h b = d)
    (hbase : ∀ σ : Fin k → Perm Δ, (∀ j, σ j ∈ A) → baseElt σ ∈ G)
    {B : Set (Fin k → Δ)} (hB : MulAction.IsBlock G B) {x : Fin k → Δ} (hx : x ∈ B)
    {g : Perm (Fin k → Δ)} (hg : g ∈ G) {τ : Perm (Fin k)} {σ : Fin k → Perm Δ}
    (hform : ∀ z l, g z (τ l) = σ l (z l)) {i : Fin k} (hi : i ∈ blockCoords B x) :
    τ i ∈ blockCoords B x := by
  -- a base element `a` with `a (g x) = x`
  have htrans : ∀ u v : Δ, ∃ h ∈ A, h u = v := by
    intro u v
    obtain ⟨u', hu'⟩ := exists_ne_ne h3 u u
    obtain ⟨v', hv'⟩ := exists_ne_ne h3 v v
    obtain ⟨h, hhA, hhu, -⟩ := hA u u' v v' (Ne.symm hu'.1) (Ne.symm hv'.1)
    exact ⟨h, hhA, hhu⟩
  choose α hαA hα using fun l => htrans (g x l) (x l)
  have haG : baseElt α ∈ G := hbase α hαA
  have hg' : baseElt α * g ∈ G := G.mul_mem haG hg
  have hfix : (baseElt α * g) x = x := by
    funext l
    simp only [Perm.mul_apply, baseElt_apply, hα]
  obtain ⟨c, hcx, -⟩ := exists_ne_ne h3 (x i) (x i)
  have hw : Function.update x i c ∈ B := block_line h3 hA hbase hB hx hi c
  have hgw := block_smul_eq hB hg' hx (by rw [hfix]; exact hx) _ hw
  refine ⟨_, hgw, ?_⟩
  intro heq
  have h1 : (baseElt α * g) (Function.update x i c) (τ i) =
      α (τ i) (σ i c) := by
    simp only [Perm.mul_apply, baseElt_apply, hform, Function.update_self]
  have h2 : x (τ i) = α (τ i) (σ i (x i)) := by
    conv_lhs => rw [← hfix]
    simp only [Perm.mul_apply, baseElt_apply, hform]
  rw [h1, h2] at heq
  exact hcx ((σ i).injective ((α (τ i)).injective heq))

/-- **Lemma 5.1 (general form).** Let `A` be 2-transitive on `Δ` with `|Δ| ≥ 3`. If `G` contains the
base group `A^k` and, for all coordinates `i, j`, an element in product form moving coordinate `i`
to `j`, then `G` is primitive on `Δ^k`. -/
theorem productAction_isPreprimitive (h3 : 2 < Fintype.card Δ)
    (hA : ∀ a b c d : Δ, a ≠ b → c ≠ d → ∃ h ∈ A, h a = c ∧ h b = d)
    (hbase : ∀ σ : Fin k → Perm Δ, (∀ j, σ j ∈ A) → baseElt σ ∈ G)
    (htop : ∀ i j : Fin k, ∃ g ∈ G, ∃ τ : Perm (Fin k), ∃ σ : Fin k → Perm Δ,
      (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j) :
    MulAction.IsPreprimitive G (Fin k → Δ) := by
  have htrans : ∀ u v : Δ, ∃ h ∈ A, h u = v := by
    intro u v
    obtain ⟨u', hu'⟩ := exists_ne_ne h3 u u
    obtain ⟨v', hv'⟩ := exists_ne_ne h3 v v
    obtain ⟨h, hhA, hhu, -⟩ := hA u u' v v' (Ne.symm hu'.1) (Ne.symm hv'.1)
    exact ⟨h, hhA, hhu⟩
  have hpre : MulAction.IsPretransitive G (Fin k → Δ) := by
    refine ⟨fun x y => ?_⟩
    choose α hαA hα using fun l => htrans (x l) (y l)
    refine ⟨⟨baseElt α, hbase α hαA⟩, ?_⟩
    funext l
    exact hα l
  refine { toIsPretransitive := hpre, isTrivialBlock_of_isBlock := ?_ }
  intro B hB
  rcases B.eq_empty_or_nonempty with hBe | ⟨x, hx⟩
  · left
    rw [hBe]
    exact Set.subsingleton_empty
  by_cases hI : ∃ i, i ∈ blockCoords B x
  · right
    obtain ⟨i, hi⟩ := hI
    have hall : ∀ j, j ∈ blockCoords B x := by
      intro j
      obtain ⟨g, hg, τ, σ, hform, hτ⟩ := htop i j
      rw [← hτ]
      exact blockCoords_closed h3 hA hbase hB hx hg hform hi
    rw [block_eq_box h3 hA hbase hB hx]
    ext z
    exact ⟨fun _ => Set.mem_univ z, fun _ j hj => absurd (hall j) hj⟩
  · left
    push Not at hI
    rw [block_eq_box h3 hA hbase hB hx]
    intro z hz w hw
    have hz' : ∀ j, j ∉ blockCoords B x → z j = x j := hz
    have hw' : ∀ j, j ∉ blockCoords B x → w j = x j := hw
    funext j
    rw [hz' j (hI j), hw' j (hI j)]

end Primitive

/-! ### The alternating group -/

/-- The alternating group on at least four points is 2-transitive. -/
theorem alternatingGroup_two_transitive [Fintype Δ] (h4 : 3 < Fintype.card Δ) (a b c d : Δ)
    (hab : a ≠ b) (hcd : c ≠ d) : ∃ h ∈ alternatingGroup Δ, h a = c ∧ h b = d := by
  set σ₁ : Perm Δ := swap a c with hσ₁
  have hσ₁a : σ₁ a = c := swap_apply_left a c
  have hσ₁b : σ₁ b ≠ c := by
    intro h
    apply hab
    apply σ₁.injective
    rw [h, hσ₁a]
  set π : Perm Δ := swap (σ₁ b) d * σ₁ with hπ
  have hπa : π a = c := by
    rw [hπ, Perm.mul_apply, hσ₁a]
    exact swap_apply_of_ne_of_ne (Ne.symm hσ₁b) hcd
  have hπb : π b = d := by
    rw [hπ, Perm.mul_apply, swap_apply_left]
  -- two points outside `{c, d}`
  have hcard2 : ({c, d} : Finset Δ).card < (Finset.univ : Finset Δ).card := by
    calc ({c, d} : Finset Δ).card ≤ 2 := Finset.card_le_two
      _ < _ := by rw [Finset.card_univ]; omega
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard2
  have hcard3 : ({c, d, u} : Finset Δ).card < (Finset.univ : Finset Δ).card := by
    calc ({c, d, u} : Finset Δ).card ≤ 3 := Finset.card_le_three
      _ < _ := by rw [Finset.card_univ]; exact h4
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
  obtain ⟨huc, hud⟩ := hu
  obtain ⟨hvc, hvd, hvu⟩ := hv
  by_cases hs : Perm.sign π = 1
  · exact ⟨π, Equiv.Perm.mem_alternatingGroup.2 hs, hπa, hπb⟩
  · refine ⟨swap u v * π, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap (Ne.symm hvu)]
      rcases Int.units_eq_one_or (Perm.sign π) with h | h
      · exact absurd h hs
      · rw [h]
        decide
    · rw [Perm.mul_apply, hπa]
      exact swap_apply_of_ne_of_ne (Ne.symm huc) (Ne.symm hvc)
    · rw [Perm.mul_apply, hπb]
      exact swap_apply_of_ne_of_ne (Ne.symm hud) (Ne.symm hvd)

/-- **Lemma 5.1.** Let `G` be a group of permutations of `[5]^k` that contains `A₅^k`, acting
coordinatewise, and that acts transitively on the coordinates through elements in product form.
Then `G` is primitive. -/
theorem lemma51 {G : Subgroup (Perm (Fin k → Fin 5))}
    (hbase : ∀ σ : Fin k → Perm (Fin 5), (∀ j, σ j ∈ alternatingGroup (Fin 5)) → baseElt σ ∈ G)
    (htop : ∀ i j : Fin k, ∃ g ∈ G, ∃ τ : Perm (Fin k), ∃ σ : Fin k → Perm (Fin 5),
      (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j) :
    MulAction.IsPreprimitive G (Fin k → Fin 5) :=
  productAction_isPreprimitive (by simp)
    (fun a b c d hab hcd => alternatingGroup_two_transitive (by simp) a b c d hab hcd) hbase htop

end GaloisGroups
