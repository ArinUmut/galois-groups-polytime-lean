import Mathlib

/-!
# Subdirect products of nonabelian simple groups (Lemma 2.8)

Let `T` be a simple group.

* `prod_eq_top_or_graph`: a subgroup `P ≤ T × T` whose two projections are onto is either `T × T`
  or the graph `{(a, φ a)}` of an automorphism `φ` of `T` (Goursat's lemma for simple groups).
* `subdirect_eq_top`: let `T` be nonabelian and let `M ≤ T^ι` with `ι` finite. If `M` maps onto
  every coordinate and onto every pair of distinct coordinates, then `M = T^ι`.
* `subdirect_eq_top_of_not_linked`: if `M` maps onto every coordinate and no two distinct
  coordinates are *linked* (coordinates `i ≠ j` are linked if `m j = φ (m i)` for all `m ∈ M`, for
  some automorphism `φ`), then `M = T^ι`. This is the form in which Lemma 2.8 is used in the proof
  of Lemma 3.5.

The proof of `subdirect_eq_top` uses iterated commutators: the elements of `M` that are trivial on
a set `S` of coordinates still map onto `T` at a coordinate `i ∉ S`, because `T = [T, T]`.
-/

namespace GaloisGroups

open scoped commutatorElement

variable {T : Type*} [Group T] [IsSimpleGroup T]

/-- **Goursat's lemma for a simple group.** A subgroup of `T × T` with both projections onto is
`T × T` or the graph of an automorphism. -/
theorem prod_eq_top_or_graph (P : Subgroup (T × T)) (h1 : ∀ a, ∃ b, (a, b) ∈ P)
    (h2 : ∀ b, ∃ a, (a, b) ∈ P) :
    P = ⊤ ∨ ∃ φ : T ≃* T, ∀ a b, (a, b) ∈ P ↔ b = φ a := by
  let N₁ : Subgroup T := P.comap (MonoidHom.inl T T)
  let N₂ : Subgroup T := P.comap (MonoidHom.inr T T)
  have hN₁ : N₁.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hn' : (n, (1 : T)) ∈ P := hn
    obtain ⟨s, hs⟩ := h1 g
    have h3 := P.mul_mem (P.mul_mem hs hn') (P.inv_mem hs)
    have e : ((g, s) * (n, 1) * (g, s)⁻¹ : T × T) = (g * n * g⁻¹, 1) := by simp
    rw [e] at h3
    exact h3
  have hN₂ : N₂.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hn' : ((1 : T), n) ∈ P := hn
    obtain ⟨s, hs⟩ := h2 g
    have h3 := P.mul_mem (P.mul_mem hs hn') (P.inv_mem hs)
    have e : ((s, g) * (1, n) * (s, g)⁻¹ : T × T) = (1, g * n * g⁻¹) := by simp
    rw [e] at h3
    exact h3
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N₁ with hb₁ | ht₁
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N₂ with hb₂ | ht₂
    · -- both kernels trivial: `P` is the graph of an automorphism
      right
      choose φ hφ using h1
      have huniq : ∀ a b, (a, b) ∈ P → b = φ a := by
        intro a b hab
        have h3 := P.mul_mem (P.inv_mem (hφ a)) hab
        have e : ((a, φ a)⁻¹ * (a, b) : T × T) = (1, (φ a)⁻¹ * b) := by simp
        rw [e] at h3
        have h4 : (φ a)⁻¹ * b ∈ N₂ := h3
        rw [hb₂, Subgroup.mem_bot] at h4
        exact (inv_mul_eq_one.1 h4).symm
      have hmul : ∀ a a', φ (a * a') = φ a * φ a' := by
        intro a a'
        have h3 := P.mul_mem (hφ a) (hφ a')
        have e : ((a, φ a) * (a', φ a') : T × T) = (a * a', φ a * φ a') := rfl
        rw [e] at h3
        exact (huniq _ _ h3).symm
      have hinj : Function.Injective φ := by
        intro a a' h
        have h3 := P.mul_mem (P.inv_mem (hφ a)) (hφ a')
        have e : ((a, φ a)⁻¹ * (a', φ a') : T × T) = (a⁻¹ * a', 1) := by simp [h]
        rw [e] at h3
        have h4 : a⁻¹ * a' ∈ N₁ := h3
        rw [hb₁, Subgroup.mem_bot] at h4
        exact inv_mul_eq_one.1 h4
      have hsurj : Function.Surjective φ := by
        intro b
        obtain ⟨a, ha⟩ := h2 b
        exact ⟨a, (huniq a b ha).symm⟩
      refine ⟨MulEquiv.ofBijective (MonoidHom.mk' φ hmul) ⟨hinj, hsurj⟩, fun a b => ?_⟩
      constructor
      · exact huniq a b
      · intro hb
        rw [hb]
        exact hφ a
    · -- `1 × T ≤ P`, so `P = ⊤`
      left
      rw [eq_top_iff]
      rintro ⟨a, b⟩ -
      obtain ⟨b', hb'⟩ := h1 a
      have h3 : ((1 : T), b'⁻¹ * b) ∈ P := by
        have h4 : b'⁻¹ * b ∈ N₂ := by
          rw [ht₂]
          exact Subgroup.mem_top _
        exact h4
      have h5 := P.mul_mem hb' h3
      have e : ((a, b') * (1, b'⁻¹ * b) : T × T) = (a, b) := by simp
      rw [e] at h5
      exact h5
  · left
    rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    obtain ⟨a', ha'⟩ := h2 b
    have h3 : (a * a'⁻¹, (1 : T)) ∈ P := by
      have h4 : a * a'⁻¹ ∈ N₁ := by
        rw [ht₁]
        exact Subgroup.mem_top _
      exact h4
    have h5 := P.mul_mem h3 ha'
    have e : ((a * a'⁻¹, 1) * (a', b) : T × T) = (a, b) := by simp
    rw [e] at h5
    exact h5

/-- A nonabelian simple group is perfect. -/
theorem commutator_top_eq_top (hT : ∃ a b : T, a * b ≠ b * a) :
    ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hT
    have h1 : ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact hab h1
  · exact h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Subdirect products.** Let `T` be nonabelian simple and `M ≤ T^ι`. If `M` maps onto every
coordinate and onto every pair of distinct coordinates, then `M = T^ι`. -/
theorem subdirect_eq_top (hT : ∃ a b : T, a * b ≠ b * a) (M : Subgroup (ι → T))
    (h1 : ∀ i a, ∃ m ∈ M, m i = a)
    (h2 : ∀ i j, i ≠ j → ∀ a b, ∃ m ∈ M, m i = a ∧ m j = b) : M = ⊤ := by
  -- elements of `M` trivial on `S` still map onto `T` at `i ∉ S`
  have key : ∀ i (S : Finset ι), i ∉ S → ∀ a : T, ∃ m ∈ M, (∀ l ∈ S, m l = 1) ∧ m i = a := by
    intro i S
    induction S using Finset.induction_on with
    | empty =>
      intro _ a
      obtain ⟨m, hm, hmi⟩ := h1 i a
      exact ⟨m, hm, fun l hl => absurd hl (Finset.notMem_empty l), hmi⟩
    | insert j S hjS ih =>
      intro hi
      have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
      have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
      let H : Subgroup T :=
        { carrier := {a | ∃ m ∈ M, (∀ l ∈ insert j S, m l = 1) ∧ m i = a}
          mul_mem' := by
            rintro _ _ ⟨m, hm, hm1, rfl⟩ ⟨m', hm', hm'1, rfl⟩
            refine ⟨m * m', M.mul_mem hm hm', fun l hl => ?_, rfl⟩
            simp [hm1 l hl, hm'1 l hl]
          one_mem' := ⟨1, M.one_mem, fun _ _ => rfl, rfl⟩
          inv_mem' := by
            rintro _ ⟨m, hm, hm1, rfl⟩
            refine ⟨m⁻¹, M.inv_mem hm, fun l hl => ?_, rfl⟩
            simp [hm1 l hl] }
      have hcomm : ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ ≤ H := by
        rw [Subgroup.commutator_le]
        intro g₁ _ g₂ _
        obtain ⟨m, hm, hmS, hmi⟩ := ih hiS g₁
        obtain ⟨m', hm', hm'i, hm'j⟩ := h2 i j hij g₂ 1
        refine ⟨⁅m, m'⁆, ?_, fun l hl => ?_, ?_⟩
        · rw [commutatorElement_def]
          exact M.mul_mem (M.mul_mem (M.mul_mem hm hm') (M.inv_mem hm)) (M.inv_mem hm')
        · rcases Finset.mem_insert.1 hl with rfl | hl
          · simp [commutatorElement_def, hm'j]
          · simp [commutatorElement_def, hmS l hl]
        · simp [commutatorElement_def, hmi, hm'i]
      intro a
      have ha : a ∈ H := by
        rw [commutator_top_eq_top hT] at hcomm
        exact hcomm (Subgroup.mem_top a)
      exact ha
  -- every `Pi.mulSingle i a` lies in `M`
  have hsingle : ∀ i (a : T), Pi.mulSingle i a ∈ M := by
    intro i a
    obtain ⟨m, hm, hm1, hmi⟩ := key i (Finset.univ.erase i) (Finset.notMem_erase i _) a
    have e : m = Pi.mulSingle i a := by
      funext l
      by_cases hl : l = i
      · subst hl
        simp [hmi]
      · rw [Pi.mulSingle_eq_of_ne hl]
        exact hm1 l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
    rw [← e]
    exact hm
  have hle : Subgroup.pi Set.univ (fun _ : ι => (⊤ : Subgroup T)) ≤ M := by
    rw [Subgroup.pi_le_iff]
    intro i
    rintro _ ⟨a, -, rfl⟩
    exact hsingle i a
  rw [Subgroup.pi_top] at hle
  exact top_le_iff.1 hle

/-- **Lemma 2.8, as used in Lemma 3.5.** Let `T` be nonabelian simple and `M ≤ T^ι` map onto every
coordinate. If no two distinct coordinates are linked, then `M = T^ι`. -/
theorem subdirect_eq_top_of_not_linked (hT : ∃ a b : T, a * b ≠ b * a) (M : Subgroup (ι → T))
    (h1 : ∀ i a, ∃ m ∈ M, m i = a)
    (hlink : ∀ i j, i ≠ j → ¬ ∃ φ : T ≃* T, ∀ m ∈ M, m j = φ (m i)) : M = ⊤ := by
  apply subdirect_eq_top hT M h1
  intro i j hij a b
  let F : (ι → T) →* T × T :=
    (Pi.evalMonoidHom (fun _ => T) i).prod (Pi.evalMonoidHom (fun _ => T) j)
  let P : Subgroup (T × T) := M.map F
  have hmemP : ∀ m ∈ M, (m i, m j) ∈ P := fun m hm => ⟨m, hm, rfl⟩
  have hP1 : ∀ a, ∃ b, (a, b) ∈ P := by
    intro a
    obtain ⟨m, hm, hmi⟩ := h1 i a
    exact ⟨m j, hmi ▸ hmemP m hm⟩
  have hP2 : ∀ b, ∃ a, (a, b) ∈ P := by
    intro b
    obtain ⟨m, hm, hmj⟩ := h1 j b
    exact ⟨m i, hmj ▸ hmemP m hm⟩
  rcases prod_eq_top_or_graph P hP1 hP2 with htop | ⟨φ, hφ⟩
  · have hab : (a, b) ∈ P := by
      rw [htop]
      exact Subgroup.mem_top _
    obtain ⟨m, hm, hmab⟩ := Subgroup.mem_map.1 hab
    have e1 : m i = a := congrArg Prod.fst hmab
    have e2 : m j = b := congrArg Prod.snd hmab
    exact ⟨m, hm, e1, e2⟩
  · exfalso
    apply hlink i j hij
    exact ⟨φ, fun m hm => (hφ (m i) (m j)).1 (hmemP m hm)⟩

/-- Coordinates `i` and `j` are linked in `M` if `m j = φ (m i)` for all `m ∈ M`, for some
automorphism `φ` of `T`. -/
def Linked (M : Subgroup (ι → T)) (i j : ι) : Prop := ∃ φ : T ≃* T, ∀ m ∈ M, m j = φ (m i)

omit [IsSimpleGroup T] [Fintype ι] [DecidableEq ι] in
theorem linked_refl (M : Subgroup (ι → T)) (i : ι) : Linked M i i :=
  ⟨MulEquiv.refl T, fun _ _ => rfl⟩

omit [IsSimpleGroup T] [Fintype ι] [DecidableEq ι] in
theorem linked_symm {M : Subgroup (ι → T)} {i j : ι} (h : Linked M i j) : Linked M j i := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, fun m hm => by rw [hφ m hm, MulEquiv.symm_apply_apply]⟩

omit [IsSimpleGroup T] [Fintype ι] [DecidableEq ι] in
theorem linked_trans {M : Subgroup (ι → T)} {i j l : ι} (h₁ : Linked M i j)
    (h₂ : Linked M j l) : Linked M i l := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  exact ⟨φ.trans ψ, fun m hm => by rw [hψ m hm, hφ m hm]; rfl⟩

/-- **Lemma 2.8.** Let `T` be nonabelian simple and let `M ≤ T^ι` map onto every coordinate. Then
there are a representative `rep i` for the linking class of each coordinate `i` and automorphisms
`φ i` of `T` such that `M` consists exactly of the `f` with `f i = φ i (f (rep i))` for all `i`.
Thus `M` is the product, over the linking classes, of diagonal subgroups isomorphic to `T`. -/
theorem subdirect_structure (hT : ∃ a b : T, a * b ≠ b * a) (M : Subgroup (ι → T))
    (h1 : ∀ i a, ∃ m ∈ M, m i = a) :
    ∃ (rep : ι → ι) (φ : ι → T ≃* T), (∀ i j, rep i = rep j ↔ Linked M i j) ∧
      (∀ i, rep (rep i) = rep i) ∧ ∀ f : ι → T, f ∈ M ↔ ∀ i, f i = φ i (f (rep i)) := by
  let s : Setoid ι := ⟨Linked M, ⟨linked_refl M, linked_symm, linked_trans⟩⟩
  let rep : ι → ι := fun i => (Quotient.mk s i).out
  have hrep : ∀ i, Linked M (rep i) i := fun i => Quotient.exact (Quotient.out_eq (Quotient.mk s i))
  have hrep_eq : ∀ i j, rep i = rep j ↔ Linked M i j := by
    intro i j
    constructor
    · intro h
      have h' := hrep j
      rw [← h] at h'
      exact linked_trans (linked_symm (hrep i)) h'
    · intro h
      have e : Quotient.mk s i = Quotient.mk s j := Quotient.sound h
      show (Quotient.mk s i).out = (Quotient.mk s j).out
      rw [e]
  have hrep_rep : ∀ i, rep (rep i) = rep i := fun i => (hrep_eq _ _).2 (hrep i)
  choose φ hφ using hrep
  refine ⟨rep, φ, hrep_eq, hrep_rep, fun f => ⟨fun hf i => hφ i f hf, fun hf => ?_⟩⟩
  -- the projection of `M` onto the representative coordinates is onto
  let res : (ι → T) →* ({i : ι // rep i = i} → T) :=
    { toFun := fun g r => g r.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hMR : M.map res = ⊤ := by
    apply subdirect_eq_top_of_not_linked hT
    · intro r a
      obtain ⟨m, hm, hmr⟩ := h1 r.1 a
      exact ⟨res m, ⟨m, hm, rfl⟩, hmr⟩
    · intro r r' hrr' ⟨ψ, hψ⟩
      apply hrr'
      apply Subtype.ext
      have hl : Linked M r.1 r'.1 := ⟨ψ, fun m hm => hψ (res m) ⟨m, hm, rfl⟩⟩
      rw [← r.2, ← r'.2]
      exact (hrep_eq _ _).2 hl
  have hf' : res f ∈ M.map res := by
    rw [hMR]
    exact Subgroup.mem_top _
  obtain ⟨m, hm, hmf⟩ := Subgroup.mem_map.1 hf'
  have e : m = f := by
    funext i
    have h2 : m (rep i) = f (rep i) := congrFun hmf ⟨rep i, hrep_rep i⟩
    rw [hφ i m hm, h2, ← hf i]
  rw [← e]
  exact hm

end GaloisGroups
