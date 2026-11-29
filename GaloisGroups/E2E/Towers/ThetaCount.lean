import GaloisGroups.E2E.Towers.ThetaChars

/-!
# The number `t_S` of generators of `Θ_S` (Theorem 6.2 (b))

* `topMap h`: the action of `h ∈ W_n` on the nodes of level `k`; `topOf_nodeMap_eq` relates it to
  the node maps at deeper levels.
* `wPar_conj`, `deepPar_conj`: for `h ∈ W_n` and `g ∈ K`, the deep parities of `h g h⁻¹` are those
  of `g` with the coefficients moved by `topMap h`.
-/

namespace GaloisGroups

open Finset

variable {n k : ℕ}

/-- The leaf with top `k` coordinates `u` and zeros below. -/
def extTop (u : {l : Fin n // (l : ℕ) < k} → ZMod 2) : Fin n → ZMod 2 :=
  fun l => if h : (l : ℕ) < k then u ⟨l, h⟩ else 0

/-- The action of `h` on the nodes of level `k`. -/
def topMap (h : Equiv.Perm (Fin n → ZMod 2)) (u : {l : Fin n // (l : ℕ) < k} → ZMod 2) :
    {l : Fin n // (l : ℕ) < k} → ZMod 2 :=
  fun l => h (extTop u) l.1

/-- For a tree automorphism, the top `k` coordinates of `h x` depend only on those of `x`. -/
theorem IsTreeAut.apply_top {h : Equiv.Perm (Fin n → ZMod 2)} (hh : IsTreeAut h)
    {x x' : Fin n → ZMod 2} (hxx : ∀ l : Fin n, (l : ℕ) < k → x l = x' l) (l : Fin n)
    (hl : (l : ℕ) < k) : h x l = h x' l := by
  rw [hh.apply_eq, hh.apply_eq, hxx l hl]
  congr 2
  funext m
  exact hxx m.1 (lt_trans m.2 hl)

theorem topOf_nodeMap_eq {h : Equiv.Perm (Fin n → ZMod 2)} (hh : IsTreeAut h) (i : Fin n)
    (hik : k ≤ (i : ℕ)) (y : {l : Fin n // l < i} → ZMod 2) :
    topOf i hik (nodeMap h i y) = topMap h (topOf i hik y) := by
  funext l
  simp only [topOf, nodeMap, below, topMap]
  refine hh.apply_top (fun m hm => ?_) l.1 l.2
  have hmi : m < i := Fin.lt_def.mpr (lt_of_lt_of_le hm hik)
  simp [extBelow, extTop, hmi, hm, topOf]

theorem coordData_inv_nodeMap {h : Equiv.Perm (Fin n → ZMod 2)} (hh : h ∈ wreathW n) (i : Fin n)
    (z : {l : Fin n // l < i} → ZMod 2) :
    coordData h⁻¹ i (nodeMap h i z) = coordData h i z := by
  have hinv := isTreeAut_of_mem_wreathW ((wreathW n).inv_mem hh)
  have h0 : coordData (h⁻¹ * h) i z = 0 := by
    rw [inv_mul_cancel]
    simp [coordData]
  rw [coordData_mul hinv] at h0
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination h0 - coordData h i z * two

/-- **Conjugation of weighted parities.** For `h ∈ W_n`, `g ∈ K` and a weight `w` at level `i` that
depends only on the top `k` coordinates (`hw`), the parity of `h g h⁻¹` weighted by `w` is the parity
of `g` weighted by `w ∘ nodeMap h`. -/
theorem wPar_conj {h g : Equiv.Perm (Fin n → ZMod 2)} (hh : h ∈ wreathW n) (hg : g ∈ wreathW n)
    (i : Fin n) (w : ({l : Fin n // l < i} → ZMod 2) → ZMod 2)
    (hw : ∀ z, w (nodeMap h i (nodeMap g i z)) = w (nodeMap h i z)) :
    wPar i w (h * g * h⁻¹) = wPar i (fun z => w (nodeMap h i z)) g := by
  have hht := isTreeAut_of_mem_wreathW hh
  have hgt := isTreeAut_of_mem_wreathW hg
  have hinv := (wreathW n).inv_mem hh
  have hsplit : ∀ y, coordData (h * g * h⁻¹) i y = coordData h i (nodeMap g i (nodeMap h⁻¹ i y)) +
      coordData g i (nodeMap h⁻¹ i y) + coordData h⁻¹ i y := by
    intro y
    rw [coordData_mul (hht.mul hgt), coordData_mul hht]
  simp only [wPar, hsplit]
  -- reindex `y = nodeMap h z`
  have hbij := nodeMap_bijective hh i
  have hre : ∀ F : ({l : Fin n // l < i} → ZMod 2) → ZMod 2,
      ∑ y, F y = ∑ z, F (nodeMap h i z) := fun F =>
    (Function.Bijective.sum_comp hbij F).symm
  have hinvmap : ∀ z, nodeMap h⁻¹ i (nodeMap h i z) = z := by
    intro z
    rw [← nodeMap_mul (isTreeAut_of_mem_wreathW hinv), inv_mul_cancel, nodeMap,
      Equiv.Perm.one_apply, below_extBelow]
  rw [hre]
  simp only [hinvmap, coordData_inv_nodeMap hh, mul_add, Finset.sum_add_distrib]
  -- the terms with `coordData h` cancel after reindexing by `nodeMap g`
  have hcancel : ∑ z, w (nodeMap h i z) * coordData h i (nodeMap g i z) =
      ∑ z, w (nodeMap h i z) * coordData h i z := by
    rw [← Function.Bijective.sum_comp (nodeMap_bijective hg i)
      (fun z => w (nodeMap h i z) * coordData h i z)]
    exact Finset.sum_congr rfl fun z _ => by rw [hw]
  rw [hcancel]
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination (∑ z, w (nodeMap h i z) * coordData h i z) * two

/-- **Conjugation of deep parities.** For `h ∈ W_n` and `g ∈ K`,
`deepPar c (h g h⁻¹) = deepPar c' g` with `c' i u = c i (topMap h u)`. -/
theorem deepPar_conj (c : Fin n → ({l : Fin n // (l : ℕ) < k} → ZMod 2) → ZMod 2)
    {h : Equiv.Perm (Fin n → ZMod 2)} (hh : h ∈ wreathW n) {g : wreathW n}
    (hg : g ∈ truncKer n k) :
    deepPar c (h * g.1 * h⁻¹) = deepPar (fun i u => c i (topMap h u)) g.1 := by
  have hht := isTreeAut_of_mem_wreathW hh
  simp only [deepPar]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hik
  · rw [wPar_conj hh g.2 i _ fun z => by
      simp only [Function.comp, topOf_nodeMap_eq hht i hik, topOf_nodeMap hg i hik]]
    congr 1
    funext z
    simp only [Function.comp, topOf_nodeMap_eq hht i hik]
  · rfl

/-! ### The `|S| + 1` classes of level-`k` nodes -/

open scoped Classical in
/-- The class of a node `u` of level `k`: the least `s ∈ S` with `u_s = 0`, or `none`. -/
noncomputable def nodeClass (S : Finset (Fin n)) (u : {l : Fin n // (l : ℕ) < k} → ZMod 2) :
    Option (Fin n) :=
  if hZ : (S.filter fun s => extTop u s = 0).Nonempty then some ((S.filter fun s => extTop u s = 0).min' hZ)
  else none

/-- The representative node of a class. -/
def classRep (S : Finset (Fin n)) : Option (Fin n) → {l : Fin n // (l : ℕ) < k} → ZMod 2
  | none => fun l => if l.1 ∈ S then 1 else 0
  | some s => fun l => if l.1 ∈ S ∧ l.1 < s then 1 else 0

theorem zmod2_eq_one_of_ne_zero'' {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a h; decide

theorem extTop_apply {u : {l : Fin n // (l : ℕ) < k} → ZMod 2} {l : Fin n} (hl : (l : ℕ) < k) :
    extTop u l = u ⟨l, hl⟩ := by simp [extTop, hl]

/-- **Every node of level `k` is moved by `H_S` to the representative of its class.** -/
theorem exists_stab_topMap {S : Finset (Fin n)}
    (u : {l : Fin n // (l : ℕ) < k} → ZMod 2) :
    ∃ h : wreathW n, h ∈ stabW S ∧ topMap h.1 u = classRep S (nodeClass S u) := by
  classical
  set w := classRep S (nodeClass S u) with hw
  set v : Fin n → ZMod 2 := extTop u + extTop w with hv
  have two : (2 : ZMod 2) = 0 := rfl
  by_cases hZ : (S.filter fun s => extTop u s = 0).Nonempty
  · -- the class of the first zero `s₀`
    set s₀ := (S.filter fun s => extTop u s = 0).min' hZ with hs₀
    have hcl : nodeClass S u = some s₀ := by simp [nodeClass, hZ, hs₀]
    have hs₀mem := Finset.min'_mem _ hZ
    rw [← hs₀, Finset.mem_filter] at hs₀mem
    obtain ⟨hs₀S, hus₀⟩ := hs₀mem
    have hmin : ∀ s ∈ S, s < s₀ → extTop u s = 1 := by
      intro s hs hlt
      by_contra hne
      have hmem : s ∈ S.filter fun s => extTop u s = 0 :=
        Finset.mem_filter.mpr ⟨hs, by
          rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (extTop u s) with h | h
          · exact h
          · exact absurd h hne⟩
      exact absurd (Finset.min'_le _ s hmem) (not_le.mpr hlt)
    let φ : ∀ i : Fin n, ({l : Fin n // l < i} → ZMod 2) → ZMod 2 := fun i y =>
      if i ∈ S then (if s₀ < i then v i * (1 + extBelow i y s₀) else 0) else v i
    obtain ⟨h, hW, hform⟩ := exists_mem_wreathW_coord φ
    have hφx : ∀ x : Fin n → ZMod 2, ∀ i : Fin n, φ i (below i x) =
        if i ∈ S then (if s₀ < i then v i * (1 + x s₀) else 0) else v i := by
      intro x i
      simp only [φ]
      split_ifs with h1 h2
      · simp [extBelow, below, h2]
      · rfl
      · rfl
    refine ⟨⟨h, hW⟩, fun x => ?_, ?_⟩
    · show bmono S (h x) = bmono S x
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x s₀) with hx | hx
      · -- both vanish
        rw [bmono_apply, bmono_apply, ite_eq_right (fun hall => by
            have := hall s₀ hs₀S
            rw [hform, hφx, ite_eq_left hs₀S, ite_eq_right (lt_irrefl s₀), add_zero, hx] at this
            exact zero_ne_one this),
          ite_eq_right (fun hall => by rw [hall s₀ hs₀S] at hx; exact one_ne_zero hx)]
      · simp only [bmono]
        refine Finset.prod_congr rfl fun s hs => ?_
        rw [hform, hφx, ite_eq_left hs, hx]
        split_ifs
        · linear_combination v s * two
        · rw [add_zero]
    · funext l
      show h (extTop u) l.1 = w l
      have hl := l.2
      rw [hform, hφx, ← extTop_apply (u := w) hl]
      have hvl : v l.1 = extTop u l.1 + extTop w l.1 := rfl
      have hwl : extTop w l.1 = if l.1 ∈ S ∧ l.1 < s₀ then 1 else 0 := by
        rw [extTop_apply hl, hw, hcl]
        rfl
      by_cases hlS : l.1 ∈ S
      · rw [ite_eq_left hlS]
        by_cases hlt : s₀ < l.1
        · rw [ite_eq_left hlt, hus₀, hvl]
          linear_combination (extTop u l.1) * two
        · rw [ite_eq_right hlt, add_zero, hwl]
          rcases lt_or_eq_of_le (not_lt.mp hlt) with h' | h'
          · rw [ite_eq_left ⟨hlS, h'⟩, hmin l.1 hlS h']
          · rw [ite_eq_right (fun hh => lt_irrefl _ (h' ▸ hh.2)), h', hus₀]
      · rw [ite_eq_right hlS, hvl]
        linear_combination (extTop u l.1) * two
  · -- no zero on `S`: the class `none`
    have hcl : nodeClass S u = none := by simp [nodeClass, hZ]
    have hone : ∀ s ∈ S, extTop u s = 1 := by
      intro s hs
      by_contra hne
      apply hZ
      refine ⟨s, Finset.mem_filter.mpr ⟨hs, ?_⟩⟩
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (extTop u s) with h | h
      · exact h
      · exact absurd h hne
    let φ : ∀ i : Fin n, ({l : Fin n // l < i} → ZMod 2) → ZMod 2 := fun i _ =>
      if i ∈ S then 0 else v i
    obtain ⟨h, hW, hform⟩ := exists_mem_wreathW_coord φ
    refine ⟨⟨h, hW⟩, fun x => ?_, ?_⟩
    · show bmono S (h x) = bmono S x
      simp only [bmono]
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [hform]
      simp [φ, hs]
    · funext l
      show h (extTop u) l.1 = w l
      have hl := l.2
      rw [hform, ← extTop_apply (u := w) hl]
      have hwl : extTop w l.1 = if l.1 ∈ S then 1 else 0 := by
        rw [extTop_apply hl, hw, hcl]
        rfl
      by_cases hlS : l.1 ∈ S
      · simp only [φ, ite_eq_left hlS, add_zero]
        rw [hwl, ite_eq_left hlS, hone l.1 hlS]
      · simp only [φ, ite_eq_right hlS]
        show extTop u l.1 + (extTop u l.1 + extTop w l.1) = extTop w l.1
        linear_combination (extTop u l.1) * two

/-! ### Counting the characters of `H_S` -/

theorem finite_hom_units (G : Type*) [Group G] [Finite G] : Finite (G →* ℤˣ) :=
  Finite.of_injective (fun χ : G →* ℤˣ => (χ : G → ℤˣ)) DFunLike.coe_injective

/-- A character with values `± 1`, as a `ℚ`-valued character. -/
def unitsCharToRat {H : Type*} [Group H] (χ : H →* ℤˣ) : H →* ℚ where
  toFun h := ((χ h : ℤ) : ℚ)
  map_one' := by simp
  map_mul' a b := by simp

theorem unitsCharToRat_injective {H : Type*} [Group H] :
    Function.Injective (unitsCharToRat (H := H)) := by
  intro χ χ' h
  refine MonoidHom.ext fun g => Units.ext ?_
  exact Int.cast_injective (DFunLike.congr_fun h g)

/-- **Characters trivial on a subgroup** (Dedekind's independence of characters): there are at most
`[H : K]` of them. -/
theorem card_hom_trivial_on_le {H : Type*} [Group H] [Finite H] (K : Subgroup H) :
    Nat.card {χ : H →* ℤˣ // ∀ g ∈ K, χ g = 1} ≤ K.index := by
  classical
  have := finite_hom_units H
  have : Fintype {χ : H →* ℤˣ // ∀ g ∈ K, χ g = 1} := Fintype.ofFinite _
  have : Fintype (H ⧸ K) := Fintype.ofFinite _
  let F : {χ : H →* ℤˣ // ∀ g ∈ K, χ g = 1} → (H ⧸ K → ℚ) := fun χ =>
    Quotient.lift (fun h => ((χ.1 h : ℤ) : ℚ)) (fun a b hab => by
      have hk := χ.2 _ (QuotientGroup.leftRel_apply.mp hab)
      rw [map_mul, map_inv, inv_mul_eq_one] at hk
      simp only [hk])
  have hli : LinearIndependent ℚ F := by
    apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (QuotientGroup.mk : H → H ⧸ K))
    have : (LinearMap.funLeft ℚ ℚ (QuotientGroup.mk : H → H ⧸ K)) ∘ F =
        fun χ => (unitsCharToRat χ.1 : H → ℚ) := by
      funext χ h
      rfl
    have hD : LinearIndependent ℚ (M := H → ℚ) (fun f => f : (H →* ℚ) → H → ℚ) :=
      linearIndependent_monoidHom H ℚ
    have hD2 := hD.comp (fun χ : {χ : H →* ℤˣ // ∀ g ∈ K, χ g = 1} => unitsCharToRat χ.1)
      (unitsCharToRat_injective.comp Subtype.val_injective)
    rw [this]
    exact hD2
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at this
  rw [Nat.card_eq_fintype_card, Subgroup.index, Nat.card_eq_fintype_card]
  exact this

theorem card_subtype_ge {k : ℕ} : Nat.card {i : Fin n // k ≤ (i : ℕ)} = n - k := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmap : (Finset.univ.filter fun i : Fin n => k ≤ (i : ℕ)).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨m, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, hmap, Nat.card_Ico]
open scoped Classical in
/-- **The number of generators of `Θ_S`** (Theorem 6.2 (b)): for `S ⊆ {0, …, k - 1}` and
`k ≤ n`, `|Hom(H_S, {±1})| ≤ 2 ^ (2 ^ k - 1) · 2 ^ ((n - k)(|S| + 1))`; that is,
`t_S ≤ 2 ^ k - 1 + (|S| + 1)(n - k)`, where `n = r - 1`. The first factor bounds the characters
trivial on `K = ker(W_n → W_k)`; the second counts the parities of the flips at the levels `≥ k`
below the `|S| + 1` classes of level-`k` nodes. -/
theorem card_hom_stabW_le {S : Finset (Fin n)} (hS : ∀ l ∈ S, (l : ℕ) < k) (hk : k ≤ n) :
    Nat.card (stabW S →* ℤˣ) ≤ 2 ^ (2 ^ k - 1) * 2 ^ ((n - k) * (S.card + 1)) := by
  classical
  set incl := Subgroup.inclusion (truncKer_le_stabW (n := n) (k := k) hS)
  let res : (stabW S →* ℤˣ) →* (truncKer n k →* ℤˣ) :=
    { toFun := fun χ => χ.comp incl
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have := finite_hom_units (stabW S)
  have := finite_hom_units (truncKer n k)
  -- `|Hom(H_S)| = |ker res| · |range res|`
  have hcard : Nat.card (stabW S →* ℤˣ) = Nat.card res.range * Nat.card res.ker := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange res).toEquiv,
      ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  -- the kernel
  have hker : Nat.card res.ker ≤ 2 ^ (2 ^ k - 1) := by
    have h1 : Nat.card res.ker ≤ Nat.card {χ : stabW S →* ℤˣ // ∀ g ∈ incl.range, χ g = 1} := by
      refine Nat.card_le_card_of_injective (fun χ => ⟨χ.1, ?_⟩) ?_
      · rintro _ ⟨g, rfl⟩
        exact DFunLike.congr_fun (MonoidHom.mem_ker.mp χ.2) g
      · intro χ χ' h
        exact Subtype.ext (Subtype.mk.inj h)
    have h2 := card_hom_trivial_on_le incl.range
    rw [Subgroup.inclusion_range] at h2
    have h3 : ((truncKer n k).subgroupOf (stabW S)).index ≤ (truncKer n k).index := by
      have := Subgroup.relIndex_mul_index (truncKer_le_stabW (n := n) (k := k) hS)
      have hpos : 0 < (stabW S).index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
      rw [Subgroup.relIndex] at this
      nlinarith
    rw [Subgroup.inclusion_range] at h1
    exact h1.trans (h2.trans (h3.trans (index_truncKer_le hk)))
  -- the range: the coefficients are constant on the classes
  have hinv : ∀ ψ ∈ res.range, ∀ i : Fin n, k ≤ (i : ℕ) → ∀ u,
      deepCoeff ψ i u = deepCoeff ψ i (classRep S (nodeClass S u)) := by
    rintro ψ ⟨χ, rfl⟩ i hik u
    obtain ⟨h, hh, hu⟩ := exists_stab_topMap (S := S) u
    set c := deepCoeff (res χ)
    have hconj : deepChar c = deepChar (fun i u => c i (topMap h.1 u)) := by
      refine MonoidHom.ext fun g => ?_
      have hgc : h * g.1 * h⁻¹ ∈ truncKer n k := (truncKer_normal k).conj_mem g.1 g.2 h
      have e1 : deepChar c ⟨h * g.1 * h⁻¹, hgc⟩ = res χ ⟨h * g.1 * h⁻¹, hgc⟩ := by
        rw [← eq_deepChar (res χ)]
      have e2 : res χ ⟨h * g.1 * h⁻¹, hgc⟩ = res χ g := by
        show χ (incl ⟨h * g.1 * h⁻¹, hgc⟩) = χ (incl g)
        have : incl ⟨h * g.1 * h⁻¹, hgc⟩ = ⟨h, hh⟩ * incl g * (⟨h, hh⟩)⁻¹ := rfl
        rw [this, map_mul, map_mul, map_inv, mul_comm (χ ⟨h, hh⟩), mul_assoc, mul_inv_cancel,
          mul_one]
      have e3 : deepChar c ⟨h * g.1 * h⁻¹, hgc⟩ =
          deepChar (fun i u => c i (topMap h.1 u)) g := by
        show signOf (deepPar c (h.1 * g.1.1 * h.1⁻¹)) = signOf (deepPar _ g.1.1)
        rw [deepPar_conj c h.2 g.2]
      rw [← e3, e1, e2, ← eq_deepChar (res χ)]
    have := deepChar_coeff_eq hconj i hik u
    rw [this, hu]
  let T := {i : Fin n // k ≤ (i : ℕ)} × Option S
  let Φ : res.range → (T → ZMod 2) := fun ψ t =>
    deepCoeff ψ.1 t.1.1 (classRep S (t.2.map Subtype.val))
  have hΦ : Function.Injective Φ := by
    intro ψ₁ ψ₂ h
    apply Subtype.ext
    rw [eq_deepChar ψ₁.1, eq_deepChar ψ₂.1]
    congr 1
    funext i u
    by_cases hik : k ≤ (i : ℕ)
    · rw [hinv ψ₁.1 ψ₁.2 i hik u, hinv ψ₂.1 ψ₂.2 i hik u]
      -- the class of `u` is `none` or an element of `S`
      obtain ⟨t, ht⟩ : ∃ t : Option S, t.map Subtype.val = nodeClass S u := by
        unfold nodeClass
        split_ifs with hZ
        · refine ⟨some ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ hZ)).1⟩, rfl⟩
        · exact ⟨none, rfl⟩
      rw [← ht]
      exact congrFun h (⟨i, hik⟩, t)
    · simp [deepCoeff, hik]
  have hrange : Nat.card res.range ≤ 2 ^ ((n - k) * (S.card + 1)) := by
    refine (Nat.card_le_card_of_injective Φ hΦ).trans (le_of_eq ?_)
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_prod, card_subtype_ge, Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_coe]
  rw [hcard]
  calc Nat.card res.range * Nat.card res.ker
      ≤ 2 ^ ((n - k) * (S.card + 1)) * 2 ^ (2 ^ k - 1) := Nat.mul_le_mul hrange hker
    _ = 2 ^ (2 ^ k - 1) * 2 ^ ((n - k) * (S.card + 1)) := mul_comm _ _

section Field

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  [MulAction (L ≃ₐ[F] L) (Fin n → ZMod 2)]

open scoped Classical in
/-- **Theorem 6.2 (b), the generators of `Θ_S`** (plan item G.10): if `Gal(L/F) ≅ W_n` compatibly
with the action on the leaves (`G_{r-1} = W_{r-1}`, `n = r - 1`), `S ⊆ {0, …, k - 1}` and `k ≤ n`,
then `Θ_S / F_S^{×2}` has at most `2 ^ (2 ^ k - 1) · 2 ^ ((n - k)(|S| + 1))` elements: it is
generated by `t_S ≤ 2 ^ k - 1 + (|S| + 1)(n - k)` elements. -/
theorem thm62b_tS (h2 : (2 : L) ≠ 0) (e : (L ≃ₐ[F] L) ≃* wreathW n)
    (he : ∀ (g : L ≃ₐ[F] L) x, (e g).1 x = g • x) {S : Finset (Fin n)}
    (hS : ∀ l ∈ S, (l : ℕ) < k) (hk : k ≤ n) :
    Nat.card (sqClasses (fieldS (F := F) (L := L) S) L ⧸
        (sqSub (fieldS (F := F) (L := L) S)).subgroupOf (sqClasses (fieldS (F := F) (L := L) S) L)) ≤
      2 ^ (2 ^ k - 1) * 2 ^ ((n - k) * (S.card + 1)) := by
  rw [thm62b_card h2 S]
  have hmap : (stabS (F := F) (L := L) S).map e.toMonoidHom = stabW S := by
    ext w
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨g, hg, rfl⟩ x
      rw [he]
      exact hg x
    · intro hw
      refine ⟨e.symm w, fun x => ?_, by simp⟩
      have := hw x
      rwa [← he, MulEquiv.apply_symm_apply]
  let eS : stabS (F := F) (L := L) S ≃* stabW S :=
    (e.subgroupMap (stabS (F := F) (L := L) S)).trans (MulEquiv.subgroupCongr hmap)
  have hcongr : Nat.card (stabS (F := F) (L := L) S →* ℤˣ) = Nat.card (stabW S →* ℤˣ) :=
    Nat.card_congr
      { toFun := fun χ => χ.comp eS.symm.toMonoidHom
        invFun := fun χ => χ.comp eS.toMonoidHom
        left_inv := fun χ => by ext g; simp
        right_inv := fun χ => by ext g; simp }
  rw [hcongr]
  exact card_hom_stabW_le hS hk

end Field

end GaloisGroups