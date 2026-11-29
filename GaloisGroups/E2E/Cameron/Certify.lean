import Mathlib
import GaloisGroups.E2E.Cameron.ProductAction
import GaloisGroups.CertifySocle
import GaloisGroups.LinkingTest
import GaloisGroups.Subdirect
import GaloisGroups.ProductPrimitive

/-!
# Lemma 3.5: certifying the socle

Let `G ≤ S_m ≀ S_r` (`Wr m r`) act transitively on the `r` coordinates (Lemma 3.1 (a)), with `m ≥ 5`
and `r ≥ 1`. The Galois-theoretic conditions of Lemma 3.5 correspond, through the Galois correspondence
stated in the proof of the lemma, to the following group-theoretic conditions:

* (a) `CondA`: for every `c`, the image `π_c(G_c)` of the stabilizer of the coordinate `c` contains
  `A_m` (`Gal(h_c/F_c) = π_c(G_c)`);
* (b) `CondB`: for `c ≠ c'` and distinct `x₁, …, x₄`, the group
  `H = G_{c'} ∩ G_{(c,x₁)} ∩ ⋯ ∩ G_{(c,x₄)}` is transitive on the coordinate `c'` (`E_{c,c'}` is the fixed
  field of `H`, and `h_{c'}` is irreducible over it);
* (c) `CondC`: the kernel `N` of the action on the coordinates is nontrivial (`L_top` is the fixed field
  of `N`, and `G` acts faithfully on the roots of `h`).

`certify_iff`: `A_m^r ≤ G ↔ (a) ∧ (b) ∧ (c)`. In the linking step the cases `m = 5, 6` use that the
pointwise stabilizer of four points has at most two elements on the remaining points; this covers the
outer automorphism of `A_6`, and no hypothesis is used there. For `m ≥ 7` the proof uses that every
automorphism of `A_m` is induced by `S_m` (`AutAlternating`), which the paper uses without proof.
-/

namespace GaloisGroups

open Equiv Wr Finset

open scoped commutatorElement

/-- **Automorphisms of the alternating groups** (a standard result used in the proof of Lemma 3.5
without a citation; see Dixon–Mortimer [DM96, §8.2]): for `m ≥ 5`, `m ≠ 6`, every automorphism of
`A_m` is conjugation by an element of `S_m`. -/
def AutAlternating : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ≠ 6 → ∀ φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m),
    ∃ π : Perm (Fin m), ∀ t : alternatingGroup (Fin m), (φ t : Perm (Fin m)) = π * t * π⁻¹

variable {m r : ℕ} (G : Subgroup (Wr m r))

/-- The action of `G` on the coordinates is transitive (Lemma 3.1 (a)). -/
def TopTransitive : Prop := ∀ c c' : Fin r, ∃ w ∈ G, w.right c = c'

/-- Condition (a) of Lemma 3.5: `π_c(G_c) ⊇ A_m` for every coordinate `c`. -/
def CondA : Prop :=
  ∀ c : Fin r, ∀ t ∈ alternatingGroup (Fin m), ∃ w ∈ G, w.right c = c ∧ w.left c = t

/-- Condition (b) of Lemma 3.5: for `c ≠ c'` and four distinct points `x i` of the coordinate `c`, the
subgroup fixing the coordinates `c, c'` and the points `(c, x i)` is transitive on the coordinate
`c'`. -/
def CondB : Prop :=
  ∀ c c' : Fin r, c ≠ c' → ∀ x : Fin 4 ↪ Fin m, ∀ y y' : Fin m, ∃ w ∈ G,
    w.right c = c ∧ w.right c' = c' ∧ (∀ i, w.left c (x i) = x i) ∧ w.left c' y = y'

/-- Condition (c) of Lemma 3.5: the kernel of the action on the coordinates is nontrivial. -/
def CondC : Prop := ∃ w ∈ G, w.right = 1 ∧ w ≠ 1

/-- Conjugation by `g` on the base group. -/
def conjHom (g : Wr m r) : (Fin r → Perm (Fin m)) →* (Fin r → Perm (Fin m)) where
  toFun n d := g.left d * n (g.right⁻¹ d) * (g.left d)⁻¹
  map_one' := by
    funext d
    simp
  map_mul' a b := by
    funext d
    simp only [Pi.mul_apply]
    group

theorem inl_conjHom (g : Wr m r) (n : Fin r → Perm (Fin m)) :
    SemidirectProduct.inl (conjHom g n) = g * SemidirectProduct.inl n * g⁻¹ :=
  (conj_inl g n).symm

theorem conjHom_apply (g : Wr m r) (n : Fin r → Perm (Fin m)) (d : Fin r) :
    conjHom g n d = g.left d * n (g.right⁻¹ d) * (g.left d)⁻¹ := rfl

/-- The base part of `G`: `N`, viewed in `(S_m)^r`. -/
def baseOf : Subgroup (Fin r → Perm (Fin m)) := G.comap SemidirectProduct.inl

theorem conjHom_mem {g : Wr m r} (hg : g ∈ G) {n : Fin r → Perm (Fin m)} (hn : n ∈ baseOf G) :
    conjHom g n ∈ baseOf G := by
  change SemidirectProduct.inl (conjHom g n) ∈ G
  rw [inl_conjHom]
  exact G.mul_mem (G.mul_mem hg hn) (G.inv_mem hg)

theorem inl_mulSingle_mem_altBase {c : Fin r} {t : Perm (Fin m)}
    (ht : t ∈ alternatingGroup (Fin m)) :
    SemidirectProduct.inl (Pi.mulSingle c t) ∈ altBase m r := by
  apply inl_mem_altBase
  intro d
  by_cases hd : d = c
  · subst hd
    simpa using ht
  · rw [Pi.mulSingle_eq_of_ne hd]
    exact (alternatingGroup (Fin m)).one_mem

/-- **Lemma 3.5, the converse direction.** If `A_m^r ≤ G` (`m ≥ 4`, `r ≥ 1`), conditions (a), (b) and
(c) hold. -/
theorem conds_of_altBase_le (h4 : 4 ≤ m) (hr : 0 < r) (hG : altBase m r ≤ G) :
    CondA G ∧ CondB G ∧ CondC G := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
  refine ⟨fun c t ht => ?_, fun c c' hcc' x y y' => ?_, ?_⟩
  · exact ⟨_, hG (inl_mulSingle_mem_altBase (c := c) ht), rfl, by simp⟩
  · obtain ⟨b, hb⟩ := exists_ne y
    obtain ⟨d, hd⟩ := exists_ne y'
    obtain ⟨t, ht, hty, -⟩ := alternatingGroup_two_transitive
      (by rw [Fintype.card_fin]; omega) y b y' d (Ne.symm hb) (Ne.symm hd)
    refine ⟨_, hG (inl_mulSingle_mem_altBase (c := c') ht), rfl, rfl, fun i => ?_, ?_⟩
    · change (Pi.mulSingle (M := fun _ : Fin r => Perm (Fin m)) c' t) c (x i) = x i
      rw [Pi.mulSingle_eq_of_ne hcc']
      rfl
    · change (Pi.mulSingle (M := fun _ : Fin r => Perm (Fin m)) c' t) c' y = y'
      simpa using hty
  · set a : Fin m := ⟨0, by omega⟩
    set b : Fin m := ⟨1, by omega⟩
    set e : Fin m := ⟨2, by omega⟩
    have hab : a ≠ b := by simp [a, b]
    have hae : a ≠ e := by simp [a, e]
    have hbe : b ≠ e := by simp [b, e]
    have ht : swap a b * swap a e ∈ alternatingGroup (Fin m) := by
      rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hab, Perm.sign_swap hae]
      decide
    refine ⟨_, hG (inl_mulSingle_mem_altBase (c := ⟨0, hr⟩) ht), rfl, fun h1 => ?_⟩
    have h2 := congrArg (fun w : Wr m r => w.left ⟨0, hr⟩ a) h1
    simp only [SemidirectProduct.left_inl, Pi.mulSingle_eq_same, Perm.mul_apply,
      swap_apply_left, SemidirectProduct.one_left, Pi.one_apply, Perm.one_apply] at h2
    rw [swap_apply_of_ne_of_ne (Ne.symm hae) hbe.symm] at h2
    exact hae h2.symm

/-! ### The main direction -/

/-- `A_m` is nonabelian for `m ≥ 4`. -/
theorem alternating_nonabelian (h4 : 4 ≤ m) :
    ∃ a b : alternatingGroup (Fin m), a * b ≠ b * a := by
  set p0 : Fin m := ⟨0, by omega⟩
  set p1 : Fin m := ⟨1, by omega⟩
  set p2 : Fin m := ⟨2, by omega⟩
  set p3 : Fin m := ⟨3, by omega⟩
  have h01 : p0 ≠ p1 := by simp [p0, p1]
  have h02 : p0 ≠ p2 := by simp [p0, p2]
  have h03 : p0 ≠ p3 := by simp [p0, p3]
  have ha : swap p0 p1 * swap p0 p2 ∈ alternatingGroup (Fin m) := by
    rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap h01, Perm.sign_swap h02]; decide
  have hb : swap p0 p1 * swap p0 p3 ∈ alternatingGroup (Fin m) := by
    rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap h01, Perm.sign_swap h03]; decide
  refine ⟨⟨_, ha⟩, ⟨_, hb⟩, fun h => ?_⟩
  have h' := congrArg (fun g : alternatingGroup (Fin m) => (g : Perm (Fin m)) p0) h
  simp only [Subgroup.coe_mul, Perm.mul_apply] at h'
  simp [p0, p1, p2, p3, swap_apply_def] at h'

variable {G}

theorem left_mem_baseOf {w : Wr m r} (hw : w ∈ G) (h1 : w.right = 1) : w.left ∈ baseOf G := by
  change SemidirectProduct.inl w.left ∈ G
  rw [← eq_inl_of_right_eq_one h1]
  exact hw

theorem inv_apply_of_apply {τ : Perm (Fin r)} {c d : Fin r} (h : τ d = c) : τ⁻¹ c = d := by
  rw [Perm.inv_eq_iff_eq]
  exact h.symm

/-- Step 1: under (c) and top transitivity, `N` projects nontrivially to every coordinate. -/
theorem baseOf_map_ne_bot (htop : TopTransitive G) (hC : CondC G) (c : Fin r) :
    (baseOf G).map (Pi.evalMonoidHom (fun _ => Perm (Fin m)) c) ≠ ⊥ := by
  obtain ⟨w, hw, hw1, hne⟩ := hC
  have hn := left_mem_baseOf hw hw1
  obtain ⟨d, hd⟩ : ∃ d, w.left d ≠ 1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hne
    rw [eq_inl_of_right_eq_one hw1, show w.left = 1 from funext h, map_one]
  obtain ⟨g, hg, hgd⟩ := htop d c
  intro hbot
  have hmem : conjHom g w.left c ∈ (baseOf G).map (Pi.evalMonoidHom (fun _ => Perm (Fin m)) c) :=
    Subgroup.mem_map.2 ⟨_, conjHom_mem G hg hn, rfl⟩
  rw [hbot, Subgroup.mem_bot, conjHom_apply, inv_apply_of_apply hgd] at hmem
  apply hd
  calc w.left d = (g.left c)⁻¹ * (g.left c * w.left d * (g.left c)⁻¹) * g.left c := by group
    _ = 1 := by rw [hmem]; group

/-- Step 2: `π_c(N) ⊇ A_m`. -/
theorem alternating_le_baseOf_map (h5 : 5 ≤ m) (htop : TopTransitive G) (hA : CondA G)
    (hC : CondC G) (c : Fin r) :
    alternatingGroup (Fin m) ≤ (baseOf G).map (Pi.evalMonoidHom (fun _ => Perm (Fin m)) c) := by
  refine alternating_le_of_normal (by rw [Fintype.card_fin]; exact h5) le_rfl ?_
    (baseOf_map_ne_bot htop hC c)
  intro h hh k hk
  obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.1 hk
  obtain ⟨w, hw, hwc, hwt⟩ := hA c h hh
  refine Subgroup.mem_map.2 ⟨conjHom w n, conjHom_mem G hw hn, ?_⟩
  change conjHom w n c = h * n c * h⁻¹
  rw [conjHom_apply, inv_apply_of_apply hwc, hwt]

/-- The commutator subgroup `M = [N, N]` of the base part. -/
def commOf (G : Subgroup (Wr m r)) : Subgroup (Fin r → Perm (Fin m)) := ⁅baseOf G, baseOf G⁆

theorem commOf_le : commOf G ≤ baseOf G :=
  Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact (baseOf G).mul_mem ((baseOf G).mul_mem ((baseOf G).mul_mem ha hb) ((baseOf G).inv_mem ha))
      ((baseOf G).inv_mem hb)

theorem commOf_alt {n : Fin r → Perm (Fin m)} (hn : n ∈ commOf G) (c : Fin r) :
    n c ∈ alternatingGroup (Fin m) := by
  have key : commOf G ≤ Subgroup.pi Set.univ fun _ => alternatingGroup (Fin m) := by
    refine Subgroup.commutator_le.2 fun a _ b _ c _ => ?_
    show ⁅a, b⁆ c ∈ alternatingGroup (Fin m)
    rw [Perm.mem_alternatingGroup]
    simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply, Perm.sign_mul, Perm.sign_inv]
    generalize Perm.sign (a c) = s
    generalize Perm.sign (b c) = s'
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl <;>
      decide
  exact key hn c (Set.mem_univ c)

theorem conjHom_mem_commOf {g : Wr m r} (hg : g ∈ G) {n : Fin r → Perm (Fin m)}
    (hn : n ∈ commOf G) : conjHom g n ∈ commOf G := by
  have hle : (commOf G).map (conjHom g) ≤ commOf G := by
    rw [commOf, Subgroup.map_commutator]
    have h1 : (baseOf G).map (conjHom g) ≤ baseOf G := by
      rintro _ ⟨n, hn, rfl⟩
      exact conjHom_mem G hg hn
    exact Subgroup.commutator_mono h1 h1
  exact hle ⟨n, hn, rfl⟩

/-- The embedding `A_m^r → S_m^r`. -/
def altIncl (m r : ℕ) : (Fin r → alternatingGroup (Fin m)) →* (Fin r → Perm (Fin m)) :=
  MonoidHom.pi fun c => (alternatingGroup (Fin m)).subtype.comp (Pi.evalMonoidHom _ c)

theorem altIncl_apply (x : Fin r → alternatingGroup (Fin m)) (c : Fin r) :
    altIncl m r x c = (x c : Perm (Fin m)) := rfl

/-- `M` as a subgroup of `A_m^r`. -/
def commOfAlt (G : Subgroup (Wr m r)) : Subgroup (Fin r → alternatingGroup (Fin m)) :=
  (commOf G).comap (altIncl m r)

theorem exists_lift {n : Fin r → Perm (Fin m)} (hn : n ∈ commOf G) :
    ∃ x ∈ commOfAlt G, altIncl m r x = n :=
  ⟨fun c => ⟨n c, commOf_alt hn c⟩, by
    change altIncl m r _ ∈ commOf G
    exact hn, rfl⟩

/-- The relation forced by a link: if `x_j = φ(x_i)` on `M`, then every `w ∈ G` fixing the coordinates
`i` and `j` satisfies `σ_j φ(t) σ_j⁻¹ = φ(σ_i t σ_i⁻¹)`. -/
theorem link_relation {i j : Fin r} {φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m)}
    (hφ : ∀ x ∈ commOfAlt G, x j = φ (x i)) (h1 : ∀ a : alternatingGroup (Fin m),
      ∃ x ∈ commOfAlt G, x i = a) {w : Wr m r} (hw : w ∈ G) (hwi : w.right i = i)
    (hwj : w.right j = j) (t : alternatingGroup (Fin m)) :
    w.left j * (φ t : Perm (Fin m)) * (w.left j)⁻¹ =
      (φ ⟨w.left i * t * (w.left i)⁻¹,
        (inferInstance : (alternatingGroup (Fin m)).Normal).conj_mem _ t.2 _⟩ : Perm (Fin m)) := by
  obtain ⟨x, hx, hxi⟩ := h1 t
  have hn : altIncl m r x ∈ commOf G := hx
  obtain ⟨x', hx', hx'eq⟩ := exists_lift (conjHom_mem_commOf hw hn)
  have hlink := congrArg Subtype.val (hφ x' hx')
  have hj : (x' j : Perm (Fin m)) = w.left j * (φ t : Perm (Fin m)) * (w.left j)⁻¹ := by
    rw [← altIncl_apply, hx'eq, conjHom_apply, inv_apply_of_apply hwj, altIncl_apply, hφ x hx, hxi]
  have hi : x' i = ⟨w.left i * t * (w.left i)⁻¹,
      (inferInstance : (alternatingGroup (Fin m)).Normal).conj_mem _ t.2 _⟩ := by
    apply Subtype.ext
    rw [← altIncl_apply, hx'eq, conjHom_apply, inv_apply_of_apply hwi, altIncl_apply, hxi]
  rw [← hj, hlink, hi]

/-- For `m ≤ 6`, a permutation fixing four points `x k` is determined by its value at a fifth point. -/
theorem perm_eq_of_fix4 (h6 : m ≤ 6) (x : Fin 4 ↪ Fin m) {u : Fin m} (hu : u ∉ univ.map x)
    {σ σ' : Perm (Fin m)} (hσ : ∀ k, σ (x k) = x k) (hσ' : ∀ k, σ' (x k) = x k)
    (hu' : σ u = σ' u) : σ = σ' := by
  set C := univ \ univ.map x with hC
  have hCcard : #C = m - 4 := by
    rw [hC, card_sdiff_of_subset (subset_univ _), card_univ, card_map, card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have hmaps : ∀ τ : Perm (Fin m), (∀ k, τ (x k) = x k) → ∀ z ∈ C, τ z ∈ C := by
    intro τ hτ z hz
    rw [hC, mem_sdiff] at hz ⊢
    refine ⟨mem_univ _, fun h => hz.2 ?_⟩
    obtain ⟨k, -, hk⟩ := mem_map.1 h
    have : z = x k := by
      rw [← hτ k] at hk
      exact (τ.injective hk).symm
    rw [this]
    exact mem_map_of_mem _ (mem_univ k)
  have huC : u ∈ C := by rw [hC, mem_sdiff]; exact ⟨mem_univ u, hu⟩
  ext z
  by_cases hz : z ∈ univ.map x
  · obtain ⟨k, -, rfl⟩ := mem_map.1 hz
    rw [hσ k, hσ' k]
  by_cases hzu : z = u
  · rw [hzu, hu']
  have hzC : z ∈ C := by rw [hC, mem_sdiff]; exact ⟨mem_univ z, hz⟩
  have h1 : σ z ∈ C.erase (σ u) :=
    mem_erase.2 ⟨fun e => hzu (σ.injective e), hmaps σ hσ z hzC⟩
  have h2 : σ' z ∈ C.erase (σ u) :=
    mem_erase.2 ⟨fun e => hzu (σ'.injective (e.trans hu')), hmaps σ' hσ' z hzC⟩
  have hcard : #(C.erase (σ u)) ≤ 1 := by
    rw [card_erase_of_mem (hmaps σ hσ u huC), hCcard]
    omega
  exact congrArg Fin.val (card_le_one.1 hcard _ h1 _ h2)

/-- **No two coordinates are linked** under (a), (b), (c). -/
theorem not_linked (hAut : AutAlternating) (h5 : 5 ≤ m) (htop : TopTransitive G) (hA : CondA G)
    (hB : CondB G) (hC : CondC G) (i j : Fin r) (hij : i ≠ j) :
    ¬ ∃ φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m), ∀ x ∈ commOfAlt G,
      x j = φ (x i) := by
  rintro ⟨φ, hφ⟩
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
  have h1 : ∀ a : alternatingGroup (Fin m), ∃ x ∈ commOfAlt G, x i = a := by
    intro a
    have hle := alternating_le_map_commutator (f := Pi.evalMonoidHom (fun _ => Perm (Fin m)) i)
      (by rw [Fintype.card_fin]; exact h5) (alternating_le_baseOf_map h5 htop hA hC i)
    obtain ⟨n, hn, hni⟩ := Subgroup.mem_map.1 (hle a.2)
    obtain ⟨x, hx, rfl⟩ := exists_lift (G := G) hn
    exact ⟨x, hx, Subtype.ext hni⟩
  have h4 : 4 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  let x₀ : Fin 4 ↪ Fin m := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  by_cases h6 : m ≤ 6
  · -- `m ∈ {5, 6}`: the pointwise stabilizer of `x₀` is small
    have hCne : (univ \ univ.map x₀).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, card_map, card_univ,
        Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨u, hu⟩ := hCne
    have hu' : u ∉ univ.map x₀ := (mem_sdiff.1 hu).2
    -- the component at `j` is determined by the component at `i`
    have hdet : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁.right i = i → w₁.right j = j → w₂.right i = i →
        w₂.right j = j → w₁.left i = w₂.left i → w₁.left j = w₂.left j := by
      intro w₁ hw₁ w₂ hw₂ h1i h1j h2i h2j heq
      have hcomm : ∀ s ∈ alternatingGroup (Fin m),
          ((w₂.left j)⁻¹ * w₁.left j) * s = s * ((w₂.left j)⁻¹ * w₁.left j) := by
        intro s hs
        have e1 := link_relation hφ h1 hw₁ h1i h1j (φ.symm ⟨s, hs⟩)
        have e2 := link_relation hφ h1 hw₂ h2i h2j (φ.symm ⟨s, hs⟩)
        simp only [MulEquiv.apply_symm_apply] at e1 e2
        have e3 : w₁.left j * s * (w₁.left j)⁻¹ = w₂.left j * s * (w₂.left j)⁻¹ := by
          rw [e1, e2]
          congr 3
          rw [heq]
        calc (w₂.left j)⁻¹ * w₁.left j * s
            = (w₂.left j)⁻¹ * (w₁.left j * s * (w₁.left j)⁻¹) * w₁.left j := by group
          _ = (w₂.left j)⁻¹ * (w₂.left j * s * (w₂.left j)⁻¹) * w₁.left j := by rw [e3]
          _ = s * ((w₂.left j)⁻¹ * w₁.left j) := by group
      have := centralizer_alternating_trivial h4 hcomm
      calc w₁.left j = w₂.left j * ((w₂.left j)⁻¹ * w₁.left j) := by group
        _ = w₂.left j := by rw [this, mul_one]
    -- three distinct targets
    let tgt : Fin 3 → Fin m := fun a => Fin.castLE (by omega) a
    have htgt : Function.Injective tgt := Fin.castLE_injective _
    choose w hw hwi hwj hwx hwy using fun a : Fin 3 => hB i j hij x₀ (x₀ 0) (tgt a)
    have hmaps : Set.MapsTo (fun a => w a |>.left i u) (univ : Finset (Fin 3)) ↑(univ \ univ.map x₀) := by
      intro a _
      simp only [coe_sdiff, coe_univ, coe_map, Set.mem_sdiff, Set.mem_univ, true_and,
        Set.mem_image, not_exists]
      intro k hk
      apply hu'
      rw [← hwx a k] at hk
      rw [← (w a).left i |>.injective hk]
      exact mem_map_of_mem _ (mem_univ k)
    have hlt : #(univ \ univ.map x₀) < #(univ : Finset (Fin 3)) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_map, card_univ, card_univ,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨a, -, b, -, hab, hfab⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    have hi : (w a).left i = (w b).left i := perm_eq_of_fix4 h6 x₀ hu' (hwx a) (hwx b) hfab
    have hj := hdet _ (hw a) _ (hw b) (hwi a) (hwj a) (hwi b) (hwj b) hi
    have := hwy a
    rw [hj, hwy b] at this
    exact hab (htgt this.symm)
  · -- `m ≥ 7`: the automorphism is inner, and a fixed point is transported
    obtain ⟨π, hπ⟩ := hAut m h5 (by omega) φ
    obtain ⟨y', hy'⟩ := exists_ne (π (x₀ 0))
    obtain ⟨w, hw, hwi, hwj, hwx, hwy⟩ := hB i j hij x₀ (π (x₀ 0)) y'
    have hrel : ∀ t ∈ alternatingGroup (Fin m), w.left j * (π * t * π⁻¹) * (w.left j)⁻¹ =
        π * (w.left i * t * (w.left i)⁻¹) * π⁻¹ := by
      intro t ht
      have := link_relation hφ h1 hw hwi hwj ⟨t, ht⟩
      rw [hπ, hπ] at this
      exact this
    have hfix := linked_fixes h4 hrel (hwx 0)
    exact hy' (hwy.symm.trans hfix)

/-- **Lemma 3.5, the main direction.** Under top transitivity, `m ≥ 5` and conditions (a), (b), (c),
`A_m^r ≤ G`. -/
theorem altBase_le_of_conds (hAut : AutAlternating) (h5 : 5 ≤ m) (htop : TopTransitive G)
    (hA : CondA G) (hB : CondB G) (hC : CondC G) : altBase m r ≤ G := by
  have : IsSimpleGroup (alternatingGroup (Fin m)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact h5)
  have h1 : ∀ i (a : alternatingGroup (Fin m)), ∃ x ∈ commOfAlt G, x i = a := by
    intro i a
    have hle := alternating_le_map_commutator (f := Pi.evalMonoidHom (fun _ => Perm (Fin m)) i)
      (by rw [Fintype.card_fin]; exact h5) (alternating_le_baseOf_map h5 htop hA hC i)
    obtain ⟨n, hn, hni⟩ := Subgroup.mem_map.1 (hle a.2)
    obtain ⟨x, hx, rfl⟩ := exists_lift (G := G) hn
    exact ⟨x, hx, Subtype.ext hni⟩
  have htop' := subdirect_eq_top_of_not_linked (alternating_nonabelian (by omega)) (commOfAlt G) h1
    (not_linked hAut h5 htop hA hB hC)
  intro w hw
  obtain ⟨hw1, hwalt⟩ := mem_altBase.1 hw
  have hx : (fun c => (⟨w.left c, hwalt c⟩ : alternatingGroup (Fin m))) ∈ commOfAlt G := by
    rw [htop']
    exact Subgroup.mem_top _
  have hn : w.left ∈ baseOf G := commOf_le hx
  rw [eq_inl_of_right_eq_one hw1]
  exact hn

/-- **Lemma 3.5.** Let `G ≤ S_m ≀ S_r` act transitively on the coordinates, `m ≥ 5`, `r ≥ 1`. Then
`A_m^r ≤ G` if and only if conditions (a), (b) and (c) hold. -/
theorem certify_iff (hAut : AutAlternating) (h5 : 5 ≤ m) (hr : 0 < r) (htop : TopTransitive G) :
    altBase m r ≤ G ↔ CondA G ∧ CondB G ∧ CondC G :=
  ⟨conds_of_altBase_le G (by omega) hr, fun ⟨hA, hB, hC⟩ => altBase_le_of_conds hAut h5 htop hA hB hC⟩

end GaloisGroups
