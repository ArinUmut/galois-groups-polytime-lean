import Mathlib
import GaloisGroups.E2E.Cameron.TopTransitive

/-!
# The action of `G ≤ Aut Γ` on the sets `W_{c,x}` (paper §3.3, inventory C.8)

Fix a structure `S` of Proposition 3.3 for a graph `Γ` on the roots: `S.ι : Γ ≃ J(m, k)^{□r}`. The
sets of the paper are `W_{c,x} = {ω : x ∈ ι(ω)_c}` (`ProductStructure.W`). For `w ∈ S_m ≀ S_r`,
acting on the roots through `ι` (`ProductStructure.toPerm`) and on the pairs `[r] × [m]` by
`blockAct`, the root `ω` lies in `W_{c,x}` iff `w ω` lies in `W_{w (c,x)}`.

* `Wr.blockMulAction`, `Wr.topMulAction`: the actions of `S_m ≀ S_r` on `[r] × [m]` and on `[r]` as
  `MulAction`s (definitions, used with `letI`).
* `ProductStructure.toPerm_mem_Wp`: `w ω ∈ W_{w p} ↔ ω ∈ W_p`; `Wf p` is `W_p` as a finset and
  `ProductStructure.image_toPerm_Wf`: `w (W_p) = W_{w p}`.
* `ProductStructure.Wf_injective`: for `1 ≤ k < m` the `rm` sets `W_{c,x}` are distinct;
  `ProductStructure.card_Wf_eq`: they all have the same size.
* `ProductStructure.liftHom`: for `G ≤ Aut Γ` (under Imrich–Miller) the homomorphism `G →* S_m ≀ S_r`
  inverse to the action through `ι`; it is injective with image `pull G`
  (`liftHom_injective`, `range_liftHom`), so `G` acts faithfully on the `rm` sets `W_{c,x}`
  (`Wr.blockAct_injective`).
-/

namespace GaloisGroups

open Equiv Finset

namespace Wr

variable {m r : ℕ}

/-- `S_m ≀ S_r` acting on the pairs `[r] × [m]` by `blockAct`. -/
abbrev blockMulAction (m r : ℕ) : MulAction (Wr m r) (Fin r × Fin m) where
  smul := blockAct
  one_smul := blockAct_one
  mul_smul := blockAct_mul

/-- `S_m ≀ S_r` acting on the coordinates `[r]`. -/
abbrev topMulAction (m r : ℕ) : MulAction (Wr m r) (Fin r) where
  smul w c := w.right c
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `S_m ≀ S_r` is transitive on `[r] × [m]`. -/
theorem exists_blockAct_eq (p q : Fin r × Fin m) : ∃ w : Wr m r, blockAct w p = q :=
  ⟨⟨fun _ => swap p.2 q.2, swap p.1 q.1⟩, by simp [blockAct]⟩

end Wr

namespace ProductStructure

variable {Ω : Type} {Γ : SimpleGraph Ω} (S : ProductStructure Γ)

/-- `W_p` for a pair `p = (c, x)`. -/
def Wp (p : Fin S.r × Fin S.m) : Set Ω := S.W p.1 p.2

theorem toPerm_mem_W (w : Wr S.m S.r) (ω : Ω) (c : Fin S.r) (x : Fin S.m) :
    S.toPerm w ω ∈ S.W c x ↔ ω ∈ S.W (w.right⁻¹ c) ((w.left c)⁻¹ x) := by
  change x ∈ (S.ι (S.toPerm w ω) c).1 ↔ (w.left c)⁻¹ x ∈ (S.ι ω (w.right⁻¹ c)).1
  rw [iota_toPerm, Wr.prodAct_apply, Finset.mem_map_equiv]
  rfl

/-- **`G` permutes the sets `W_{c,x}`** (paper §3.3): `w ω ∈ W_{w p} ↔ ω ∈ W_p`. -/
theorem toPerm_mem_Wp (w : Wr S.m S.r) (ω : Ω) (p : Fin S.r × Fin S.m) :
    S.toPerm w ω ∈ S.Wp (Wr.blockAct w p) ↔ ω ∈ S.Wp p := by
  rw [Wp, toPerm_mem_W]
  simp [Wr.blockAct, Wp]

variable [Fintype Ω] [DecidableEq Ω]

open Classical in
/-- `W_p` as a finset. -/
noncomputable def Wf (p : Fin S.r × Fin S.m) : Finset Ω := univ.filter (· ∈ S.Wp p)

omit [DecidableEq Ω] in
theorem mem_Wf {p : Fin S.r × Fin S.m} {ω : Ω} : ω ∈ S.Wf p ↔ ω ∈ S.Wp p := by
  classical
  simp [Wf]

theorem image_toPerm_Wf (w : Wr S.m S.r) (p : Fin S.r × Fin S.m) :
    (S.Wf p).image (S.toPerm w) = S.Wf (Wr.blockAct w p) := by
  ext ω
  rw [Finset.mem_image, mem_Wf]
  constructor
  · rintro ⟨ω', hω', rfl⟩
    exact (S.toPerm_mem_Wp w ω' p).2 (S.mem_Wf.1 hω')
  · intro h
    refine ⟨(S.toPerm w)⁻¹ ω, S.mem_Wf.2 ?_, by simp⟩
    rw [← S.toPerm_mem_Wp w]
    simpa using h

/-- All the sets `W_{c,x}` have the same size. -/
theorem card_Wf_eq (p q : Fin S.r × Fin S.m) : #(S.Wf p) = #(S.Wf q) := by
  obtain ⟨w, hw⟩ := Wr.exists_blockAct_eq p q
  rw [← hw, ← image_toPerm_Wf, Finset.card_image_of_injective _ (S.toPerm w).injective]

/-- A `k`-subset of `[m]` containing `a` and avoiding `b ≠ a`, for `1 ≤ k < m`. -/
theorem exists_kset_mem_not_mem {m k : ℕ} (hk : 1 ≤ k) (hm : k < m) {a b : Fin m} (hab : a ≠ b) :
    ∃ A : {A : Finset (Fin m) // A.card = k}, a ∈ A.1 ∧ b ∉ A.1 := by
  obtain ⟨A, hsub, hAt, hcard⟩ := Finset.exists_subsuperset_card_eq
    (s := ({a} : Finset (Fin m))) (t := univ.erase b) (n := k)
    (by simpa using hab) (by simpa using hk)
    (by rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]; omega)
  exact ⟨⟨A, hcard⟩, hsub (mem_singleton_self a), fun hb => by simpa using hAt hb⟩

/-- A `k`-subset of `[m]` avoiding `b`, for `k < m`. -/
theorem exists_kset_not_mem {m k : ℕ} (hm : k < m) (b : Fin m) :
    ∃ A : {A : Finset (Fin m) // A.card = k}, b ∉ A.1 := by
  obtain ⟨A, hAt, hcard⟩ := Finset.exists_subset_card_eq (s := univ.erase b) (n := k)
    (by rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]; omega)
  exact ⟨⟨A, hcard⟩, fun hb => by simpa using hAt hb⟩

/-- A `k`-subset of `[m]` containing `a`, for `1 ≤ k ≤ m`. -/
theorem exists_kset_mem {m k : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (a : Fin m) :
    ∃ A : {A : Finset (Fin m) // A.card = k}, a ∈ A.1 := by
  obtain ⟨A, hsub, -, hcard⟩ := Finset.exists_subsuperset_card_eq
    (s := ({a} : Finset (Fin m))) (t := univ) (n := k) (subset_univ _) (by simpa using hk)
    (by rw [card_univ, Fintype.card_fin]; exact hm)
  exact ⟨⟨A, hcard⟩, hsub (mem_singleton_self a)⟩

omit [Fintype Ω] [DecidableEq Ω] in
/-- **The `rm` sets `W_{c,x}` are distinct** for `1 ≤ k < m`. -/
theorem Wp_injective (hk : 1 ≤ S.k) (hm : S.k < S.m) : Function.Injective S.Wp := by
  classical
  intro p q hpq
  by_contra hne
  obtain ⟨B, hB⟩ := exists_kset_not_mem hm q.2
  have hA : ∃ A : {A : Finset (Fin S.m) // A.card = S.k}, p.2 ∈ A.1 ∧ (p.1 = q.1 → q.2 ∉ A.1) := by
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
      obtain ⟨A, hA1, hA2⟩ := exists_kset_mem_not_mem hk hm h2
      exact ⟨A, hA1, fun _ => hA2⟩
    · obtain ⟨A, hA1⟩ := exists_kset_mem hk hm.le p.2
      exact ⟨A, hA1, fun h => absurd h h1⟩
  obtain ⟨A, hA1, hA2⟩ := hA
  set z : Fin S.r → {A : Finset (Fin S.m) // A.card = S.k} := fun c => if c = p.1 then A else B
  set ω := S.ι.symm z
  have hωp : ω ∈ S.Wp p := by
    change p.2 ∈ (S.ι ω p.1).1
    simp [ω, z, hA1]
  have hωq : ω ∉ S.Wp q := by
    intro hq
    have : q.2 ∈ (S.ι ω q.1).1 := hq
    simp only [ω, RelIso.apply_symm_apply, z] at this
    by_cases h1 : q.1 = p.1
    · simp only [h1, ↓reduceIte] at this
      exact hA2 h1.symm this
    · simp only [h1, ↓reduceIte] at this
      exact hB this
  exact hωq (hpq ▸ hωp)

omit [DecidableEq Ω] in
theorem Wf_injective (hk : 1 ≤ S.k) (hm : S.k < S.m) : Function.Injective S.Wf := by
  intro p q h
  apply S.Wp_injective hk hm
  ext ω
  rw [← mem_Wf, ← mem_Wf, h]

end ProductStructure

/-! ### `G ≤ Aut Γ` inside `S_m ≀ S_r` -/

namespace ProductStructure

variable {Ω : Type} {Γ : SimpleGraph Ω} (S : ProductStructure Γ)

/-- Under Imrich–Miller, every group of automorphisms of `Γ` lies in the image of `S_m ≀ S_r`. -/
theorem le_range_toPerm (hIM : ImrichMillerPower) (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m)
    (G : Subgroup (Perm Ω)) (hG : ∀ g ∈ G, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω') :
    G ≤ S.toPerm.range := by
  rw [← S.map_pull hIM hk hm G hG]
  exact Subgroup.map_le_range _ _

/-- **`G ≤ S_m ≀ S_r` through `ι`**: the homomorphism `G →* S_m ≀ S_r` inverse to the action through
`ι`, for `G` contained in the image of `S_m ≀ S_r`. -/
noncomputable def liftHom (hinj : Function.Injective S.toPerm) {G : Subgroup (Perm Ω)}
    (hG : G ≤ S.toPerm.range) : G →* Wr S.m S.r :=
  (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp (Subgroup.inclusion hG)

theorem toPerm_liftHom (hinj : Function.Injective S.toPerm) {G : Subgroup (Perm Ω)}
    (hG : G ≤ S.toPerm.range) (g : G) : S.toPerm (S.liftHom hinj hG g) = g := by
  have h := congrArg Subtype.val
    ((MonoidHom.ofInjective hinj).apply_symm_apply (Subgroup.inclusion hG g))
  rw [MonoidHom.ofInjective_apply] at h
  exact h

theorem liftHom_injective (hinj : Function.Injective S.toPerm) {G : Subgroup (Perm Ω)}
    (hG : G ≤ S.toPerm.range) : Function.Injective (S.liftHom hinj hG) := by
  intro g g' h
  apply Subtype.ext
  rw [← S.toPerm_liftHom hinj hG g, ← S.toPerm_liftHom hinj hG g', h]

theorem range_liftHom (hinj : Function.Injective S.toPerm) {G : Subgroup (Perm Ω)}
    (hG : G ≤ S.toPerm.range) : (S.liftHom hinj hG).range = S.pull G := by
  ext w
  constructor
  · rintro ⟨g, rfl⟩
    change S.toPerm (S.liftHom hinj hG g) ∈ G
    rw [S.toPerm_liftHom]
    exact g.2
  · intro hw
    refine ⟨⟨S.toPerm w, hw⟩, hinj ?_⟩
    rw [S.toPerm_liftHom]

end ProductStructure

end GaloisGroups
