import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBase
import GaloisGroups.CertifySocle
import GaloisGroups.Subdirect
import GaloisGroups.E2E.Cameron.Certify

/-!
# Part 2 of `giantLinkingP_sound`: the diagonal socle

Given the fold blocks of Part 1 and the linking data `ld.linkIso`, this module proves the two
socle statements of `GiantLinkSocle`:

* `closure ld.coreGens = (commOf G).map inl`;
* `closure ld.coreGens ≤ G ⊓ Wr.altBase m r`.

The algebraic assembly is unconditional in the block data. The field-arithmetic input of Part 3
(`LinkTestSound`) enters through `SocleLinkInput`: the `LinkAutValid` certificates, the linking
relation `n c = linkApply (ld.linkIso c₀ c) (n c₀)` on every block, and the converse placing
block-supported elements in `commOf G` (the `hmem_str` direction of `Subdirect.subdirect_structure`
for the linked classes). `giantLinkSocle_of_socleLinkInput` is the exact conditional statement that
Part 3 will discharge.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open Equiv

open scoped commutatorElement

theorem closure_threeCyclesL_eq_alternating (m : ℕ) :
    Subgroup.closure {σ : Perm (Fin m) | σ ∈ threeCyclesL m} = alternatingGroup (Fin m) := by
  rw [← Perm.closure_three_cycles_eq_alternating]
  congr 1
  ext σ
  exact mem_threeCyclesL

theorem closure_threeCyclesL_alt_eq_top (m : ℕ) :
    Subgroup.closure {t : alternatingGroup (Fin m) | (t : Perm (Fin m)) ∈ threeCyclesL m} = ⊤ := by
  let A := alternatingGroup (Fin m)
  have hset : A.subtype '' {t : A | (t : Perm (Fin m)) ∈ threeCyclesL m} =
      {σ : Perm (Fin m) | σ ∈ threeCyclesL m} := by
    ext σ
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hσ
      exact ⟨⟨σ, (mem_threeCyclesL.mp hσ).mem_alternatingGroup⟩, hσ, rfl⟩
  have h1 : (Subgroup.closure {t : A | (t : Perm (Fin m)) ∈ threeCyclesL m}).map A.subtype =
      alternatingGroup (Fin m) := by
    rw [MonoidHom.map_closure, hset, closure_threeCyclesL_eq_alternating]
  have h2 : (⊤ : Subgroup A).map A.subtype = alternatingGroup (Fin m) := by
    rw [Subgroup.map_top, Subgroup.range_subtype]
  exact Subgroup.map_subtype_inj.mp (h1.trans h2.symm)

theorem LinkAutValid.linkApply_mem_alternating {m : ℕ} {iso : LinkAut m}
    (h : LinkAutValid iso) {t : Perm (Fin m)} (ht : t ∈ alternatingGroup (Fin m)) :
    linkApply iso t ∈ alternatingGroup (Fin m) := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ ⟨t, ht⟩]
  exact (φ ⟨t, ht⟩).2

theorem LinkAutValid.linkApply_one {m : ℕ} {iso : LinkAut m} (h : LinkAutValid iso) :
    linkApply iso 1 = 1 := by
  obtain ⟨φ, hφ⟩ := h
  have h' := congrArg Subtype.val (map_one φ)
  rw [hφ (1 : alternatingGroup (Fin m))] at h'
  exact h'

theorem LinkAutValid.linkApply_mul {m : ℕ} {iso : LinkAut m} (h : LinkAutValid iso)
    {a b : Perm (Fin m)} (ha : a ∈ alternatingGroup (Fin m))
    (hb : b ∈ alternatingGroup (Fin m)) :
    linkApply iso (a * b) = linkApply iso a * linkApply iso b := by
  obtain ⟨φ, hφ⟩ := h
  have h' := congrArg Subtype.val (map_mul φ ⟨a, ha⟩ ⟨b, hb⟩)
  simp only [Subgroup.coe_mul] at h'
  rw [hφ (⟨a, ha⟩ * ⟨b, hb⟩), hφ ⟨a, ha⟩, hφ ⟨b, hb⟩] at h'
  exact h'

theorem LinkAutValid.linkApply_inv {m : ℕ} {iso : LinkAut m} (h : LinkAutValid iso)
    {a : Perm (Fin m)} (ha : a ∈ alternatingGroup (Fin m)) :
    linkApply iso a⁻¹ = (linkApply iso a)⁻¹ := by
  obtain ⟨φ, hφ⟩ := h
  have h' := congrArg Subtype.val (map_inv φ ⟨a, ha⟩)
  simp only [Subgroup.coe_inv] at h'
  rw [hφ (⟨a, ha⟩⁻¹), hφ ⟨a, ha⟩] at h'
  exact h'

/-- Coordinate surjectivity of `M = commOf G` from `CondA`/`CondC`. -/
lemma commOf_proj_surjective {m r : ℕ} {G : Subgroup (Wr m r)}
    (h5 : 5 ≤ m) (htop : TopTransitive G) (hA : CondA G) (hC : CondC G)
    (c : Fin r) (a : alternatingGroup (Fin m)) :
    ∃ n ∈ commOf G, (n c : Perm (Fin m)) = a := by
  have hbase := alternating_le_baseOf_map (G := G) h5 htop hA hC c
  have hcomm := alternating_le_map_commutator (α := Fin m)
    (by rw [Fintype.card_fin]; exact h5)
    (f := Pi.evalMonoidHom (fun _ : Fin r => Perm (Fin m)) c)
    (N := baseOf G) hbase
  have hle : alternatingGroup (Fin m) ≤
      (commOf G).map (Pi.evalMonoidHom (fun _ : Fin r => Perm (Fin m)) c) := by
    simpa [commOf] using hcomm
  obtain ⟨n, hn, hnc⟩ := Subgroup.mem_map.1 (hle a.2)
  exact ⟨n, hn, hnc⟩

/-- Coordinate surjectivity of `commOfAlt G`. -/
lemma commOfAlt_proj_surjective {m r : ℕ} {G : Subgroup (Wr m r)}
    (h5 : 5 ≤ m) (htop : TopTransitive G) (hA : CondA G) (hC : CondC G)
    (c : Fin r) (a : alternatingGroup (Fin m)) :
    ∃ x ∈ commOfAlt G, x c = a := by
  obtain ⟨n, hn, hnc⟩ := commOf_proj_surjective (G := G) h5 htop hA hC c a
  obtain ⟨x, hx, hxeq⟩ := exists_lift (G := G) hn
  refine ⟨x, hx, Subtype.ext ?_⟩
  have h1 : (x c : Perm (Fin m)) = (a : Perm (Fin m)) := by
    have := congrFun hxeq c
    simpa [altIncl_apply, hnc] using this
  exact h1

/-- The subdirect decomposition of `commOfAlt G`: linked classes and linking automorphisms. -/
lemma commOfAlt_subdirect_structure {m r : ℕ} {G : Subgroup (Wr m r)} (h5 : 5 ≤ m)
    (hsurj : ∀ c (a : alternatingGroup (Fin m)), ∃ x ∈ commOfAlt G, x c = a) :
    ∃ (rep : Fin r → Fin r)
      (φ : Fin r → alternatingGroup (Fin m) ≃* alternatingGroup (Fin m)),
      (∀ i j, rep i = rep j ↔ Linked (commOfAlt G) i j) ∧
      (∀ i, rep (rep i) = rep i) ∧
      (∀ f : Fin r → alternatingGroup (Fin m), f ∈ commOfAlt G ↔
        ∀ i, f i = φ i (f (rep i))) := by
  have : IsSimpleGroup (alternatingGroup (Fin m)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact h5)
  exact subdirect_structure (alternating_nonabelian (m := m) (by omega)) (commOfAlt G) hsurj

/-- A list product in which only the unique occurrence of `a` contributes nontrivially. -/
lemma list_prod_map_eq_of_mem_unique {α G : Type*} [Monoid G] (l : List α) (f : α → G)
    (hl : l.Nodup) {a : α} (ha : a ∈ l) (h : ∀ b ∈ l, b ≠ a → f b = 1) :
    (l.map f).prod = f a := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.map_cons, List.prod_cons]
    obtain ⟨hbnd, hbsnd⟩ := List.nodup_cons.mp hl
    by_cases hb : b = a
    · subst hb
      have hbs : ∀ x ∈ bs, f x = 1 := by
        intro x hx
        exact h x (List.mem_cons_of_mem b hx) (fun hxa => hbnd (hxa ▸ hx))
      have hprod : (bs.map f).prod = 1 := by
        rw [List.prod_eq_one]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hbs y hy
      rw [hprod, mul_one]
    · have hb1 : f b = 1 := h b (by simp) hb
      have ha' : a ∈ bs := by
        rcases List.mem_cons.mp ha with h' | h'
        · exact absurd h'.symm hb
        · exact h'
      rw [hb1, one_mul]
      exact ih hbsnd ha' (fun x hx => h x (List.mem_cons_of_mem b hx))

/-- The block-supported function: `t` transported to coordinate `c` by `linkIso c₀ c`, and `1`
outside the block. -/
def blockElt {m r : ℕ} (iso : Fin r → Fin r → LinkAut m)
    (B : List (Fin r)) (c₀ : Fin r) (t : Perm (Fin m)) : Fin r → Perm (Fin m) :=
  fun c => if c ∈ B then linkApply (iso c₀ c) t else 1

def headOf {r : ℕ} (default : Fin r) (B : List (Fin r)) : Fin r := B.headD default

lemma headOf_eq_of_head? {r : ℕ} {default c : Fin r} {B : List (Fin r)}
    (h : B.head? = some c) : headOf default B = c := by
  simp [headOf, List.headD_eq_head?_getD, h]

lemma head?_eq_some_headOf {r : ℕ} {default : Fin r} {B : List (Fin r)} (h : B ≠ []) :
    B.head? = some (headOf default B) := by
  cases B with
  | nil => exact absurd rfl h
  | cons a l => rfl

lemma blockElt_one {m r : ℕ} {iso : Fin r → Fin r → LinkAut m} {B : List (Fin r)}
    {c₀ : Fin r} (hval : ∀ c ∈ B, LinkAutValid (iso c₀ c)) :
    blockElt iso B c₀ 1 = 1 := by
  funext c
  by_cases hc : c ∈ B
  · simp [blockElt, hc, (hval c hc).linkApply_one]
  · simp [blockElt, hc]

lemma blockElt_mul {m r : ℕ} {iso : Fin r → Fin r → LinkAut m} {B : List (Fin r)}
    {c₀ : Fin r} (hval : ∀ c ∈ B, LinkAutValid (iso c₀ c))
    {a b : Perm (Fin m)} (ha : a ∈ alternatingGroup (Fin m))
    (hb : b ∈ alternatingGroup (Fin m)) :
    blockElt iso B c₀ (a * b) = blockElt iso B c₀ a * blockElt iso B c₀ b := by
  funext c
  by_cases hc : c ∈ B
  · simp [blockElt, hc, Pi.mul_apply, (hval c hc).linkApply_mul ha hb]
  · simp [blockElt, hc, Pi.mul_apply]

lemma blockElt_mem_alternating {m r : ℕ} {iso : Fin r → Fin r → LinkAut m} {B : List (Fin r)}
    {c₀ : Fin r} (hval : ∀ c ∈ B, LinkAutValid (iso c₀ c))
    {t : Perm (Fin m)} (ht : t ∈ alternatingGroup (Fin m)) :
    ∀ c, blockElt iso B c₀ t c ∈ alternatingGroup (Fin m) := by
  intro c
  by_cases hc : c ∈ B
  · simpa [blockElt, hc] using (hval c hc).linkApply_mem_alternating ht
  · simp [blockElt, hc]

lemma mem_coreGensFromLink {m r : ℕ} (blocks : List (List (Fin r)))
    (linkIso : Fin r → Fin r → LinkAut m) {x : Wr m r} :
    x ∈ coreGensFromLink m r blocks linkIso ↔
      ∃ B ∈ blocks, ∃ c₀, B.head? = some c₀ ∧ ∃ t ∈ threeCyclesL m,
        x = SemidirectProduct.inl (blockElt linkIso B c₀ t) := by
  unfold coreGensFromLink
  induction blocks with
  | nil => simp
  | cons B bs ih =>
    rw [List.flatMap_cons, List.mem_append]
    constructor
    · rintro (hx | hx)
      · cases hBh : B.head? with
        | none => simp [hBh] at hx
        | some c₀ =>
          simp only [hBh, List.mem_map] at hx
          obtain ⟨t, ht, rfl⟩ := hx
          exact ⟨B, by simp, c₀, hBh, t, ht, rfl⟩
      · obtain ⟨B', hB', c₀, hBh, t, ht, rfl⟩ := ih.mp hx
        exact ⟨B', by simp [hB'], c₀, hBh, t, ht, rfl⟩
    · rintro ⟨B', hB', c₀, hBh, t, ht, rfl⟩
      rcases List.mem_cons.mp hB' with rfl | hB'
      · left
        simp only [hBh, List.mem_map]
        exact ⟨t, ht, rfl⟩
      · right
        exact ih.mpr ⟨B', hB', c₀, hBh, t, ht, rfl⟩

lemma coreGensFromLink_mem_altBase {m r : ℕ} {default : Fin r}
    {blocks : List (List (Fin r))} {linkIso : Fin r → Fin r → LinkAut m}
    (hval : ∀ B ∈ blocks, ∀ c ∈ B, LinkAutValid (linkIso (headOf default B) c))
    {x : Wr m r} (hx : x ∈ coreGensFromLink m r blocks linkIso) :
    x ∈ Wr.altBase m r := by
  obtain ⟨B, hB, c₀, hBh, t, ht, rfl⟩ := (mem_coreGensFromLink blocks linkIso).1 hx
  have hc₀ : headOf default B = c₀ := headOf_eq_of_head? hBh
  have hvalB : ∀ c ∈ B, LinkAutValid (linkIso c₀ c) := by
    intro c hc
    simpa [hc₀] using hval B hB c hc
  exact Wr.inl_mem_altBase (m := m) (r := r)
    (blockElt_mem_alternating (iso := linkIso) (B := B) hvalB
      (mem_threeCyclesL.mp ht).mem_alternatingGroup)

lemma closure_coreGensFromLink_le_altBase {m r : ℕ} {default : Fin r}
    {blocks : List (List (Fin r))} {linkIso : Fin r → Fin r → LinkAut m}
    (hval : ∀ B ∈ blocks, ∀ c ∈ B, LinkAutValid (linkIso (headOf default B) c)) :
    Subgroup.closure {x : Wr m r | x ∈ coreGensFromLink m r blocks linkIso} ≤
      Wr.altBase m r := by
  rw [Subgroup.closure_le]
  intro x hx
  exact coreGensFromLink_mem_altBase (default := default) hval hx

example {m r : ℕ} {G : Subgroup (Wr m r)} {ld : GiantLinkData m r} {default : Fin r}
    (hnodup : ld.blocks.Nodup)
    (hpart : (∀ B ∈ ld.blocks, B ≠ [] ∧ B.Nodup) ∧ (∀ c : Fin r, ∃! B ∈ ld.blocks, c ∈ B))
    (hlink : ∀ B ∈ ld.blocks, ∀ c ∈ B, ∀ n ∈ commOf G,
      (n c : Perm (Fin m)) = linkApply (ld.linkIso (headOf default B) c) (n (headOf default B)))
    {n : Fin r → Perm (Fin m)} (hn : n ∈ commOf G) :
    (ld.blocks.map fun B => blockElt ld.linkIso B (headOf default B) (n (headOf default B))).prod = n := by
  funext c
  let F : List (Fin r → Perm (Fin m)) :=
    ld.blocks.map fun B => blockElt ld.linkIso B (headOf default B) (n (headOf default B))
  change F.prod c = n c
  rw [Pi.list_prod_apply]
  simp only [F, List.map_map, Function.comp_def]
  obtain ⟨B₀, ⟨hB₀, hcB₀⟩, huniq⟩ := hpart.2 c
  have hsingle : blockElt ld.linkIso B₀ (headOf default B₀) (n (headOf default B₀)) c = n c := by
    simp only [blockElt, hcB₀, ite_true]
    exact (hlink B₀ hB₀ c hcB₀ n hn).symm
  rw [list_prod_map_eq_of_mem_unique ld.blocks
    (fun B => blockElt ld.linkIso B (headOf default B) (n (headOf default B)) c) hnodup hB₀ ?_]
  · exact hsingle
  · intro B hB hne
    have hcB : c ∉ B := fun hc => hne (huniq B ⟨hB, hc⟩)
    simp [blockElt, hcB]

lemma map_commOf_le_closure_coreGensFromLink {m r : ℕ} {G : Subgroup (Wr m r)}
    {ld : GiantLinkData m r} {default : Fin r}
    (hnodup : ld.blocks.Nodup)
    (hpart : (∀ B ∈ ld.blocks, B ≠ [] ∧ B.Nodup) ∧ (∀ c : Fin r, ∃! B ∈ ld.blocks, c ∈ B))
    (hval : ∀ B ∈ ld.blocks, ∀ c ∈ B, LinkAutValid (ld.linkIso (headOf default B) c))
    (hlink : ∀ B ∈ ld.blocks, ∀ c ∈ B, ∀ n ∈ commOf G,
      (n c : Perm (Fin m)) = linkApply (ld.linkIso (headOf default B) c) (n (headOf default B))) :
    (commOf G).map SemidirectProduct.inl ≤
      Subgroup.closure {x : Wr m r | x ∈ coreGensFromLink m r ld.blocks ld.linkIso} := by
  rintro _ ⟨n, hn, rfl⟩
  let A := alternatingGroup (Fin m)
  have hFprod : (ld.blocks.map fun B =>
      blockElt ld.linkIso B (headOf default B) (n (headOf default B))).prod = n := by
    funext c
    let F : List (Fin r → Perm (Fin m)) :=
      ld.blocks.map fun B => blockElt ld.linkIso B (headOf default B) (n (headOf default B))
    change F.prod c = n c
    rw [Pi.list_prod_apply]
    simp only [F, List.map_map, Function.comp_def]
    obtain ⟨B₀, ⟨hB₀, hcB₀⟩, huniq⟩ := hpart.2 c
    have hsingle : blockElt ld.linkIso B₀ (headOf default B₀) (n (headOf default B₀)) c = n c := by
      simp only [blockElt, hcB₀, ite_true]
      exact (hlink B₀ hB₀ c hcB₀ n hn).symm
    rw [list_prod_map_eq_of_mem_unique ld.blocks
      (fun B => blockElt ld.linkIso B (headOf default B) (n (headOf default B)) c) hnodup hB₀ ?_]
    · exact hsingle
    · intro B hB hne
      have hcB : c ∉ B := fun hc => hne (huniq B ⟨hB, hc⟩)
      simp [blockElt, hcB]
  have hblock : ∀ B ∈ ld.blocks,
      SemidirectProduct.inl (blockElt ld.linkIso B (headOf default B) (n (headOf default B))) ∈
        Subgroup.closure {x : Wr m r | x ∈ coreGensFromLink m r ld.blocks ld.linkIso} := by
    intro B hB
    let Ψ : A →* Wr m r :=
      (SemidirectProduct.inl).comp
        { toFun := fun t => blockElt ld.linkIso B (headOf default B) t.1
          map_one' := blockElt_one (fun c hc => hval B hB c hc)
          map_mul' := fun a b => blockElt_mul (fun c hc => hval B hB c hc) a.2 b.2 }
    have hgen : ∀ t : A, (t : Perm (Fin m)) ∈ threeCyclesL m →
        Ψ t ∈ Subgroup.closure {x : Wr m r | x ∈ coreGensFromLink m r ld.blocks ld.linkIso} := by
      intro t ht
      have hmem : SemidirectProduct.inl (blockElt ld.linkIso B (headOf default B) t.1) ∈
          coreGensFromLink m r ld.blocks ld.linkIso :=
        (mem_coreGensFromLink ld.blocks ld.linkIso).2
          ⟨B, hB, headOf default B, head?_eq_some_headOf (hpart.1 B hB).1, t.1, ht, rfl⟩
      show SemidirectProduct.inl (blockElt ld.linkIso B (headOf default B) t.1) ∈ _
      exact Subgroup.subset_closure hmem
    have hle : Subgroup.closure {t : A | (t : Perm (Fin m)) ∈ threeCyclesL m} ≤
        (Subgroup.closure {x : Wr m r | x ∈ coreGensFromLink m r ld.blocks ld.linkIso}).comap Ψ := by
      rw [Subgroup.closure_le]
      exact hgen
    rw [closure_threeCyclesL_alt_eq_top] at hle
    have htB : (⟨n (headOf default B), commOf_alt hn (headOf default B)⟩ : A) ∈
        (⊤ : Subgroup A) := Subgroup.mem_top _
    have := hle htB
    simpa [Ψ] using this
  have hFmem : ∀ x ∈ ld.blocks.map (fun B =>
      SemidirectProduct.inl (blockElt ld.linkIso B (headOf default B) (n (headOf default B)))),
      x ∈ Subgroup.closure {x : Wr m r | x ∈ coreGensFromLink m r ld.blocks ld.linkIso} := by
    intro x hx
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
    exact hblock B hB
  have hprod_mem : (ld.blocks.map (fun B =>
      SemidirectProduct.inl (blockElt ld.linkIso B (headOf default B) (n (headOf default B))))).prod ∈
        Subgroup.closure {x : Wr m r | x ∈ coreGensFromLink m r ld.blocks ld.linkIso} :=
    (Subgroup.closure _).list_prod_mem hFmem
  have hprod_eq : (ld.blocks.map (fun B =>
      (SemidirectProduct.inl (blockElt ld.linkIso B (headOf default B) (n (headOf default B))) : Wr m r))).prod =
        (SemidirectProduct.inl n : Wr m r) := by
    rw [show (fun B => (SemidirectProduct.inl
        (blockElt ld.linkIso B (headOf default B) (n (headOf default B))) : Wr m r)) =
        (SemidirectProduct.inl ∘ fun B => blockElt ld.linkIso B (headOf default B)
          (n (headOf default B))) from rfl]
    rw [← List.map_map]
    rw [← MonoidHom.map_list_prod SemidirectProduct.inl]
    exact congrArg SemidirectProduct.inl hFprod
  rwa [hprod_eq] at hprod_mem

/-- The Part 2 statement: the closure of `coreGens` is the diagonal socle and lies in
`G ⊓ altBase`. -/
def GiantLinkSocle (m r : ℕ) (ld : GiantLinkData m r) (G : Subgroup (Wr m r)) : Prop :=
  Subgroup.closure {x | x ∈ ld.coreGens} = (commOf G).map SemidirectProduct.inl ∧
    Subgroup.closure {x | x ∈ ld.coreGens} ≤ G ⊓ Wr.altBase m r

/-- **Part 2 input from Part 3 (explicit gap).** For every fold block with head `c₀`:
`LinkAutValid` for the linking automorphism, the linking relation on `commOf G`, and the converse
that the block-supported elements belong to `commOf G` (the `hmem_str` direction of
`Subdirect.subdirect_structure` for the linked classes). -/
def SocleLinkInput {m r : ℕ} (ld : GiantLinkData m r) (G : Subgroup (Wr m r))
    (default : Fin r) : Prop :=
  (∀ B ∈ ld.blocks, ∀ c ∈ B, LinkAutValid (ld.linkIso (headOf default B) c)) ∧
  (∀ B ∈ ld.blocks, ∀ c ∈ B, ∀ n ∈ commOf G,
    (n c : Perm (Fin m)) = linkApply (ld.linkIso (headOf default B) c) (n (headOf default B))) ∧
  (∀ B ∈ ld.blocks, ∀ t : alternatingGroup (Fin m),
    blockElt ld.linkIso B (headOf default B) t.1 ∈ commOf G)

theorem giantLinkSocle_of_blockData {m r : ℕ} {G : Subgroup (Wr m r)}
    {ld : GiantLinkData m r} {default : Fin r}
    (hcore : ld.coreGens = coreGensFromLink m r ld.blocks ld.linkIso)
    (hnodup : ld.blocks.Nodup)
    (hpart : (∀ B ∈ ld.blocks, B ≠ [] ∧ B.Nodup) ∧ (∀ c : Fin r, ∃! B ∈ ld.blocks, c ∈ B))
    (hval : ∀ B ∈ ld.blocks, ∀ c ∈ B, LinkAutValid (ld.linkIso (headOf default B) c))
    (hlink : ∀ B ∈ ld.blocks, ∀ c ∈ B, ∀ n ∈ commOf G,
      (n c : Perm (Fin m)) = linkApply (ld.linkIso (headOf default B) c) (n (headOf default B)))
    (hconv : ∀ B ∈ ld.blocks, ∀ t : alternatingGroup (Fin m),
      blockElt ld.linkIso B (headOf default B) t.1 ∈ commOf G) :
    GiantLinkSocle m r ld G := by
  have hle_map : Subgroup.closure {x : Wr m r | x ∈ ld.coreGens} ≤
      (commOf G).map SemidirectProduct.inl := by
    rw [hcore, Subgroup.closure_le]
    intro x hx
    obtain ⟨B, hB, c₀, hBh, t, ht, rfl⟩ :=
      (mem_coreGensFromLink ld.blocks ld.linkIso).1 hx
    have hc₀ : headOf default B = c₀ := headOf_eq_of_head? hBh
    have hmem : blockElt ld.linkIso B (headOf default B) t ∈ commOf G := by
      simpa [hc₀] using hconv B hB
        (⟨t, (mem_threeCyclesL.mp ht).mem_alternatingGroup⟩ : alternatingGroup (Fin m))
    rw [← hc₀]
    exact Subgroup.mem_map.2 ⟨_, hmem, rfl⟩
  have hge_map : (commOf G).map SemidirectProduct.inl ≤
      Subgroup.closure {x : Wr m r | x ∈ ld.coreGens} := by
    rw [hcore]
    exact map_commOf_le_closure_coreGensFromLink (G := G) (ld := ld) (default := default)
      hnodup hpart hval hlink
  have hmapG : (commOf G).map SemidirectProduct.inl ≤ G := by
    rintro _ ⟨n, hn, rfl⟩
    exact commOf_le hn
  constructor
  · exact le_antisymm hle_map hge_map
  · apply le_inf
    · exact hle_map.trans hmapG
    · rw [hcore]
      exact closure_coreGensFromLink_le_altBase (default := default) hval

/-- **Part 2, conditional on the Part 3 link data.** Both closure conjuncts follow from the block
partition, the `LinkAutValid`/linking input, and the `subdirect_structure` converse. -/
theorem giantLinkSocle_of_socleLinkInput {m r : ℕ} {G : Subgroup (Wr m r)}
    {ld : GiantLinkData m r} {default : Fin r}
    (hcore : ld.coreGens = coreGensFromLink m r ld.blocks ld.linkIso)
    (hnodup : ld.blocks.Nodup)
    (hpart : (∀ B ∈ ld.blocks, B ≠ [] ∧ B.Nodup) ∧ (∀ c : Fin r, ∃! B ∈ ld.blocks, c ∈ B))
    (hlink : SocleLinkInput ld G default) :
    GiantLinkSocle m r ld G := by
  obtain ⟨hval, hrel, hconv⟩ := hlink
  exact giantLinkSocle_of_blockData hcore hnodup hpart hval hrel hconv

end GaloisGroups.E2E.Primitive
