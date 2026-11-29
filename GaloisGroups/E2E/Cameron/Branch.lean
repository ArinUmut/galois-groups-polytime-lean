import Mathlib
import GaloisGroups.E2E.Cameron.Structure
import GaloisGroups.E2E.Cameron.Certify
import GaloisGroups.E2E.Cameron.TopQuotient

/-!
# The Cameron branch: group-theoretic content of Algorithm 3.7, Theorem 3.8 and Theorem 1.1

* `Wr.prodAct`: the product action of `S_m ≀ S_r` on `Δ_{m,k}^r`, `(w • z)_c = σ_c • z_{τ⁻¹ c}`; it is a
  homomorphism into `Aut (J(m,k)^{□r})` (`prodAct_eq_wreathAut`).
* `ProductStructure.toPerm S`: the action on the roots through `ι` (paper §3.3: "`G ≤ S_m ≀ S_r` through
  `ι`"); `toPerm_injective` (faithful), `toPerm_mem_aut`, and under Imrich–Miller
  `aut_mem_range_toPerm` (`Aut Γ` is the image).
* `ProductStructure.pull G`: the subgroup of `S_m ≀ S_r` corresponding to `G ≤ Aut Γ`; `map_pull`.
* `cameronBranch_correct`: if the conditions of Lemma 3.5 hold for `pull G`, then `G` is the image of
  `π⁻¹(Ḡ)`, so the output of Algorithm 3.7 (step 3(c)) equals `G`.
* `cameronBranch_passes`: the base `A_m^r` through `ι` does not depend on the structure `ι` (under
  Imrich–Miller), so for a Cameron group every structure of `Γ_J` passes Lemma 3.5.
* `johnsonPow_not_twoTransitive` (Theorem 1.1 (iii)): for `(k, r) ≠ (1, 1)` no group of automorphisms of
  `J(m, k)^{□r}` is 2-transitive.
* `five_pow_le` (`r ≤ log₅ n`) and `cameron_small_m_bound` (the remark after Theorem 2.7).
-/

namespace GaloisGroups

open Equiv Finset

namespace Wr

variable {m r : ℕ}

/-- The product action of `S_m ≀ S_r` on `Δ_{m,k}^r`: `(w • z)_c = σ_c • z_{τ⁻¹ c}`. -/
def prodAct (k : ℕ) (w : Wr m r) : johnsonPow (Fin m) k r ≃g johnsonPow (Fin m) k r :=
  wreathAut w.right⁻¹ w.left

theorem prodAct_apply (k : ℕ) (w : Wr m r) (z : Fin r → {S : Finset (Fin m) // S.card = k})
    (c : Fin r) : (prodAct k w z c).1 = (z (w.right⁻¹ c)).1.map (w.left c).toEmbedding := rfl

theorem prodAct_mul (k : ℕ) (a b : Wr m r) (z : Fin r → {S : Finset (Fin m) // S.card = k}) :
    prodAct k (a * b) z = prodAct k a (prodAct k b z) := by
  funext c
  apply Subtype.ext
  rw [prodAct_apply, prodAct_apply, prodAct_apply, map_map, mul_left_apply]
  congr 1

theorem prodAct_one (k : ℕ) (z : Fin r → {S : Finset (Fin m) // S.card = k}) :
    prodAct k (1 : Wr m r) z = z := by
  funext c
  apply Subtype.ext
  rw [prodAct_apply]
  ext x
  rw [mem_map_equiv]
  rfl

/-- `S_m` acts faithfully on `k`-sets for `1 ≤ k < m`. -/
theorem perm_eq_one_of_fix_ksets {k : ℕ} (hk : 1 ≤ k) (hm : k < m) {σ : Perm (Fin m)}
    (h : ∀ S : Finset (Fin m), S.card = k → S.map σ.toEmbedding = S) : σ = 1 := by
  refine Equiv.ext fun x => ?_
  by_contra hx
  have hx' : σ x ≠ x := hx
  have hcard : k - 1 ≤ #((univ.erase x).erase (σ x)) := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hx', mem_univ _⟩), card_erase_of_mem (mem_univ x),
      card_univ, Fintype.card_fin]
    omega
  obtain ⟨R, hR, hRk⟩ := exists_subset_card_eq hcard
  have hxR : x ∉ R := fun h => (mem_erase.1 (mem_of_mem_erase (hR h))).1 rfl
  have hσR : σ x ∉ R := fun h => (mem_erase.1 (hR h)).1 rfl
  have hS := h (insert x R) (by rw [card_insert_of_notMem hxR]; omega)
  have : σ x ∈ (insert x R).map σ.toEmbedding := mem_map_of_mem _ (mem_insert_self x R)
  rw [hS, mem_insert] at this
  rcases this with h1 | h1
  · exact hx' h1
  · exact hσR h1

/-- The product action is faithful for `1 ≤ k < m`. -/
theorem prodAct_injective {k : ℕ} (hk : 1 ≤ k) (hm : k < m) {w : Wr m r}
    (h : ∀ z, prodAct k w z = z) : w = 1 := by
  have hΔ := johnson_nontrivial (α := Fin m) (k := k) hk (by rw [Fintype.card_fin]; exact hm)
  have hright : w.right = 1 := by
    refine Equiv.ext fun c => ?_
    by_contra hc
    set d := w.right⁻¹ c with hd
    have hdc : d ≠ c := fun e => hc ((Perm.inv_eq_iff_eq.1 (hd.symm.trans e)).symm)
    obtain ⟨S₀⟩ := johnson_nonempty (α := Fin m) (k := k) (by rw [Fintype.card_fin]; omega)
    obtain ⟨S₂, hS₂⟩ := exists_ne (prodAct k w (fun _ => S₀) c)
    let z : Fin r → {S : Finset (Fin m) // S.card = k} := Function.update (fun _ => S₀) c S₂
    have h1 := congrFun (h z) c
    have h2 : prodAct k w z c = prodAct k w (fun _ => S₀) c := by
      apply Subtype.ext
      rw [prodAct_apply, prodAct_apply, ← hd]
      simp [z, Function.update_of_ne hdc]
    rw [h2] at h1
    exact hS₂ (by rw [h1]; simp [z])
  have hleft : w.left = 1 := by
    funext c
    apply perm_eq_one_of_fix_ksets hk hm
    intro S hS
    obtain ⟨S₀⟩ := johnson_nonempty (α := Fin m) (k := k) (by rw [Fintype.card_fin]; omega)
    let z : Fin r → {S : Finset (Fin m) // S.card = k} := fun _ => ⟨S, hS⟩
    have := congrArg Subtype.val (congrFun (h z) c)
    rw [prodAct_apply, hright] at this
    simpa [z] using this
  exact SemidirectProduct.ext hleft hright

end Wr

namespace ProductStructure

variable {Ω : Type} {Γ : SimpleGraph Ω} (S : ProductStructure Γ)

/-- The action of `S_m ≀ S_r` on the roots through `ι`. -/
def toPerm : Wr S.m S.r →* Perm Ω where
  toFun w := S.ι.toEquiv.trans ((Wr.prodAct S.k w).toEquiv.trans S.ι.symm.toEquiv)
  map_one' := by
    ext ω
    simp [Wr.prodAct_one]
  map_mul' a b := by
    ext ω
    simp [Wr.prodAct_mul, Perm.mul_apply]

theorem iota_toPerm (w : Wr S.m S.r) (ω : Ω) : S.ι (S.toPerm w ω) = Wr.prodAct S.k w (S.ι ω) := by
  simp [toPerm]

/-- Every element of `S_m ≀ S_r` acts on the roots by an automorphism of `Γ`. -/
theorem toPerm_mem_aut (w : Wr S.m S.r) (ω ω' : Ω) :
    Γ.Adj (S.toPerm w ω) (S.toPerm w ω') ↔ Γ.Adj ω ω' := by
  rw [← S.ι.map_adj_iff, iota_toPerm, iota_toPerm, (Wr.prodAct S.k w).map_adj_iff,
    S.ι.map_adj_iff]

/-- **The action through `ι` is faithful** (paper §3.3), for `1 ≤ k < m`. -/
theorem toPerm_injective (hk : 1 ≤ S.k) (hm : S.k < S.m) : Function.Injective S.toPerm := by
  rw [injective_iff_map_eq_one]
  intro w hw
  apply Wr.prodAct_injective hk hm
  intro z
  have := congrArg S.ι (congrFun (congrArg DFunLike.coe hw) (S.ι.symm z))
  rw [iota_toPerm] at this
  simpa using this

/-- **`Aut Γ` is `S_m ≀ S_r` through `ι`** (under Imrich–Miller): every automorphism of `Γ` is
`toPerm w`. -/
theorem aut_mem_range_toPerm (hIM : ImrichMillerPower) (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m)
    (φ : Γ ≃g Γ) : ∃ w : Wr S.m S.r, S.toPerm w = φ.toEquiv := by
  obtain ⟨π, σ, h⟩ := S.aut_eq_wreath hIM hk hm φ
  refine ⟨⟨σ, π⁻¹⟩, ?_⟩
  ext ω
  apply S.ι.injective
  rw [iota_toPerm]
  funext c
  apply Subtype.ext
  rw [Wr.prodAct_apply]
  change _ = (S.ι (φ ω) c).1
  rw [h ω c, inv_inv]

/-- The subgroup of `S_m ≀ S_r` corresponding to a group of permutations of the roots. -/
def pull (G : Subgroup (Perm Ω)) : Subgroup (Wr S.m S.r) := G.comap S.toPerm

/-- If `G ≤ Aut Γ` (under Imrich–Miller), `G` is the image of `pull G`. -/
theorem map_pull (hIM : ImrichMillerPower) (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m)
    (G : Subgroup (Perm Ω)) (hG : ∀ g ∈ G, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω') :
    (S.pull G).map S.toPerm = G := by
  apply le_antisymm (Subgroup.map_comap_le _ _)
  intro g hg
  obtain ⟨w, hw⟩ := S.aut_mem_range_toPerm hIM hk hm ⟨g, fun {a b} => hG g hg a b⟩
  exact ⟨w, show S.toPerm w ∈ G by rw [hw]; exact hg, hw⟩

/-- **Theorem 3.8, correctness of an output.** Let `S` be a structure of `Γ` (Proposition 3.3) with
`1 ≤ k`, `2k < m`, `m ≥ 5`, `r ≥ 1`, and `G ≤ Aut Γ`. If `pull G` acts transitively on the coordinates
(Lemma 3.1 (a)) and satisfies conditions (a)–(c) of Lemma 3.5, then `G` is the image of `π⁻¹(Ḡ)` with
`Ḡ = π(pull G)` (Lemma 3.6): the group output in step 3(c) of Algorithm 3.7 is `G`. -/
theorem cameronBranch_correct (hIM : ImrichMillerPower) (hAut : AutAlternating) (hk : 1 ≤ S.k)
    (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) (hr : 0 < S.r) (G : Subgroup (Perm Ω))
    (hG : ∀ g ∈ G, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω') (htop : TopTransitive (S.pull G))
    (hconds : CondA (S.pull G) ∧ CondB (S.pull G) ∧ CondC (S.pull G)) :
    G = ((((S.pull G).map (Wr.signHom S.m S.r)).comap (Wr.signHom S.m S.r))).map S.toPerm := by
  have hbase := (certify_iff hAut h5 hr htop).2 hconds
  rw [← Wr.eq_comap_map_signHom hbase, S.map_pull hIM hk hm G hG]

end ProductStructure

/-! ### Cameron groups pass -/

/-- The action of `S_m ≀ S_r` on `Ω` through a bijection `ι : Ω ≃ Δ_{m,k}^r`. -/
def actVia {Ω : Type} {m k r : ℕ} (ι : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k})) :
    Wr m r →* Perm Ω where
  toFun w := ι.trans ((Wr.prodAct k w).toEquiv.trans ι.symm)
  map_one' := by
    ext ω
    simp [Wr.prodAct_one]
  map_mul' a b := by
    ext ω
    simp [Wr.prodAct_mul, Perm.mul_apply]

/-- **Definition 2.6.** `G` is a Cameron group of type `(m, k, r)` (with `1 ≤ k < m/2`): for some
identification `ι` of the points with `Δ_{m,k}^r`, `A_m^r ≤ G ≤ S_m ≀ S_r` in product action, and
`(k, r) ≠ (1, 1)`. -/
def IsCameron {Ω : Type} (G : Subgroup (Perm Ω)) (m k r : ℕ) : Prop :=
  1 ≤ k ∧ 2 * k < m ∧ (k, r) ≠ (1, 1) ∧
    ∃ ι : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k}),
      (Wr.altBase m r).map (actVia ι) ≤ G ∧ G ≤ (actVia ι).range

/-- The Johnson orbital graph `Γ_J` of the identification `ι`, and its isomorphism with
`J(m, k)^{□r}`. -/
def gammaJ {Ω : Type} {m k r : ℕ} (ι : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k})) :
    SimpleGraph Ω := (johnsonPow (Fin m) k r).comap ι

def gammaJIso {Ω : Type} {m k r : ℕ} (ι : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k})) :
    gammaJ ι ≃g johnsonPow (Fin m) k r :=
  { toEquiv := ι, map_rel_iff' := Iff.rfl }

theorem altBase_normal {m r : ℕ} : (Wr.altBase m r).Normal := by
  rw [← Wr.ker_signHom]
  exact MonoidHom.normal_ker _

/-- **The base `A_m^r` through `ι` does not depend on the structure** (under Imrich–Miller): for two
isomorphisms `ι, ι' : Γ ≃ J(m, k)^{□r}`, the images of `A_m^r` agree. -/
theorem altBase_map_eq (hIM : ImrichMillerPower) {Ω : Type} {Γ : SimpleGraph Ω} {m k r : ℕ}
    (hk : 1 ≤ k) (hm : 2 * k < m) (ι ι' : Γ ≃g johnsonPow (Fin m) k r) :
    (Wr.altBase m r).map (actVia ι'.toEquiv) ≤ (Wr.altBase m r).map (actVia ι.toEquiv) := by
  obtain ⟨π, σ, h⟩ := aut_johnsonPow hIM hk (by rw [Fintype.card_fin]; exact hm)
    (ι'.symm.trans ι)
  set v : Wr m r := ⟨σ, π⁻¹⟩
  have hv : ∀ z, (ι'.symm.trans ι) z = Wr.prodAct k v z := by
    intro z
    funext c
    apply Subtype.ext
    rw [h z c, Wr.prodAct_apply]
    simp [v]
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨v * w * v⁻¹, altBase_normal.conj_mem w hw v, ?_⟩
  ext ω
  apply ι.injective
  change ι (ι.symm (Wr.prodAct k (v * w * v⁻¹) (ι ω))) = ι (ι'.symm (Wr.prodAct k w (ι' ω)))
  rw [ι.apply_symm_apply, Wr.prodAct_mul, Wr.prodAct_mul]
  have e : ι ω = Wr.prodAct k v (ι' ω) := by
    rw [← hv]
    show ι ω = ι (ι'.symm (ι' ω))
    rw [RelIso.symm_apply_apply]
  have h1 : ι' ω = Wr.prodAct k v⁻¹ (ι ω) := by
    rw [e, ← Wr.prodAct_mul, inv_mul_cancel, Wr.prodAct_one]
  rw [← h1]
  exact (hv _).symm

/-- **Theorem 3.8, Cameron groups pass** (under Imrich–Miller). If `G` is a Cameron group of type
`(m, k, r)` via `ι₀`, then for every structure `ι` of its Johnson orbital graph `Γ_J` with parameters
`(m, k, r)` (for instance the output of Proposition 3.3, `structureAlg_complete`), `A_m^r ≤ pull G`;
by `conds_of_altBase_le` the conditions of Lemma 3.5 hold, so the structure passes step 3(b). -/
theorem cameronBranch_passes (hIM : ImrichMillerPower) {Ω : Type} {G : Subgroup (Perm Ω)}
    {m k r : ℕ} {ι₀ : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k})}
    (hk : 1 ≤ k) (hm : 2 * k < m) (hbase : (Wr.altBase m r).map (actVia ι₀) ≤ G)
    (ι : gammaJ ι₀ ≃g johnsonPow (Fin m) k r) :
    Wr.altBase m r ≤ (ProductStructure.pull ⟨m, k, r, ι⟩ G) := by
  intro w hw
  have h := altBase_map_eq hIM hk hm (gammaJIso ι₀) ι ⟨w, hw, rfl⟩
  exact hbase h

/-! ### Theorem 1.1 (iii): Cameron groups are not 2-transitive -/

/-- For `(k, r) ≠ (1, 1)`, `J(m, k)^{□r}` has an edge and a non-edge between distinct vertices. -/
theorem johnsonPow_edge_nonedge {m k r : ℕ} (hk : 1 ≤ k) (hm : 2 * k < m) (hr : 0 < r)
    (h11 : (k, r) ≠ (1, 1)) :
    ∃ x y x' y' : Fin r → {S : Finset (Fin m) // S.card = k}, x ≠ y ∧ x' ≠ y' ∧
      (johnsonPow (Fin m) k r).Adj x y ∧ ¬ (johnsonPow (Fin m) k r).Adj x' y' := by
  obtain ⟨S₀, -, hS₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := k)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨b, -, hb⟩ := exists_mem_notMem_of_card_lt_card
    (show #S₀ < #(univ : Finset (Fin m)) by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #S₀ by omega)
  have hex := jadj_exchange hS₀ ha hb
  let s₀ : {S : Finset (Fin m) // S.card = k} := ⟨S₀, hS₀⟩
  let s₁ : {S : Finset (Fin m) // S.card = k} := ⟨_, hex.2.1⟩
  have hne01 : s₀ ≠ s₁ := fun e => jadj_ne hex (congrArg Subtype.val e)
  let c₀ : Fin r := ⟨0, hr⟩
  let x : Fin r → {S : Finset (Fin m) // S.card = k} := fun _ => s₀
  let y := Function.update x c₀ s₁
  have hxy : x ≠ y := fun e => hne01 (by
    have := congrFun e c₀
    simpa [y] using this)
  have hadj : (johnsonPow (Fin m) k r).Adj x y :=
    ⟨c₀, by simp only [x, y, Function.update_self]; exact hex.2.2,
      fun d hd => by simp [x, y, Function.update_of_ne hd]⟩
  by_cases hr1 : r = 1
  · -- `k ≥ 2`: two disjoint `k`-sets
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · exact absurd (Prod.ext (by omega) hr1) h11
      · exact h
    obtain ⟨T, hT, hTk⟩ := exists_subset_card_eq (s := univ \ S₀) (n := k)
      (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
    let t : {S : Finset (Fin m) // S.card = k} := ⟨T, hTk⟩
    have hdisj : S₀ ∩ T = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      exact (mem_sdiff.1 (hT (mem_inter.1 hz).2)).2 (mem_inter.1 hz).1
    have hst : s₀ ≠ t := by
      intro e
      obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #S₀ by omega)
      have hzT : z ∈ T := by
        have : S₀ = T := congrArg Subtype.val e
        rw [← this]
        exact hz
      exact (mem_sdiff.1 (hT hzT)).2 hz
    refine ⟨x, y, x, fun _ => t, hxy, fun e => hst (congrFun e c₀), hadj, ?_⟩
    rintro ⟨c, hc, -⟩
    have h3 : (s₀.1 ∩ t.1).card + 1 = k := hc
    change (S₀ ∩ T).card + 1 = k at h3
    rw [hdisj, card_empty] at h3
    omega
  · -- `r ≥ 2`: two coordinates changed
    let c₁ : Fin r := ⟨1, by omega⟩
    have hc01 : c₀ ≠ c₁ := by simp [c₀, c₁]
    let y' := Function.update y c₁ s₁
    refine ⟨x, y, x, y', hxy, fun e => hne01 ?_, hadj, ?_⟩
    · have := congrFun e c₀
      simpa [y', y, Function.update_of_ne hc01] using this
    · rintro ⟨c, hc, hrest⟩
      by_cases h0 : c = c₀
      · have := hrest c₁ (by rw [h0]; exact hc01.symm)
        exact hne01 (by simpa [y', y, x] using this)
      · have := hrest c₀ (Ne.symm h0)
        exact hne01 (by simpa [y', y, x, Function.update_of_ne hc01] using this)

/-- **Theorem 1.1 (iii), the rank claim.** For `(k, r) ≠ (1, 1)` and `2k < m`, no group of
automorphisms of `J(m, k)^{□r}` is 2-transitive; so a Cameron group with `(k, r) ≠ (1, 1)` is not
2-transitive, and step 4 of the algorithm of Theorem A does not apply to it. -/
theorem johnsonPow_not_twoTransitive {m k r : ℕ} (hk : 1 ≤ k) (hm : 2 * k < m) (hr : 0 < r)
    (h11 : (k, r) ≠ (1, 1)) (G : Subgroup (Perm (Fin r → {S : Finset (Fin m) // S.card = k})))
    (hG : ∀ g ∈ G, ∀ x y, (johnsonPow (Fin m) k r).Adj (g x) (g y) ↔
      (johnsonPow (Fin m) k r).Adj x y) :
    ¬ ∀ x y x' y', x ≠ y → x' ≠ y' → ∃ g ∈ G, g x = x' ∧ g y = y' := by
  intro h2
  obtain ⟨x, y, x', y', hxy, hxy', hadj, hnadj⟩ := johnsonPow_edge_nonedge hk hm hr h11
  obtain ⟨g, hg, hgx, hgy⟩ := h2 x y x' y' hxy hxy'
  apply hnadj
  rw [← hgx, ← hgy, hG g hg]
  exact hadj

/-! ### Arithmetic used in Theorem 3.8 and Theorem A -/

theorem choose_ge_self {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k < m) : m ≤ m.choose k := by
  induction k, hk using Nat.le_induction with
  | base => rw [Nat.choose_one_right]
  | succ k hk ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- `n = C(m, k)^r ≥ 5^r` for `m ≥ 5` and `2k < m`, so `r ≤ log₅ n` (proof of Theorem 3.8). -/
theorem five_pow_le {m k r : ℕ} (h5 : 5 ≤ m) (hk : 1 ≤ k) (hm : 2 * k < m) :
    5 ^ r ≤ (m.choose k) ^ r :=
  Nat.pow_le_pow_left (h5.trans (choose_ge_self hk hm)) r

theorem twentyfour_mul_le (n : ℕ) (hn : 2 ≤ n) : 24 * n ≤ 9 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h81 : 81 ≤ 9 ^ n := by
      calc 81 = 9 ^ 2 := by norm_num
        _ ≤ 9 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_succ]
    omega

/-- `24^r r! < 3^{r(r+1)}` for `r ≥ 3` (the remark after Theorem 2.7). -/
theorem pow_factorial_lt (r : ℕ) (hr : 3 ≤ r) : 24 ^ r * r.factorial < 3 ^ (r * (r + 1)) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ r hr ih =>
    have h9 := twentyfour_mul_le (r + 1) (by omega)
    have e : 3 ^ ((r + 1) * (r + 1 + 1)) = 9 ^ (r + 1) * 3 ^ (r * (r + 1)) := by
      rw [show (r + 1) * (r + 1 + 1) = 2 * (r + 1) + r * (r + 1) by ring, pow_add, pow_mul]
      norm_num
    rw [e, pow_succ, Nat.factorial_succ]
    calc 24 ^ r * 24 * ((r + 1) * r.factorial) = (24 * (r + 1)) * (24 ^ r * r.factorial) := by ring
      _ < (24 * (r + 1)) * 3 ^ (r * (r + 1)) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ 9 ^ (r + 1) * 3 ^ (r * (r + 1)) := Nat.mul_le_mul_right _ h9

/-- **The remark after Theorem 2.7.** For `3 ≤ m ≤ 4` and `n = m^r > 24`,
`(m!)^r r! < n^{1+⌊log₂ n⌋}`; this bounds `|S_m ≀ S_r|`, hence the order of every Cameron group with
`m ≤ 4` (then `k = 1`) and `n > 24`. -/
theorem cameron_small_m_bound {m r : ℕ} (hm3 : 3 ≤ m) (hm4 : m ≤ 4) (hn : 24 < m ^ r) :
    m.factorial ^ r * r.factorial < (m ^ r) ^ (1 + Nat.log 2 (m ^ r)) := by
  have hr : 3 ≤ r := by
    by_contra h
    have hr2 : r ≤ 2 := by omega
    have : m ^ r ≤ 4 ^ 2 :=
      (Nat.pow_le_pow_left hm4 r).trans (Nat.pow_le_pow_right (by norm_num) hr2)
    omega
  have hfac : m.factorial ≤ 24 := by
    have := Nat.factorial_le hm4
    simpa [Nat.factorial] using this
  have hlog : r ≤ Nat.log 2 (m ^ r) :=
    Nat.le_log_of_pow_le (by norm_num) (Nat.pow_le_pow_left (by omega) r)
  calc m.factorial ^ r * r.factorial ≤ 24 ^ r * r.factorial :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfac r)
    _ < 3 ^ (r * (r + 1)) := pow_factorial_lt r hr
    _ = (3 ^ r) ^ (r + 1) := by rw [pow_mul]
    _ ≤ (m ^ r) ^ (r + 1) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm3 r) _
    _ ≤ (m ^ r) ^ (1 + Nat.log 2 (m ^ r)) :=
        Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega)

end GaloisGroups