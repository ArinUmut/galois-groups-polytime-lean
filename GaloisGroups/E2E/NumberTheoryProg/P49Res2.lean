import GaloisGroups.E2E.NumberTheoryProg.P49Res

/-!
# Proposition 4.9: residue labels and the degree of the residue field

`f` monic, `p ∤ disc f` prime, `𝔓 ∋ p` a prime of `rootRing f`, `E = rootRing f ⧸ 𝔓`.

* `isMaximal_quot`: `E` is a finite field;
* `splits_E`, `isSplittingField_E`: `E` is a splitting field of `f mod p`;
* `ResRootsOK`: `R` lists the `n` roots of `f mod p` in `𝔽_p[x]/(m)`, each once;
* **`exists_compat`**: for such `R`, some reduction `φ : rootRing f → 𝔽_p[x]/(m)` killing `𝔓` and
  some labelling `ℓ'` make `R` residue labels of `ℓ'` along `φ`;
* **`exists_split`**: for a Frobenius permutation `π` at `𝔓`, `f mod p` splits in `𝔽_p[x]/(m)` for
  every monic irreducible `m mod p` of degree `κ = [E : 𝔽_p] ≤ ord π`.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

variable {f : ℤ[X]}

theorem isMaximal_quot (hf : f.Monic) {p : ℕ} [Fact p.Prime] (𝔓 : Ideal (rootRing f)) [𝔓.IsPrime]
    (hp𝔓 : (p : rootRing f) ∈ 𝔓) : 𝔓.IsMaximal := by
  haveI := finite_quot hf 𝔓 hp𝔓
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isDomain_to_isField _)

/-- `f mod p`. -/
noncomputable abbrev fP (f : ℤ[X]) (p : ℕ) : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))

/-- `R` lists the `n` roots of `f mod p` in `𝔽_p[x]/(m)`, each once. -/
def ResRootsOK (f : ℤ[X]) (p : ℕ) (m : ℤ[X]) (R : List ℤ[X]) : Prop :=
  (mP p m).Monic ∧ Irreducible (mP p m) ∧ R.length = f.natDegree ∧
    (R.map fun r => AdjoinRoot.mk (mP p m) (r.map (Int.castRingHom (ZMod p)))).Nodup ∧
    ∀ r ∈ R, ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m)))).IsRoot
      (AdjoinRoot.mk (mP p m) (r.map (Int.castRingHom (ZMod p))))

section Quot

variable (hf : f.Monic) (ℓ : Labelling f) {p : ℕ} [hp : Fact p.Prime] (hd : ¬ (p : ℤ) ∣ f.discr)
  (𝔓 : Ideal (rootRing f)) [h𝔓 : 𝔓.IsMaximal] [CharP (rootRing f ⧸ 𝔓) p]
  [Algebra (ZMod p) (rootRing f ⧸ 𝔓)]

attribute [local instance] Ideal.Quotient.field

include hf in
theorem aeval_mk_rootElt (α : (fQ f).rootSet ℂ) :
    aeval (Ideal.Quotient.mk 𝔓 (rootElt α)) (fP f p) = 0 := by
  rw [aeval_def, eval₂_map, show (algebraMap (ZMod p) (rootRing f ⧸ 𝔓)).comp
      (Int.castRingHom (ZMod p)) = (Ideal.Quotient.mk 𝔓).comp (Int.castRingHom (rootRing f)) from
    RingHom.ext_int _ _, ← hom_eval₂, ← algebraMap_int_eq, ← aeval_def, aeval_rootElt, map_zero]
include hf hd in
theorem mk_rootElt_injective (hp𝔓 : (p : rootRing f) ∈ 𝔓) :
    Function.Injective fun i => Ideal.Quotient.mk 𝔓 (rootElt (ℓ i)) := by
  have hsplitS := card_aroots_rootRing hf ℓ
  have hnodup := nodup_map_mk_of_discr 𝔓 hf hsplitS (discr_not_mem_under hp.out hd 𝔓 hp𝔓)
  intro i j hij
  exact ℓ.injective (rootElt_injective (Multiset.inj_on_of_nodup_map hnodup _
    (rootElt_mem_aroots hf _) _ (rootElt_mem_aroots hf _) hij))

include hf ℓ hd in
theorem roots_E_card (hp𝔓 : (p : rootRing f) ∈ 𝔓) :
    ((fP f p).map (algebraMap (ZMod p) (rootRing f ⧸ 𝔓))).roots.card = f.natDegree := by
  classical
  have hm : ((fP f p).map (algebraMap (ZMod p) (rootRing f ⧸ 𝔓))).Monic := (hf.map _).map _
  have hdeg : ((fP f p).map (algebraMap (ZMod p) (rootRing f ⧸ 𝔓))).natDegree = f.natDegree := by
    rw [(hf.map (Int.castRingHom (ZMod p))).natDegree_map, hf.natDegree_map]
  refine le_antisymm (hdeg ▸ card_roots' _) ?_
  have hsub : (Finset.univ.image fun i => Ideal.Quotient.mk 𝔓 (rootElt (ℓ i))) ⊆
      ((fP f p).map (algebraMap (ZMod p) (rootRing f ⧸ 𝔓))).roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hm.ne_zero, IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def]
    exact aeval_mk_rootElt hf 𝔓 (ℓ i)
  calc f.natDegree = (Finset.univ.image fun i => Ideal.Quotient.mk 𝔓 (rootElt (ℓ i))).card := by
        rw [Finset.card_image_of_injective _ (mk_rootElt_injective hf ℓ hd 𝔓 hp𝔓),
          Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Multiset.toFinset_card_le _

include hf ℓ hd in
theorem isSplittingField_E (hp𝔓 : (p : rootRing f) ∈ 𝔓) :
    IsSplittingField (ZMod p) (rootRing f ⧸ 𝔓) (fP f p) := by
  constructor
  · rw [splits_iff_card_roots, roots_E_card hf ℓ hd 𝔓 hp𝔓, Polynomial.natDegree_map,
      hf.natDegree_map]
  · rw [eq_top_iff]
    intro x _
    refine quot_induction 𝔓 (· ∈ Algebra.adjoin (ZMod p) ((fP f p).rootSet (rootRing f ⧸ 𝔓)))
      (fun α => ?_) (fun z => ?_) (fun x y hx hy => Subalgebra.add_mem _ hx hy)
      (fun x y hx hy => Subalgebra.mul_mem _ hx hy) x
    · apply Algebra.subset_adjoin
      rw [mem_rootSet']
      exact ⟨((hf.map _).map _).ne_zero, aeval_mk_rootElt hf 𝔓 α⟩
    · rw [show (z : rootRing f ⧸ 𝔓) = algebraMap (ZMod p) _ (z : ZMod p) by simp]
      exact Subalgebra.algebraMap_mem _ _

include hf ℓ hd in
/-- **Residue labels through a given prime.** -/
theorem exists_compat (hp𝔓 : (p : rootRing f) ∈ 𝔓) {m : ℤ[X]} {R : List ℤ[X]}
    (hR : ResRootsOK f p m R) :
    ∃ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f), (∀ x ∈ 𝔓, φ x = 0) ∧
      ResidueCompatible ℓ' φ fun i =>
        AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p))) := by
  classical
  obtain ⟨hm, hirr, hlen, hnd, hroot⟩ := hR
  haveI : Fact (Irreducible (mP p m)) := ⟨hirr⟩
  haveI := isSplittingField_E hf ℓ hd 𝔓 hp𝔓
  set ρ : Fin f.natDegree → AdjoinRoot (mP p m) := fun i =>
    AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p))) with hρ
  have hgetD : ∀ i : Fin f.natDegree, ρ i = (R.map fun r => AdjoinRoot.mk (mP p m)
      (r.map (Int.castRingHom (ZMod p))))[i.1]'(by rw [List.length_map, hlen]; exact i.2) := by
    intro i
    simp only [hρ, List.getElem_map, List.getD_eq_getElem _ _ (show i.1 < R.length by
      rw [hlen]; exact i.2)]
  have hρinj : Function.Injective ρ := by
    intro i j hij
    rw [hgetD, hgetD] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  have hmem : ∀ i : Fin f.natDegree, R.getD i 0 ∈ R := fun i => by
    rw [List.getD_eq_getElem _ _ (show i.1 < R.length by rw [hlen]; exact i.2)]
    exact List.getElem_mem _
  have hρroot : ∀ i, ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m)))).IsRoot (ρ i) :=
    fun i => hroot _ (hmem i)
  set g := (fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m))) with hgdef
  have hg0 : g ≠ 0 := ((hf.map _).map _).ne_zero
  have hgdeg : g.natDegree = f.natDegree := by
    rw [hgdef, Polynomial.natDegree_map, hf.natDegree_map]
  have himg : (Finset.univ.image ρ) ⊆ g.roots.toFinset := fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    rw [Multiset.mem_toFinset, mem_roots hg0]; exact hρroot i
  have hcard_img : (Finset.univ.image ρ).card = f.natDegree := by
    rw [Finset.card_image_of_injective _ hρinj, Finset.card_univ, Fintype.card_fin]
  have hcardR : g.roots.card = f.natDegree := le_antisymm (hgdeg ▸ card_roots' g)
    (hcard_img ▸ (Finset.card_le_card himg).trans (Multiset.toFinset_card_le _))
  have hsplit : Splits g := splits_iff_card_roots.2 (by rw [hcardR, hgdeg])
  have hall : ∀ z, g.IsRoot z → ∃ j, ρ j = z := by
    intro z hz
    by_contra hne
    push_neg at hne
    have hnot : z ∉ Finset.univ.image ρ := by
      intro h; obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h; exact hne j hj
    have hsub : insert z (Finset.univ.image ρ) ⊆ g.roots.toFinset := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [Multiset.mem_toFinset, mem_roots hg0]; exact hz
      · exact himg hw
    have := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    rw [Finset.card_insert_of_notMem hnot, hcard_img, hcardR] at this
    omega
  let lift := IsSplittingField.lift (rootRing f ⧸ 𝔓) (fP f p) hsplit
  let φ : rootRing f →+* AdjoinRoot (mP p m) := lift.toRingHom.comp (Ideal.Quotient.mk 𝔓)
  have hφroot : ∀ i, g.IsRoot (φ (rootElt (ℓ i))) := by
    intro i
    have h2 := congrArg lift (aeval_mk_rootElt hf 𝔓 (ℓ i))
    rw [map_zero, ← aeval_algHom_apply] at h2
    rw [hgdef, IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def]
    exact h2
  choose gi hgi using fun i => hall _ (hφroot i)
  have hginj : Function.Injective gi := by
    intro i j hij
    have h := (hgi i).symm.trans ((congrArg ρ hij).trans (hgi j))
    exact mk_rootElt_injective hf ℓ hd 𝔓 hp𝔓 (lift.toRingHom.injective h)
  let eg := Equiv.ofBijective gi (Finite.injective_iff_bijective.1 hginj)
  refine ⟨φ, eg.symm.trans ℓ, fun x hx => ?_, fun j => ?_⟩
  · change lift (Ideal.Quotient.mk 𝔓 x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  · change φ (rootElt (ℓ (eg.symm j))) = ρ j
    rw [← hgi (eg.symm j)]
    exact congrArg ρ (eg.apply_symm_apply j)

include hf hd in
/-- **Splitting at the degree of the residue field.** -/
theorem exists_split (hp𝔓 : (p : rootRing f) ∈ 𝔓) {π : Equiv.Perm (Fin f.natDegree)}
    (hπ : ∀ i, rootElt (ℓ (π i)) - rootElt (ℓ i) ^ p ∈ 𝔓) :
    ∃ κ, 1 ≤ κ ∧ κ ≤ orderOf π ∧ ∀ m : ℤ[X], (mP p m).Monic → Irreducible (mP p m) →
      (mP p m).natDegree = κ → Splits ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m)))) := by
  classical
  haveI := finite_quot hf 𝔓 hp𝔓
  letI : Fintype (rootRing f ⧸ 𝔓) := Fintype.ofFinite _
  set κ := Module.finrank (ZMod p) (rootRing f ⧸ 𝔓)
  have hcardE : Fintype.card (rootRing f ⧸ 𝔓) = p ^ κ := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hκ1 : 1 ≤ κ := Module.finrank_pos
  have hstep : ∀ i, Ideal.Quotient.mk 𝔓 (rootElt (ℓ (π i))) =
      (Ideal.Quotient.mk 𝔓 (rootElt (ℓ i))) ^ p := fun i => by
    rw [← map_pow]; exact Ideal.Quotient.eq.2 (hπ i)
  have hiter : ∀ j i, Ideal.Quotient.mk 𝔓 (rootElt (ℓ ((π ^ j) i))) =
      (Ideal.Quotient.mk 𝔓 (rootElt (ℓ i))) ^ (p ^ j) := by
    intro j
    induction j with
    | zero => intro i; simp
    | succ j ih => intro i; rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, ← pow_mul, pow_succ]
  have hk : π ^ orderOf π = 1 := pow_orderOf_eq_one π
  have hkpos : 0 < orderOf π := orderOf_pos π
  have hfix : ∀ x : rootRing f ⧸ 𝔓, x ^ (p ^ orderOf π) = x := by
    intro x
    refine quot_induction 𝔓 (fun x => x ^ (p ^ orderOf π) = x) (fun α => ?_) (fun z => ?_)
      (fun x y hx hy => ?_) (fun x y hx hy => ?_) x
    · obtain ⟨i, rfl⟩ := ℓ.surjective α
      rw [← hiter (orderOf π) i, hk, Equiv.Perm.one_apply]
    · have : (z : rootRing f ⧸ 𝔓) = algebraMap (ZMod p) _ (z : ZMod p) := by simp
      rw [this, ← map_pow, ZMod.pow_card_pow]
    · rw [add_pow_char_pow, hx, hy]
    · rw [mul_pow, hx, hy]
  have hp2 : 2 ≤ p ^ orderOf π := by
    have := Nat.pow_le_pow_right hp.out.pos hkpos
    have := hp.out.two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ orderOf π := Nat.pow_le_pow_right hp.out.pos hkpos
  have hdegX : (X ^ p ^ orderOf π - X : (rootRing f ⧸ 𝔓)[X]).natDegree = p ^ orderOf π := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; omega),
      natDegree_X_pow]
  have hne : (X ^ p ^ orderOf π - X : (rootRing f ⧸ 𝔓)[X]) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdegX; omega
  have hcard_le : Fintype.card (rootRing f ⧸ 𝔓) ≤ p ^ orderOf π := by
    have := card_le_degree_of_subset_roots (p := (X ^ p ^ orderOf π - X : (rootRing f ⧸ 𝔓)[X]))
      (Z := Finset.univ) (by
        intro x _
        rw [mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X, hfix x, sub_self])
    rwa [Finset.card_univ, hdegX] at this
  have hκk : κ ≤ orderOf π := by
    rw [hcardE] at hcard_le
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hcard_le
  refine ⟨κ, hκ1, hκk, fun m hm hirr hdeg => ?_⟩
  haveI : Fact (Irreducible (mP p m)) := ⟨hirr⟩
  haveI : Module.Finite (ZMod p) (AdjoinRoot (mP p m)) := (AdjoinRoot.powerBasis hm.ne_zero).finite
  haveI : Finite (AdjoinRoot (mP p m)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (AdjoinRoot (mP p m)) := Fintype.ofFinite _
  have hcardK : Fintype.card (AdjoinRoot (mP p m)) = p ^ κ := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
      (AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  let e := FiniteField.ringEquivOfCardEq (hcardE.trans hcardK.symm)
  have hsE : Splits ((fP f p).map (algebraMap (ZMod p) (rootRing f ⧸ 𝔓))) := by
    rw [splits_iff_card_roots, roots_E_card hf ℓ hd 𝔓 hp𝔓, Polynomial.natDegree_map,
      hf.natDegree_map]
  have := hsE.map e.toRingHom
  rwa [Polynomial.map_map, show e.toRingHom.comp
    (algebraMap (ZMod p) _) = algebraMap (ZMod p) (AdjoinRoot (mP p m)) from
      RingHom.ext_zmod _ _] at this
end Quot

end GaloisGroups.E2E.NumberTheoryProg
