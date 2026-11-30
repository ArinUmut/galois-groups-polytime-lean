import Mathlib

/-!
# Frobenius elements acting on the roots of a polynomial (Dedekind)

Paper references: §2.1 (`p`-adic labels), Proposition 1.2 (§5, Frobenius at `𝔭₂`, `𝔭₃`),
Proposition 4.9 (§4.2, readings modulo `p`), Theorem C2 (§6.5).

Setting. `S` is a domain with an action of a group `G` by ring automorphisms that fixes the image
of `R`, `Q` is a prime of `S`, and `σ : G` is an arithmetic Frobenius at `Q` in the sense of Mathlib
(`IsArithFrobAt R σ Q`: `σ • x ≡ x ^ q (mod Q)` with `q = #(R ⧸ (Q ∩ R))`). For a monic `f : R[X]`
whose roots all lie in `S` and stay distinct modulo `Q`, reduction modulo `Q` is a bijection from
the roots of `f` in `S` to the roots of `f` in `S ⧸ Q`, and it carries the action of `σ` to the
power map `x ↦ x ^ q`. Over the finite field `R ⧸ (Q ∩ R)` the orbit of a root `β` under
`x ↦ x ^ q` has the size of the degree of the minimal polynomial of `β`, which is the irreducible
factor of `f mod Q` at `β`.

## Main results

* `pow_card_pow_eq_self_iff`, `minimalPeriod_pow_card`: the finite-field statement.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheory

section FiniteField

variable {F B : Type*} [Field F] [Finite F] [CommRing B] [IsDomain B] [Algebra F B]

/-- Iterating `x ↦ x ^ n` `d` times gives `x ↦ x ^ (n ^ d)`. -/
theorem iterate_pow_apply {M : Type*} [Monoid M] (n d : ℕ) (x : M) :
    (fun y : M => y ^ n)^[d] x = x ^ n ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]

/-- Over a finite field `F` with `q` elements, `β ^ (q ^ d) = β` exactly when the degree of the
minimal polynomial of `β` over `F` divides `d`. -/
theorem pow_card_pow_eq_self_iff {β : B} (hβ : IsIntegral F β) (d : ℕ) :
    β ^ (Nat.card F) ^ d = β ↔ (minpoly F β).natDegree ∣ d := by
  rw [(minpoly.irreducible hβ).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, minpoly.dvd_iff]
  simp [sub_eq_zero]

/-- The orbit of `β` under the `q`-power map has the size of the degree of its minimal polynomial
over the field `F` with `q` elements. -/
theorem minimalPeriod_pow_card {β : B} (hβ : IsIntegral F β) :
    Function.minimalPeriod (fun x : B => x ^ Nat.card F) β = (minpoly F β).natDegree := by
  apply Nat.dvd_antisymm
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    change (fun x : B => x ^ Nat.card F)^[_] β = β
    rw [iterate_pow_apply, pow_card_pow_eq_self_iff hβ]
  · rw [← pow_card_pow_eq_self_iff hβ, ← iterate_pow_apply]
    exact Function.iterate_minimalPeriod

end FiniteField

/-- A map that is injective and semiconjugates `f` to `g` preserves minimal periods. -/
theorem minimalPeriod_eq_of_semiconj {α β : Type*} {f : α → α} {g : β → β} {h : α → β}
    (hinj : Function.Injective h) (hs : Function.Semiconj h f g) (x : α) :
    Function.minimalPeriod f x = Function.minimalPeriod g (h x) := by
  have key : ∀ n, Function.IsPeriodicPt f n x ↔ Function.IsPeriodicPt g n (h x) := by
    intro n
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [← hs.iterate_right n x]
    exact hinj.eq_iff.symm
  apply Nat.dvd_antisymm
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, key]
    exact Function.isPeriodicPt_minimalPeriod g (h x)
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, ← key]
    exact Function.isPeriodicPt_minimalPeriod f x

section Roots

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
variable {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

omit [IsDomain S] in
theorem aeval_smul (f : R[X]) (g : G) (a : S) : aeval (g • a) f = g • aeval a f := by
  simpa using Polynomial.aeval_algHom_apply (MulSemiringAction.toAlgHom R S g) a f

theorem smul_mem_rootSet {f : R[X]} (g : G) {a : S} (ha : a ∈ f.rootSet S) :
    g • a ∈ f.rootSet S := by
  rw [mem_rootSet'] at ha ⊢
  exact ⟨ha.1, by rw [aeval_smul, ha.2, smul_zero]⟩

variable (G) in
/-- The permutation of the roots of `f` in `S` induced by the action of `G`. -/
def rootPerm (f : R[X]) : G →* Equiv.Perm (f.rootSet S) where
  toFun g :=
    { toFun := fun a => ⟨g • a.1, smul_mem_rootSet g a.2⟩
      invFun := fun a => ⟨g⁻¹ • a.1, smul_mem_rootSet g⁻¹ a.2⟩
      left_inv := fun a => Subtype.ext (inv_smul_smul g a.1)
      right_inv := fun a => Subtype.ext (smul_inv_smul g a.1) }
  map_one' := Equiv.ext fun a => Subtype.ext (one_smul G a.1)
  map_mul' g h := Equiv.ext fun a => Subtype.ext (mul_smul g h a.1)

@[simp] theorem rootPerm_apply_coe (f : R[X]) (g : G) (a : f.rootSet S) :
    ((rootPerm G f g a : f.rootSet S) : S) = g • (a : S) := rfl

variable (Q : Ideal S) [Q.IsPrime]

theorem mk_mem_rootSet {f : R[X]} (hf : f.Monic) {a : S} (ha : a ∈ f.rootSet S) :
    Ideal.Quotient.mk Q a ∈ f.rootSet (S ⧸ Q) := by
  rw [mem_rootSet'] at ha ⊢
  refine ⟨(hf.map _).ne_zero, ?_⟩
  rw [show Ideal.Quotient.mk Q a = Ideal.Quotient.mkₐ R Q a from rfl,
    Polynomial.aeval_algHom_apply, ha.2, map_zero]

/-- Reduction modulo `Q` of the roots of a monic `f`. -/
def reduceRoot {f : R[X]} (hf : f.Monic) (a : f.rootSet S) : f.rootSet (S ⧸ Q) :=
  ⟨Ideal.Quotient.mk Q a, mk_mem_rootSet Q hf a.2⟩

@[simp] theorem reduceRoot_coe {f : R[X]} (hf : f.Monic) (a : f.rootSet S) :
    (reduceRoot Q hf a : S ⧸ Q) = Ideal.Quotient.mk Q (a : S) := rfl

theorem mem_rootSet_iff_mem_aroots {T : Type*} [CommRing T] [IsDomain T] [Algebra R T] {f : R[X]}
    {a : T} : a ∈ f.rootSet T ↔ a ∈ f.aroots T := by
  classical
  rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]

/-- If the roots of `f` in `S` stay distinct modulo `Q`, reduction is injective on them. -/
theorem reduceRoot_injective {f : R[X]} (hf : f.Monic)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup) :
    Function.Injective (reduceRoot Q hf) := by
  intro a b hab
  apply Subtype.ext
  exact Multiset.inj_on_of_nodup_map hnodup _ (mem_rootSet_iff_mem_aroots.1 a.2) _
    (mem_rootSet_iff_mem_aroots.1 b.2) (congrArg Subtype.val hab)

omit [IsDomain S] [Q.IsPrime] in
theorem map_mk_eq_map_algebraMap (f : R[X]) :
    (f.map (algebraMap R S)).map (Ideal.Quotient.mk Q) = f.map (algebraMap R (S ⧸ Q)) := by
  rw [Polynomial.map_map, IsScalarTower.algebraMap_eq R S (S ⧸ Q), Ideal.Quotient.algebraMap_eq]

/-- If all roots of the monic `f` lie in `S`, every root of `f` in `S ⧸ Q` is a reduction. -/
theorem reduceRoot_surjective {f : R[X]} (hf : f.Monic)
    (hsplit : Multiset.card (f.aroots S) = f.natDegree) :
    Function.Surjective (reduceRoot Q hf) := by
  rintro ⟨γ, hγ⟩
  have hprod : f.map (algebraMap R S) = ((f.aroots S).map fun a => X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hf.map _)
      (by rw [hf.natDegree_map]; exact hsplit)).symm
  have hγ0 : aeval γ f = 0 := ((mem_rootSet'.1 hγ).2)
  have : ((f.aroots S).map fun a => γ - Ideal.Quotient.mk Q a).prod = 0 := by
    rw [← hγ0, ← aeval_map_algebraMap S, aeval_def, eval₂_eq_eval_map, hprod,
      Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp [Ideal.Quotient.algebraMap_eq]
  obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 this)
  refine ⟨⟨x, mem_rootSet_iff_mem_aroots.2 hx⟩, Subtype.ext ?_⟩
  exact (sub_eq_zero.1 hx0).symm

/-- Reduction modulo `Q` is a bijection from the roots of `f` in `S` onto its roots in `S ⧸ Q`,
when all roots of the monic `f` lie in `S` and stay distinct modulo `Q`. -/
noncomputable def reduceRootEquiv {f : R[X]} (hf : f.Monic)
    (hsplit : Multiset.card (f.aroots S) = f.natDegree)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup) :
    f.rootSet S ≃ f.rootSet (S ⧸ Q) :=
  Equiv.ofBijective (reduceRoot Q hf)
    (show Function.Bijective (reduceRoot Q hf) from
      ⟨reduceRoot_injective Q hf hnodup, reduceRoot_surjective Q hf hsplit⟩)

@[simp] theorem reduceRootEquiv_coe {f : R[X]} (hf : f.Monic)
    (hsplit : Multiset.card (f.aroots S) = f.natDegree)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup) (a : f.rootSet S) :
    (reduceRootEquiv Q hf hsplit hnodup a : S ⧸ Q) = Ideal.Quotient.mk Q (a : S) := by
  rw [reduceRootEquiv, Equiv.ofBijective_apply, reduceRoot_coe]

end Roots

section Frobenius

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
variable {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
variable (Q : Ideal S) [Q.IsPrime]

/-- Reduction modulo `Q` carries a Frobenius element at `Q` to the `q`-power map. -/
theorem reduceRoot_frob {f : R[X]} (hf : f.Monic) {σ : G} (H : IsArithFrobAt R σ Q)
    (a : f.rootSet S) :
    (reduceRoot Q hf (rootPerm G f σ a) : S ⧸ Q) =
      (reduceRoot Q hf a : S ⧸ Q) ^ Nat.card (R ⧸ Q.under R) :=
  H.mk_apply a

omit [IsDomain S] in
/-- The residue ring `R ⧸ (Q ∩ R)` at a prime with a Frobenius element is a finite field. -/
theorem under_isMaximal_of_isArithFrobAt {σ : G} (H : IsArithFrobAt R σ Q) :
    (Q.under R).IsMaximal := by
  have := H.finite_quotient
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (R ⧸ Q.under R))

theorem isIntegral_mk_root {f : R[X]} (hf : f.Monic) (a : f.rootSet S) :
    IsIntegral R (Ideal.Quotient.mk Q (a : S)) :=
  ⟨f, hf, by rw [← aeval_def]; exact (mem_rootSet'.1 (mk_mem_rootSet Q hf a.2)).2⟩

/-- **Dedekind, orbit form.** Let `σ` be a Frobenius element at `Q` and let the roots of the
monic `f` in `S` stay distinct modulo `Q`. Then the `σ`-orbit of a root `a` has the size of the
degree of the minimal polynomial of `a mod Q` over the finite field `R ⧸ (Q ∩ R)`. -/
theorem frob_minimalPeriod {f : R[X]} (hf : f.Monic)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup)
    {σ : G} (H : IsArithFrobAt R σ Q) (a : f.rootSet S) :
    Function.minimalPeriod (rootPerm G f σ) a =
      (minpoly (R ⧸ Q.under R) (Ideal.Quotient.mk Q (a : S))).natDegree := by
  have := H.finite_quotient
  have := under_isMaximal_of_isArithFrobAt Q H
  letI := Ideal.Quotient.field (Q.under R)
  rw [minimalPeriod_eq_of_semiconj (h := fun b => (reduceRoot Q hf b : S ⧸ Q))
    (g := fun x : S ⧸ Q => x ^ Nat.card (R ⧸ Q.under R))
    (Subtype.val_injective.comp (reduceRoot_injective Q hf hnodup))
    (fun b => reduceRoot_frob Q hf H b) a]
  exact minimalPeriod_pow_card ((isIntegral_mk_root Q hf a).tower_top)

/-- A root is fixed by a Frobenius element at `Q` exactly when its reduction lies in the residue
field `R ⧸ (Q ∩ R)`. -/
theorem frob_fixed_iff {f : R[X]} (hf : f.Monic)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup)
    {σ : G} (H : IsArithFrobAt R σ Q) (a : f.rootSet S) :
    rootPerm G f σ a = a ↔
      Ideal.Quotient.mk Q (a : S) ∈ (algebraMap (R ⧸ Q.under R) (S ⧸ Q)).range := by
  rw [← minpoly.natDegree_eq_one_iff, ← frob_minimalPeriod Q hf hnodup H a]
  exact Function.minimalPeriod_eq_one_iff_isFixedPt.symm

omit [IsDomain S] [Q.IsPrime] in
theorem aeval_algebraMap_residue (f : R[X]) (c : R ⧸ Q.under R) :
    aeval (algebraMap (R ⧸ Q.under R) (S ⧸ Q) c) f =
      algebraMap (R ⧸ Q.under R) (S ⧸ Q) (aeval c f) :=
  aeval_algHom_apply (IsScalarTower.toAlgHom R (R ⧸ Q.under R) (S ⧸ Q)) c f

theorem algebraMap_mem_rootSet {f : R[X]} (hf : f.Monic) {c : R ⧸ Q.under R}
    (hc : c ∈ f.rootSet (R ⧸ Q.under R)) :
    algebraMap (R ⧸ Q.under R) (S ⧸ Q) c ∈ f.rootSet (S ⧸ Q) := by
  rw [mem_rootSet'] at hc ⊢
  refine ⟨(hf.map _).ne_zero, ?_⟩
  rw [aeval_algebraMap_residue, hc.2, map_zero]

/-- **Theorem C2 (1), counting form.** The number of roots of `f` in `S` fixed by a Frobenius
element at `Q` equals the number of roots of `f` in the residue field `R ⧸ (Q ∩ R)`. -/
theorem card_frob_fixed {f : R[X]} (hf : f.Monic)
    (hsplit : Multiset.card (f.aroots S) = f.natDegree)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup)
    {σ : G} (H : IsArithFrobAt R σ Q) :
    Nat.card {a : f.rootSet S // rootPerm G f σ a = a} =
      Nat.card (f.rootSet (R ⧸ Q.under R)) := by
  set e := reduceRootEquiv Q hf hsplit hnodup
  have hinj : Function.Injective (algebraMap (R ⧸ Q.under R) (S ⧸ Q)) :=
    Ideal.algebraMap_quotient_injective
  let φ : f.rootSet (R ⧸ Q.under R) → {a : f.rootSet S // rootPerm G f σ a = a} := fun c =>
    ⟨e.symm ⟨_, algebraMap_mem_rootSet Q hf c.2⟩, by
      rw [frob_fixed_iff Q hf hnodup H]
      refine ⟨c, ?_⟩
      have := congrArg Subtype.val (e.apply_symm_apply ⟨_, algebraMap_mem_rootSet Q hf c.2⟩)
      rw [reduceRootEquiv_coe] at this
      exact this.symm⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro c d hcd
      have h1 := congrArg (fun x => (e x : S ⧸ Q)) (congrArg Subtype.val hcd)
      simp only [φ, Equiv.apply_symm_apply] at h1
      exact Subtype.ext (hinj h1)
    · rintro ⟨a, ha⟩
      obtain ⟨c, hc⟩ := (frob_fixed_iff Q hf hnodup H a).1 ha
      have hroot : c ∈ f.rootSet (R ⧸ Q.under R) := by
        have h2 := (mem_rootSet'.1 (mk_mem_rootSet Q hf a.2)).2
        rw [← hc, aeval_algebraMap_residue] at h2
        rw [mem_rootSet']
        exact ⟨(hf.map _).ne_zero, hinj (by rw [h2, map_zero])⟩
      refine ⟨⟨c, hroot⟩, Subtype.ext ?_⟩
      simp only [φ]
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext (by rw [reduceRootEquiv_coe]; exact hc)
  exact (Nat.card_congr (Equiv.ofBijective φ hφ)).symm

/-- Under the splitting and distinctness hypotheses, `f` has `deg f` roots in `S`. -/
theorem natCard_rootSet {f : R[X]} (hsplit : Multiset.card (f.aroots S) = f.natDegree)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup) :
    Nat.card (f.rootSet S) = f.natDegree := by
  classical
  have hnd : (f.aroots S).Nodup := Multiset.Nodup.of_map _ hnodup
  rw [rootSet_def, Nat.card_coe_set_eq, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnd,
    hsplit]

/-- **Dedekind, irreducible case.** If `f mod (Q ∩ R)` is irreducible, every root has a
`σ`-orbit of size `deg f`. -/
theorem frob_minimalPeriod_of_irreducible {f : R[X]} (hf : f.Monic)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup)
    {σ : G} (H : IsArithFrobAt R σ Q)
    (hirr : Irreducible (f.map (algebraMap R (R ⧸ Q.under R)))) (a : f.rootSet S) :
    Function.minimalPeriod (rootPerm G f σ) a = f.natDegree := by
  have := H.finite_quotient
  have := under_isMaximal_of_isArithFrobAt Q H
  letI := Ideal.Quotient.field (Q.under R)
  rw [frob_minimalPeriod Q hf hnodup H a]
  have hroot : aeval (Ideal.Quotient.mk Q (a : S)) (f.map (algebraMap R (R ⧸ Q.under R))) = 0 := by
    rw [aeval_map_algebraMap]
    exact (mem_rootSet'.1 (mk_mem_rootSet Q hf a.2)).2
  rw [← minpoly.eq_of_irreducible_of_monic hirr hroot (hf.map _), hf.natDegree_map]

end Frobenius

section Perm

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A permutation with an orbit of full size is a cycle whose support is everything. -/
theorem isCycle_of_minimalPeriod_eq_card (π : Equiv.Perm X) {x : X}
    (hx : Function.minimalPeriod π x = Fintype.card X) (h2 : 2 ≤ Fintype.card X) :
    π.IsCycle ∧ π.support = Finset.univ := by
  have himage : (Finset.range (Fintype.card X)).image (fun i => (π ^ i) x) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := π) (x := x)
    rw [hx] at hinj
    refine hinj (by simpa using hi) (by simpa using hj) ?_
    simpa [Equiv.Perm.iterate_eq_pow] using hij
  have hsame : ∀ y, π.SameCycle x y := by
    intro y
    have hy : y ∈ (Finset.range (Fintype.card X)).image (fun i => (π ^ i) x) := by
      rw [himage]; exact Finset.mem_univ y
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨(i : ℤ), by simp [zpow_natCast]⟩
  have hx1 : π x ≠ x := by
    intro h
    have : Function.minimalPeriod π x = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 h
    omega
  refine ⟨⟨x, hx1, fun y _ => hsame y⟩, ?_⟩
  ext y
  simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
  exact fun h => hx1 (((hsame y).apply_eq_self_iff).2 h)

/-- The support and the fixed points of a permutation partition the set. -/
theorem card_support_add_natCard_fixed (π : Equiv.Perm X) :
    π.support.card + Nat.card {a // π a = a} = Fintype.card X := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, add_comm]
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun a : X => π a = a)
  convert this using 2
  · simp only [Equiv.Perm.support, ne_eq]
  · exact Finset.card_univ.symm

/-- Two permutations intertwined by a bijection have the same number of fixed points. -/
theorem natCard_fixed_congr {X Y : Type*} (E : X ≃ Y) (ρ : Equiv.Perm X) (π : Equiv.Perm Y)
    (h : ∀ a, E (ρ a) = π (E a)) : Nat.card {a // ρ a = a} = Nat.card {y // π y = y} :=
  Nat.card_congr (E.subtypeEquiv fun a => by rw [← h, E.apply_eq_iff_eq])

/-- A permutation fixing all but two points is a transposition. -/
theorem isSwap_of_natCard_fixed (π : Equiv.Perm X)
    (h : Nat.card {a // π a = a} + 2 = Fintype.card X) : π.IsSwap := by
  rw [← Equiv.Perm.card_support_eq_two]
  have := card_support_add_natCard_fixed π
  omega

end Perm

end GaloisGroups.E2E.NumberTheory
