import GaloisGroups.E2E.OuterSubs.ResidueOrbit
import GaloisGroups.E2E.OuterSubs.OrbitSets

/-!
# The coordinatization bridge

Two permutations `ρ`, `ι` that both carry the residue blocks of a tuple resolvent to the complex orbit
blocks differ by a permutation preserving the `G`-orbit partition of injective `t`-tuples.

The abstract statement is `preservesTupleOrbits_of_structureOK`: if `out` is the `G`-orbit partition of
the injective `t`-tuples (`TupOK`), `res` is a partition with as many blocks as `out`, and both `ρ`
and `ι` satisfy `structureOKT`, then `ι * ρ⁻¹` preserves the orbit partition. The hypotheses needed
beyond the block inclusions are:

* `hout_ne`: the blocks of `out` are nonempty (the induced map on blocks is surjective);
* `hout_nodup`: the list `out` has no repeated block (equal blocks must have equal indices; a
  duplicated block in `out` admits an arbitrary permutation of the pieces of the duplicate);
* `BlocksDisjoint out`: distinct blocks are disjoint;
* `hlen : res.length = out.length`: the two partitions have the same number of blocks, so the induced
  surjection on blocks is a bijection.

The concrete instantiation is `preservesTupleOrbits_residue`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory GaloisGroups.E2E.NumberTheoryProg

/-! ### Partitions of injective tuples -/

/-- The blocks of `out` are pairwise disjoint. -/
def BlocksDisjoint {t n : ℕ} (out : List (List (Fin t ↪ Fin n))) : Prop :=
  ∀ B₁ ∈ out, ∀ B₂ ∈ out, ∀ x, x ∈ B₁ → x ∈ B₂ → B₁ = B₂

/-- `out` is the `G`-orbit partition of the injective `t`-tuples: it covers every tuple, and two
tuples lie in a common block iff they are in the same `G`-orbit. -/
def TupOK {n : ℕ} (t : ℕ) (G : Subgroup (Perm (Fin n)))
    (out : List (List (Fin t ↪ Fin n))) : Prop :=
  (∀ x : Fin t ↪ Fin n, ∃ B ∈ out, x ∈ B) ∧
    ∀ x y : Fin t ↪ Fin n,
      ((∃ B ∈ out, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ G, x.trans π.toEmbedding = y)

/-- The permutation `σ` carries the residue block `res[i]` into the complex block `out[k i]`. -/
def BlkMap {t n : ℕ} (out res : List (List (Fin t ↪ Fin n))) (σ : Perm (Fin n))
    (k : Fin res.length → Fin out.length) : Prop :=
  ∀ i, ∀ x ∈ res.get i, x.trans σ.toEmbedding ∈ out.get (k i)

/-! ### The induced map on blocks -/

variable {t n : ℕ} {out res : List (List (Fin t ↪ Fin n))}

/-- From `structureOKT`, a choice of target block for each residue block. -/
theorem exists_blkMap {σ : Perm (Fin n)} (h : structureOKT t n out res σ = true) :
    ∃ k : Fin res.length → Fin out.length, BlkMap out res σ k := by
  classical
  have h' := (structureOKT_eq_true_iff (t := t) (n := n) (out := out) (res := res)
    (ι := σ)).1 h
  choose k hkmem hk using fun i : Fin res.length => h' (res.get i) (List.getElem_mem i.2)
  choose j hj hje using fun i : Fin res.length => List.mem_iff_getElem.1 (hkmem i)
  refine ⟨fun i => ⟨j i, hj i⟩, fun i x hx => ?_⟩
  have h1 : out.get ⟨j i, hj i⟩ = k i := by
    rw [List.get_eq_getElem]
    exact hje i
  rw [h1]
  exact hk i x hx

/-- The induced map on blocks is surjective: every complex block is the target of some residue
block. -/
theorem blkMap_surjective {σ : Perm (Fin n)} {k : Fin res.length → Fin out.length}
    (hk : BlkMap out res σ k) (hcover : ∀ x : Fin t ↪ Fin n, ∃ B ∈ res, x ∈ B)
    (hne : ∀ B ∈ out, B ≠ []) (hdisj : BlocksDisjoint out) (hnodup : out.Nodup) :
    Function.Surjective k := by
  classical
  intro i
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hne _ (List.getElem_mem i.2))
  have hyget : y ∈ out[i] := hy
  obtain ⟨B, hB, hxB⟩ := hcover (y.trans σ.symm)
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hB
  have hx' : y.trans σ.symm ∈ res.get ⟨j, hj⟩ := by
    rw [List.get_eq_getElem]
    rw [hje]
    exact hxB
  have h1 := hk ⟨j, hj⟩ _ hx'
  have h2 : (y.trans σ.symm.toEmbedding).trans σ.toEmbedding = y := by
    ext i
    simp
  rw [h2] at h1
  have hEq : out[k ⟨j, hj⟩] = out[i] := hdisj _ (List.getElem_mem (k ⟨j, hj⟩).2) _ (List.getElem_mem i.2)
    y h1 hyget
  refine ⟨⟨j, hj⟩, Fin.ext ?_⟩
  exact (hnodup.getElem_inj_iff (i := (k ⟨j, hj⟩).1) (hi := (k ⟨j, hj⟩).2)
    (j := i.1) (hj := i.2)).1 hEq

/-- With as many residue blocks as complex blocks, the induced map on blocks is a bijection. -/
theorem blkMap_bijective {σ : Perm (Fin n)} {k : Fin res.length → Fin out.length}
    (hk : BlkMap out res σ k) (hcover : ∀ x : Fin t ↪ Fin n, ∃ B ∈ res, x ∈ B)
    (hne : ∀ B ∈ out, B ≠ []) (hdisj : BlocksDisjoint out) (hnodup : out.Nodup)
    (hlen : res.length = out.length) : Function.Bijective k := by
  have hsurj := blkMap_surjective hk hcover hne hdisj hnodup
  have hcard : Fintype.card (Fin res.length) = Fintype.card (Fin out.length) := by
    simp [hlen]
  exact (Fintype.bijective_iff_surjective_and_card k).2 ⟨hsurj, hcard⟩

/-- **The bridge theorem.** If `out` is the `G`-orbit partition of the injective `t`-tuples with
nonempty, pairwise disjoint and pairwise distinct blocks, `res` is a partition with as many blocks,
and both `ρ` and `ι` carry every residue block into a complex block (`structureOKT`), then
`ι * ρ⁻¹` preserves the orbit partition. -/
theorem preservesTupleOrbits_of_structureOK
    {G : Subgroup (Perm (Fin n))}
    (hout : TupOK t G out) (hout_ne : ∀ B ∈ out, B ≠ [])
    (hout_disj : BlocksDisjoint out) (hout_nodup : out.Nodup)
    (hres_cover : ∀ x : Fin t ↪ Fin n, ∃ B ∈ res, x ∈ B)
    (hlen : res.length = out.length)
    {ρ ι : Perm (Fin n)}
    (hρ : structureOKT t n out res ρ = true) (hι : structureOKT t n out res ι = true) :
    PreservesTupleOrbits t G (ι * ρ⁻¹) := by
  classical
  obtain ⟨kρ, hkρ⟩ := exists_blkMap hρ
  obtain ⟨kι, hkι⟩ := exists_blkMap hι
  have hkρ_bij := blkMap_bijective hkρ hres_cover hout_ne hout_disj hout_nodup hlen
  have hkι_bij := blkMap_bijective hkι hres_cover hout_ne hout_disj hout_nodup hlen
  have hkρ_inj : Function.Injective kρ := hkρ_bij.1
  have hkι_inj : Function.Injective kι := hkι_bij.1
  have htrans : ∀ u : Fin t ↪ Fin n,
      (u.trans ρ.symm.toEmbedding).trans ι.toEmbedding = u.trans (ι * ρ⁻¹).toEmbedding := by
    intro u
    ext i
    simp [Equiv.Perm.mul_apply]
  -- lying in a common complex block is preserved
  have key : ∀ u v : Fin t ↪ Fin n,
      ((∃ B ∈ out, u ∈ B ∧ v ∈ B) ↔
        (∃ B ∈ out, u.trans (ι * ρ⁻¹).toEmbedding ∈ B ∧
          v.trans (ι * ρ⁻¹).toEmbedding ∈ B)) := by
    intro u v
    constructor
    · rintro ⟨B, hB, hu, hv⟩
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hB
      have huC : u ∈ out[i] := hie ▸ hu
      have hvC : v ∈ out[i] := hie ▸ hv
      obtain ⟨B₁, hB₁, hu'⟩ := hres_cover (u.trans ρ.symm)
      obtain ⟨B₂, hB₂, hv'⟩ := hres_cover (v.trans ρ.symm)
      obtain ⟨j₁, hj₁, hj₁e⟩ := List.mem_iff_getElem.1 hB₁
      obtain ⟨j₂, hj₂, hj₂e⟩ := List.mem_iff_getElem.1 hB₂
      have hu₁ : u.trans ρ.symm ∈ res.get ⟨j₁, hj₁⟩ := by
        rw [List.get_eq_getElem, hj₁e]; exact hu'
      have hv₂ : v.trans ρ.symm ∈ res.get ⟨j₂, hj₂⟩ := by
        rw [List.get_eq_getElem, hj₂e]; exact hv'
      have h1 := hkρ ⟨j₁, hj₁⟩ _ hu₁
      have h2 := hkρ ⟨j₂, hj₂⟩ _ hv₂
      have h1' : (u.trans ρ.symm.toEmbedding).trans ρ.toEmbedding = u := by ext i; simp
      have h2' : (v.trans ρ.symm.toEmbedding).trans ρ.toEmbedding = v := by ext i; simp
      rw [h1'] at h1
      rw [h2'] at h2
      have hEq1 : out[kρ ⟨j₁, hj₁⟩] = out[i] :=
        hout_disj _ (List.getElem_mem (kρ ⟨j₁, hj₁⟩).2) _ (List.getElem_mem hi) u h1 huC
      have hEq2 : out[kρ ⟨j₂, hj₂⟩] = out[i] :=
        hout_disj _ (List.getElem_mem (kρ ⟨j₂, hj₂⟩).2) _ (List.getElem_mem hi) v h2 hvC
      have hk1 : kρ ⟨j₁, hj₁⟩ = ⟨i, hi⟩ :=
        Fin.ext ((hout_nodup.getElem_inj_iff (i := (kρ ⟨j₁, hj₁⟩).1)
          (hi := (kρ ⟨j₁, hj₁⟩).2) (j := i) (hj := hi)).1 hEq1)
      have hk2 : kρ ⟨j₂, hj₂⟩ = ⟨i, hi⟩ :=
        Fin.ext ((hout_nodup.getElem_inj_iff (i := (kρ ⟨j₂, hj₂⟩).1)
          (hi := (kρ ⟨j₂, hj₂⟩).2) (j := i) (hj := hi)).1 hEq2)
      have hjj : (⟨j₁, hj₁⟩ : Fin res.length) = ⟨j₂, hj₂⟩ := hkρ_inj (hk1.trans hk2.symm)
      have hsub : res.get ⟨j₁, hj₁⟩ = res.get ⟨j₂, hj₂⟩ := congrArg res.get hjj
      have h3 := hkι ⟨j₁, hj₁⟩ _ hu₁
      have h4 := hkι ⟨j₂, hj₂⟩ _ hv₂
      rw [← hjj] at h4
      rw [htrans] at h3 h4
      exact ⟨out.get (kι ⟨j₁, hj₁⟩), List.getElem_mem _, h3, h4⟩
    · rintro ⟨B, hB, hu, hv⟩
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hB
      have huC : u.trans (ι * ρ⁻¹) ∈ out[i] := hie ▸ hu
      have hvC : v.trans (ι * ρ⁻¹) ∈ out[i] := hie ▸ hv
      obtain ⟨B₁, hB₁, hu'⟩ := hres_cover (u.trans ρ.symm)
      obtain ⟨B₂, hB₂, hv'⟩ := hres_cover (v.trans ρ.symm)
      obtain ⟨j₁, hj₁, hj₁e⟩ := List.mem_iff_getElem.1 hB₁
      obtain ⟨j₂, hj₂, hj₂e⟩ := List.mem_iff_getElem.1 hB₂
      have hu₁ : u.trans ρ.symm ∈ res.get ⟨j₁, hj₁⟩ := by
        rw [List.get_eq_getElem, hj₁e]; exact hu'
      have hv₂ : v.trans ρ.symm ∈ res.get ⟨j₂, hj₂⟩ := by
        rw [List.get_eq_getElem, hj₂e]; exact hv'
      have h3 := hkι ⟨j₁, hj₁⟩ _ hu₁
      have h4 := hkι ⟨j₂, hj₂⟩ _ hv₂
      rw [htrans] at h3 h4
      have hEq1 : out[kι ⟨j₁, hj₁⟩] = out[i] :=
        hout_disj _ (List.getElem_mem (kι ⟨j₁, hj₁⟩).2) _ (List.getElem_mem hi) _ h3 huC
      have hEq2 : out[kι ⟨j₂, hj₂⟩] = out[i] :=
        hout_disj _ (List.getElem_mem (kι ⟨j₂, hj₂⟩).2) _ (List.getElem_mem hi) _ h4 hvC
      have hk1 : kι ⟨j₁, hj₁⟩ = ⟨i, hi⟩ :=
        Fin.ext ((hout_nodup.getElem_inj_iff (i := (kι ⟨j₁, hj₁⟩).1)
          (hi := (kι ⟨j₁, hj₁⟩).2) (j := i) (hj := hi)).1 hEq1)
      have hk2 : kι ⟨j₂, hj₂⟩ = ⟨i, hi⟩ :=
        Fin.ext ((hout_nodup.getElem_inj_iff (i := (kι ⟨j₂, hj₂⟩).1)
          (hi := (kι ⟨j₂, hj₂⟩).2) (j := i) (hj := hi)).1 hEq2)
      have hjj : (⟨j₁, hj₁⟩ : Fin res.length) = ⟨j₂, hj₂⟩ := hkι_inj (hk1.trans hk2.symm)
      have hsub : res.get ⟨j₁, hj₁⟩ = res.get ⟨j₂, hj₂⟩ := congrArg res.get hjj
      have h1 := hkρ ⟨j₁, hj₁⟩ _ hu₁
      have h2 := hkρ ⟨j₁, hj₁⟩ _ (hsub ▸ hv₂)
      have h1' : (u.trans ρ.symm.toEmbedding).trans ρ.toEmbedding = u := by ext i; simp
      have h2' : (v.trans ρ.symm.toEmbedding).trans ρ.toEmbedding = v := by ext i; simp
      rw [h1'] at h1
      rw [h2'] at h2
      exact ⟨out.get (kρ ⟨j₁, hj₁⟩), List.getElem_mem _, h1, h2⟩
  intro x y
  rw [← hout.2 x y, ← hout.2 (x.trans (ι * ρ⁻¹).toEmbedding) (y.trans (ι * ρ⁻¹).toEmbedding)]
  exact key x y

/-! ### Equalities of monic irreducible factors with a common root -/

/-- Two monic irreducible integer polynomials with a common complex root are equal. -/
theorem eq_of_monic_irreducible_common_root {a b : ℤ[X]} (ha : a.Monic) (hb : b.Monic)
    (hia : Irreducible a) (hib : Irreducible b) {z : ℂ} (hza : aeval z a = 0)
    (hzb : aeval z b = 0) : a = b := by
  have hQa : Irreducible (a.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast ha.isPrimitive).1 hia
  have hQb : Irreducible (b.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hb.isPrimitive).1 hib
  have hza' : aeval z (a.map (Int.castRingHom ℚ)) = 0 := by rw [aeval_fQ]; exact hza
  have hzb' : aeval z (b.map (Int.castRingHom ℚ)) = 0 := by rw [aeval_fQ]; exact hzb
  have e1 : a.map (Int.castRingHom ℚ) = minpoly ℚ z :=
    minpoly.eq_of_irreducible_of_monic hQa hza' (ha.map _)
  have e2 : b.map (Int.castRingHom ℚ) = minpoly ℚ z :=
    minpoly.eq_of_irreducible_of_monic hQb hzb' (hb.map _)
  exact Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    (e1.trans e2.symm)

/-- **A squarefree factorization has distinct factors.** If the product of a list of monic
irreducibles is squarefree, the list has no repetitions. -/
theorem nodup_of_prod_squarefree (l : List ℤ[X])
    (hsq : Squarefree (l.prod.map (Int.castRingHom ℂ)))
    (hmon : ∀ h ∈ l, h.Monic) (hirr : ∀ h ∈ l, Irreducible h) : l.Nodup := by
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.prod_cons, Polynomial.map_mul] at hsq
    rw [List.nodup_cons]
    constructor
    · intro hmem
      have hdvd : h ∣ t.prod := List.dvd_prod hmem
      have h2 : h * h ∣ h * t.prod := mul_dvd_mul_left h hdvd
      have h2m : h.map (Int.castRingHom ℂ) * h.map (Int.castRingHom ℂ) ∣
          (h * t.prod).map (Int.castRingHom ℂ) := by
        have h' := Polynomial.map_dvd (Int.castRingHom ℂ) h2
        rwa [Polynomial.map_mul] at h'
      rw [Polynomial.map_mul] at h2m
      have hunit : IsUnit (h.map (Int.castRingHom ℂ)) := hsq _ h2m
      have hone : h.map (Int.castRingHom ℂ) = 1 :=
        (hmon h (List.mem_cons_self)).map _ |>.eq_one_of_isUnit hunit
      have hdeg : h.natDegree = 0 := by
        have h' := natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int h
        rw [hone] at h'
        simpa using h'.symm
      have h1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero
        (hmon h List.mem_cons_self) hdeg
      exact (hirr h List.mem_cons_self).not_isUnit (h1 ▸ isUnit_one)
    · refine ih ?_ (fun x hx => hmon x (List.mem_cons_of_mem _ hx))
        (fun x hx => hirr x (List.mem_cons_of_mem _ hx))
      exact Squarefree.squarefree_of_dvd (dvd_mul_left _ _) hsq

/-- `filterMap` with values everywhere `some` preserves the length. -/
theorem length_filterMap_some {α β : Type*} (l : List α) (f : α → Option β) (g : α → β)
    (h : ∀ a ∈ l, f a = some (g a)) : (l.filterMap f).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.filterMap_cons, h a (List.mem_cons_self), List.length_cons,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

/-! ### The concrete instantiation -/

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
  {p : ℕ} [hp : Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}

/-- A monic irreducible integer polynomial has a complex root. -/
theorem exists_complex_root {h : ℤ[X]} (hmon : h.Monic) (hirr : Irreducible h) :
    ∃ z : ℂ, aeval z h = 0 := by
  have hdeg : h.natDegree ≠ 0 := by
    intro h0
    exact hirr.not_isUnit
      (Polynomial.eq_one_of_monic_natDegree_zero hmon h0 ▸ isUnit_one)
  have hdegm : (h.map (Int.castRingHom ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hmon.map _).ne_zero,
      natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int h]
    exact_mod_cast hdeg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (h.map (Int.castRingHom ℂ)) hdegm
  refine ⟨z, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]
  exact hz

set_option maxHeartbeats 4000000 in
/-- **The coordinatization bridge for the residue blocks of the tuple resolvent.** Let `out` be the
complex orbit blocks of `tupleOrbP` (the orbit partition of `GalLab f ℓ` on injective `t`-tuples) and
`res` the residue blocks `residueBlocksT` computed from the resolvent factors `F`. If `ρ = relab ℓ' ℓ`
carries `res` into `out` (`structureOKT_residueBlocksTC`) and an arbitrary permutation `ι` does too,
then `ι * ρ⁻¹` preserves the `G`-orbit partition of the injective `t`-tuples. -/
theorem preservesTupleOrbits_residue
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (hR : ResRootsOK f p m R)
    (hd : ¬ (p : ℤ) ∣ f.discr)
    {ℓ' : Labelling f} {φ : rootRing f →+* AdjoinRoot (mP p m)}
    (hcomp : ResidueCompatible ℓ' φ (resRho p m R))
    (t c : ℕ) (hc : ((candsP f a t).run O).find? (fun q => q.2) = some (c, true))
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x))
    {Rc : ℤ[X]} (hRc : (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O = Rc)
    {F : List ℤ[X]} (hF : (factorQP Rc).run O = F)
    (hdR : ¬ (p : ℤ) ∣ Rc.discr)
    {ι : Perm (Fin f.natDegree)}
    (hι : structureOKT t f.natDegree ((tupleOrbP f a t).run O)
      (residueBlocksT t f.natDegree p (modBE p m) c R F) ι = true) :
    PreservesTupleOrbits t (GalLab f ℓ) (ι * (relab ℓ' ℓ)⁻¹) := by
  classical
  -- (a) the resolvent and its factorization
  obtain ⟨hRm, hRsplit⟩ := resolvent_spec (t := t) hO hg c hRc
  have hcard : (Rc.aroots (rootRing f)).card = Rc.natDegree :=
    card_aroots_of_factors (ι := Fin t ↪ Fin f.natDegree) hRm hRsplit
      (fun x => coe_tupleRoot ℓ c x) hinj
  obtain ⟨hF1, hF2⟩ := hO.lll Rc hRm
  have hFq : ansFactorQ O Rc = F := by rw [← hF]; rfl
  rw [hFq] at hF1 hF2
  -- (b) the complex blocks of `tupleOrbP`
  set K := tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c
  set Ωl := tupleList t f.natDegree
  set blk : ℤ[X] → List (Fin t ↪ Fin f.natDegree) := fun h =>
    (blockP ((1 / 4) ^ K) (K + 2) Ωl (Ωl.map (tupVal O f a t c)) h).run O
  have hrunOrb : (orbitsWithP f a t c).run O = F.map blk := by
    simp only [orbitsWithP, Prog.run_bind, run_powQP hO, run_valsS, List.map_map, Prog.run_mapM,
      length_tupleList]
    rw [hRc, hF]
    rfl
  have hrunTuple : (tupleOrbP f a t).run O = F.map blk := by
    simp only [tupleOrbP, Prog.run_bind]
    rw [hc]
    exact hrunOrb
  rw [hrunTuple] at hι
  -- (c) the roots of the resolvent and the covering by the factors
  have haevalR : ∀ z : ℂ, aeval z Rc = ∏ x, (z - tupleValC t ℓ c x) := by
    intro z
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, hRsplit, eval_prod]
    simp
  have hroots : ∀ h ∈ F, ∀ z : ℂ, aeval z h = 0 → ∃ x, z = tupleValC t ℓ c x := by
    intro h hh z hz
    obtain ⟨q, hq⟩ : h ∣ Rc := hF2 ▸ List.dvd_prod hh
    have h0 : aeval z Rc = 0 := by rw [hq, map_mul, hz, zero_mul]
    rw [haevalR] at h0
    obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
    exact ⟨x, sub_eq_zero.1 hx⟩
  have hcover : ∀ x : Fin t ↪ Fin f.natDegree,
      ∃ h ∈ F, aeval (tupleValC t ℓ c x) h = 0 := by
    intro x
    have h0 : aeval (tupleValC t ℓ c x) Rc = 0 := by
      rw [haevalR]; exact Finset.prod_eq_zero (Finset.mem_univ x) (sub_self _)
    rw [← hF2, map_list_prod, List.prod_eq_zero_iff, List.mem_map] at h0
    obtain ⟨h, hh, h0⟩ := h0
    exact ⟨h, hh, h0⟩
  have hmemA : ∀ x : Fin t ↪ Fin f.natDegree, tupleRoot ℓ' c x ∈ Rc.aroots (rootRing f) := by
    intro x
    rw [tupleRoot_relab ℓ ℓ' c x]
    rw [mem_aroots']
    refine ⟨(hRm.map _).ne_zero, ?_⟩
    apply Subtype.val_injective
    rw [aeval_subalgebra_coe, coe_tupleRoot, aeval_def, eval₂_eq_eval_map, algebraMap_int_eq,
      hRsplit, eval_prod]
    exact Finset.prod_eq_zero
      (Finset.mem_univ (x.trans (relab ℓ' ℓ).toEmbedding)) (by simp [tupleValC])
  -- (d) `1 ≤ c` and the length of `R`
  have hcands : (candsP f a t).run O =
      (List.range (t * Fintype.card (Fin t ↪ Fin f.natDegree) ^ 2 + 1)).map
        fun k => (k + 1, (injCheckP f a t (k + 1)).run O) := by
    simp only [candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure', length_tupleList]
  have hcmem : (c, true) ∈ (candsP f a t).run O := List.mem_of_find?_eq_some hc
  rw [hcands, List.mem_map] at hcmem
  obtain ⟨k, -, hk⟩ := hcmem
  have hc1 : 1 ≤ c := by
    have h1 := congrArg Prod.fst hk
    simp only at h1
    omega
  have hlenR : ∀ (x : Fin t ↪ Fin f.natDegree) i, (x i : ℕ) < R.length := by
    intro x i
    rw [hR.2.2.1]
    exact (x i).2
  -- (e) the transport
  have htransport : ∀ (x : Fin t ↪ Fin f.natDegree) {j : ℕ}, j < F.length →
      (aeval (exprVal ℓ' (tupleExpr c x)) (F.getD j 0) = 0 ↔
        orbTest p (modBE p m) c t R F x j = true) := by
    intro x j hj
    have hmemF : F.getD j 0 ∈ F := by
      rw [List.getD_eq_getElem F 0 hj]
      exact List.getElem_mem _
    have hdvd : F.getD j 0 ∣ Rc := hF2 ▸ List.dvd_prod hmemF
    rw [orbTest, getD_map_coeffs hj, eqMod_evalModC_coeffs_iff hR.1]
    exact (eqMod_factor_iff_complex hR hcomp hRm hcard hdR hdvd c x (hlenR x) (hmemA x)).symm
  -- (f) the search always succeeds
  have hcover' : ∀ x : Fin t ↪ Fin f.natDegree,
      ∃ j < F.length, orbTest p (modBE p m) c t R F x j = true := by
    intro x
    obtain ⟨h, hh, hzero⟩ := hcover (x.trans (relab ℓ' ℓ).toEmbedding)
    simp only [tupleValC] at hzero
    rw [exprVal_tupleAct_relab] at hzero
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hh
    refine ⟨j, hj, ?_⟩
    rw [← htransport x hj, List.getD_eq_getElem F 0 hj]
    exact hzero
  have hfind_some : ∀ x : Fin t ↪ Fin f.natDegree,
      ((List.range F.length).find? (orbTest p (modBE p m) c t R F x)).isSome := by
    intro x
    obtain ⟨j, hj, htrue⟩ := hcover' x
    rw [List.find?_isSome]
    exact ⟨j, List.mem_range.2 hj, htrue⟩
  -- (g) the factorization is squarefree, hence `F` has no repetitions
  have hsq : Squarefree (Rc.map (Int.castRingHom ℂ)) := by
    have hsep : (Rc.map (Int.castRingHom ℂ)).Separable := by
      rw [hRsplit]
      exact separable_prod (pairwise_coprime_X_sub_C hinj) (fun x => separable_X_sub_C)
    exact hsep.squarefree
  have hFnodup : F.Nodup := by
    refine nodup_of_prod_squarefree F ?_ (fun h hh => (hF1 h hh).1)
      (fun h hh => (hF1 h hh).2)
    rw [hF2]
    exact hsq
  -- (h) the membership in a complex block
  have hmemB : ∀ h ∈ F, ∀ y : Fin t ↪ Fin f.natDegree,
      y ∈ blk h ↔ aeval (tupleValC t ℓ c y) h = 0 := by
    intro h hh y
    simp only [blk]
    rw [mem_run_blockP hO]
    exact ⟨fun hp => (mem_block_iff hO hg hc1 hinj (hF1 h hh).1 (hF1 h hh).2
        (hroots h hh) y).1 hp.2,
      fun h0 => ⟨mem_tupleList y, (mem_block_iff hO hg hc1 hinj (hF1 h hh).1 (hF1 h hh).2
        (hroots h hh) y).2 h0⟩⟩
  -- (i) the complex blocks are nonempty, disjoint and distinct
  have hout_ne : ∀ B ∈ F.map blk, B ≠ [] := by
    intro B hB
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hB
    obtain ⟨z, hz⟩ := exists_complex_root (hF1 h hh).1 (hF1 h hh).2
    obtain ⟨x, rfl⟩ := hroots h hh z hz
    exact List.ne_nil_of_mem ((hmemB h hh x).2 hz)
  have hout_disj : BlocksDisjoint (F.map blk) := by
    intro B₁ hB₁ B₂ hB₂ x hx₁ hx₂
    obtain ⟨h₁, hh₁, rfl⟩ := List.mem_map.1 hB₁
    obtain ⟨h₂, hh₂, rfl⟩ := List.mem_map.1 hB₂
    rw [eq_of_monic_irreducible_common_root (hF1 h₁ hh₁).1 (hF1 h₂ hh₂).1
      (hF1 h₁ hh₁).2 (hF1 h₂ hh₂).2 ((hmemB h₁ hh₁ x).1 hx₁) ((hmemB h₂ hh₂ x).1 hx₂)]
  have hout_nodup : (F.map blk).Nodup := by
    refine hFnodup.map_on ?_
    intro h₁ hh₁ h₂ hh₂ heq
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _
      (hout_ne _ (List.mem_map_of_mem (f := blk) hh₁))
    have hy₂ : y ∈ blk h₂ := by rw [← heq]; exact hy
    exact eq_of_monic_irreducible_common_root (hF1 h₁ hh₁).1 (hF1 h₂ hh₂).1
      (hF1 h₁ hh₁).2 (hF1 h₂ hh₂).2 ((hmemB h₁ hh₁ y).1 hy) ((hmemB h₂ hh₂ y).1 hy₂)
  -- (j) the orbit partition
  have hout : TupOK t (GalLab f ℓ) (F.map blk) := by
    have h' := tupleOrb_spec (O := O) (f := f) (a := a) (ℓ := ℓ) hO hg t
    rw [hrunTuple] at h'
    exact h'
  -- (k) the residue blocks cover
  have hres_cover : ∀ x : Fin t ↪ Fin f.natDegree,
      ∃ B ∈ residueBlocksTC t f.natDegree p (modBE p m) c R F, x ∈ B := by
    intro x
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hfind_some x)
    have hjlt : j < F.length := by
      have hmem := List.mem_of_find?_eq_some hj
      rwa [List.mem_range] at hmem
    have horb : orbIndexTC t f.natDegree p (modBE p m) c R F x = j := by
      rw [orbIndexTC_eq_getD, hj]
      rfl
    have hxB : x ∈ (tupleList t f.natDegree).filter
        (fun y => orbIndexTC t f.natDegree p (modBE p m) c R F y == j) := by
      rw [List.mem_filter]
      exact ⟨mem_tupleList x, by rw [horb]; simp⟩
    exact ⟨_, mem_residueBlocksTC.2 ⟨j, hjlt, rfl, List.ne_nil_of_mem hxB⟩, hxB⟩
  -- (l) every residue block is nonempty, so the two partitions have the same number of blocks
  have hBne : ∀ j, j < F.length → ((tupleList t f.natDegree).filter
      (fun x => orbIndexTC t f.natDegree p (modBE p m) c R F x == j)) ≠ [] := by
    intro j hj
    have hmemF : F.getD j 0 ∈ F := by
      rw [List.getD_eq_getElem F 0 hj]
      exact List.getElem_mem _
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _
      (hout_ne _ (List.mem_map_of_mem (f := blk) hmemF))
    have hyv : aeval (tupleValC t ℓ c y) (F.getD j 0) = 0 := (hmemB _ hmemF y).1 hy
    have hxρ : (y.trans (relab ℓ' ℓ).symm.toEmbedding).trans (relab ℓ' ℓ) = y := by ext i; simp
    have htrue : orbTest p (modBE p m) c t R F (y.trans (relab ℓ' ℓ).symm.toEmbedding) j = true := by
      rw [← htransport _ hj, ← exprVal_tupleAct_relab ℓ ℓ' c (y.trans (relab ℓ' ℓ).symm.toEmbedding),
        hxρ]
      exact hyv
    have hprev : ∀ k < j,
        orbTest p (modBE p m) c t R F (y.trans (relab ℓ' ℓ).symm.toEmbedding) k = false := by
      intro k hk
      rcases hb : orbTest p (modBE p m) c t R F (y.trans (relab ℓ' ℓ).symm.toEmbedding) k with _ | _
      · rfl
      · exfalso
        have hk0 : aeval (exprVal ℓ' (tupleExpr c (y.trans (relab ℓ' ℓ).symm.toEmbedding)))
            (F.getD k 0) = 0 :=
          (htransport (y.trans (relab ℓ' ℓ).symm.toEmbedding) (j := k) (by omega)).2 hb
        rw [← exprVal_tupleAct_relab ℓ ℓ' c (y.trans (relab ℓ' ℓ).symm.toEmbedding), hxρ] at hk0
        have hkmem : F.getD k 0 ∈ F := by
          rw [List.getD_eq_getElem F 0 (by omega)]
          exact List.getElem_mem _
        have heq : F.getD k 0 = F.getD j 0 :=
          eq_of_monic_irreducible_common_root (hF1 _ hkmem).1 (hF1 _ hmemF).1
            (hF1 _ hkmem).2 (hF1 _ hmemF).2 hk0 hyv
        rw [List.getD_eq_getElem F 0 (by omega), List.getD_eq_getElem F 0 hj] at heq
        have hkj : k = j :=
          (hFnodup.getElem_inj_iff (i := k) (hi := by omega) (j := j) (hj := hj)).1 heq
        omega
    have horb : orbIndexTC t f.natDegree p (modBE p m) c R F
        (y.trans (relab ℓ' ℓ).symm.toEmbedding) = j :=
      orbIndexTC_eq_of_first (p := p) (mB := modBE p m) (c := c) (R := R) (Hs := F) hj htrue hprev
    refine List.ne_nil_of_mem (a := y.trans (relab ℓ' ℓ).symm.toEmbedding) ?_
    rw [List.mem_filter]
    exact ⟨mem_tupleList _, by rw [horb]; simp⟩
  have hres_len : (residueBlocksTC t f.natDegree p (modBE p m) c R F).length = F.length := by
    have h := length_filterMap_some (l := List.range F.length)
      (f := fun j => if ((tupleList t f.natDegree).filter
          (fun x => orbIndexTC t f.natDegree p (modBE p m) c R F x == j)).isEmpty = true
        then (none : Option (List (Fin t ↪ Fin f.natDegree)))
        else some ((tupleList t f.natDegree).filter
          (fun x => orbIndexTC t f.natDegree p (modBE p m) c R F x == j)))
      (g := fun j => (tupleList t f.natDegree).filter
        (fun x => orbIndexTC t f.natDegree p (modBE p m) c R F x == j))
      (by
        intro j hj
        rw [List.mem_range] at hj
        rw [if_neg]
        intro hnil
        exact hBne j hj (by simpa using hnil))
    simpa [residueBlocksTC, List.length_range] using h
  -- (m) the bridge
  have hρ : structureOKT t f.natDegree (F.map blk) (residueBlocksTC t f.natDegree p (modBE p m) c R F)
      (relab ℓ' ℓ) = true := by
    rw [← hrunTuple]
    exact structureOKT_residueBlocksTC hO hg hR hd hcomp t c hc hinj hRc hF hdR
  have hout_len : (F.map blk).length = F.length := by simp
  exact preservesTupleOrbits_of_structureOK hout hout_ne hout_disj hout_nodup hres_cover
    (by rw [hres_len, hout_len]) hρ hι

end GaloisGroups.E2E.OuterSubs

