import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Bounds
import GaloisGroups.E2E.Primitive.ClassicalCert

/-!
# `N_k` Generator-Count Combinators & Partner/Generator Bounds for `Sp` and `SU`
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenSpU`)

Provides:
1. Uniform finite-group relative generation combinators `GenOverLE A B k` (for cyclic quotients,
   index-`≤ 2` quotients, simple quotients via `aschbacherGuralnick`, and subgroup restriction),
   plus `isCyclic_ringAut_galoisField`.
2. Complete partner-pair, incidence, and `≤ 5` / `≤ 6` generator-bound theorems for non-degenerate
   `k`-subspace actions of `PSp ≤ H ≤ PΓSp` and `PSU ≤ H ≤ PΓU`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4NKGenBase

/-! ## 1. Relative Generation Combinators (`GenOverLE`) and Cyclic `RingAut (GaloisField p e)` -/

/-- `B` is generated over `A` by at most `k` elements of `B`. -/
def GenOverLE {G : Type*} [Group G] (A B : Subgroup G) (k : ℕ) : Prop :=
  ∃ gs : List G, gs.length ≤ k ∧ (∀ g ∈ gs, g ∈ B) ∧
    B ≤ Subgroup.closure ((A : Set G) ∪ {g | g ∈ gs})

theorem genOverLE_mono {G : Type*} [Group G] {A A' B : Subgroup G} {k k' : ℕ}
    (hAA' : A ≤ A') (hkk' : k ≤ k') (h : GenOverLE A B k) : GenOverLE A' B k' := by
  obtain ⟨gs, hlen, hmem, hcl⟩ := h
  refine ⟨gs, hlen.trans hkk', hmem, hcl.trans (Subgroup.closure_mono ?_)⟩
  exact Set.union_subset_union_left _ (fun x hx => hAA' hx)

theorem genOverLE_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : B ≤ A) :
    GenOverLE A B 0 :=
  ⟨[], le_rfl, (fun _ hg => nomatch hg), h.trans fun _ hx => Subgroup.subset_closure (Or.inl hx)⟩

/-- Extend a relative generating set across a homomorphism `φ : B →* Q` with cyclic image (`+1`). -/
theorem genOverLE_of_hom_cyclic {G Q : Type*} [Group G] [Group Q] [IsCyclic Q]
    {A B : Subgroup G} {k : ℕ} (φ : B →* Q)
    (hker : GenOverLE A (φ.ker.map B.subtype) k) :
    GenOverLE A B (k + 1) := by
  obtain ⟨gs, hlen, hmem, hcl⟩ := hker
  obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := φ.range)
  obtain ⟨b, hb⟩ := y.2
  refine ⟨b.1 :: gs, by simp; omega, ?_, ?_⟩
  · intro g hg; rcases List.mem_cons.1 hg with rfl | hg'
    · exact b.2
    · rcases Subgroup.mem_map.1 (hmem g hg') with ⟨b', _, rfl⟩
      exact b'.2
  · intro x hx
    obtain ⟨m, hm⟩ := hy ⟨φ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
    have hpow : φ (b ^ m) = φ ⟨x, hx⟩ := by
      have := congrArg Subtype.val hm
      simpa [← hb, map_zpow] using this
    have hk : (b ^ m)⁻¹ * ⟨x, hx⟩ ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hpow, inv_mul_cancel]
    have hkm : (b.1 ^ m)⁻¹ * x ∈ φ.ker.map B.subtype :=
      ⟨(b ^ m)⁻¹ * ⟨x, hx⟩, hk, by simp⟩
    have hcl_sub : Subgroup.closure ((A : Set G) ∪ {g | g ∈ gs}) ≤
        Subgroup.closure ((A : Set G) ∪ {g | g ∈ b.1 :: gs}) :=
      Subgroup.closure_mono (Set.union_subset_union_right _ fun g hg => List.mem_cons_of_mem _ hg)
    have h1 := hcl_sub (hcl hkm)
    have hb_in : b.1 ^ m ∈ Subgroup.closure ((A : Set G) ∪ {g | g ∈ b.1 :: gs}) :=
      Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr List.mem_cons_self)) m
    have hx_eq : x = (b.1 ^ m) * ((b.1 ^ m)⁻¹ * x) := by group
    rw [hx_eq]; exact Subgroup.mul_mem _ hb_in h1

/-- Extend across a homomorphism `φ : B →* Q` whose codomain has `Nat.card Q ≤ 2` (`+1`). -/
theorem genOverLE_of_hom_card_le_two {G Q : Type*} [Group G] [Group Q] [Finite Q]
    {A B : Subgroup G} {k : ℕ} (φ : B →* Q) (h2 : Nat.card Q ≤ 2)
    (hker : GenOverLE A (φ.ker.map B.subtype) k) :
    GenOverLE A B (k + 1) := by
  have : IsCyclic Q := by
    let _ : Fintype Q := Fintype.ofFinite Q
    have hfc : Fintype.card Q ≤ 2 := by rw [← Nat.card_eq_fintype_card]; exact h2
    have hpos : 0 < Fintype.card Q := Fintype.card_pos
    rcases (show Fintype.card Q = 1 ∨ Fintype.card Q = 2 by omega) with h1 | h2'
    · have : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      exact ⟨⟨1, fun x => ⟨0, by simp [Subsingleton.elim x 1]⟩⟩⟩
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact isCyclic_of_prime_card (p := 2) (by rw [Nat.card_eq_fintype_card]; exact h2')
  exact genOverLE_of_hom_cyclic φ hker

/-- Extend across a surjective homomorphism `φ : B →* S` onto a finite simple group `S` (`+2` via
`hPrimLit.aschbacherGuralnick`). -/
theorem genOverLE_of_hom_simple (hPrimLit : PrimitiveLiterature)
    {G : Type*} [Group G] {S : Type} [Group S] [Finite S] (hS : IsSimpleGroup S)
    {A B : Subgroup G} {k : ℕ} (φ : B →* S) (hsurj : Function.Surjective φ)
    (hker : GenOverLE A (φ.ker.map B.subtype) k) :
    GenOverLE A B (k + 2) := by
  obtain ⟨gs, hlen, hmem, hcl⟩ := hker
  obtain ⟨s₁, s₂, hgenS⟩ := hPrimLit.aschbacherGuralnick S (Or.inl hS)
  obtain ⟨b₁, hb₁⟩ := hsurj s₁
  obtain ⟨b₂, hb₂⟩ := hsurj s₂
  let M : Subgroup G := Subgroup.closure ((A : Set G) ∪ {g | g ∈ b₁.1 :: b₂.1 :: gs})
  have hcl_sub : Subgroup.closure ((A : Set G) ∪ {g | g ∈ gs}) ≤ M :=
    Subgroup.closure_mono (Set.union_subset_union_right _ fun g hg => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))
  have hb1M : b₁.1 ∈ M := Subgroup.subset_closure (Or.inr List.mem_cons_self)
  have hb2M : b₂.1 ∈ M := Subgroup.subset_closure (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨b₁.1 :: b₂.1 :: gs, by simp; omega, ?_, ?_⟩
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg1
    · exact b₁.2
    · rcases List.mem_cons.1 hg1 with rfl | hg2
      · exact b₂.2
      · rcases Subgroup.mem_map.1 (hmem g hg2) with ⟨b', _, rfl⟩
        exact b'.2
  · intro x hx
    have hreach : ∀ s : S, ∃ b : B, b.1 ∈ M ∧ φ b = s := fun s => by
      have hs : s ∈ Subgroup.closure ({s₁, s₂} : Set S) := by rw [hgenS]; trivial
      refine Subgroup.closure_induction (p := fun s _ => ∃ b : B, b.1 ∈ M ∧ φ b = s) ?_ ?_ ?_ ?_ hs
      · rintro s (rfl | rfl)
        · exact ⟨b₁, hb1M, hb₁⟩
        · exact ⟨b₂, hb2M, hb₂⟩
      · exact ⟨1, M.one_mem, map_one φ⟩
      · rintro _ _ _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ * x₂, M.mul_mem hx₁ hx₂, map_mul φ x₁ x₂⟩
      · rintro _ _ ⟨x₁, hx₁, rfl⟩
        exact ⟨x₁⁻¹, M.inv_mem hx₁, map_inv φ x₁⟩
    obtain ⟨b, hbM, hbx⟩ := hreach (φ ⟨x, hx⟩)
    have hk : b⁻¹ * ⟨x, hx⟩ ∈ φ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hbx, inv_mul_cancel]
    have hkm : b.1⁻¹ * x ∈ φ.ker.map B.subtype := ⟨b⁻¹ * ⟨x, hx⟩, hk, by simp⟩
    have hx_eq : x = b.1 * (b.1⁻¹ * x) := by group
    rw [hx_eq]; exact M.mul_mem hbM (hcl_sub (hcl hkm))

/-- If `K ≤ B` and `B` is generated by `A ∪ K` (i.e., `B ≤ closure (A ∪ K)`), then `GenOverLE A K k`
implies `GenOverLE A B k` (zero extra generators!). -/
theorem genOverLE_of_le_closure_union {G : Type*} [Group G] {A K B : Subgroup G} {k : ℕ}
    (hKB : K ≤ B) (hB : B ≤ Subgroup.closure ((A : Set G) ∪ (K : Set G)))
    (hK : GenOverLE A K k) : GenOverLE A B k := by
  obtain ⟨gs, hlen, hmem, hcl⟩ := hK
  refine ⟨gs, hlen, fun g hg => hKB (hmem g hg), hB.trans ?_⟩
  rw [Subgroup.closure_le]
  rintro x (hxA | hxK)
  · exact Subgroup.subset_closure (Or.inl hxA)
  · exact hcl hxK

/-- `RingAut (GaloisField p e)` is cyclic (generated by Frobenius `x ↦ x^p`). -/
theorem isCyclic_ringAut_galoisField (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) :
    IsCyclic (RingAut (GaloisField p e)) := by
  classical
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have : Finite (RingAut K) := Finite.of_injective (fun f : RingAut K => (f : K → K))
    (fun f g h => RingEquiv.ext (congrFun h))
  let _ : Fintype (RingAut K) := Fintype.ofFinite _
  have hK : Fintype.card K = p ^ e := by rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  let fr : RingAut K := RingEquiv.ofBijective (frobenius K p)
    ⟨(frobenius K p).injective, Finite.injective_iff_surjective.1 (frobenius K p).injective⟩
  have hfr_pow : ∀ (r : ℕ) (x : K), (fr ^ r) x = x ^ (p ^ r) := fun r => by
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      rw [pow_succ, RingAut.mul_apply, ih, show fr x = x ^ p from rfl, ← pow_mul, mul_comm p, ← pow_succ]
  have hord_ge : e ≤ orderOf fr := by
    have hpos : 0 < orderOf fr := orderOf_pos fr
    by_contra hlt
    have hpow1 : fr ^ (orderOf fr) = 1 := pow_orderOf_eq_one fr
    let poly : K[X] := Polynomial.X ^ (p ^ orderOf fr) - Polynomial.X
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q : K[X] => q.coeff (p ^ orderOf fr)) h0
      have hgt : 1 < p ^ orderOf fr := by
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        calc 1 < p := by omega
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ orderOf fr := Nat.pow_le_pow_right (by omega) hpos
      have hne : 1 ≠ p ^ orderOf fr := ne_of_lt hgt
      simp [poly, Polynomial.coeff_X, hne] at h1
    have hdeg : poly.natDegree ≤ p ^ orderOf fr := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) ?_)
      have h1 : (Polynomial.X : K[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      have hle : 1 ≤ p ^ orderOf fr := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      omega
    have hroots : ∀ x : K, x ∈ poly.roots := fun x => by
      rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
      simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      rw [← hfr_pow, hpow1]; rfl
    have hcard_le : Fintype.card K ≤ poly.roots.card := by
      calc Fintype.card K = (Finset.univ : Finset K).val.card := by simp
        _ ≤ poly.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.2 fun x _ => hroots x)
    have hcard_roots : poly.roots.card ≤ p ^ orderOf fr := (Polynomial.card_roots' poly).trans hdeg
    have hlt_pow : p ^ orderOf fr < p ^ e := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
    omega
  have hcardA : Nat.card (RingAut K) = e := card_ringAut_galoisField p (by omega)
  have hord_le : orderOf fr ≤ Nat.card (RingAut K) := by
    rw [Nat.card_eq_fintype_card]; exact orderOf_le_card_univ
  exact isCyclic_of_orderOf_eq_card fr (le_antisymm hord_le (hcardA.symm ▸ hord_ge))

/-- Extract the unique field automorphism `τ ∈ RingAut K` from `g ∈ GammaL K V` (using `d ≥ 1`
non-zero vector). -/
def gammaL_autHom {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V] :
    GammaL K V →* RingAut K where
  toFun g := Classical.choose g.2
  map_one' := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hspec := Classical.choose_spec (GammaL K V).one_mem
    ext a
    have h1 := hspec.2 a v
    have h2 : ((1 : Perm V) (a • v)) = a • v := rfl
    have h3 : ((1 : Perm V) v) = v := rfl
    rw [h2, h3] at h1
    change (Classical.choose (GammaL K V).one_mem) a = a
    exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, ← h1, sub_self])).resolve_right hv)
  map_mul' g₁ g₂ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 := Classical.choose_spec g₁.2
    have h2 := Classical.choose_spec g₂.2
    have h12 := Classical.choose_spec (g₁ * g₂).2
    ext a
    have hm := h12.2 a v
    have hcomp : ((g₁ * g₂ : GammaL K V) : Perm V) (a • v) = (g₁ : Perm V) ((g₂ : Perm V) (a • v)) := rfl
    have hcomp2 : ((g₁ * g₂ : GammaL K V) : Perm V) v = (g₁ : Perm V) ((g₂ : Perm V) v) := rfl
    rw [hcomp, h2.2, h1.2, ← hcomp2] at hm
    have hv' : ((g₁ * g₂ : GammaL K V) : Perm V) v ≠ 0 := GammaL_apply_ne_zero (g₁ * g₂) hv
    change (Classical.choose (g₁ * g₂).2) a = (Classical.choose g₁.2) ((Classical.choose g₂.2) a)
    exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, hm, sub_self])).resolve_right hv')

private lemma pgammaL_mem_range {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (π : PGammaL K V) : ∃ g : GammaL K V, projHom K V g = π.1 :=
  (SetLike.ext_iff.1 (@PGammaL_eq_range K V _ _ _ _) π.1).1 π.2

private lemma gammaL_autHom_scalar {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (c : Kˣ) : gammaL_autHom (scalarHom K V c) = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hspec := Classical.choose_spec (scalarHom K V c).2
  ext a
  have h1 := hspec.2 a v
  have h2' : ((scalarHom K V c : GammaL K V) : Perm V) (a • v) = (c : K) • (a • v) := rfl
  have h3' : ((scalarHom K V c : GammaL K V) : Perm V) v = (c : K) • v := rfl
  rw [h2', h3', smul_comm (c : K) a v] at h1
  change (Classical.choose (scalarHom K V c).2) a = a
  exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, ← h1, sub_self])).resolve_right (smul_ne_zero c.ne_zero hv))

/-- Induced field-automorphism homomorphism `PGammaL K V →* RingAut K` (factors through scalars
since scalars are `K`-linear!). -/
def pgammaL_autHom {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (h2 : 2 ≤ Module.finrank K V) : PGammaL K V →* RingAut K := by
  classical
  have hker_le : (projHom K V).ker ≤ (gammaL_autHom (K := K) (V := V)).ker := by
    intro g hg
    rw [gammaL_ker_projHom_eq_scalars h2] at hg
    obtain ⟨c, rfl⟩ := hg
    exact MonoidHom.mem_ker.2 (gammaL_autHom_scalar c)
  exact
    { toFun := fun π => gammaL_autHom (Classical.choose (pgammaL_mem_range π))
      map_one' := by
        have h1 : Classical.choose (pgammaL_mem_range (K := K) (V := V) 1) ∈ (projHom K V).ker :=
          Classical.choose_spec (pgammaL_mem_range (K := K) (V := V) 1)
        exact MonoidHom.mem_ker.1 (hker_le h1)
      map_mul' := fun π₁ π₂ => by
        set g₁ := Classical.choose (pgammaL_mem_range π₁)
        set g₂ := Classical.choose (pgammaL_mem_range π₂)
        set g₁₂ := Classical.choose (pgammaL_mem_range (π₁ * π₂))
        have hk : (g₁ * g₂)⁻¹ * g₁₂ ∈ (projHom K V).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul,
            Classical.choose_spec (pgammaL_mem_range π₁),
            Classical.choose_spec (pgammaL_mem_range π₂),
            Classical.choose_spec (pgammaL_mem_range (π₁ * π₂))]
          exact inv_mul_cancel _
        have h0 := MonoidHom.mem_ker.1 (hker_le hk)
        rw [map_mul, map_inv, map_mul] at h0
        exact (eq_of_inv_mul_eq_one h0).symm }

theorem pgammaL_autHom_projHom {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (h2 : 2 ≤ Module.finrank K V) (g : GammaL K V)
    (hg : projHom K V g ∈ PGammaL K V :=
      (SetLike.ext_iff.1 (@PGammaL_eq_range K V _ _ _ _) _).2 ⟨g, rfl⟩) :
    pgammaL_autHom h2 ⟨projHom K V g, hg⟩ = gammaL_autHom g := by
  set g' := Classical.choose (pgammaL_mem_range (⟨projHom K V g, hg⟩ : PGammaL K V))
  have hg' : projHom K V g' = projHom K V g :=
    Classical.choose_spec (pgammaL_mem_range (⟨projHom K V g, hg⟩ : PGammaL K V))
  change gammaL_autHom g' = gammaL_autHom g
  have hk : g⁻¹ * g' ∈ (projHom K V).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg', inv_mul_cancel]
  rw [gammaL_ker_projHom_eq_scalars h2] at hk
  obtain ⟨c, hc⟩ := hk
  have hgl : g' = g * scalarHom K V c := by rw [hc]; group
  rw [hgl, map_mul, gammaL_autHom_scalar, mul_one]

/-- Every element in `ker(pgammaL_autHom)` is represented by a `K`-linear equivalence (`GLV K V`). -/
theorem exists_linear_of_pgammaL_autHom_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (h2 : 2 ≤ Module.finrank K V) {π : PGammaL K V}
    (hker : pgammaL_autHom h2 π = 1) :
    ∃ L : V ≃ₗ[K] V, projHom K V ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ = π.1 := by
  obtain ⟨⟨g, hg⟩, hπ⟩ := pgammaL_mem_range π
  have hmemPG : projHom K V ⟨g, hg⟩ ∈ PGammaL K V :=
    (SetLike.ext_iff.1 (@PGammaL_eq_range K V _ _ _ _) _).2 ⟨⟨g, hg⟩, rfl⟩
  have hπ_sub : (⟨projHom K V ⟨g, hg⟩, hmemPG⟩ : PGammaL K V) = π := Subtype.ext hπ
  have haut : gammaL_autHom ⟨g, hg⟩ = 1 := by
    rw [← pgammaL_autHom_projHom h2 ⟨g, hg⟩ hmemPG, hπ_sub]; exact hker
  have hspec := Classical.choose_spec hg
  let L : V ≃ₗ[K] V :=
    { toFun := g, invFun := g.symm, left_inv := g.left_inv, right_inv := g.right_inv
      map_add' := hspec.1
      map_smul' := fun a x => by
        have h1 := hspec.2 a x
        have h2' : Classical.choose hg a = a := RingEquiv.congr_fun haut a
        rw [h2'] at h1; exact h1 }
  have hEq : (⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ : GammaL K V) = ⟨g, hg⟩ :=
    Subtype.ext (Equiv.ext fun _ => rfl)
  exact ⟨L, by rw [hEq]; exact hπ⟩

theorem subspaceActHom_apply_of_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (h2 : 2 ≤ Module.finrank K V) (k : ℕ)
    {π : PGammaL K V} {g : GammaL K V} (hπ : π.1 = projHom K V g) (W : SubspaceK K V k) :
    (subspaceActHom K V h2 k π W).1 = gammaMapSubspace g W.1 := by
  have h : π = ⟨projHom K V g, @PGammaL_eq_range K V _ _ _ _ ▸ ⟨g, rfl⟩⟩ := Subtype.ext hπ
  rw [h]; exact subspaceActHom_apply h2 k g W


end G4NKGenBase

end GaloisGroups.E2E.Primitive
