import GaloisGroups.E2E.NumberTheoryProg.P49Read
import GaloisGroups.E2E.NumberTheoryProg.P49Cheb

/-!
# Proposition 4.9: correctness of `outerProg`

**`outerProg_correct`**: assume the WP-6 contract `OuterSubsSpec model coord`, `QRH δ` and the
analytic literature. There is `c` such that for every oracle meeting `Level0Spec`, under the
literature hypotheses, for `GoodInput f a ℓ` and `Prop45Hyp f ℓ`, `outerProg model coord c f a`
returns an output whose generators generate `GalLab f ℓ'` for every labelling `ℓ'` compatible with
its residue labels.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

variable {O : GOracle}

theorem mem_scanPrimes {f : ℤ[X]} (hf : f.Monic) (hpos : 0 < f.natDegree) (B p : ℕ) :
    p ∈ scanPrimes f B ↔ p ≤ B ∧ p.Prime ∧ ¬ (p : ℤ) ∣ f.discr := by
  unfold scanPrimes
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, isPrimeB_iff]
  constructor
  · rintro ⟨hB, hp, hs⟩
    haveI : Fact p.Prime := ⟨hp⟩
    exact ⟨by omega, hp, (sepModB_iff hf hpos p).1 hs⟩
  · rintro ⟨hB, hp, hd⟩
    haveI : Fact p.Prime := ⟨hp⟩
    exact ⟨by omega, hp, (sepModB_iff hf hpos p).2 hd⟩

theorem genGroup_map_conj {n : ℕ} (ι : Perm (Fin n)) (l : List (Perm (Fin n))) :
    genGroup (l.map fun g => ι⁻¹ * g * ι) = conjSub ι⁻¹ (genGroup l) := by
  unfold genGroup conjSub
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, List.mem_map, Set.mem_image, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]

theorem conjSub_inv_conjSub {n : ℕ} (ι : Perm (Fin n)) (H : Subgroup (Perm (Fin n))) :
    conjSub ι⁻¹ (conjSub ι H) = H := by
  ext x
  rw [mem_conjSub, mem_conjSub]
  constructor <;> intro h <;> simpa [mul_assoc] using h

/-- A Frobenius permutation of the labels comes from a Frobenius element of `Gal(f)`. -/
theorem frob_of_frobLab {f : ℤ[X]} (ℓ : Labelling f) {p : ℕ} {π : Perm (Fin f.natDegree)}
    (hπ : π ∈ GalLab f ℓ) (hfr : IsFrobLab ℓ p π) :
    ∃ (σ : (fQ f).Gal) (𝔓 : Ideal (rootRing f)), 𝔓.IsPrime ∧ (p : rootRing f) ∈ 𝔓 ∧
      (galLabEquiv ℓ σ : Perm (Fin f.natDegree)) = π ∧
      ∀ α : (fQ f).rootSet ℂ, rootElt (σ • α) - rootElt α ^ p ∈ 𝔓 := by
  obtain ⟨𝔓, h𝔓, hp𝔓, hcong⟩ := hfr
  obtain ⟨σ, hσ⟩ := (galLabEquiv ℓ).surjective ⟨π, hπ⟩
  have hσπ : (galLabEquiv ℓ σ : Perm (Fin f.natDegree)) = π := by rw [hσ]
  refine ⟨σ, 𝔓, h𝔓, hp𝔓, hσπ, fun α => ?_⟩
  obtain ⟨i, rfl⟩ := ℓ.surjective α
  rw [← galLabEquiv_apply, hσπ]
  exact hcong i

/-- Field parts generate a cyclic group: some element of `H ≤ A` has field part generating all. -/
theorem exists_psi_gen {n e : ℕ} [NeZero e] {A H : Subgroup (Perm (Fin n))} {ψ : Perm (Fin n) → ZMod e}
    (hψ : ∀ x ∈ A, ∀ y ∈ A, ψ (x * y) = ψ x + ψ y) (hHA : H ≤ A) :
    ∃ x ∈ H, ∀ y ∈ H, ∃ j < e, (j : ZMod e) * ψ x = ψ y := by
  classical
  set P : Subgroup (Multiplicative (ZMod e)) := (H.subgroupOf A).map (psiHom hψ)
  obtain ⟨⟨g, hg⟩, hgen⟩ := IsCyclic.exists_generator (α := P)
  obtain ⟨⟨x, hxA⟩, hxH, hxg⟩ := Subgroup.mem_map.1 hg
  refine ⟨x, hxH, fun y hy => ?_⟩
  have hyP : psiHom hψ ⟨y, hHA hy⟩ ∈ P := Subgroup.mem_map.2 ⟨⟨y, hHA hy⟩, hy, rfl⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨_, hyP⟩)
  have hk' : g ^ k = psiHom hψ ⟨y, hHA hy⟩ := congrArg Subtype.val hk
  rw [← hxg] at hk'
  have hk'' : (k : ZMod e) * ψ x = ψ y := by
    have := congrArg Multiplicative.toAdd hk'
    simpa [psiHom, zsmul_eq_mul] using this
  refine ⟨(k : ZMod e).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val]; exact hk''

theorem genTest_true {n : ℕ} (M : OuterModel n) [NeZero M.e] {F F' : Perm (Fin n)}
    (h : ∃ j < M.e, (j : ZMod M.e) * M.psi F = M.psi F') : genTest M F F' = true := by
  obtain ⟨j, hj, hjF⟩ := h
  unfold genTest
  rw [List.any_eq_true]
  exact ⟨j, List.mem_range.2 hj, by simpa using hjF⟩

theorem genTest_spec {n : ℕ} (M : OuterModel n) {F F' : Perm (Fin n)} (h : genTest M F F' = true) :
    ∃ j : ℕ, (j : ZMod M.e) * M.psi F = M.psi F' := by
  unfold genTest at h
  rw [List.any_eq_true] at h
  obtain ⟨j, -, hj⟩ := h
  exact ⟨j, by simpa using hj⟩

end GaloisGroups.E2E.NumberTheoryProg
