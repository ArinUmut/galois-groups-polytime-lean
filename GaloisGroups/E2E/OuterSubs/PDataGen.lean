import GaloisGroups.E2E.Geometry.CompP2
import GaloisGroups.E2E.OuterSubs.TableIsoComplete

/-!
# A multiplicative generator of the computed base line

`PData` identifies the base line `baseList L F` with a finite field `K` through `σ`. The unit
group of `K` is cyclic; transporting a generator back through `σ` gives a base element whose
powers cover every nonzero base element. This discharges the generator hypothesis of
`findTableIso_complete`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

variable {n k : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {F : FrameC n k}
  {K : Type} [Field K] [Finite K] [Fintype K] {σ : Fin n → K} {ι : Fin n ≃ ℙ K (Fin (k + 3) → K)}

/-- The base line has as many points as the field. -/
theorem pdata_card_base (D : PData Lb F σ ι) :
    Fintype.card K = (baseList Lb F).length := by
  classical
  have hbij : Function.Bijective (fun x : {x // x ∈ baseList Lb F} => σ x.1) := by
    constructor
    · intro a b h
      exact Subtype.ext (D.inj a.1 b.1 ((mem_baseList Lb F).1 a.2) ((mem_baseList Lb F).1 b.2) h)
    · intro c
      obtain ⟨s, hs, hsc⟩ := D.surj c
      exact ⟨⟨s, (mem_baseList Lb F).2 hs⟩, hsc⟩
  calc Fintype.card K = Fintype.card {x // x ∈ baseList Lb F} :=
        (Fintype.card_congr (Equiv.ofBijective _ hbij)).symm
    _ = (baseList Lb F).length := by
        rw [Fintype.card_subtype]
        have hnodup : (baseList Lb F).Nodup := by
          show (baseList Lb F).Nodup
          rw [baseList]
          exact List.Nodup.filter _ (List.nodup_finRange n)
        rw [show (Finset.filter (fun x => x ∈ baseList Lb F) Finset.univ) =
          (baseList Lb F).toFinset from by
            ext x
            simp [List.mem_toFinset]]
        exact List.toFinset_card_of_nodup hnodup

/-- The field has at most `n` elements, since the base line is a sublist of `Fin n`. -/
theorem pdata_card_le (D : PData Lb F σ ι) : Fintype.card K ≤ n := by
  classical
  rw [pdata_card_base D]
  calc (baseList Lb F).length ≤ (List.finRange n).length := by
        unfold baseList
        exact List.length_filter_le _ _
    _ = n := by simp

/-- **A multiplicative generator of the base line.** There is a base element `g` whose table
powers cover every nonzero base element, with exponent below `Fintype.card K`. -/
theorem pdata_generator (D : PData Lb F σ ι) :
    ∃ g, g ∈ baseList Lb F ∧ ∀ x, x ∈ baseList Lb F → x ≠ zeroP F →
      ∃ i, i < Fintype.card K ∧ tablePow (mulP Lb F) (oneP F) g i = x := by
  classical
  haveI : Fintype Kˣ := Fintype.ofFinite Kˣ
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
  simp only [Subgroup.mem_zpowers_iff] at hγ
  obtain ⟨g, hgB, hgσ⟩ := D.surj (γ : K)
  have hgbase : g ∈ baseList Lb F := (mem_baseList Lb F).2 hgB
  refine ⟨g, hgbase, ?_⟩
  intro x hxB hx0
  have hxOn : OnBase (LR Lb) F.e x := (mem_baseList Lb F).1 hxB
  have hσx0 : σ x ≠ 0 := by
    intro h0
    apply hx0
    apply D.inj x (zeroP F) hxOn D.zeroB
    rw [h0, D.zero]
  obtain ⟨i, hi⟩ := hγ (Units.mk0 (σ x) hσx0)
  set m := Fintype.card Kˣ with hm
  have hmm : 0 < m := Fintype.card_pos
  have hm1 : γ ^ m = 1 := pow_card_eq_one
  have hmod : γ ^ i = γ ^ (Int.toNat (i % (m : ℤ))) := by
    rw [zpow_eq_zpow_emod' i hm1]
    rw [← zpow_natCast]
    congr 1
    exact (Int.toNat_of_nonneg (Int.emod_nonneg i (by positivity))).symm
  set j := Int.toNat (i % (m : ℤ)) with hj
  have hjσ : (γ : K) ^ j = σ x := by
    have h1 : (γ ^ j : Kˣ) = Units.mk0 (σ x) hσx0 := hmod.symm.trans hi
    have := congrArg (fun u : Kˣ => (u : K)) h1
    simpa using this
  have hpow : ∀ t, σ (tablePow (mulP Lb F) (oneP F) g t) = (γ : K) ^ t := by
    intro t
    induction t with
    | zero => simpa [tablePow] using D.one
    | succ t ih =>
      have hmem : tablePow (mulP Lb F) (oneP F) g t ∈ baseList Lb F :=
        tablePow_mem ((mem_baseList Lb F).2 D.oneB) hgbase (fun a ha b hb =>
          (mem_baseList Lb F).2 (D.closed a b ((mem_baseList Lb F).1 ha)
            ((mem_baseList Lb F).1 hb)).2) t
      show σ (mulP Lb F (tablePow (mulP Lb F) (oneP F) g t) g) = (γ : K) ^ (t + 1)
      rw [D.mul _ _ ((mem_baseList Lb F).1 hmem) hgB, ih, hgσ, pow_succ]
  have hxeq : tablePow (mulP Lb F) (oneP F) g j = x := by
    refine D.inj (tablePow (mulP Lb F) (oneP F) g j) x ?_ hxOn ?_
    · exact (mem_baseList Lb F).1
        (tablePow_mem ((mem_baseList Lb F).2 D.oneB) hgbase (fun a ha b hb =>
          (mem_baseList Lb F).2 (D.closed a b ((mem_baseList Lb F).1 ha)
            ((mem_baseList Lb F).1 hb)).2) j)
    · rw [hpow j, hjσ]
  have hjcast : (j : ℤ) = i % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hjlt : j < m := by
    have h1 : i % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by positivity)
    exact (Int.toNat_lt_of_ne_zero (by omega : m ≠ 0)).2 h1
  have hc : m = Fintype.card K - 1 := by
    rw [hm, ← Nat.card_eq_fintype_card (α := Kˣ), Nat.card_units,
      Nat.card_eq_fintype_card (α := K)]
  have hmleK : m ≤ Fintype.card K := by rw [hc]; exact Nat.sub_le _ _
  exact ⟨j, Nat.lt_of_lt_of_le hjlt hmleK, hxeq⟩

/-- The generator with the exponent bound `i < n`. -/
theorem pdata_generator_n (D : PData Lb F σ ι) :
    ∃ g, g ∈ baseList Lb F ∧ ∀ x, x ∈ baseList Lb F → x ≠ zeroP F →
      ∃ i, i < n ∧ tablePow (mulP Lb F) (oneP F) g i = x := by
  obtain ⟨g, hg, hgen⟩ := pdata_generator D
  refine ⟨g, hg, fun x hx hx0 => ?_⟩
  obtain ⟨i, hi, hix⟩ := hgen x hx hx0
  exact ⟨i, by have := pdata_card_le (Lb := Lb) (F := F) D; omega, hix⟩

end GaloisGroups.E2E.OuterSubs
