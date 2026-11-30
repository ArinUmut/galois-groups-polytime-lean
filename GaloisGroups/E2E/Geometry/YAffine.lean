import GaloisGroups.E2E.Geometry.YReject
import GaloisGroups.E2E.Geometry.YComplete
import GaloisGroups.E2E.Geometry.CompAff8

/-!
# The affine branch (families (L) and (Y), `q ≥ 3`): the computable decision

`passY out k o T₀`: the greedy symplectic sequence of the candidate `T₀` is affinely independent and
`checkG` passes. `foundT out k o`: the first passing block head. `affGens out k o`: the generator lists
of `S` and `A`: the (Y) lists for the first passing candidate and the (L) lists otherwise.

`compY_correct`: in family (Y) the output generates `S = ι⁻¹ (V ⋊ Sp(B)) ι ≤ G ≤ A = ι⁻¹ (V ⋊ ΓSp(B)) ι`
with `GoodPair S A n`. `compAff_L`: in family (L) no candidate passes and the output is the (L) pair.

Uncharged local work: `passY` for one candidate is `m` closure computations, a form evaluation on `n²`
pairs, and the label searches of `gramB`; the loop over candidates is over the at most `|out|` block heads.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n]

/-- The test of one candidate. -/
def passY (out : List (List (Finset (Fin n)))) (k : ℕ) (o : Fin n) (T₀ : Finset (Fin n)) : Bool :=
  indepB (lineB out) (sseq (zrB out T₀ o) o) (k + 2) &&
    checkG (lineB out) (sseq (zrB out T₀ o) o) (k := k) out T₀

/-- The first passing candidate. -/
def foundT (out : List (List (Finset (Fin n)))) (k : ℕ) (o : Fin n) : Option (Finset (Fin n)) :=
  (out.filterMap List.head?).find? (passY out k o)

/-- The generator lists of `S` and `A` in the affine branch. -/
def affGens (out : List (List (Finset (Fin n)))) (k : ℕ) (o : Fin n) :
    List (Perm (Fin n)) × List (Perm (Fin n)) :=
  match foundT out k o with
  | some T₀ =>
    (gensSY (lineB out) (sseq (zrB out T₀ o) o) (k := k) (gramB (lineB out) (sseq (zrB out T₀ o) o) (k := k) out T₀)
        (gramN (lineB out) (sseq (zrB out T₀ o) o) (k := k) out T₀),
      gensAY (lineB out) (sseq (zrB out T₀ o) o) (k := k) (gramB (lineB out) (sseq (zrB out T₀ o) o) (k := k) out T₀)
        (gramN (lineB out) (sseq (zrB out T₀ o) o) (k := k) out T₀))
  | none => (gensSA (lineB out) (gseq (lineB out)) (k := k), gensAA (lineB out) (gseq (lineB out)) (k := k))

variable {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))}

theorem heads_card (hout : OrbitOK G out) {T : Finset (Fin n)} (hT : T ∈ out.filterMap List.head?) :
    T.card = 3 := by
  obtain ⟨B0, hB0, hhead⟩ := List.mem_filterMap.1 hT
  cases B0 with
  | nil => simp at hhead
  | cons h t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact hout.1 _ hB0 _ List.mem_cons_self

section Y

variable {K : Type} [Field K] [Finite K]

theorem compY_correct (hSp : SpTransPairs) (hSG : SymplecticTransvectionsGenerate)
    (hout : OrbitOK G out) {k : ℕ} (hk : 2 ≤ k) (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1)
    {B : LinearMap.BilinForm K (Fin (k + 2) → K)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Fin n ≃ (Fin (k + 2) → K)) (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B)
    (p : ℕ) [Fact p.Prime] [CharP K p] (o : Fin n) :
    ∃ S A : Subgroup (Perm (Fin n)), genGroup (affGens out k o).1 = S ∧
      genGroup (affGens out k o).2 = A ∧ S ≤ G ∧ G ≤ A ∧ (S.subgroupOf G).Normal ∧
      GoodPair S A n := by
  obtain ⟨T₁, hT₁, hc1, hi1, hck1⟩ := compY_complete hSp hout hk h3 hBa hBn ι hS hA o
  have hpass : passY out k o T₁ = true := by unfold passY; simp [hi1, hck1]
  have hfound : ∃ T₀, foundT out k o = some T₀ := by
    unfold foundT
    rcases hf : (out.filterMap List.head?).find? (passY out k o) with _ | T
    · exfalso
      have := List.find?_eq_none.1 hf T₁ hT₁
      simp [hpass] at this
    · exact ⟨T, rfl⟩
  obtain ⟨T₀, hT₀⟩ := hfound
  have hmem : T₀ ∈ out.filterMap List.head? := by
    unfold foundT at hT₀; exact List.mem_of_find?_eq_some hT₀
  have hp0 : passY out k o T₀ = true := by
    unfold foundT at hT₀; exact List.find?_some hT₀
  unfold passY at hp0
  rw [Bool.and_eq_true] at hp0
  obtain ⟨hind, hchk⟩ := hp0
  obtain ⟨hgS, hgA⟩ := compY_sound hSp hSG hout hk h3 hBa hBn ι hS hA p (heads_card hout hmem) hind hchk
  have hSG' : tr ι.symm (ASp K B) ≤ G := tr_le_iff.2 (by rw [Equiv.symm_symm]; exact hS)
  have hGA : G ≤ tr ι.symm (AGammaSp K B) := le_tr_iff.2 (by rw [Equiv.symm_symm]; exact hA)
  have hg := goodPair_tr ι.symm (goodPair_ASp (by omega : 2 ≤ k + 2) B)
  rw [← Nat.card_congr ι, Nat.card_eq_fintype_card, Fintype.card_fin] at hg
  refine ⟨_, _, ?_, ?_, hSG', hGA, normal_of_le hg.1 hSG' hGA, hg⟩
  · unfold affGens; rw [hT₀]; exact hgS
  · unfold affGens; rw [hT₀]; exact hgA

end Y

theorem compAff_L (hSL : SLTransIndepPairs) (hOQ : OuterQuotientSpec)
    {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))} (hout : OrbitOK G out)
    (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 1 ≤ e) {k : ℕ} (hk : 1 ≤ k)
    (hK : 3 ≤ Nat.card (GaloisField p e)) (ι : Fin n ≃ (Fin (k + 2) → GaloisField p e))
    (hS : ASL (GaloisField p e) (Fin (k + 2) → GaloisField p e) ≤ tr ι G)
    (hA : tr ι G ≤ AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) (o : Fin n) :
    ∃ S A : Subgroup (Perm (Fin n)), genGroup (affGens out k o).1 = S ∧
      genGroup (affGens out k o).2 = A ∧ S ≤ G ∧ G ≤ A ∧ (S.subgroupOf G).Normal ∧
      GoodPair S A n := by
  have : Finite (GaloisField p e) := inferInstance
  have h3 := exists_three_of_card hK
  have hnone : foundT out k o = none := by
    unfold foundT
    rw [List.find?_eq_none]
    intro T hT
    have hrej := compL_reject hSL hout hk h3 ι hS hA (bs := sseq (zrB out T o) o) (heads_card hout hT)
    unfold passY
    cases hi : indepB (lineB out) (sseq (zrB out T o) o) (k + 2)
    · simp
    · simp [hrej hi]
  have := compL_correct hSL hOQ hout p he hk hK ι hS hA
  unfold affGens
  rw [hnone]
  exact this
end GaloisGroups.E2E.Geometry
