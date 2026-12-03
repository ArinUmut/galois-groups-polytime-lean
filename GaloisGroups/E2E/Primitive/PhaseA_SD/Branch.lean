import Mathlib
import GaloisGroups.E2E.Primitive.PhaseA_SD.Aut
import GaloisGroups.E2E.Primitive.Spec

/-!
# Simple Diagonal (`SD`) Branch (`IsSDBranchAlg`)

Computable polynomial-time algorithm `phaseASDProg : BranchProg` for primitive Galois groups
of Simple Diagonal (`SD`) type:

1. **Threshold Landau (`b = n^4`)**: solves `|G| ≤ n^4` directly via `Core.landauLabP`.
2. **Combinatorial & Table Recovery**: calls `symOrbitalGraphsP` and `sdRelRecoverP` to obtain
   `T` (order `t ≥ 60`, nonabelian simple), `k > 2t`, and `ι : Fin n ≃ DiagSpace T k`
   certifying `sdNormalCore T k ≤ G' ≤ sdTop T k` via `sdRelRecoverP_sound` and
   `sd_auto_normal_of_primitive`.
3. **Generating Pair & Automorphism Computation (`sdAutP`)**: finds a generating pair `(t₁, t₂)`
   of `T`, enumerates `Aut(T)` in `O(t^4)` time, and deduplicates coset representatives `outReps`
   modulo `Inn(T)` (starting with `id`).
4. **Outer Quotient `G / N ≤ Out(T) × C_2`**: constructs `Out(T)`-separating trilinear `θ_out`
   (`O_gen` / `sdOGenSet`), `A_k`-invariant bilinear `θ_sgn` (`F_i` / `sdFoliationSet`),
   forms `R(X) = ∏_{q ∈ Out(T) × C_2} (X - (θ_out + λ θ_sgn)^q)` via `Core.labResP`, solves
   `Gal(R)` (`≤ N < 4 log₂ n`) via `Core.landauLabP`, and outputs generators of `G = GalLab f ℓ`.

Exports `SDAutData`, `sdAutP`, `sdAutP_spec`, `sdAutP_cost`, `sdPermFin`, `rightCoordStep`,
`sdNormalCoreGens`, `sdOGenOfAut`, `sdFoliationList`, `phaseASDProg`, and
`phaseASDProg_isSDBranchAlg` (also reusable by `PhaseA_TW_HC_CD` regime `CD-2`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators Polynomial GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core

/-! ## 1. Pure & Computable `Aut(T)`, Permutation, and Resolvent Builders -/

section SDBranchComputable
/-- Ordered strictly-increasing pairs `(l[i], l[j])` with `i < j`. -/
def pairsLT {α : Type*} (l : List α) : List (α × α) :=
  let rec go : List α → List (α × α)
    | [] => []
    | x :: xs => (xs.map (x, ·)) ++ go xs
  go l

/-- Coset representatives `Out(T) × C_2` in `Perm (Fin m)` with `1` at head (`index 0`). -/
def sdQuotientReps {m : ℕ} (rec : SDRecovery m) (outReps : List (Array (Fin rec.t))) :
    List (Perm (Fin m)) :=
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let hk := rec.hk
  let e0 : Fin rec.t := ⟨0, ht0⟩
  let swap01 : Perm (Fin rec.k) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  outReps.flatMap fun α =>
    [sdPermFin rec (fun _ => e0) α 1,
     sdPermFin rec (fun _ => e0) α swap01]

private def sdThetaOutE {m : ℕ} (rec : SDRecovery m) (t₁ t₂ : Fin rec.t)
    (wsO : List (ℤ × (Fin 3 → Fin m))) : SExpr m :=
  let idArr : Array (Fin rec.t) := ((List.finRange rec.t).map id).toArray
  comboMultilinearE m 3 wsO (sdOGenOfAut rec t₁ t₂ idArr)

private def sdThetaSgnE {m : ℕ} (rec : SDRecovery m)
    (wsF : List (ℤ × (Fin 2 → Fin m))) : SExpr m :=
  let sE : Fin rec.k → SExpr m := fun i =>
    comboMultilinearE m 2 wsF (sdFoliationList rec i)
  SExpr.prodE ((pairsLT (List.finRange rec.k)).map fun p =>
    SExpr.sub (sE p.1) (sE p.2))

private def sdThetaE {m : ℕ} (rec : SDRecovery m) (t₁ t₂ : Fin rec.t)
    (wsO : List (ℤ × (Fin 3 → Fin m))) (wsF : List (ℤ × (Fin 2 → Fin m))) (lam : ℤ) : SExpr m :=
  SExpr.add (sdThetaOutE rec t₁ t₂ wsO) (SExpr.mul (.const lam) (sdThetaSgnE rec wsF))

/-- **Simple Diagonal (`SD`) branch algorithm**:
computes labelled generators of any primitive Galois group of `SD` type in deterministic
polynomial time (without QRH).

Uncharged local steps:
* candidate table / permutation materialization (`sdNormalCoreGens`, `sdQuotientReps`, `sdOGenOfAut`,
  `sdFoliationList`, `pairsLT`, `comboMultilinearE`, `SExpr.toSLP`), all of size bounded by
  `poly(n)` and charged via `stepsLinP`;
* oracle work is carried by `Core.landauLabP`, `symOrbitalGraphsP`, `sdRelRecoverP`, `sdAutP`,
  `multilinearSepFamilyP`, `Core.labResP`, and `Core.landauLabP` on the `Out(T) × C_2` resolvent. -/
def phaseASDProg (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let n := f.natDegree
  match ← Core.landauLabP f a (n ^ 4) with
  | some gens => pure (some gens)
  | none =>
    let graphs ← symOrbitalGraphsP f a
    match ← sdRelRecoverP n graphs with
    | none => pure none
    | some rSD =>
      match ← sdAutP rSD with
      | none => pure none
      | some aut =>
        let oFam := aut.outReps.map (sdOGenOfAut rSD aut.t₁ aut.t₂)
        let pairsO := pairsLT oFam
        stepsLinP (n * rSD.k * rSD.t * aut.outReps.length + pairsO.length + 1)
        match ← multilinearSepFamilyP f a 3 aut.outReps.length pairsO with
        | none => pure none
        | some wsO =>
          let fFam := (List.finRange rSD.k).map (sdFoliationList rSD)
          let pairsF := pairsLT fFam
          stepsLinP (n * rSD.t * rSD.k + pairsF.length + 1)
          match ← multilinearSepFamilyP f a 2 rSD.k pairsF with
          | none => pure none
          | some wsF =>
            let qReps := sdQuotientReps rSD aut.outReps
            let N := qReps.length
            if _hN : 0 < N then
              let res ← ((List.range (N * N + 1)).map (fun i : ℕ => ((i : ℤ) + 1))).foldlM
                (fun acc lam =>
                  match acc with
                  | some _ => pure acc
                  | none => do
                    let θ := (sdThetaE rSD aut.t₁ aut.t₂ wsO wsF lam).toSLP
                    let E : Fin N → SLP n := fun q => θ.relabel (qReps.get q)
                    match ← Core.labResP f a N E with
                    | none => pure none
                    | some (R, b) =>
                      match ← Core.landauLabP R b N with
                      | none => pure none
                      | some els =>
                        if hR : 0 < R.natDegree then
                          let qEls := els.map fun σ =>
                            qReps.getD (σ ⟨0, hR⟩).1 1
                          pure (some (sdNormalCoreGens rSD aut.t₁ aut.t₂ ++ qEls))
                        else pure none) none
              pure res
            else pure none


section ComputabilityChecks

#assert_computable pairsLT sdQuotientReps phaseASDProg

end ComputabilityChecks

end SDBranchComputable

/-! ## 4. Branch Correctness, Polynomial Cost, and `IsSDBranchAlg` -/

noncomputable section SDBranchProofs

open GaloisGroups.E2E GaloisGroups.E2E.Core Polynomial Equiv

private theorem mem_pairsLT_iff {α : Type*} :
    ∀ (l : List α) (p : α × α), p ∈ pairsLT l ↔
      ∃ (i j : Fin l.length), i < j ∧ p = (l.get i, l.get j)
  | [], _ => by simp [pairsLT, pairsLT.go]
  | x :: xs, p => by
    change p ∈ (xs.map (x, ·)) ++ pairsLT xs ↔ _
    rw [List.mem_append, List.mem_map, mem_pairsLT_iff xs p]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨i, j, hij, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
        exact ⟨⟨0, by simp⟩, ⟨j + 1, by simp; omega⟩, Nat.zero_lt_succ _, rfl⟩
      · exact ⟨i.succ, j.succ, Nat.succ_lt_succ hij, rfl⟩
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, rfl⟩
      rcases i with _ | i
      · rcases j with _ | j
        · exact absurd hij (Nat.lt_irrefl 0)
        · left; exact ⟨xs.get ⟨j, by simpa using Nat.lt_of_succ_lt_succ hj⟩, List.get_mem _ _, rfl⟩
      · rcases j with _ | j
        · exact absurd hij (Nat.not_lt_zero _)
        · right
          exact ⟨⟨i, by simpa using Nat.lt_of_succ_lt_succ hi⟩,
            ⟨j, by simpa using Nat.lt_of_succ_lt_succ hj⟩, Nat.succ_lt_succ_iff.1 hij, rfl⟩

private theorem nodup_pairsLT {α : Type*} {l : List α} (hnd : l.Nodup) : (pairsLT l).Nodup := by
  induction l with
  | nil => simp [pairsLT, pairsLT.go]
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.1 hnd).1
    have hxs : xs.Nodup := (List.nodup_cons.1 hnd).2
    change ((xs.map (x, ·)) ++ pairsLT xs).Nodup
    refine List.nodup_append.2 ⟨hxs.map fun a b h => (Prod.mk.inj h).2, ih hxs, ?_⟩
    intro p₁ hp1 p₂ hp2 heq
    subst heq
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp1
    obtain ⟨i, j, -, hxy⟩ := (mem_pairsLT_iff xs _).1 hp2
    have hxeq : x = xs.get i := congrArg Prod.fst hxy
    exact hx (hxeq ▸ List.get_mem xs i)

private theorem mem_pairsLT_finRange {k : ℕ} (p : Fin k × Fin k) :
    p ∈ pairsLT (List.finRange k) ↔ p.1 < p.2 := by
  rw [mem_pairsLT_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩; simpa using hij
  · intro hij
    exact ⟨⟨p.1.1, by simp⟩, ⟨p.2.1, by simp⟩, hij, by ext <;> simp⟩

private theorem prod_pairsLT_adj_swap {k : ℕ} (g : Fin k → ℂ) {a b : Fin k}
    (hba : b.1 = a.1 + 1) :
    (∏ p ∈ (pairsLT (List.finRange k)).toFinset, (g (Equiv.swap a b p.1) - g (Equiv.swap a b p.2))) =
      -(∏ p ∈ (pairsLT (List.finRange k)).toFinset, (g p.1 - g p.2)) := by
  classical
  let S : Finset (Fin k × Fin k) := (pairsLT (List.finRange k)).toFinset
  have hS : ∀ p : Fin k × Fin k, p ∈ S ↔ p.1 < p.2 := fun p => by
    simp only [S, List.mem_toFinset, mem_pairsLT_finRange]
  have hlt : a < b := Fin.lt_def.2 (by omega)
  have hab_mem : (a, b) ∈ S := (hS (a, b)).2 hlt
  have hsplit : ∀ f : Fin k × Fin k → ℂ,
      (∏ p ∈ S, f p) = f (a, b) * ∏ p ∈ S.erase (a, b), f p := fun f =>
    (Finset.mul_prod_erase S f hab_mem).symm
  rw [hsplit, hsplit]
  have hhead : g (Equiv.swap a b a) - g (Equiv.swap a b b) = -(g a - g b) := by
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  rw [hhead, neg_mul]
  dsimp only
  congr 1
  congr 1
  let τ := Equiv.swap a b
  have hτ_ord : ∀ p ∈ S.erase (a, b), τ p.1 < τ p.2 := by
    intro p hp
    rw [Finset.mem_erase, hS] at hp
    rcases hp with ⟨hne, hp⟩
    have h12 : p.1.1 < p.2.1 := hp
    have hne_ba : b ≠ a := fun h => by subst h; omega
    change (τ p.1).1 < (τ p.2).1
    by_cases h1a : p.1 = a <;> by_cases h1b : p.1 = b <;>
      by_cases h2a : p.2 = a <;> by_cases h2b : p.2 = b
    all_goals simp only [τ, Equiv.swap_apply_def, h1a, h1b, h2a, h2b, ↓reduceIte]
    all_goals try exact absurd (Prod.ext h1a h2b) hne
    all_goals simp only [hne_ba, ↓reduceIte, Fin.ext_iff] at h1a h1b h2a h2b ⊢
    all_goals omega
  apply Finset.prod_bij (fun (p : Fin k × Fin k) _ => (τ p.1, τ p.2))
  · intro p hp
    refine Finset.mem_erase.2 ⟨fun heq => ?_, (hS _).2 (hτ_ord p hp)⟩
    have h1 : p.1 = b := τ.injective ((congrArg Prod.fst heq).trans (Equiv.swap_apply_right a b).symm)
    have h2 : p.2 = a := τ.injective ((congrArg Prod.snd heq).trans (Equiv.swap_apply_left a b).symm)
    rw [Finset.mem_erase, hS] at hp
    have : p.1 < p.2 := hp.2
    omega
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (τ.injective (congrArg Prod.fst heq)) (τ.injective (congrArg Prod.snd heq))
  · intro q hq
    refine ⟨(τ q.1, τ q.2), Finset.mem_erase.2 ⟨fun heq => ?_, (hS _).2 ?_⟩, ?_⟩
    · have h1 : q.1 = b := τ.injective ((congrArg Prod.fst heq).trans (Equiv.swap_apply_right a b).symm)
      have h2 : q.2 = a := τ.injective ((congrArg Prod.snd heq).trans (Equiv.swap_apply_left a b).symm)
      rw [Finset.mem_erase, hS] at hq
      have : q.1 < q.2 := hq.2
      omega
    · exact hτ_ord q hq
    · ext <;> simp [τ]
  · intro p _; rfl

private theorem prod_pairsLT_swap {k : ℕ} {a b : Fin k} (hab : a ≠ b) (g : Fin k → ℂ) :
    (∏ p ∈ (pairsLT (List.finRange k)).toFinset, (g (Equiv.swap a b p.1) - g (Equiv.swap a b p.2))) =
      -(∏ p ∈ (pairsLT (List.finRange k)).toFinset, (g p.1 - g p.2)) := by
  wlog hlt : a < b generalizing a b
  · exact Equiv.swap_comm a b ▸ this hab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  have hdiff : ∀ d : ℕ, ∀ a b : Fin k, a < b → b.1 - a.1 = d → ∀ g : Fin k → ℂ,
      (∏ p ∈ (pairsLT (List.finRange k)).toFinset, (g (Equiv.swap a b p.1) - g (Equiv.swap a b p.2))) =
        -(∏ p ∈ (pairsLT (List.finRange k)).toFinset, (g p.1 - g p.2)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b hab' hd g'
      rcases le_or_gt (b.1 - a.1) 1 with h1 | h1
      · have hba : b.1 = a.1 + 1 := by have : a.1 < b.1 := hab'; omega
        exact prod_pairsLT_adj_swap g' hba
      · let c : Fin k := ⟨a.1 + 1, by omega⟩
        have hac : a < c := Fin.lt_def.2 (by simp [c])
        have hcb : c < b := Fin.lt_def.2 (by simp [c]; omega)
        have hswap_eq : Equiv.swap a b = Equiv.swap a c * Equiv.swap c b * Equiv.swap a c := by
          ext x
          have hne_ac : a ≠ c := ne_of_lt hac
          have hne_cb : c ≠ b := ne_of_lt hcb
          have hne_ab : a ≠ b := ne_of_lt hab'
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
          split_ifs <;> subst_vars <;> simp_all
        have hcomp : ∀ (σ₁ σ₂ : Perm (Fin k)) (g₀ : Fin k → ℂ),
            (fun i => g₀ ((σ₁ * σ₂) i)) = (fun i => (g₀ ∘ σ₁) (σ₂ i)) := fun _ _ _ => rfl
        rw [hswap_eq]
        have s1 := ih (c.1 - a.1) (by simp [c]; omega) a c hac rfl (fun i => g' ((Equiv.swap a c * Equiv.swap c b) i))
        have s2 := ih (b.1 - c.1) (by simp [c]; omega) c b hcb rfl (fun i => g' (Equiv.swap a c i))
        have s3 := ih (c.1 - a.1) (by simp [c]; omega) a c hac rfl g'
        have s2' : (∏ p ∈ (pairsLT (List.finRange k)).toFinset,
            (g' ((Equiv.swap a c * Equiv.swap c b) p.1) - g' ((Equiv.swap a c * Equiv.swap c b) p.2))) =
            -(∏ p ∈ (pairsLT (List.finRange k)).toFinset, (g' (Equiv.swap a c p.1) - g' (Equiv.swap a c p.2))) := by
          simpa [Equiv.Perm.mul_apply] using s2
        simpa [Equiv.Perm.mul_apply] using s1.trans (by rw [s2', neg_neg]; exact s3)
  exact hdiff (b.1 - a.1) a b hlt rfl g

private theorem prod_pairsLT_perm {k : ℕ} (σ : Perm (Fin k)) (g : Fin k → ℂ) :
    (∏ p ∈ (pairsLT (List.finRange k)).toFinset, (g (σ p.1) - g (σ p.2))) =
      (Equiv.Perm.sign σ : ℂ) * ∏ p ∈ (pairsLT (List.finRange k)).toFinset, (g p.1 - g p.2) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing g with
  | one => simp
  | swap_mul σ a b hab ih =>
    have hs := prod_pairsLT_swap hab g
    have ih' := ih (fun i => g (Equiv.swap a b i))
    have hmul : (fun p : Fin k × Fin k => g ((Equiv.swap a b * σ) p.1) - g ((Equiv.swap a b * σ) p.2)) =
        fun p => g (Equiv.swap a b (σ p.1)) - g (Equiv.swap a b (σ p.2)) := by
      ext p; simp [Equiv.Perm.mul_apply]
    rw [hmul, ih', hs, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
    simp

private theorem prod_pairsLT_eq_finset {k : ℕ} (h : Fin k × Fin k → ℂ) :
    ((pairsLT (List.finRange k)).map h).prod =
      ∏ p ∈ (pairsLT (List.finRange k)).toFinset, h p := by
  rw [← List.prod_toFinset _ (nodup_pairsLT (List.nodup_finRange k))]
private theorem eval_relabel_comboMultilinearE {n d : ℕ}
    (ws : List (ℤ × (Fin d → Fin n))) {S₁ S₂ : List (Fin d → Fin n)}
    (hnd₁ : S₁.Nodup) (hnd₂ : S₂.Nodup) (π : Perm (Fin n))
    (hmap : ∀ u : Fin d → Fin n, u ∈ S₁ ↔ (fun j => π (u j)) ∈ S₂) (x : Fin n → ℂ) :
    ((comboMultilinearE n d ws S₁).toSLP.relabel π).eval x =
      (comboMultilinearE n d ws S₂).toSLP.eval x := by
  change ((comboMultilinearSLP n d ws S₁).relabel π).eval x = (comboMultilinearSLP n d ws S₂).eval x
  rw [SLP.eval_relabel, eval_comboMultilinearSLP_nodup ws hnd₁, eval_comboMultilinearSLP_nodup ws hnd₂]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  congr 1
  let eπ : (Fin d → Fin n) ≃ (Fin d → Fin n) :=
    ⟨fun u j => π (u j), fun u j => π⁻¹ (u j),
      fun u => funext fun j => π.symm_apply_apply (u j),
      fun u => funext fun j => π.apply_symm_apply (u j)⟩
  refine Finset.sum_bij (fun u _ => eπ u) ?_ ?_ ?_ ?_
  · intro u hu; rw [List.mem_toFinset] at hu ⊢; exact (hmap u).1 hu
  · intro u₁ _ u₂ _ h; exact eπ.injective h
  · intro v hv
    rw [List.mem_toFinset] at hv
    refine ⟨eπ.symm v, List.mem_toFinset.2 ((hmap _).2 ?_), eπ.apply_symm_apply v⟩
    simpa [eπ] using hv
  · intro u _; rfl

private theorem sdQuotientReps_length {m : ℕ} (rec : SDRecovery m)
    (outReps : List (Array (Fin rec.t))) :
    (sdQuotientReps rec outReps).length = 2 * outReps.length := by
  induction outReps with
  | nil => simp [sdQuotientReps]
  | cons α rest ih =>
    change ([_, _] ++ sdQuotientReps rec rest).length = 2 * (rest.length + 1)
    rw [List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem sdQuotientReps_get {m : ℕ} (rec : SDRecovery m)
    (outReps : List (Array (Fin rec.t))) (q : Fin (sdQuotientReps rec outReps).length) :
    let ht0 : 0 < rec.t := by have := rec.ht; omega
    let e0 : Fin rec.t := ⟨0, ht0⟩
    have hk : 5 ≤ rec.k := rec.hk
    let swap01 : Perm (Fin rec.k) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    let i : Fin outReps.length := ⟨q.1 / 2, by have := sdQuotientReps_length rec outReps; omega⟩
    let b : Bool := (q.1 % 2 == 1)
    (sdQuotientReps rec outReps).get q =
      sdPermFin rec (fun _ => e0) (outReps.get i) (if b then swap01 else 1) := by
  induction outReps with
  | nil => exact Fin.elim0 (Fin.cast (by simp [sdQuotientReps]) q)
  | cons α rest ih =>
    rcases q with ⟨qn, hq⟩
    have hrest := sdQuotientReps_length rec rest
    have hq' : qn < 2 + (sdQuotientReps rec rest).length := by
      rw [sdQuotientReps_length] at hq
      simp only [List.length_cons] at hq
      omega
    rcases qn with _ | _ | qn'
    · simp [sdQuotientReps]
    · simp [sdQuotientReps]
    · have ihq := ih ⟨qn', by omega⟩
      have hdiv : (qn' + 2) / 2 = qn' / 2 + 1 := by omega
      have hmod : (qn' + 2) % 2 = qn' % 2 := by omega
      change (([_, _] ++ sdQuotientReps rec rest).get ⟨qn' + 2, _⟩) = _
      rw [List.get_eq_getElem, List.getElem_append_right (by simp)]
      simpa [hdiv, hmod, List.get_eq_getElem] using ihq

private theorem sdQuotientReps_mem {m : ℕ} (rec : SDRecovery m)
    (outReps : List (Array (Fin rec.t))) (i : Fin outReps.length) (b : Bool) :
    let q : Fin (sdQuotientReps rec outReps).length :=
      ⟨2 * i.1 + (if b then 1 else 0), by
        rw [sdQuotientReps_length]
        have hb : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
        omega⟩
    q.1 / 2 = i.1 ∧ (q.1 % 2 == 1) = b := by
  cases b
  · refine ⟨by simp, by simp⟩
  · dsimp only
    refine ⟨by simp; omega, by simp⟩

private theorem sdQuotientReps_head_eq_one {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    {outReps : List (Array (Fin rec.t))}
    (hhead : outReps.head? = some ((List.finRange rec.t).map id).toArray)
    (hpos : 0 < (sdQuotientReps rec outReps).length) :
    (sdQuotientReps rec outReps).get ⟨0, hpos⟩ = 1 := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let idArr : Array (Fin rec.t) := ((List.finRange rec.t).map id).toArray
  have hget0 : outReps.get ⟨0, by rw [sdQuotientReps_length] at hpos; omega⟩ = idArr := by
    cases outReps with
    | nil => cases hhead
    | cons a l =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead; rfl
  have hspec := sdQuotientReps_get rec outReps ⟨0, hpos⟩
  simp only [Nat.zero_div, Nat.zero_mod, beq_iff_eq, zero_ne_one, ↓reduceIte] at hspec
  rw [hget0] at hspec
  have hid := (idArr_isAutArray ht0 rec.mulT).1
  have hid_aut : hid.toMulAut htab = MulEquiv.refl (SDCarrier rec.t) :=
    MulEquiv.ext fun x => SDCarrier.ext ((idArr_isAutArray ht0 rec.mulT).2 x.1)
  apply (permCongrHom ι).injective
  rw [map_one, hspec]
  change ι.permCongr (sdPermFin rec _ idArr 1) = 1
  rw [sdPermFin_eq_sdPerm rec htab hbij _ idArr hid 1, hid_aut]
  ext q
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply]
    congr 1; funext u
    rw [show (⟨⟨0, ht0⟩⟩ : SDCarrier rec.t) = 1 from rfl, one_mul, inv_one, Perm.one_apply]
private theorem coset_of_sdTop {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    (aut : SDAutData rec.t)
    (hgen : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      Subgroup.closure ({⟨aut.t₁⟩, ⟨aut.t₂⟩} : Set (SDCarrier rec.t)) = ⊤)
    (hreps : let ht0 : 0 < rec.t := by have := rec.ht; omega
      let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
      ∀ β : MulAut (SDCarrier rec.t), ∃ arr ∈ aut.outReps, ∃ h : IsAutArray ht0 rec.mulT arr,
        (QuotientGroup.mk (h.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) =
          QuotientGroup.mk β)
    (huniq : let ht0 : 0 < rec.t := by have := rec.ht; omega
      let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
      ∀ i j : Fin aut.outReps.length, i ≠ j →
        ∀ (hi : IsAutArray ht0 rec.mulT (aut.outReps.get i))
          (hj : IsAutArray ht0 rec.mulT (aut.outReps.get j)),
          (QuotientGroup.mk (hi.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) ≠
            QuotientGroup.mk (hj.toMulAut htab))
    (hout_all : ∀ arr ∈ aut.outReps, IsAutArray (by have := rec.ht; omega) rec.mulT arr)
    {g : Perm (Fin m)}
    (hg : let _ := sdGroupOfTable rec.t (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 59) rec.ht) rec.mulT rec.invT htab
      (rec.diagEquiv htab hbij).permCongr g ∈ sdTop (SDCarrier rec.t) rec.k) :
    let _ := sdGroupOfTable rec.t (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 59) rec.ht) rec.mulT rec.invT htab
    let ι := rec.diagEquiv htab hbij
    ∃! q : Fin (sdQuotientReps rec aut.outReps).length,
      (ι.permCongr ((sdQuotientReps rec aut.outReps).get q))⁻¹ * (ι.permCongr g) ∈
        sdNormalCore (SDCarrier rec.t) rec.k := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let e0 : Fin rec.t := ⟨0, ht0⟩
  let swap01 : Perm (Fin rec.k) := Equiv.swap ⟨0, by have := rec.hk; omega⟩ ⟨1, by have := rec.hk; omega⟩
  have hnt : Nontrivial (SDCarrier rec.t) := by
    rw [← Finite.one_lt_card_iff_nontrivial, Nat.card_eq_fintype_card]
    have ht := rec.ht
    change 1 < Fintype.card (SDCarrier rec.t)
    have hfc : Fintype.card (SDCarrier rec.t) = rec.t := by
      rw [Fintype.card_congr (Equiv.mk SDCarrier.val SDCarrier.mk (fun ⟨_⟩ => rfl) (fun _ => rfl)), Fintype.card_fin]
    omega
  obtain ⟨s, β, τ, hgt⟩ := hg
  obtain ⟨arr, harr_mem, hα, hq_mk⟩ := hreps β
  obtain ⟨i_nat, hi_lt, hi_eq⟩ := List.mem_iff_getElem.1 harr_mem
  let i : Fin aut.outReps.length := ⟨i_nat, hi_lt⟩
  have hαi : IsAutArray ht0 rec.mulT (aut.outReps.get i) := hout_all _ (List.get_mem _ i)
  have hq_eq : (QuotientGroup.mk (hαi.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) =
      QuotientGroup.mk β := by
    have : hαi.toMulAut htab = hα.toMulAut htab :=
      MulEquiv.ext fun x => SDCarrier.ext (by
        subst hi_eq; rfl)
    rwa [this]
  have hinn : (hαi.toMulAut htab)⁻¹ * β ∈ innAut (SDCarrier rec.t) := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq_eq, inv_mul_cancel]
  obtain ⟨d, hd⟩ := hinn
  have hβ_eq : β = hαi.toMulAut htab * innAutHom (SDCarrier rec.t) d := by
    rw [hd]; group
  let b : Bool := decide (Equiv.Perm.sign τ = -1)
  let q : Fin (sdQuotientReps rec aut.outReps).length :=
    ⟨2 * i.1 + (if b then 1 else 0), by
      rw [sdQuotientReps_length]; cases b <;> simp <;> omega⟩
  have hqm := sdQuotientReps_mem rec aut.outReps i b
  have hq_rep : (sdQuotientReps rec aut.outReps).get q =
      sdPermFin rec (fun _ => e0) (aut.outReps.get i) (if b then swap01 else 1) := by
    have hs := sdQuotientReps_get rec aut.outReps q
    dsimp only at hs hqm
    have hi_fin : (⟨q.1 / 2, by have := sdQuotientReps_length rec aut.outReps; omega⟩ : Fin aut.outReps.length) = i :=
      Fin.ext hqm.1
    rw [hs, hqm.2]
    congr 2
  have hperm_r : ι.permCongr ((sdQuotientReps rec aut.outReps).get q) =
      sdPerm (fun _ => 1) (hαi.toMulAut htab) (if b then swap01 else 1) := by
    rw [hq_rep, sdPermFin_eq_sdPerm rec htab hbij _ (aut.outReps.get i) hαi]
    congr 1
  have hτ_alt : (if b then swap01 else 1)⁻¹ * τ ∈ alternatingGroup (Fin rec.k) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    have hsw : Equiv.Perm.sign swap01 = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
    cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte, inv_one, one_mul]
      have hs1 : Equiv.Perm.sign τ ≠ -1 := fun h => by simp [b, h] at hb
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
      · exact h1
      · exact absurd h1 hs1
    · simp only [↓reduceIte, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hsw]
      have hs1 : Equiv.Perm.sign τ = -1 := by simpa [b] using hb
      rw [hs1]; norm_num
  have hmem_core : (ι.permCongr ((sdQuotientReps rec aut.outReps).get q))⁻¹ * (ι.permCongr g) ∈
      sdNormalCore (SDCarrier rec.t) rec.k := by
    rw [hperm_r, hgt, sdPerm_inv, sdPerm_mul]
    have hφ_eq : β.trans (hαi.toMulAut htab).symm = innAutHom (SDCarrier rec.t) d := by
      change (hαi.toMulAut htab)⁻¹ * β = innAutHom (SDCarrier rec.t) d
      rw [hβ_eq]; group
    rw [hφ_eq]
    change sdPerm _ (innAutHom (SDCarrier rec.t) d) _ ∈ _
    rw [show innAutHom (SDCarrier rec.t) d = MulEquiv.refl _ * innAutHom (SDCarrier rec.t) d from (one_mul _).symm,
      sdPerm_comp_innAut]
    exact ⟨_, _, hτ_alt, rfl⟩
  refine ⟨q, hmem_core, fun q' hq' => ?_⟩
  have hdiff : (ι.permCongr ((sdQuotientReps rec aut.outReps).get q'))⁻¹ *
      (ι.permCongr ((sdQuotientReps rec aut.outReps).get q)) ∈ sdNormalCore (SDCarrier rec.t) rec.k := by
    have h1 := (sdNormalCore (SDCarrier rec.t) rec.k).mul_mem hq'
      ((sdNormalCore (SDCarrier rec.t) rec.k).inv_mem hmem_core)
    dsimp only [ι] at h1 ⊢
    simpa [mul_assoc] using h1
  have hq'_spec := sdQuotientReps_get rec aut.outReps q'
  set i' : Fin aut.outReps.length := ⟨q'.1 / 2, by have := sdQuotientReps_length rec aut.outReps; omega⟩
  set b' : Bool := (q'.1 % 2 == 1)
  have hαi' : IsAutArray ht0 rec.mulT (aut.outReps.get i') := hout_all _ (List.get_mem _ i')
  have hperm_r' : ι.permCongr ((sdQuotientReps rec aut.outReps).get q') =
      sdPerm (fun _ => 1) (hαi'.toMulAut htab) (if b' then swap01 else 1) := by
    rw [hq'_spec, sdPermFin_eq_sdPerm rec htab hbij _ (aut.outReps.get i') hαi']
    congr 1
  rw [hperm_r', hperm_r, sdPerm_inv, sdPerm_mul] at hdiff
  obtain ⟨t_c, τ_c, hτ_c, hdiff_eq⟩ := hdiff
  have hτ_eq := sdPerm_eq_sdPerm_perm_eq (by have := rec.hk; omega : 3 ≤ rec.k) hdiff_eq
  have hb_eq : b' = b := by
    have hsgn := congrArg Equiv.Perm.sign hτ_eq
    have hτc_sgn : Equiv.Perm.sign τ_c = 1 := Equiv.Perm.mem_alternatingGroup.1 hτ_c
    have hsw : Equiv.Perm.sign swap01 = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
    cases hb1 : b' <;> cases hb2 : b <;> simp [hb1, hb2, hsw, hτc_sgn] at hsgn ⊢
  have hi_eq' : i' = i := by
    by_contra hine
    let r₁ := sdPerm (fun _ => (1 : SDCarrier rec.t)) (hαi.toMulAut htab) (if b then swap01 else 1)
    let r₂ := sdPerm (fun _ => (1 : SDCarrier rec.t)) (hαi'.toMulAut htab) (if b' then swap01 else 1)
    let n_c := sdPerm t_c (MulEquiv.refl (SDCarrier rec.t)) τ_c
    have hr_rel : r₁ = r₂ * n_c := by
      have hdiff_eq' : r₂⁻¹ * r₁ = n_c := by
        dsimp only [r₁, r₂, n_c]
        rw [← hdiff_eq, sdPerm_inv, sdPerm_mul]
      exact eq_mul_of_inv_mul_eq hdiff_eq'
    have hset1 : sdOGenSet (SDCarrier rec.t) rec.k ⟨aut.t₁⟩ ⟨aut.t₂⟩ (hαi'.toMulAut htab) =
        sdOGenSet (SDCarrier rec.t) rec.k ⟨aut.t₁⟩ ⟨aut.t₂⟩ (hαi.toMulAut htab) := by
      ext v
      have hp_r2 : ∀ w : Fin 3 → DiagSpace (SDCarrier rec.t) rec.k,
          w ∈ sdOGenSet (SDCarrier rec.t) rec.k ⟨aut.t₁⟩ ⟨aut.t₂⟩ (hαi'.toMulAut htab) ↔
          (fun a => r₂⁻¹ (w a)) ∈ sdOGenSet (SDCarrier rec.t) rec.k ⟨aut.t₁⟩ ⟨aut.t₂⟩ 1 := fun w => by
        have h := sd_perm_sdOGenSet (⟨aut.t₁⟩ : SDCarrier rec.t) ⟨aut.t₂⟩ (1 : MulAut (SDCarrier rec.t))
          (hαi'.toMulAut htab) (fun _ => 1) (if b' then swap01 else 1) (fun a => r₂⁻¹ (w a))
        simpa [r₂, mul_one] using h
      have hp_r1 : ∀ w : Fin 3 → DiagSpace (SDCarrier rec.t) rec.k,
          w ∈ sdOGenSet (SDCarrier rec.t) rec.k ⟨aut.t₁⟩ ⟨aut.t₂⟩ (hαi.toMulAut htab) ↔
          (fun a => r₁⁻¹ (w a)) ∈ sdOGenSet (SDCarrier rec.t) rec.k ⟨aut.t₁⟩ ⟨aut.t₂⟩ 1 := fun w => by
        have h := sd_perm_sdOGenSet (⟨aut.t₁⟩ : SDCarrier rec.t) ⟨aut.t₂⟩ (1 : MulAut (SDCarrier rec.t))
          (hαi.toMulAut htab) (fun _ => 1) (if b then swap01 else 1) (fun a => r₁⁻¹ (w a))
        simpa [r₁, mul_one] using h
      have hp_nc : ∀ w : Fin 3 → DiagSpace (SDCarrier rec.t) rec.k,
          (fun a => n_c (w a)) ∈ sdOGenSet (SDCarrier rec.t) rec.k ⟨aut.t₁⟩ ⟨aut.t₂⟩ 1 ↔
          w ∈ sdOGenSet (SDCarrier rec.t) rec.k ⟨aut.t₁⟩ ⟨aut.t₂⟩ 1 := fun w => by
        have h := sd_perm_sdOGenSet (⟨aut.t₁⟩ : SDCarrier rec.t) ⟨aut.t₂⟩ (1 : MulAut (SDCarrier rec.t))
          (MulEquiv.refl (SDCarrier rec.t)) t_c τ_c w
        rw [mul_one] at h
        exact h
      rw [hp_r2, hp_r1, ← hp_nc (fun a => r₁⁻¹ (v a))]
      have hcomp_v : (fun a => n_c (r₁⁻¹ (v a))) = (fun a => r₂⁻¹ (v a)) := by
        funext a; have := congrArg (fun p : Perm (DiagSpace (SDCarrier rec.t) rec.k) => p (v a))
          (show n_c * r₁⁻¹ = r₂⁻¹ by rw [hr_rel]; group)
        exact this
      rw [hcomp_v]
    exact absurd ((sd_stab_sdOGenSet_eq (by have := rec.hk; omega) hgen (hαi'.toMulAut htab)
      (hαi.toMulAut htab)).1 hset1) (huniq i' i hine hαi' hαi)
  ext
  have hq_val : q.1 = 2 * i.1 + (if b then 1 else 0) := rfl
  have hq'_arith : q'.1 = 2 * i'.1 + q'.1 % 2 := (Nat.div_add_mod q'.1 2).symm
  have hi'_val : i'.1 = q'.1 / 2 := rfl
  have hmod_eq : q'.1 % 2 = (if b then 1 else 0) := by
    have : (q'.1 % 2 == 1) = b := hb_eq
    cases hb : b
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne, ne_eq] at this ⊢
      have := Nat.mod_two_eq_zero_or_one q'.1
      omega
    · simp only [hb, ↓reduceIte, beq_iff_eq] at this ⊢
      exact this
  have hi_val : i'.1 = i.1 := congrArg Fin.val hi_eq'
  omega
private theorem eval_sdThetaOutE_relabel {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    (t₁ t₂ : Fin rec.t) (wsO : List (ℤ × (Fin 3 → Fin m)))
    (α : Array (Fin rec.t)) (hα : IsAutArray (by have := rec.ht; omega) rec.mulT α)
    (s : Fin rec.k → (let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab; SDCarrier rec.t))
    (τ : Perm (Fin rec.k)) (r : Perm (Fin m))
    (hr : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      (rec.diagEquiv htab hbij).permCongr r = sdPerm s (hα.toMulAut htab) τ)
    (x : Fin m → ℂ) :
    ((sdThetaOutE rec t₁ t₂ wsO).toSLP.relabel r).eval x =
      (comboMultilinearE m 3 wsO (sdOGenOfAut rec t₁ t₂ α)).toSLP.eval x := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let idArr : Array (Fin rec.t) := ((List.finRange rec.t).map id).toArray
  have hid := (idArr_isAutArray ht0 rec.mulT).1
  have hid_aut : hid.toMulAut htab = MulEquiv.refl (SDCarrier rec.t) :=
    MulEquiv.ext fun z => SDCarrier.ext ((idArr_isAutArray ht0 rec.mulT).2 z.1)
  have hspec0 := sdOGenOfAut_spec rec htab hbij t₁ t₂ idArr hid
  have hspecα := sdOGenOfAut_spec rec htab hbij t₁ t₂ α hα
  refine eval_relabel_comboMultilinearE wsO hspec0.1 hspecα.1 r (fun u => ?_) x
  rw [hspec0.2.2 u, hspecα.2.2 (fun j => r (u j)), hid_aut]
  have hperm_eq : (fun j => ι (r (u j))) = fun j => (ι.permCongr r) (ι (u j)) := by
    funext j; simp
  rw [hperm_eq, hr]
  have hsd := sd_perm_sdOGenSet (⟨t₁⟩ : SDCarrier rec.t) ⟨t₂⟩ (1 : MulAut (SDCarrier rec.t))
    (hα.toMulAut htab) s τ (fun j => ι (u j))
  rw [mul_one] at hsd
  exact hsd.symm

private theorem eval_sdThetaSgnE_relabel {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    (wsF : List (ℤ × (Fin 2 → Fin m)))
    (s : Fin rec.k → (let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab; SDCarrier rec.t))
    (φ : (let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab; MulAut (SDCarrier rec.t)))
    (τ : Perm (Fin rec.k)) (r : Perm (Fin m))
    (hr : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      (rec.diagEquiv htab hbij).permCongr r = sdPerm s φ τ)
    (x : Fin m → ℂ) :
    ((sdThetaSgnE rec wsF).toSLP.relabel r).eval x =
      (Equiv.Perm.sign τ : ℂ) * (sdThetaSgnE rec wsF).toSLP.eval x := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let sE : Fin rec.k → SExpr m := fun i => comboMultilinearE m 2 wsF (sdFoliationList rec i)
  have hsE_rel : ∀ i : Fin rec.k,
      (sE i).toSLP.eval (x ∘ r) = (sE (τ i)).toSLP.eval x := fun i => by
    have hsi := sdFoliationList_spec rec htab hbij i
    have hsti := sdFoliationList_spec rec htab hbij (τ i)
    rw [← SLP.eval_relabel]
    refine eval_relabel_comboMultilinearE wsF hsi.1 hsti.1 r (fun u => ?_) x
    rw [hsi.2.2 u, hsti.2.2 (fun j => r (u j))]
    have hperm_eq : (fun j => ι (r (u j))) = fun j => (ι.permCongr r) (ι (u j)) := by
      funext j; simp
    rw [hperm_eq, hr]
    exact (sd_perm_sdFoliationSet s φ τ i (fun j => ι (u j))).symm
  rw [SLP.eval_relabel, SExpr.eval_toSLP, SExpr.eval_toSLP]
  unfold sdThetaSgnE
  rw [SExpr.eval_prodE, SExpr.eval_prodE, List.map_map, List.map_map]
  simp only [Function.comp_def, SExpr.eval, ← SExpr.eval_toSLP]
  have h1 : ((pairsLT (List.finRange rec.k)).map fun p : Fin rec.k × Fin rec.k =>
      (sE p.1).toSLP.eval (fun z => x (r z)) - (sE p.2).toSLP.eval (fun z => x (r z))) =
      (pairsLT (List.finRange rec.k)).map fun p : Fin rec.k × Fin rec.k =>
        (sE (τ p.1)).toSLP.eval x - (sE (τ p.2)).toSLP.eval x := by
    refine List.map_congr_left fun p _ => by
      change (sE p.1).toSLP.eval (x ∘ r) - (sE p.2).toSLP.eval (x ∘ r) = _
      rw [hsE_rel p.1, hsE_rel p.2]
  dsimp only [sE] at h1
  rw [h1]
  change (List.map (fun p : Fin rec.k × Fin rec.k => (sE (τ p.1)).toSLP.eval x - (sE (τ p.2)).toSLP.eval x)
    (pairsLT (List.finRange rec.k))).prod = _
  rw [prod_pairsLT_eq_finset, prod_pairsLT_eq_finset]
  exact prod_pairsLT_perm τ (fun i => (sE i).toSLP.eval x)

private theorem eval_sdThetaE_relabel_core {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    (t₁ t₂ : Fin rec.t) (wsO : List (ℤ × (Fin 3 → Fin m))) (wsF : List (ℤ × (Fin 2 → Fin m)))
    (lam : ℤ) {r : Perm (Fin m)}
    (hr : let _ := sdGroupOfTable rec.t (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 59) rec.ht) rec.mulT rec.invT htab
      (rec.diagEquiv htab hbij).permCongr r ∈ sdNormalCore (SDCarrier rec.t) rec.k)
    (x : Fin m → ℂ) :
    ((sdThetaE rec t₁ t₂ wsO wsF lam).toSLP.relabel r).eval x =
      (sdThetaE rec t₁ t₂ wsO wsF lam).toSLP.eval x := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  obtain ⟨s, τ, hτ_alt, hreq⟩ := hr
  let idArr : Array (Fin rec.t) := ((List.finRange rec.t).map id).toArray
  have hid := (idArr_isAutArray ht0 rec.mulT).1
  have hid_aut : hid.toMulAut htab = MulEquiv.refl (SDCarrier rec.t) :=
    MulEquiv.ext fun z => SDCarrier.ext ((idArr_isAutArray ht0 rec.mulT).2 z.1)
  have hr' : (rec.diagEquiv htab hbij).permCongr r = sdPerm s (hid.toMulAut htab) τ := by
    rw [hid_aut]; exact hreq
  have ho := eval_sdThetaOutE_relabel rec htab hbij t₁ t₂ wsO idArr hid s τ r hr' x
  have hs := eval_sdThetaSgnE_relabel rec htab hbij wsF s (MulEquiv.refl _) τ r hreq x
  have hτ1 : Equiv.Perm.sign τ = 1 := Equiv.Perm.mem_alternatingGroup.1 hτ_alt
  rw [hτ1] at hs
  simp only [Units.val_one, Int.cast_one, one_mul] at hs
  rw [SLP.eval_relabel, SExpr.eval_toSLP, SExpr.eval_toSLP]
  unfold sdThetaE
  simp only [SExpr.eval, ← SExpr.eval_toSLP]
  rw [← SLP.eval_relabel, ho, ← SLP.eval_relabel, hs]; rfl

private theorem exists_lam_sdTheta_injective {f : ℤ[X]} (ℓ : Labelling f)
    {rec : SDRecovery f.natDegree}
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij f.natDegree (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega))
      rec.phiArr rec.phiInvArr = true)
    (aut : SDAutData rec.t)
    (hout_all : ∀ arr ∈ aut.outReps, IsAutArray (by have := rec.ht; omega) rec.mulT arr)
    (wsO : List (ℤ × (Fin 3 → Fin f.natDegree)))
    (hwsO : ∀ p ∈ pairsLT (aut.outReps.map (sdOGenOfAut rec aut.t₁ aut.t₂)),
      slpVal ℓ (comboMultilinearSLP f.natDegree 3 wsO p.1) ≠
        slpVal ℓ (comboMultilinearSLP f.natDegree 3 wsO p.2))
    (wsF : List (ℤ × (Fin 2 → Fin f.natDegree)))
    (hwsF : ∀ p ∈ pairsLT ((List.finRange rec.k).map (sdFoliationList rec)),
      slpVal ℓ (comboMultilinearSLP f.natDegree 2 wsF p.1) ≠
        slpVal ℓ (comboMultilinearSLP f.natDegree 2 wsF p.2)) :
    let qReps := sdQuotientReps rec aut.outReps
    let N := qReps.length
    ∃ lam ∈ (List.range (N * N + 1)).map (fun i : ℕ => ((i : ℤ) + 1)),
      Function.Injective fun q : Fin N =>
        slpVal ℓ ((sdThetaE rec aut.t₁ aut.t₂ wsO wsF lam).toSLP.relabel (qReps.get q)) := by
  classical
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let e0 : Fin rec.t := ⟨0, ht0⟩
  let swap01 : Perm (Fin rec.k) := Equiv.swap ⟨0, by have := rec.hk; omega⟩ ⟨1, by have := rec.hk; omega⟩
  set qReps := sdQuotientReps rec aut.outReps
  set N := qReps.length
  have hqlen : N = 2 * aut.outReps.length := sdQuotientReps_length rec aut.outReps
  let vO : Fin N → ℂ := fun q =>
    let i : Fin aut.outReps.length := ⟨q.1 / 2, by omega⟩
    slpVal ℓ (comboMultilinearSLP f.natDegree 3 wsO (sdOGenOfAut rec aut.t₁ aut.t₂ (aut.outReps.get i)))
  let V : ℂ := slpVal ℓ (sdThetaSgnE rec wsF).toSLP
  let vS : Fin N → ℂ := fun q =>
    (if (q.1 % 2 == 1) then (-1 : ℂ) else 1) * V
  have hV_ne0 : V ≠ 0 := by
    change (sdThetaSgnE rec wsF).toSLP.eval (fun r => (ℓ r : ℂ)) ≠ 0
    rw [SExpr.eval_toSLP]
    unfold sdThetaSgnE
    rw [SExpr.eval_prodE]
    apply List.prod_ne_zero
    intro hz
    rw [List.mem_map] at hz
    obtain ⟨e, he, hzero⟩ := hz
    rw [List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    obtain ⟨i, j, hij, hp_eq⟩ := (mem_pairsLT_iff (List.finRange rec.k) p).1 hp
    have hi_len : i.1 < ((List.finRange rec.k).map (sdFoliationList rec)).length := by
      rw [List.length_map]; exact (Fin.lt_def.1 hij).trans j.2
    have hj_len : j.1 < ((List.finRange rec.k).map (sdFoliationList rec)).length := by
      rw [List.length_map]; exact j.2
    have hp_pair : (sdFoliationList rec ((List.finRange rec.k).get i),
        sdFoliationList rec ((List.finRange rec.k).get j)) ∈
        pairsLT ((List.finRange rec.k).map (sdFoliationList rec)) := by
      rw [mem_pairsLT_iff]
      refine ⟨⟨i.1, hi_len⟩, ⟨j.1, hj_len⟩, hij, ?_⟩
      simp [List.get_eq_getElem]
    have hdiff := hwsF _ hp_pair
    rw [hp_eq] at hzero
    change SExpr.eval (fun r => (ℓ r : ℂ))
        (comboMultilinearE f.natDegree 2 wsF (sdFoliationList rec ((List.finRange rec.k).get i))) -
      SExpr.eval (fun r => (ℓ r : ℂ))
        (comboMultilinearE f.natDegree 2 wsF (sdFoliationList rec ((List.finRange rec.k).get j))) = 0 at hzero
    simp only [← SExpr.eval_toSLP] at hzero
    exact hdiff (sub_eq_zero.1 hzero)
  have hval_rep : ∀ (lam : ℤ) (q : Fin N),
      slpVal ℓ ((sdThetaE rec aut.t₁ aut.t₂ wsO wsF lam).toSLP.relabel (qReps.get q)) =
        vO q + (lam : ℂ) * vS q := fun lam q => by
    let i : Fin aut.outReps.length := ⟨q.1 / 2, by omega⟩
    let b : Bool := (q.1 % 2 == 1)
    have hα : IsAutArray ht0 rec.mulT (aut.outReps.get i) := hout_all _ (List.get_mem _ i)
    have hq_eq := sdQuotientReps_get rec aut.outReps q
    have hr : ι.permCongr (qReps.get q) =
        sdPerm (fun _ => 1) (hα.toMulAut htab) (if b then swap01 else 1) := by
      change ι.permCongr ((sdQuotientReps rec aut.outReps).get q) = _
      rw [hq_eq, sdPermFin_eq_sdPerm rec htab hbij _ (aut.outReps.get i) hα]
      congr 1
    have ho := eval_sdThetaOutE_relabel rec htab hbij aut.t₁ aut.t₂ wsO
      (aut.outReps.get i) hα (fun _ => 1) (if b then swap01 else 1) (qReps.get q) hr
      (fun r => (ℓ r : ℂ))
    have hs := eval_sdThetaSgnE_relabel rec htab hbij wsF
      (fun _ => 1) (hα.toMulAut htab) (if b then swap01 else 1) (qReps.get q) hr
      (fun r => (ℓ r : ℂ))
    have hsgn : (Equiv.Perm.sign (if b then swap01 else 1) : ℂ) = if b then (-1 : ℂ) else 1 := by
      have hsw : Equiv.Perm.sign swap01 = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
      cases b <;> simp [hsw]
    rw [hsgn] at hs
    change ((sdThetaE rec aut.t₁ aut.t₂ wsO wsF lam).toSLP.relabel (qReps.get q)).eval _ = _
    rw [SLP.eval_relabel, SExpr.eval_toSLP]
    unfold sdThetaE
    simp only [SExpr.eval, ← SExpr.eval_toSLP]
    rw [← SLP.eval_relabel, ho, ← SLP.eval_relabel, hs]
    rfl
  let pairs := (List.finRange N).flatMap fun q₁ =>
    ((List.finRange N).filter fun q₂ => decide (q₁ < q₂)).map fun q₂ => (q₁, q₂)
  have hpairs_len : pairs.length ≤ N * N := by
    dsimp only [pairs]
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ N fun x hx => ?_).trans (by simp [N])
    obtain ⟨q₁, -, rfl⟩ := List.mem_map.1 hx
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (List.length_finRange).le
  let polyDiff : Fin N × Fin N → ℂ[X] := fun p => C (vO p.1 - vO p.2) + C (vS p.1 - vS p.2) * X
  have hne0 : ∀ p ∈ pairs, polyDiff p ≠ 0 := by
    intro p hp hzero
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hp
    obtain ⟨q₁, q₂, hlt, rfl⟩ := hp
    have h0 := congrArg (fun P : ℂ[X] => P.coeff 0) hzero
    have h1 := congrArg (fun P : ℂ[X] => P.coeff 1) hzero
    simp [polyDiff] at h0 h1
    have hvO_eq : vO q₁ = vO q₂ := sub_eq_zero.1 h0
    have hvS_eq : vS q₁ = vS q₂ := sub_eq_zero.1 h1
    let i₁ : Fin aut.outReps.length := ⟨q₁.1 / 2, by omega⟩
    let i₂ : Fin aut.outReps.length := ⟨q₂.1 / 2, by omega⟩
    by_cases hi : i₁ = i₂
    · have hmod_ne : (q₁.1 % 2 == 1) ≠ (q₂.1 % 2 == 1) := by
        intro hmeq
        have h1d : q₁.1 = 2 * (q₁.1 / 2) + q₁.1 % 2 := (Nat.div_add_mod q₁.1 2).symm
        have h2d : q₂.1 = 2 * (q₂.1 / 2) + q₂.1 % 2 := (Nat.div_add_mod q₂.1 2).symm
        have hm1 : q₁.1 % 2 < 2 := Nat.mod_lt _ (by omega)
        have hm2 : q₂.1 % 2 < 2 := Nat.mod_lt _ (by omega)
        have hi_v : q₁.1 / 2 = q₂.1 / 2 := congrArg Fin.val hi
        have hm_eq : q₁.1 % 2 = q₂.1 % 2 := by
          rcases Nat.mod_two_eq_zero_or_one q₁.1 with h1 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one q₂.1 with h2 | h2 <;>
            simp [h1, h2] at hmeq <;> omega
        exact (ne_of_lt hlt) (Fin.ext (by omega))
      simp only [vS] at hvS_eq
      cases h1b : (q₁.1 % 2 == 1) <;> cases h2b : (q₂.1 % 2 == 1) <;>
        simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hvS_eq hmod_ne
      · exact hmod_ne rfl
      · have h2V : (2 : ℂ) * V = 0 := by linear_combination hvS_eq
        exact hV_ne0 ((mul_eq_zero.1 h2V).resolve_left two_ne_zero)
      · have h2V : (2 : ℂ) * V = 0 := by linear_combination -hvS_eq
        exact hV_ne0 ((mul_eq_zero.1 h2V).resolve_left two_ne_zero)
      · exact hmod_ne rfl
    · have hlt_i : i₁ < i₂ := by
        have hle : q₁.1 ≤ q₂.1 := hlt.le
        have hd : q₁.1 / 2 ≤ q₂.1 / 2 := Nat.div_le_div_right hle
        exact Fin.lt_def.2 (lt_of_le_of_ne hd (fun h => hi (Fin.ext h)))
      have hmemP : (sdOGenOfAut rec aut.t₁ aut.t₂ (aut.outReps.get i₁),
          sdOGenOfAut rec aut.t₁ aut.t₂ (aut.outReps.get i₂)) ∈
          pairsLT (aut.outReps.map (sdOGenOfAut rec aut.t₁ aut.t₂)) := by
        rw [mem_pairsLT_iff]
        refine ⟨⟨i₁.1, by simp⟩, ⟨i₂.1, by simp⟩, hlt_i, ?_⟩
        simp [List.get_eq_getElem, i₁, i₂]
      exact hwsO _ hmemP hvO_eq
  have hdeg : ∀ p ∈ pairs, (polyDiff p).natDegree ≤ 1 := fun p _ =>
    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1))
      ((Polynomial.natDegree_mul_le).trans (add_le_add (Polynomial.natDegree_C _).le Polynomial.natDegree_X_le)))
  let badC : Finset ℂ := pairs.toFinset.biUnion fun p => (polyDiff p).roots.toFinset
  have hbad_card : badC.card ≤ N * N := by
    calc badC.card ≤ ∑ p ∈ pairs.toFinset, ((polyDiff p).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ pairs.toFinset, 1 := Finset.sum_le_sum fun p hp =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (polyDiff p)).trans
            (hdeg p (List.mem_toFinset.1 hp)))
      _ ≤ pairs.length := by simpa using List.toFinset_card_le pairs
      _ ≤ N * N := hpairs_len
  let cands := (List.range (N * N + 1)).map (fun i : ℕ => ((i : ℤ) + 1))
  let candsC : Finset ℂ := (cands.map fun z : ℤ => (z : ℂ)).toFinset
  have hcands_card : candsC.card = N * N + 1 := by
    have hnd : (cands.map fun z : ℤ => (z : ℂ)).Nodup :=
      List.Nodup.map (fun a b h => Int.cast_injective h)
        (List.Nodup.map (fun a b h => by omega) List.nodup_range)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, List.length_range]
  obtain ⟨z, hzC, hzbad⟩ : ∃ z ∈ candsC, z ∉ badC := by
    by_contra hnone; push Not at hnone
    have := Finset.card_le_card hnone; omega
  simp only [candsC, cands, List.mem_toFinset, List.mem_map, List.mem_range] at hzC
  rcases hzC with ⟨_, ⟨i, hi_lt, rfl⟩, rfl⟩
  refine ⟨((i : ℤ) + 1), List.mem_map.2 ⟨i, List.mem_range.2 hi_lt, rfl⟩, fun q₁ q₂ heq => ?_⟩
  by_contra hne
  wlog hlt : q₁ < q₂ generalizing q₁ q₂
  · exact this q₂ q₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hmem : (q₁, q₂) ∈ pairs := by
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨q₁, q₂, hlt, rfl⟩
  have hroot : (((i + 1 : ℤ) : ℂ)) ∈ (polyDiff (q₁, q₂)).roots := by
    rw [Polynomial.mem_roots (hne0 _ hmem), Polynomial.IsRoot]
    simp only [polyDiff, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]
    dsimp only at heq
    rw [hval_rep _ q₁, hval_rep _ q₂] at heq
    linear_combination heq
  exact hzbad (Finset.mem_biUnion.2 ⟨(q₁, q₂), List.mem_toFinset.2 hmem, Multiset.mem_toFinset.2 hroot⟩)
private theorem permCongr_inv' {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    e.permCongr σ⁻¹ = (e.permCongr σ)⁻¹ :=
  (permCongrHom e).map_inv σ

private theorem sdQuotientReps_act_spec {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true)
    (aut : SDAutData rec.t)
    (hgen : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      Subgroup.closure ({⟨aut.t₁⟩, ⟨aut.t₂⟩} : Set (SDCarrier rec.t)) = ⊤)
    (hhead : aut.outReps.head? = some ((List.finRange rec.t).map id).toArray)
    (hreps : let ht0 : 0 < rec.t := by have := rec.ht; omega
      let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
      ∀ β : MulAut (SDCarrier rec.t), ∃ arr ∈ aut.outReps, ∃ h : IsAutArray ht0 rec.mulT arr,
        (QuotientGroup.mk (h.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) =
          QuotientGroup.mk β)
    (huniq : let ht0 : 0 < rec.t := by have := rec.ht; omega
      let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
      ∀ i j : Fin aut.outReps.length, i ≠ j →
        ∀ (hi : IsAutArray ht0 rec.mulT (aut.outReps.get i))
          (hj : IsAutArray ht0 rec.mulT (aut.outReps.get j)),
          (QuotientGroup.mk (hi.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) ≠
            QuotientGroup.mk (hj.toMulAut htab))
    (hout_all : ∀ arr ∈ aut.outReps, IsAutArray (by have := rec.ht; omega) rec.mulT arr)
    {G : Subgroup (Perm (Fin m))}
    (hTop : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      G.map (permCongrHom (rec.diagEquiv htab hbij)).toMonoidHom ≤ sdTop (SDCarrier rec.t) rec.k)
    (hpos : 0 < (sdQuotientReps rec aut.outReps).length) :
    let _ := sdGroupOfTable rec.t (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 59) rec.ht) rec.mulT rec.invT htab
    let ι := rec.diagEquiv htab hbij
    let qReps := sdQuotientReps rec aut.outReps
    ∃ act : G →* Perm (Fin qReps.length),
      (∀ (π : G) (q : Fin qReps.length),
        (ι.permCongr (qReps.get (act π q)))⁻¹ * (ι.permCongr (π.1 * qReps.get q)) ∈
          sdNormalCore (SDCarrier rec.t) rec.k) ∧
      (∀ (π : G) (q q' : Fin qReps.length),
        (ι.permCongr (qReps.get q'))⁻¹ * (ι.permCongr (π.1 * qReps.get q)) ∈
          sdNormalCore (SDCarrier rec.t) rec.k → act π q = q') ∧
      (∀ π₁ π₂ : G, act π₁ ⟨0, hpos⟩ = act π₂ ⟨0, hpos⟩ → act π₁ = act π₂) := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let qReps := sdQuotientReps rec aut.outReps
  have hhead1 : qReps.get ⟨0, hpos⟩ = 1 := sdQuotientReps_head_eq_one rec htab hbij hhead hpos
  have hqlen : qReps.length = 2 * aut.outReps.length := sdQuotientReps_length rec aut.outReps
  have hrep_top : ∀ q : Fin qReps.length, ι.permCongr (qReps.get q) ∈ sdTop (SDCarrier rec.t) rec.k := by
    intro q
    let i : Fin aut.outReps.length := ⟨q.1 / 2, by omega⟩
    let b : Bool := (q.1 % 2 == 1)
    have hα : IsAutArray ht0 rec.mulT (aut.outReps.get i) := hout_all _ (List.get_mem _ i)
    have hq := sdQuotientReps_get rec aut.outReps q
    change ι.permCongr ((sdQuotientReps rec aut.outReps).get q) ∈ _
    rw [hq, sdPermFin_eq_sdPerm rec htab hbij _ (aut.outReps.get i) hα]
    exact ⟨_, _, _, rfl⟩
  have hcoset : ∀ (π : G) (q : Fin qReps.length),
      ∃! q' : Fin qReps.length,
        (ι.permCongr (qReps.get q'))⁻¹ * (ι.permCongr (π.1 * qReps.get q)) ∈
          sdNormalCore (SDCarrier rec.t) rec.k := by
    intro π q
    have hg : ι.permCongr (π.1 * qReps.get q) ∈ sdTop (SDCarrier rec.t) rec.k := by
      rw [Equiv.permCongr_mul]
      exact (sdTop (SDCarrier rec.t) rec.k).mul_mem (hTop ⟨π.1, π.2, rfl⟩) (hrep_top q)
    exact coset_of_sdTop rec htab hbij aut hgen hreps huniq hout_all hg
  let actFun : G → Fin qReps.length → Fin qReps.length := fun π q =>
    Classical.choose (hcoset π q)
  have hactFun : ∀ (π : G) (q : Fin qReps.length),
      (ι.permCongr (qReps.get (actFun π q)))⁻¹ * (ι.permCongr (π.1 * qReps.get q)) ∈
        sdNormalCore (SDCarrier rec.t) rec.k := fun π q =>
    (Classical.choose_spec (hcoset π q)).1
  have hactFun_mul : ∀ (π₁ π₂ : G) (q : Fin qReps.length),
      actFun (π₁ * π₂) q = actFun π₁ (actFun π₂ q) := by
    intro π₁ π₂ q
    apply (hcoset (π₁ * π₂) q).unique (hactFun (π₁ * π₂) q)
    have h2 := hactFun π₂ q
    have h1 := hactFun π₁ (actFun π₂ q)
    have hmul_id : (ι.permCongr (qReps.get (actFun π₁ (actFun π₂ q))))⁻¹ *
        (ι.permCongr ((π₁ * π₂).1 * qReps.get q)) =
        ((ι.permCongr (qReps.get (actFun π₁ (actFun π₂ q))))⁻¹ *
          (ι.permCongr (π₁.1 * qReps.get (actFun π₂ q)))) *
        ((ι.permCongr (qReps.get (actFun π₂ q)))⁻¹ *
          (ι.permCongr (π₂.1 * qReps.get q))) := by
      simp only [Subgroup.coe_mul, Equiv.permCongr_mul]; group
    rw [hmul_id]
    exact (sdNormalCore (SDCarrier rec.t) rec.k).mul_mem h1 h2
  have hactFun_one : ∀ q : Fin qReps.length, actFun 1 q = q := by
    intro q
    apply (hcoset 1 q).unique (hactFun 1 q)
    simp [(sdNormalCore (SDCarrier rec.t) rec.k).one_mem]
  let act : G →* Perm (Fin qReps.length) :=
    { toFun := fun π =>
        { toFun := actFun π
          invFun := actFun π⁻¹
          left_inv := fun q => by rw [← hactFun_mul, inv_mul_cancel, hactFun_one]
          right_inv := fun q => by rw [← hactFun_mul, mul_inv_cancel, hactFun_one] }
      map_one' := Equiv.ext fun q => hactFun_one q
      map_mul' := fun π₁ π₂ => Equiv.ext fun q => hactFun_mul π₁ π₂ q }
  refine ⟨act, hactFun, fun π q q' hmem => (hcoset π q).unique (hactFun π q) hmem, fun π₁ π₂ heq0 => ?_⟩
  have hπ12 : ι.permCongr (π₂.1⁻¹ * π₁.1) ∈ sdNormalCore (SDCarrier rec.t) rec.k := by
    have ha1 := hactFun π₁ ⟨0, hpos⟩
    have ha2 := hactFun π₂ ⟨0, hpos⟩
    have h0' : actFun π₁ ⟨0, hpos⟩ = actFun π₂ ⟨0, hpos⟩ := heq0
    rw [h0', hhead1, mul_one] at ha1
    rw [hhead1, mul_one] at ha2
    have hp := (sdNormalCore (SDCarrier rec.t) rec.k).mul_mem
      ((sdNormalCore (SDCarrier rec.t) rec.k).inv_mem ha2) ha1
    simpa [Equiv.permCongr_mul, permCongr_inv', mul_assoc] using hp
  apply Equiv.ext
  intro q
  change actFun π₁ q = actFun π₂ q
  apply (hcoset π₁ q).unique (hactFun π₁ q)
  obtain ⟨sq, βq, τq, hq_eq⟩ := (sdTop (SDCarrier rec.t) rec.k).inv_mem (hrep_top q)
  have hconj : ι.permCongr ((qReps.get q)⁻¹ * (π₂.1⁻¹ * π₁.1) * qReps.get q) ∈
      sdNormalCore (SDCarrier rec.t) rec.k := by
    have hcomp := sdPerm_conj_sdNormalCore sq βq τq hπ12
    rw [← hq_eq, inv_inv] at hcomp
    simpa [Equiv.permCongr_mul, permCongr_inv', mul_assoc] using hcomp
  have hm_eq : (ι.permCongr (qReps.get (actFun π₂ q)))⁻¹ * (ι.permCongr (π₁.1 * qReps.get q)) =
      ((ι.permCongr (qReps.get (actFun π₂ q)))⁻¹ * (ι.permCongr (π₂.1 * qReps.get q))) *
        ι.permCongr ((qReps.get q)⁻¹ * (π₂.1⁻¹ * π₁.1) * qReps.get q) := by
    simp only [Equiv.permCongr_mul, permCongr_inv']; group
  rw [hm_eq]
  exact (sdNormalCore (SDCarrier rec.t) rec.k).mul_mem (hactFun π₂ q) hconj
private theorem sdStep_hstab {f : ℤ[X]} (ℓ : Labelling f)
    {rec : SDRecovery f.natDegree}
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij f.natDegree (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega))
      rec.phiArr rec.phiInvArr = true)
    (aut : SDAutData rec.t)
    (hgen : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      Subgroup.closure ({⟨aut.t₁⟩, ⟨aut.t₂⟩} : Set (SDCarrier rec.t)) = ⊤)
    (hhead : aut.outReps.head? = some ((List.finRange rec.t).map id).toArray)
    (hreps : let ht0 : 0 < rec.t := by have := rec.ht; omega
      let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
      ∀ β : MulAut (SDCarrier rec.t), ∃ arr ∈ aut.outReps, ∃ h : IsAutArray ht0 rec.mulT arr,
        (QuotientGroup.mk (h.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) =
          QuotientGroup.mk β)
    (huniq : let ht0 : 0 < rec.t := by have := rec.ht; omega
      let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
      ∀ i j : Fin aut.outReps.length, i ≠ j →
        ∀ (hi : IsAutArray ht0 rec.mulT (aut.outReps.get i))
          (hj : IsAutArray ht0 rec.mulT (aut.outReps.get j)),
          (QuotientGroup.mk (hi.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) ≠
            QuotientGroup.mk (hj.toMulAut htab))
    (hout_all : ∀ arr ∈ aut.outReps, IsAutArray (by have := rec.ht; omega) rec.mulT arr)
    (hTop : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      (GalLab f ℓ).map (permCongrHom (rec.diagEquiv htab hbij)).toMonoidHom ≤ sdTop (SDCarrier rec.t) rec.k)
    (hpos : 0 < (sdQuotientReps rec aut.outReps).length)
    (wsO : List (ℤ × (Fin 3 → Fin f.natDegree)))
    (wsF : List (ℤ × (Fin 2 → Fin f.natDegree)))
    (lam : ℤ) :
    let qReps := sdQuotientReps rec aut.outReps
    let θ := (sdThetaE rec aut.t₁ aut.t₂ wsO wsF lam).toSLP
    let E : Fin qReps.length → SLP f.natDegree := fun q => θ.relabel (qReps.get q)
    ∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun q => slpVal ℓ ((E q).relabel π)) =
      Finset.univ.val.map fun q => slpVal ℓ (E q) := by
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let qReps := sdQuotientReps rec aut.outReps
  let θ := (sdThetaE rec aut.t₁ aut.t₂ wsO wsF lam).toSLP
  let E : Fin qReps.length → SLP f.natDegree := fun q => θ.relabel (qReps.get q)
  obtain ⟨act, hact, -, -⟩ := sdQuotientReps_act_spec rec htab hbij aut hgen hhead hreps huniq hout_all hTop hpos
  dsimp only
  intro π hπ
  have hrel_eq : ∀ q : Fin qReps.length, slpVal ℓ ((E q).relabel π) = slpVal ℓ (E (act ⟨π, hπ⟩ q)) := by
    intro q
    let q' := act ⟨π, hπ⟩ q
    let n_c := (qReps.get q')⁻¹ * (π * qReps.get q)
    have hn_c : ι.permCongr n_c ∈ sdNormalCore (SDCarrier rec.t) rec.k := by
      simpa [n_c, Equiv.permCongr_mul, permCongr_inv'] using hact ⟨π, hπ⟩ q
    have hπq : π * qReps.get q = qReps.get q' * n_c := by simp [n_c]
    have hin := eval_sdThetaE_relabel_core rec htab hbij aut.t₁ aut.t₂ wsO wsF lam hn_c
      (fun i => (ℓ (qReps.get q' i) : ℂ))
    change ((E q).relabel π).eval (fun i => (ℓ i : ℂ)) = (E q').eval (fun i => (ℓ i : ℂ))
    rw [SLP.eval_relabel]
    simp only [E, SLP.eval_relabel]
    have hfun : (fun i => (ℓ (π i) : ℂ)) ∘ (qReps.get q) =
        ((fun i => (ℓ (qReps.get q' i) : ℂ)) ∘ n_c) := by
      funext i
      change (ℓ ((π * qReps.get q) i) : ℂ) = (ℓ ((qReps.get q' * n_c) i) : ℂ)
      rw [hπq]
    change θ.eval ((fun i => (ℓ (π i) : ℂ)) ∘ qReps.get q) = _
    rw [hfun, ← SLP.eval_relabel]
    exact hin
  have hmap : (Finset.univ.val.map fun q => slpVal ℓ ((E q).relabel π)) =
      Finset.univ.val.map (fun q => slpVal ℓ (E (act ⟨π, hπ⟩ q))) := by
    congr 1; funext q; exact hrel_eq q
  rw [hmap]
  have huniv : Finset.univ.val.map (act ⟨π, hπ⟩) = (Finset.univ.val : Multiset (Fin qReps.length)) := by
    simpa [Finset.map_val] using congrArg Finset.val (Finset.map_univ_equiv (act ⟨π, hπ⟩))
  calc Finset.univ.val.map (fun q => slpVal ℓ (E (act ⟨π, hπ⟩ q)))
      = (Finset.univ.val.map (act ⟨π, hπ⟩)).map (fun q => slpVal ℓ (E q)) := by
          rw [Multiset.map_map]; rfl
    _ = Finset.univ.val.map (fun q => slpVal ℓ (E q)) := by rw [huniv]

private theorem sdStep_tower_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {rec : SDRecovery f.natDegree}
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij f.natDegree (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega))
      rec.phiArr rec.phiInvArr = true)
    (aut : SDAutData rec.t)
    (hgen : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      Subgroup.closure ({⟨aut.t₁⟩, ⟨aut.t₂⟩} : Set (SDCarrier rec.t)) = ⊤)
    (hhead : aut.outReps.head? = some ((List.finRange rec.t).map id).toArray)
    (hreps : let ht0 : 0 < rec.t := by have := rec.ht; omega
      let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
      ∀ β : MulAut (SDCarrier rec.t), ∃ arr ∈ aut.outReps, ∃ h : IsAutArray ht0 rec.mulT arr,
        (QuotientGroup.mk (h.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) =
          QuotientGroup.mk β)
    (huniq : let ht0 : 0 < rec.t := by have := rec.ht; omega
      let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
      ∀ i j : Fin aut.outReps.length, i ≠ j →
        ∀ (hi : IsAutArray ht0 rec.mulT (aut.outReps.get i))
          (hj : IsAutArray ht0 rec.mulT (aut.outReps.get j)),
          (QuotientGroup.mk (hi.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) ≠
            QuotientGroup.mk (hj.toMulAut htab))
    (hout_all : ∀ arr ∈ aut.outReps, IsAutArray (by have := rec.ht; omega) rec.mulT arr)
    (hCore : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      sdNormalCore (SDCarrier rec.t) rec.k ≤ (GalLab f ℓ).map (permCongrHom (rec.diagEquiv htab hbij)).toMonoidHom)
    (hTop : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      (GalLab f ℓ).map (permCongrHom (rec.diagEquiv htab hbij)).toMonoidHom ≤ sdTop (SDCarrier rec.t) rec.k)
    (hpos : 0 < (sdQuotientReps rec aut.outReps).length)
    (wsO : List (ℤ × (Fin 3 → Fin f.natDegree)))
    (wsF : List (ℤ × (Fin 2 → Fin f.natDegree)))
    (lam : ℤ)
    {R : ℤ[X]} {b : List (ℚ × ℚ)}
    (hR : (Core.labResP f a (sdQuotientReps rec aut.outReps).length
      (fun q => (sdThetaE rec aut.t₁ aut.t₂ wsO wsF lam).toSLP.relabel
        ((sdQuotientReps rec aut.outReps).get q))).run O = some (R, b)) :
    (∃ els, (Core.landauLabP R b (sdQuotientReps rec aut.outReps).length).run O = some els) ∧
    ∀ els, (Core.landauLabP R b (sdQuotientReps rec aut.outReps).length).run O = some els →
      ∃ hRpos : 0 < R.natDegree,
        genGroup (sdNormalCoreGens rec aut.t₁ aut.t₂ ++
          els.map fun σ => (sdQuotientReps rec aut.outReps).getD (σ ⟨0, hRpos⟩).1 1) =
          GalLab f ℓ := by
  classical
  let ht0 : 0 < rec.t := by have := rec.ht; omega
  let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
  let ι := rec.diagEquiv htab hbij
  let qReps := sdQuotientReps rec aut.outReps
  let N := qReps.length
  let θ := (sdThetaE rec aut.t₁ aut.t₂ wsO wsF lam).toSLP
  let E : Fin N → SLP f.natDegree := fun q => θ.relabel (qReps.get q)
  obtain ⟨act, hact, hact_uniq, hact_inj0⟩ :=
    sdQuotientReps_act_spec rec htab hbij aut hgen hhead hreps huniq hout_all hTop hpos
  have hhead1 : qReps.get ⟨0, hpos⟩ = 1 := sdQuotientReps_head_eq_one rec htab hbij hhead hpos
  have hrel_eq : ∀ (π : Perm (Fin f.natDegree)) (hπ : π ∈ GalLab f ℓ) (q : Fin N),
      slpVal ℓ ((E q).relabel π) = slpVal ℓ (E (act ⟨π, hπ⟩ q)) := fun π hπ q => by
    let q' := act ⟨π, hπ⟩ q
    let n_c := (qReps.get q')⁻¹ * (π * qReps.get q)
    have hn_c : ι.permCongr n_c ∈ sdNormalCore (SDCarrier rec.t) rec.k := by
      simpa [n_c, Equiv.permCongr_mul, permCongr_inv'] using hact ⟨π, hπ⟩ q
    have hπq : π * qReps.get q = qReps.get q' * n_c := by simp [n_c]
    have hin := eval_sdThetaE_relabel_core rec htab hbij aut.t₁ aut.t₂ wsO wsF lam hn_c
      (fun i => (ℓ (qReps.get q' i) : ℂ))
    change ((E q).relabel π).eval (fun i => (ℓ i : ℂ)) = (E q').eval (fun i => (ℓ i : ℂ))
    rw [SLP.eval_relabel]
    simp only [E, SLP.eval_relabel]
    have hfun : (fun i => (ℓ (π i) : ℂ)) ∘ (qReps.get q) =
        ((fun i => (ℓ (qReps.get q' i) : ℂ)) ∘ n_c) := by
      funext i
      change (ℓ ((π * qReps.get q) i) : ℂ) = (ℓ ((qReps.get q' * n_c) i) : ℂ)
      rw [hπq]
    change θ.eval ((fun i => (ℓ (π i) : ℂ)) ∘ qReps.get q) = _
    rw [hfun, ← SLP.eval_relabel]
    exact hin
  have hstab := sdStep_hstab ℓ htab hbij aut hgen hhead hreps huniq hout_all hTop hpos wsO wsF lam
  obtain ⟨hRinj_iff, hRspec⟩ := Core.labRes_spec hO hg N E hstab
  have hv : Function.Injective (fun q => slpVal ℓ (E q)) := by
    by_contra hni
    have hnone := hRinj_iff.2 hni
    rw [hnone] at hR; cases hR
  obtain ⟨hRprod, hApprox⟩ := hRspec R b hR
  have hRmon : R.Monic := monic_of_prod hRprod
  have hRsep : (fQ R).Separable := separable_of_prod hv hRprod
  have hRdeg : R.natDegree = N := natDegree_of_prod hRprod
  have hRpos : 0 < R.natDegree := by rw [hRdeg]; exact hpos
  let ℓR : Labelling R := labelOfProd hv hRprod
  have hRlab : LabelledBy (fQ R) b ℓR := labelledBy_of_approx hv hRprod hApprox
  have hSepIn : SepInput R b ℓR := ⟨hRmon, hRsep, hRlab⟩
  let L := rootField (fQ f) ℂ
  have hirr : Irreducible (fQ f) := irreducible_map_rat hg.1.isPrimitive hg.2.1
  have hsep : (fQ f).Separable := hirr.separable
  have : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have : FiniteDimensional ℚ L := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
  have : IsGalois ℚ L := isGalois_adjoin_rootSet (fQ f) hsep (IsAlgClosed.splits _)
  let toGalLab : Gal(L/ℚ) →* GalLab f ℓ :=
    { toFun := fun g => ⟨permOfAut (fQ f) ℂ ℓ g, permOfAut_mem (fQ f) ℂ ℓ g⟩
      map_one' := Subtype.ext (Equiv.ext fun i => ℓ.injective (Subtype.ext (by rw [coe_permOfAut]; rfl)))
      map_mul' := fun x y => Subtype.ext (Equiv.ext fun i => ℓ.injective (Subtype.ext (by
        rw [coe_permOfAut, AlgEquiv.mul_apply, Subgroup.coe_mul, Perm.mul_apply, coe_permOfAut]
        congr 1; congr 1; apply Subtype.ext; rw [coe_permOfAut]))) }
  let actL : Gal(L/ℚ) →* Perm (Fin N) := act.comp toGalLab
  let vL : Fin N → L := fun q => ⟨slpVal ℓ (E q), by rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ _⟩
  have hvL : Function.Injective vL := fun q₁ q₂ h => hv (congrArg Subtype.val h)
  have hveq : ∀ (g : Gal(L/ℚ)) (q : Fin N), vL (actL g q) = g (vL q) := fun g q => by
    apply Subtype.ext
    have hπ := permOfAut_mem (fQ f) ℂ ℓ g
    have hre := hrel_eq (permOfAut (fQ f) ℂ ℓ g) hπ q
    change slpVal ℓ (E (act ⟨permOfAut (fQ f) ℂ ℓ g, hπ⟩ q)) = (g (vL q) : ℂ)
    rw [← hre, slpVal_relabel_eq_exprVal_rename, ← coe_aeval_labL, ← algEquiv_aeval_labL]
    congr 2; apply Subtype.ext
    rw [coe_aeval_labL, ← slpVal_eq_exprVal]
  have hR_L : (fQ R).map (algebraMap ℚ L) = ∏ q : Fin N, (X - C (vL q)) := by
    apply Polynomial.map_injective (algebraMap L ℂ) (RingHom.injective _)
    rw [Polynomial.map_map, show (algebraMap L ℂ).comp (algebraMap ℚ L) = algebraMap ℚ ℂ from rfl,
      map_fQ_of_prod hRprod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp [vL]
  have : Fact (((fQ R).map (algebraMap ℚ ℂ)).Splits) := ⟨by rw [map_fQ_of_prod hRprod]; exact prodSplits _⟩
  have hres_mem : ∀ σ : Perm (Fin R.natDegree),
      σ ∈ GalLab R ℓR ↔ ∃ (π : GalLab f ℓ), (finCongr hRdeg).permCongr σ = act π := by
    intro σ
    have hres' := mem_galPermGroup_resolvent_of_tower (K := ℚ) (L := L) (E := ℂ)
      actL vL hvL hveq (fQ R) hR_L (finCongr hRdeg) ℓR
      (fun i => by rw [labelOfProd_apply]; simp [vL]) σ
    change σ ∈ GalLab R ℓR ↔ _ at hres'
    rw [hres']
    constructor
    · rintro ⟨g, hg'⟩
      refine ⟨⟨permOfAut (fQ f) ℂ ℓ g, permOfAut_mem (fQ f) ℂ ℓ g⟩, ?_⟩
      ext q
      have hi := hg' ((finCongr hRdeg).symm q)
      simp only [Equiv.apply_symm_apply] at hi
      simpa [Equiv.permCongr_apply, actL, toGalLab] using congrArg Fin.val hi.symm
    · rintro ⟨⟨π, hπ⟩, hσ_eq⟩
      obtain ⟨g, hg'⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
      have hperm : permOfAut (fQ f) ℂ ℓ g = π := by
        ext i; apply congrArg Fin.val; apply ℓ.injective; apply Subtype.ext; rw [coe_permOfAut, hg' i]
      refine ⟨g, fun i => ?_⟩
      have h := congrArg (fun τ : Perm (Fin N) => τ (finCongr hRdeg i)) hσ_eq
      simp only [Equiv.permCongr_apply] at h
      have : toGalLab g = ⟨π, hπ⟩ := Subtype.ext hperm
      simpa [actL, this] using h.symm
  have hcard_R_le : Nat.card (GalLab R ℓR) ≤ N := by
    have hinj_0 : Function.Injective (fun σ : GalLab R ℓR => σ.1 ⟨0, hRpos⟩) := by
      rintro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ heq
      obtain ⟨π₁, hp₁⟩ := (hres_mem σ₁).1 hσ₁
      obtain ⟨π₂, hp₂⟩ := (hres_mem σ₂).1 hσ₂
      have h0_eq : act π₁ ⟨0, hpos⟩ = act π₂ ⟨0, hpos⟩ := by
        have h1 := congrArg (fun τ : Perm (Fin N) => τ ⟨0, hpos⟩) hp₁
        have h2 := congrArg (fun τ : Perm (Fin N) => τ ⟨0, hpos⟩) hp₂
        simp only [Equiv.permCongr_apply] at h1 h2
        have h0c : (finCongr hRdeg).symm ⟨0, hpos⟩ = ⟨0, hRpos⟩ := Fin.ext rfl
        rw [h0c] at h1 h2
        dsimp only at heq
        rw [← h1, ← h2, heq]
      apply Subtype.ext
      apply (finCongr hRdeg).permCongr.injective
      rw [hp₁, hp₂]
      exact hact_inj0 π₁ π₂ h0_eq
    calc Nat.card (GalLab R ℓR) = Fintype.card (GalLab R ℓR) := Nat.card_eq_fintype_card
      _ ≤ Fintype.card (Fin R.natDegree) := Fintype.card_le_of_injective _ hinj_0
      _ = N := by simp [hRdeg]
  obtain ⟨hlan_comp, _⟩ := Core.landauLab_spec hO hSepIn hpos
  refine ⟨?_, fun els hels => ?_⟩
  · obtain ⟨els, hels, _⟩ := hlan_comp hcard_R_le
    exact ⟨els, hels⟩
  · obtain ⟨els', hels', -, hels_mem⟩ := hlan_comp hcard_R_le
    have hels_eq : els' = els := Option.some.inj (hels'.symm.trans hels)
    subst hels_eq
    have hcore_le_gal : ∀ g ∈ genGroup (sdNormalCoreGens rec aut.t₁ aut.t₂), g ∈ GalLab f ℓ := by
      intro g hg_c
      have hmap : (permCongrHom ι) g ∈ sdNormalCore (SDCarrier rec.t) rec.k := by
        rw [← sdNormalCoreGens_eq rec htab hbij hgen]
        change (permCongrHom (rec.diagEquiv htab hbij)) g ∈ _
        exact ⟨g, hg_c, rfl⟩
      obtain ⟨π, hπ, hπ_eq⟩ := hCore hmap
      exact (permCongrHom ι).injective hπ_eq.symm ▸ hπ
    have hgal_le_core : ∀ g : Perm (Fin f.natDegree),
        ι.permCongr g ∈ sdNormalCore (SDCarrier rec.t) rec.k →
        g ∈ genGroup (sdNormalCoreGens rec aut.t₁ aut.t₂) := by
      intro g hg_c
      have hmap : (permCongrHom ι) g ∈
          (genGroup (sdNormalCoreGens rec aut.t₁ aut.t₂)).map (permCongrHom ι).toMonoidHom := by
        rw [sdNormalCoreGens_eq rec htab hbij hgen]; exact hg_c
      obtain ⟨g', hg', hg_eq⟩ := hmap
      exact (permCongrHom ι).injective hg_eq ▸ hg'
    let qEls := els'.map fun σ => qReps.getD (σ ⟨0, hRpos⟩).1 1
    let G_out := genGroup (sdNormalCoreGens rec aut.t₁ aut.t₂ ++ qEls)
    have hqN : qReps.length = N := rfl
    have hG_le : ∀ g ∈ G_out, g ∈ GalLab f ℓ := by
      intro g hg_out
      induction hg_out using Subgroup.closure_induction with
      | mem x hx =>
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_map, qEls] at hx
        rcases hx with h1 | ⟨σ, hσ, rfl⟩
        · exact hcore_le_gal x (Subgroup.subset_closure h1)
        · have hσ_gal : σ ∈ GalLab R ℓR := (hels_mem σ).1 hσ
          obtain ⟨π, hπ_eq⟩ := (hres_mem σ).1 hσ_gal
          have hlt : (σ ⟨0, hRpos⟩).1 < qReps.length := by rw [hqN, ← hRdeg]; exact (σ ⟨0, hRpos⟩).2
          have hget : qReps.getD (σ ⟨0, hRpos⟩).1 1 = qReps.get ⟨(σ ⟨0, hRpos⟩).1, hlt⟩ :=
            List.getD_eq_getElem _ _ hlt
          have h0_eq : act π ⟨0, hpos⟩ = ⟨(σ ⟨0, hRpos⟩).1, hlt⟩ := by
            have h1 := congrArg (fun τ : Perm (Fin N) => τ ⟨0, hpos⟩) hπ_eq
            simp only [Equiv.permCongr_apply] at h1
            have h0c : (finCongr hRdeg).symm ⟨0, hpos⟩ = ⟨0, hRpos⟩ := Fin.ext rfl
            rw [h0c] at h1
            exact Fin.ext (congrArg Fin.val h1.symm)
          have ha := hact π ⟨0, hpos⟩
          rw [h0_eq, hhead1, mul_one] at ha
          have hn : (qReps.get ⟨(σ ⟨0, hRpos⟩).1, hlt⟩)⁻¹ * π.1 ∈
              genGroup (sdNormalCoreGens rec aut.t₁ aut.t₂) :=
            hgal_le_core _ (by simpa [ι, Equiv.permCongr_mul, permCongr_inv'] using ha)
          have hq_mem : qReps.get ⟨(σ ⟨0, hRpos⟩).1, hlt⟩ = π.1 *
              ((qReps.get ⟨(σ ⟨0, hRpos⟩).1, hlt⟩)⁻¹ * π.1)⁻¹ := by group
          rw [hget, hq_mem]
          exact (GalLab f ℓ).mul_mem π.2 ((GalLab f ℓ).inv_mem (hcore_le_gal _ hn))
      | one => exact (GalLab f ℓ).one_mem
      | mul _ _ _ _ h1 h2 => exact (GalLab f ℓ).mul_mem h1 h2
      | inv _ _ h1 => exact (GalLab f ℓ).inv_mem h1
    have hcore_sub : genGroup (sdNormalCoreGens rec aut.t₁ aut.t₂) ≤ G_out :=
      Subgroup.closure_mono fun g hg => List.mem_append_left qEls hg
    have hind : ∀ σ : Perm (Fin R.natDegree), σ ∈ genGroup els' →
        ∃ (g : Perm (Fin f.natDegree)) (hg : g ∈ G_out),
          act ⟨g, hG_le g hg⟩ = (finCongr hRdeg).permCongr σ := by
      intro σ hσ_cl
      induction hσ_cl using Subgroup.closure_induction with
      | mem σ hσ =>
        have hσ_gal : σ ∈ GalLab R ℓR := (hels_mem σ).1 hσ
        obtain ⟨π, hπ_eq⟩ := (hres_mem σ).1 hσ_gal
        let g := qReps.getD (σ ⟨0, hRpos⟩).1 1
        have hg_mem : g ∈ G_out := Subgroup.subset_closure
          (List.mem_append_right _ (List.mem_map.2 ⟨σ, hσ, rfl⟩))
        have hlt : (σ ⟨0, hRpos⟩).1 < qReps.length := by rw [hqN, ← hRdeg]; exact (σ ⟨0, hRpos⟩).2
        have hget : g = qReps.get ⟨(σ ⟨0, hRpos⟩).1, hlt⟩ := List.getD_eq_getElem _ _ hlt
        have h0_g : act ⟨g, hG_le g hg_mem⟩ ⟨0, hpos⟩ = ⟨(σ ⟨0, hRpos⟩).1, hlt⟩ := by
          apply hact_uniq ⟨g, hG_le g hg_mem⟩ ⟨0, hpos⟩ ⟨(σ ⟨0, hRpos⟩).1, hlt⟩
          change (ι.permCongr (qReps.get ⟨(σ ⟨0, hRpos⟩).1, hlt⟩))⁻¹ *
              (ι.permCongr (g * qReps.get ⟨0, hpos⟩)) ∈ sdNormalCore (SDCarrier rec.t) rec.k
          rw [hget, hhead1, mul_one, inv_mul_cancel]
          exact (sdNormalCore (SDCarrier rec.t) rec.k).one_mem
        have h0_π : act π ⟨0, hpos⟩ = ⟨(σ ⟨0, hRpos⟩).1, hlt⟩ := by
          have h1 := congrArg (fun τ : Perm (Fin N) => τ ⟨0, hpos⟩) hπ_eq
          simp only [Equiv.permCongr_apply] at h1
          have h0c : (finCongr hRdeg).symm ⟨0, hpos⟩ = ⟨0, hRpos⟩ := Fin.ext rfl
          rw [h0c] at h1
          exact Fin.ext (congrArg Fin.val h1.symm)
        refine ⟨g, hg_mem, ?_⟩
        rw [hπ_eq]
        exact hact_inj0 ⟨g, hG_le g hg_mem⟩ π (h0_g.trans h0_π.symm)
      | one =>
        refine ⟨1, G_out.one_mem, ?_⟩
        rw [show (⟨1, (GalLab f ℓ).one_mem⟩ : GalLab f ℓ) = 1 from rfl, map_one]
        exact (permCongrHom (finCongr hRdeg)).map_one.symm
      | mul σ₁ σ₂ _ _ ih1 ih2 =>
        obtain ⟨g₁, hg₁, he1⟩ := ih1
        obtain ⟨g₂, hg₂, he2⟩ := ih2
        refine ⟨g₁ * g₂, G_out.mul_mem hg₁ hg₂, ?_⟩
        rw [show (⟨g₁ * g₂, hG_le (g₁ * g₂) (G_out.mul_mem hg₁ hg₂)⟩ : GalLab f ℓ) =
            ⟨g₁, hG_le g₁ hg₁⟩ * ⟨g₂, hG_le g₂ hg₂⟩ from rfl, map_mul, he1, he2]
        exact ((permCongrHom (finCongr hRdeg)).map_mul σ₁ σ₂).symm
      | inv σ₁ _ ih1 =>
        obtain ⟨g₁, hg₁, he1⟩ := ih1
        refine ⟨g₁⁻¹, G_out.inv_mem hg₁, ?_⟩
        rw [show (⟨g₁⁻¹, hG_le g₁⁻¹ (G_out.inv_mem hg₁)⟩ : GalLab f ℓ) =
            (⟨g₁, hG_le g₁ hg₁⟩ : GalLab f ℓ)⁻¹ from rfl, map_inv, he1]
        exact ((permCongrHom (finCongr hRdeg)).map_inv σ₁).symm
    refine ⟨hRpos, le_antisymm (fun g hg => hG_le g hg) fun π hπ => ?_⟩
    let σ := (finCongr hRdeg).symm.permCongr (act ⟨π, hπ⟩)
    have hσ_gal : σ ∈ GalLab R ℓR := (hres_mem σ).2 ⟨⟨π, hπ⟩, by ext x; simp [σ, Equiv.permCongr_apply]⟩
    have hσ_cl : σ ∈ genGroup els' := Subgroup.subset_closure ((hels_mem σ).2 hσ_gal)
    obtain ⟨g, hg, hact_eq⟩ := hind σ hσ_cl
    have hact_eq' : act ⟨g, hG_le g hg⟩ = act ⟨π, hπ⟩ := by
      refine hact_eq.trans ?_
      ext x; simp [σ, Equiv.permCongr_apply]
    have ha := hact ⟨g, hG_le g hg⟩ ⟨0, hpos⟩
    have hb := hact ⟨π, hπ⟩ ⟨0, hpos⟩
    rw [hact_eq'] at ha
    have hn_core : ι.permCongr (g⁻¹ * π) ∈ sdNormalCore (SDCarrier rec.t) rec.k := by
      have hp := (sdNormalCore (SDCarrier rec.t) rec.k).mul_mem
        ((sdNormalCore (SDCarrier rec.t) rec.k).inv_mem ha) hb
      dsimp only [qReps] at hhead1
      rw [List.get_eq_getElem] at hhead1
      simpa [ι, hhead1, Equiv.permCongr_mul, permCongr_inv', mul_assoc] using hp
    have hpi : π = g * (g⁻¹ * π) := by group
    rw [hpi]
    exact G_out.mul_mem hg (hcore_sub (hgal_le_core _ hn_core))
private theorem symOrbitalGraphsP_sdGraphSpec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) :
    SDGraphSpec f.natDegree (GalLab f ℓ) ((symOrbitalGraphsP f a).run O) := by
  obtain ⟨h1, h2⟩ := symOrbitalGraphsP_spec hO hg
  have hAdj : ∀ Γ : GraphData, (∀ i j : Fin Γ.N, Γ.adj i j = Γ.adj j i) →
      (∀ i : Fin Γ.N, Γ.adj i i = false) →
      ∀ x y : Fin Γ.N, Γ.toGraph.Adj x y ↔ Γ.adj x y = true := fun Γ hsym hloop x y => by
    simp only [GraphData.toGraph, hsym y x, or_self]
    refine ⟨fun h => h.2, fun h => ⟨fun hxy => ?_, h⟩⟩
    subst hxy; simp [hloop] at h
  refine ⟨fun Γ hΓ => ?_, fun x₀ => ?_⟩
  · obtain ⟨hN, hsym, hloop, hinv, hex⟩ := h1 Γ hΓ
    refine ⟨hN, hsym, hloop, fun g hg' i j => ?_, ?_⟩
    · have := hinv g hg' i j
      rw [hAdj Γ hsym hloop, hAdj Γ hsym hloop] at this
      exact Bool.eq_iff_iff.2 this
    · obtain ⟨x₀, hx₀⟩ := hex
      exact ⟨x₀, fun i j => by simpa [hAdj Γ hsym hloop] using hx₀ i j⟩
  · obtain ⟨Γ, hΓ, hN, hsym, hloop, hx₀⟩ := h2 x₀
    exact ⟨Γ, hΓ, hN, hsym, hloop, fun i j => by simpa [hAdj Γ hsym hloop] using hx₀ i j⟩

private theorem isPreprimitive_map_permCongr' {α β : Type*} (e : α ≃ β) (G : Subgroup (Perm α)) :
    MulAction.IsPreprimitive (G.map (permCongrHom e).toMonoidHom) β ↔ MulAction.IsPreprimitive G α := by
  let φ : G →* G.map (permCongrHom e).toMonoidHom :=
    (permCongrHom e).toMonoidHom.subgroupMap G
  have hφ : Function.Surjective φ := (permCongrHom e).toMonoidHom.subgroupMap_surjective G
  let ff : α →ₑ[φ] β := ⟨e, fun g x => by
    change e ((g : Perm α) x) = (e.permCongr (g : Perm α)) (e x)
    simp [Equiv.permCongr_apply]⟩
  exact (MulAction.isPreprimitive_congr hφ (f := ff) e.bijective).symm

theorem phaseASDProg_sound {O : GOracle} (hO : Level0Spec O)
    (_hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (phaseASDProg f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  classical
  set n := f.natDegree
  have hdeg_pos : 0 < n := by
    have h1 := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
    rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at h1
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hdeg_pos
  obtain ⟨hlan_comp, -⟩ := Core.landauLab_spec hO (Core.GoodInput.sepInput hg) hn4
  by_cases hcard : Nat.card (GalLab f ℓ) ≤ n ^ 4
  · obtain ⟨els, hels, -, hels_mem⟩ := hlan_comp hcard
    unfold phaseASDProg at hrun
    rw [Prog.run_bind, hels] at hrun
    simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    ext σ; constructor
    · intro hσ
      induction hσ using Subgroup.closure_induction with
      | mem x hx => exact (hels_mem x).1 hx
      | one => exact (GalLab f ℓ).one_mem
      | mul _ _ _ _ h1 h2 => exact (GalLab f ℓ).mul_mem h1 h2
      | inv _ _ h1 => exact (GalLab f ℓ).inv_mem h1
    · intro hσ; exact Subgroup.subset_closure ((hels_mem σ).2 hσ)
  · have hord : n ^ 4 < Nat.card (GalLab f ℓ) := lt_of_not_ge hcard
    have hnone_lan : (Core.landauLabP f a (n ^ 4)).run O = none :=
      (Core.landauLab_spec hO (Core.GoodInput.sepInput hg) hn4).2 hord
    unfold phaseASDProg at hrun
    rw [Prog.run_bind, hnone_lan] at hrun
    dsimp only at hrun
    rw [Prog.run_bind] at hrun
    set graphs := (symOrbitalGraphsP f a).run O
    rw [Prog.run_bind] at hrun
    cases hrec : (sdRelRecoverP n graphs).run O with
    | none => rw [hrec] at hrun; simp at hrun
    | some rec =>
      rw [hrec] at hrun
      dsimp only at hrun
      rw [Prog.run_bind] at hrun
      cases haut : (sdAutP rec).run O with
      | none => rw [haut] at hrun; simp at hrun
      | some aut =>
        rw [haut] at hrun
        dsimp only at hrun
        rw [Prog.run_bind, Prog.run_bind] at hrun
        let oFam := aut.outReps.map (sdOGenOfAut rec aut.t₁ aut.t₂)
        let pairsO := pairsLT oFam
        cases hwsO : (multilinearSepFamilyP f a 3 aut.outReps.length pairsO).run O with
        | none => rw [hwsO] at hrun; simp at hrun
        | some wsO =>
          rw [hwsO] at hrun
          dsimp only at hrun
          rw [Prog.run_bind, Prog.run_bind] at hrun
          let fFam := (List.finRange rec.k).map (sdFoliationList rec)
          let pairsF := pairsLT fFam
          cases hwsF : (multilinearSepFamilyP f a 2 rec.k pairsF).run O with
          | none => rw [hwsF] at hrun; simp at hrun
          | some wsF =>
            rw [hwsF] at hrun
            dsimp only at hrun
            let qReps := sdQuotientReps rec aut.outReps
            let N := qReps.length
            split_ifs at hrun with hN
            swap
            · simp at hrun
            obtain ⟨htab, hbij, hSimp, hNonab, -, -, hTop_fn⟩ := sdRelRecoverP_sound O n graphs hrec
            have hGspec := symOrbitalGraphsP_sdGraphSpec hO hg
            have hTop : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
                (GalLab f ℓ).map (permCongrHom (rec.diagEquiv htab hbij)).toMonoidHom ≤
                  sdTop (SDCarrier rec.t) rec.k :=
              hTop_fn (GalLab f ℓ) fun Γ hΓ hN' g hg' i j =>
                (hGspec.1 Γ hΓ).choose_spec.2.2.1 g hg' i j
            let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
            let ι := rec.diagEquiv htab hbij
            have hprim' : MulAction.IsPreprimitive
                ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) (DiagSpace (SDCarrier rec.t) rec.k) :=
              (isPreprimitive_map_permCongr' ι (GalLab f ℓ)).2 ((isPrimitiveGal_iff ℓ).1 hprim)
            have hcard_eq : Nat.card (DiagSpace (SDCarrier rec.t) rec.k) = n := by
              rw [Nat.card_eq_fintype_card, ← Fintype.card_congr ι]; simp
            have hord' : Nat.card (DiagSpace (SDCarrier rec.t) rec.k) ^ 4 <
                Nat.card ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) := by
              rw [hcard_eq, Subgroup.card_map_of_injective (permCongrHom ι).injective]
              exact hord
            have h2tk' : 2 * Nat.card (SDCarrier rec.t) < rec.k := by
              rw [Nat.card_eq_fintype_card]
              change 2 * Fintype.card (SDCarrier rec.t) < rec.k
              rw [Fintype.card_congr (Equiv.mk SDCarrier.val SDCarrier.mk (fun ⟨_⟩ => rfl) (fun _ => rfl)), Fintype.card_fin]
              exact rec.h2tk
            have hCore : sdNormalCore (SDCarrier rec.t) rec.k ≤
                (GalLab f ℓ).map (permCongrHom ι).toMonoidHom :=
              sd_auto_normal_of_primitive hPrimLit hSimp hNonab h2tk' hTop hprim' hord'
            obtain ⟨hgen, _, hhead, _, hout_ex, hreps, huniq⟩ :=
              ((sdAutP_spec O rec htab).1 aut haut)
            have hout_all : ∀ arr ∈ aut.outReps, IsAutArray (by have := rec.ht; omega) rec.mulT arr :=
              fun arr ha => (hout_ex arr ha).choose
            let stepLam : Option (List (Perm (Fin f.natDegree))) → ℤ →
                GProg (Option (List (Perm (Fin f.natDegree)))) := fun acc lam =>
              match acc with
              | some _ => pure acc
              | none => do
                let θ := (sdThetaE rec aut.t₁ aut.t₂ wsO wsF lam).toSLP
                let E : Fin N → SLP f.natDegree := fun q => θ.relabel (qReps.get q)
                match ← Core.labResP f a N E with
                | none => pure none
                | some (R, b) =>
                  match ← Core.landauLabP R b N with
                  | none => pure none
                  | some els =>
                    if hR : 0 < R.natDegree then
                      let qEls := els.map fun σ => qReps.getD (σ ⟨0, hR⟩).1 1
                      pure (some (sdNormalCoreGens rec aut.t₁ aut.t₂ ++ qEls))
                    else pure none
            have hfold : ∀ (l : List ℤ) (acc : Option (List (Perm (Fin f.natDegree)))),
                (∀ g, acc = some g → genGroup g = GalLab f ℓ) →
                ∀ g, (l.foldlM stepLam acc).run O = some g → genGroup g = GalLab f ℓ := by
              intro l
              induction l with
              | nil => intro acc hacc g hg_eq; exact hacc g hg_eq
              | cons lam l' ih =>
                intro acc hacc g hg_eq
                rw [List.foldlM_cons, Prog.run_bind] at hg_eq
                rcases acc with _ | accg
                · dsimp only [stepLam] at hg_eq
                  rw [Prog.run_bind] at hg_eq
                  cases hR : (Core.labResP f a N _).run O with
                  | none =>
                    rw [hR] at hg_eq; simp only [Prog.run_pure'] at hg_eq
                    exact ih none (fun _ h => by cases h) g hg_eq
                  | some Rb =>
                    rcases Rb with ⟨R, b⟩
                    rw [hR] at hg_eq; dsimp only at hg_eq; rw [Prog.run_bind] at hg_eq
                    cases hels : (Core.landauLabP R b N).run O with
                    | none =>
                      rw [hels] at hg_eq; simp only [Prog.run_pure'] at hg_eq
                      exact ih none (fun _ h => by cases h) g hg_eq
                    | some els =>
                      rw [hels] at hg_eq; dsimp only at hg_eq
                      obtain ⟨_, hstep_sound⟩ := sdStep_tower_spec hO hg htab hbij aut hgen hhead
                        hreps huniq hout_all hCore hTop hN wsO wsF lam hR
                      obtain ⟨hRpos, hgen_eq⟩ := hstep_sound els hels
                      rw [dite_eq_left hRpos] at hg_eq
                      simp only [Prog.run_pure'] at hg_eq
                      exact ih _ (fun g' hg' => by cases hg'; exact hgen_eq) _ hg_eq
                · simp only [stepLam, Prog.run_pure'] at hg_eq
                  exact ih (some accg) hacc _ hg_eq
            exact hfold ((List.range (N * N + 1)).map (fun i : ℕ => ((i : ℤ) + 1))) none
              (fun _ h => by cases h) _ hrun
private theorem foldlM_lam_complete {O : GOracle} {n : ℕ}
    (stepLam : Option (List (Perm (Fin n))) → ℤ → GProg (Option (List (Perm (Fin n)))))
    (hstep_some : ∀ (r : List (Perm (Fin n))) (lam : ℤ), (stepLam (some r) lam).run O = some r)
    {l : List ℤ} {lam₀ : ℤ} (hmem : lam₀ ∈ l)
    (hnone : ∃ g, (stepLam none lam₀).run O = some g) :
    ∃ g, (l.foldlM stepLam none).run O = some g := by
  have hgen : ∀ (l : List ℤ) (acc : Option (List (Perm (Fin n)))),
      (acc.isSome = true ∨ ∃ lam ∈ l, ∃ g, (stepLam none lam).run O = some g) →
      ∃ g, (l.foldlM stepLam acc).run O = some g := by
    intro l
    induction l with
    | nil =>
      intro acc h
      rcases h with ha | ⟨_, h, _⟩
      · exact Option.isSome_iff_exists.1 ha
      · cases h
    | cons lam l' ih =>
      intro acc h
      rw [List.foldlM_cons, Prog.run_bind]
      rcases acc with _ | r
      · rcases h with h0 | ⟨lam1, hlam1, g1, hg1⟩
        · cases h0
        · cases hst : (stepLam none lam).run O with
          | some g =>
            refine ⟨g, ?_⟩
            have hconst : ∀ (m : List ℤ) (r : List (Perm (Fin n))),
                (m.foldlM stepLam (some r)).run O = some r := by
              intro m; induction m with
              | nil => intro r; rfl
              | cons a as ih' =>
                intro r; rw [List.foldlM_cons, Prog.run_bind, hstep_some r a]; exact ih' r
            exact hconst l' g
          | none =>
            rcases List.mem_cons.1 hlam1 with rfl | hm'
            · rw [hg1] at hst; cases hst
            · exact ih none (Or.inr ⟨lam1, hm', g1, hg1⟩)
      · rw [hstep_some r lam]; exact ih (some r) (Or.inl rfl)
  exact hgen l none (Or.inr ⟨lam₀, hmem, hnone⟩)

private theorem length_le_maxPairLen_pairsLT {α : Type*} {l : List (List α)}
    (hl : 2 ≤ l.length) {S : List α} (hS : S ∈ l) :
    S.length ≤ maxPairLen (pairsLT l) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hS
  by_cases hi0 : i = 0
  · subst hi0
    have hp : (l.get ⟨0, hi⟩, l.get ⟨1, by omega⟩) ∈ pairsLT l :=
      (mem_pairsLT_iff l _).2 ⟨⟨0, hi⟩, ⟨1, by omega⟩, Fin.lt_def.2 (by simp), rfl⟩
    exact (maxPairLen_spec (pairsLT l) _ hp).1
  · have hp : (l.get ⟨0, by omega⟩, l.get ⟨i, hi⟩) ∈ pairsLT l :=
      (mem_pairsLT_iff l _).2 ⟨⟨0, by omega⟩, ⟨i, hi⟩, Fin.lt_def.2 (by simp; omega), rfl⟩
    exact (maxPairLen_spec (pairsLT l) _ hp).2

theorem phaseASDProg_complete {O : GOracle} (hO : Level0Spec O)
    (_hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    (hSD : IsSDType (GalLab f ℓ)) :
    ∃ gens : List (Perm (Fin f.natDegree)), (phaseASDProg f a).run O = some gens := by
  classical
  set n := f.natDegree
  have hdeg_pos : 0 < n := by
    have h1 := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
    rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at h1
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hdeg_pos
  obtain ⟨hlan_comp, hlan_none⟩ := Core.landauLab_spec hO (Core.GoodInput.sepInput hg) hn4
  by_cases hcard : Nat.card (GalLab f ℓ) ≤ n ^ 4
  · obtain ⟨els, hels, -⟩ := hlan_comp hcard
    refine ⟨els, ?_⟩
    unfold phaseASDProg; dsimp only; rw [Prog.run_bind, hels]; rfl
  · have hord : n ^ 4 < Nat.card (GalLab f ℓ) := lt_of_not_ge hcard
    have hnone_lan : (Core.landauLabP f a (n ^ 4)).run O = none := hlan_none hord
    have hord_f : Fintype.card (Fin n) ^ 4 < Nat.card (GalLab f ℓ) := by simpa using hord
    obtain ⟨T₀, _, _, _, k₀, hS₀, hNA₀, h60₀, hk3₀, h2tk₀, _, hm₀, ι₀, _, hTop₀, _⟩ :=
      sd_threshold_of_card_gt hPrimLit hSD hord_f
    have hprim₀ : MulAction.IsPreprimitive
        ((GalLab f ℓ).map (permCongrHom ι₀).toMonoidHom) (DiagSpace T₀ k₀) :=
      (isPreprimitive_map_permCongr' ι₀ (GalLab f ℓ)).2 ((isPrimitiveGal_iff ℓ).1 hprim)
    have hcard_ds₀ : Nat.card (DiagSpace T₀ k₀) = n := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_congr ι₀, Fintype.card_fin]
    have hord₀ : Nat.card (DiagSpace T₀ k₀) ^ 4 <
        Nat.card ((GalLab f ℓ).map (permCongrHom ι₀).toMonoidHom) := by
      rw [hcard_ds₀, Subgroup.card_map_of_injective (permCongrHom ι₀).injective]
      exact hord
    have hCore₀ : sdNormalCore T₀ k₀ ≤ (GalLab f ℓ).map (permCongrHom ι₀).toMonoidHom :=
      sd_auto_normal_of_primitive hPrimLit hS₀ hNA₀ h2tk₀ hTop₀ hprim₀ hord₀
    have hm₀' : Nat.card T₀ ^ (k₀ - 1) = n := by simpa using hm₀
    have hGspec := symOrbitalGraphsP_sdGraphSpec hO hg
    set graphs := (symOrbitalGraphsP f a).run O
    obtain ⟨rec, hrec⟩ := sdRelRecoverP_complete O hS₀ hNA₀ h60₀ (by omega) h2tk₀ hm₀' hCore₀ hTop₀ hGspec
    obtain ⟨htab, hbij, hSimp, hNonab, -, -, hTop_fn⟩ := sdRelRecoverP_sound O n graphs hrec
    have hTop : let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
        (GalLab f ℓ).map (permCongrHom (rec.diagEquiv htab hbij)).toMonoidHom ≤
          sdTop (SDCarrier rec.t) rec.k :=
      hTop_fn (GalLab f ℓ) fun Γ hΓ hN' g hg' i j => (hGspec.1 Γ hΓ).choose_spec.2.2.1 g hg' i j
    let ht0 : 0 < rec.t := by have := rec.ht; omega
    let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
    let ι := rec.diagEquiv htab hbij
    have hprim' : MulAction.IsPreprimitive
        ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) (DiagSpace (SDCarrier rec.t) rec.k) :=
      (isPreprimitive_map_permCongr' ι (GalLab f ℓ)).2 ((isPrimitiveGal_iff ℓ).1 hprim)
    have hcard_eq : Nat.card (DiagSpace (SDCarrier rec.t) rec.k) = n := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_congr ι, Fintype.card_fin]
    have hord' : Nat.card (DiagSpace (SDCarrier rec.t) rec.k) ^ 4 <
        Nat.card ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) := by
      rw [hcard_eq, Subgroup.card_map_of_injective (permCongrHom ι).injective]
      exact hord
    have h2tk' : 2 * Nat.card (SDCarrier rec.t) < rec.k := by
      rw [Nat.card_eq_fintype_card]
      change 2 * Fintype.card (SDCarrier rec.t) < rec.k
      rw [Fintype.card_congr (Equiv.mk SDCarrier.val SDCarrier.mk (fun ⟨_⟩ => rfl) (fun _ => rfl)), Fintype.card_fin]
      exact rec.h2tk
    have hCore : sdNormalCore (SDCarrier rec.t) rec.k ≤
        (GalLab f ℓ).map (permCongrHom ι).toMonoidHom :=
      sd_auto_normal_of_primitive hPrimLit hSimp hNonab h2tk' hTop hprim' hord'
    obtain ⟨aut, haut⟩ := (sdAutP_spec O rec htab).2 hSimp hPrimLit
    obtain ⟨hgen, hpos_out, hhead, -, hout_ex, hreps, huniq⟩ := (sdAutP_spec O rec htab).1 aut haut
    have hout_all : ∀ arr ∈ aut.outReps, IsAutArray ht0 rec.mulT arr :=
      fun arr ha => (hout_ex arr ha).choose
    let oFam := aut.outReps.map (sdOGenOfAut rec aut.t₁ aut.t₂)
    let pairsO := pairsLT oFam
    let famO := if aut.outReps.length ≤ 1 then [] else oFam
    have ho_len : famO.length ≤ aut.outReps.length := by
      dsimp only [famO]; split_ifs <;> simp [oFam]
    have ho_nd : ∀ S ∈ famO, S.Nodup := by
      intro S hS; dsimp only [famO] at hS; split_ifs at hS
      · cases hS
      · obtain ⟨arr, harr, rfl⟩ := List.mem_map.1 hS
        exact (sdOGenOfAut_spec rec htab hbij aut.t₁ aut.t₂ arr (hout_all arr harr)).1
    have ho_max : ∀ S ∈ famO, S.length ≤ maxPairLen pairsO := by
      intro S hS; dsimp only [famO] at hS; split_ifs at hS with h1
      · cases hS
      · exact length_le_maxPairLen_pairsLT (by simp [oFam]; omega) hS
    have ho_mem : ∀ p ∈ pairsO, p.1 ∈ famO ∧ p.2 ∈ famO := by
      intro p hp
      obtain ⟨i, j, hij, rfl⟩ := (mem_pairsLT_iff oFam p).1 hp
      have hgt1 : ¬ aut.outReps.length ≤ 1 := by
        have hij' : i.1 < j.1 := Fin.lt_def.1 hij
        have hj' : j.1 < aut.outReps.length := by simpa [oFam] using j.2
        omega
      have hfamO : famO = oFam := by
        dsimp only [famO]
        exact if_neg hgt1
      rw [hfamO]
      exact ⟨List.get_mem oFam i, List.get_mem oFam j⟩
    have ho_hne : ∀ p ∈ pairsO, p.1.toFinset ≠ p.2.toFinset := by
      intro p hp heq
      obtain ⟨i, j, hij, rfl⟩ := (mem_pairsLT_iff oFam p).1 hp
      simp only [oFam] at i j
      let i' : Fin aut.outReps.length := ⟨i.1, by simpa using i.2⟩
      let j' : Fin aut.outReps.length := ⟨j.1, by simpa using j.2⟩
      have hne' : i' ≠ j' := fun h => (ne_of_lt hij) (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
      have hiα := hout_all _ (List.get_mem _ i')
      have hjα := hout_all _ (List.get_mem _ j')
      have hset : sdOGenSet (SDCarrier rec.t) rec.k ⟨aut.t₁⟩ ⟨aut.t₂⟩ (hiα.toMulAut htab) =
          sdOGenSet (SDCarrier rec.t) rec.k ⟨aut.t₁⟩ ⟨aut.t₂⟩ (hjα.toMulAut htab) := by
        ext v
        obtain ⟨u, rfl⟩ : ∃ u : Fin 3 → Fin n, v = fun r => ι (u r) :=
          ⟨fun r => ι.symm (v r), funext fun r => (ι.apply_symm_apply (v r)).symm⟩
        have hmem_iff : u ∈ (oFam.get i) ↔ u ∈ (oFam.get j) := by
          dsimp only at heq
          rw [← List.mem_toFinset, heq, List.mem_toFinset]
        have h1 : oFam.get i = sdOGenOfAut rec aut.t₁ aut.t₂ (aut.outReps.get i') := by simp [oFam, i']
        have h2 : oFam.get j = sdOGenOfAut rec aut.t₁ aut.t₂ (aut.outReps.get j') := by simp [oFam, j']
        rw [h1, (sdOGenOfAut_spec rec htab hbij aut.t₁ aut.t₂ _ hiα).2.2 u] at hmem_iff
        rw [h2, (sdOGenOfAut_spec rec htab hbij aut.t₁ aut.t₂ _ hjα).2.2 u] at hmem_iff
        exact hmem_iff
      have hq := (sd_stab_sdOGenSet_eq (k := rec.k) (by have := rec.hk; omega) hgen _ _).1 hset
      exact huniq i' j' hne' hiα hjα hq
    have ho_gal : ∀ π ∈ GalLab f ℓ, TupleFamilyStable famO π := by
      intro π hπ S hS
      dsimp only [famO] at hS ⊢
      split_ifs at hS ⊢
      · cases hS
      · obtain ⟨arr, harr, rfl⟩ := List.mem_map.1 hS
        have hα := hout_all arr harr
        obtain ⟨s, β, τ, hπ_eq⟩ := hTop ⟨π, hπ, rfl⟩
        obtain ⟨arr', harr', hα', hq'⟩ := hreps (β * hα.toMulAut htab)
        have hα'' := hout_all arr' harr'
        have hq'' : (QuotientGroup.mk (hα''.toMulAut htab) : MulAut (SDCarrier rec.t) ⧸ innAut (SDCarrier rec.t)) =
            QuotientGroup.mk (β * hα.toMulAut htab) := by
          have : hα''.toMulAut htab = hα'.toMulAut htab := by ext x; rfl
          rwa [this]
        have hstab_set := (sd_stab_sdOGenSet_eq (k := rec.k) (by have := rec.hk; omega) hgen
          (hα''.toMulAut htab) (β * hα.toMulAut htab)).2 hq''
        refine ⟨sdOGenOfAut rec aut.t₁ aut.t₂ arr', List.mem_map.2 ⟨arr', harr', rfl⟩, fun u => ?_⟩
        rw [(sdOGenOfAut_spec rec htab hbij aut.t₁ aut.t₂ arr hα).2.2 u,
          (sdOGenOfAut_spec rec htab hbij aut.t₁ aut.t₂ arr' hα'').2.2 (fun r => π (u r))]
        have hperm_eq : (fun r => ι (π (u r))) = fun r => (ι.permCongr π) (ι (u r)) := by
          funext r; simp
        change ι.permCongr π = sdPerm s β τ at hπ_eq
        rw [hperm_eq, hπ_eq, hstab_set, sd_perm_sdOGenSet]
    obtain ⟨wsO, hwsO_run, -, -, hwsO_sep⟩ := multilinearSepFamilyP_complete hO hg 3 aut.outReps.length
      famO pairsO ho_len ho_nd ho_max ho_mem ho_hne ho_gal
    let fFam := (List.finRange rec.k).map (sdFoliationList rec)
    let pairsF := pairsLT fFam
    have hf_len : fFam.length ≤ rec.k := by simp [fFam]
    have hf_nd : ∀ S ∈ fFam, S.Nodup := by
      intro S hS; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hS
      exact (sdFoliationList_spec rec htab hbij i).1
    have hf_max : ∀ S ∈ fFam, S.length ≤ maxPairLen pairsF :=
      fun S hS => length_le_maxPairLen_pairsLT (by simp [fFam]; have := rec.hk; omega) hS
    have hf_mem : ∀ p ∈ pairsF, p.1 ∈ fFam ∧ p.2 ∈ fFam := by
      intro p hp; obtain ⟨i, j, -, rfl⟩ := (mem_pairsLT_iff fFam p).1 hp
      exact ⟨List.get_mem fFam i, List.get_mem fFam j⟩
    have hf_hne : ∀ p ∈ pairsF, p.1.toFinset ≠ p.2.toFinset := by
      intro p hp heq
      obtain ⟨i, j, hij, rfl⟩ := (mem_pairsLT_iff fFam p).1 hp
      simp only [fFam] at i j
      let i' : Fin rec.k := ⟨i.1, by simpa using i.2⟩
      let j' : Fin rec.k := ⟨j.1, by simpa using j.2⟩
      have hne' : i' ≠ j' := fun h => (ne_of_lt hij) (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
      have hspec_i := sdFoliationList_spec rec htab hbij i'
      have hlen_pos : 0 < (fFam.get i).length := by
        have : fFam.get i = sdFoliationList rec i' := by simp [fFam, i']
        rw [this, hspec_i.2.1]
        exact Nat.mul_pos (by have := hg.1.isPrimitive; exact hdeg_pos) (by have := rec.ht; omega)
      obtain ⟨u, hu⟩ := List.length_pos_iff_exists_mem.1 hlen_pos
      have hu' : u ∈ fFam.get j := by
        rw [← List.mem_toFinset, ← heq, List.mem_toFinset]; exact hu
      have h1 : fFam.get i = sdFoliationList rec i' := by simp [fFam, i']
      have h2 : fFam.get j = sdFoliationList rec j' := by simp [fFam, j']
      rw [h1, hspec_i.2.2 u] at hu
      rw [h2, (sdFoliationList_spec rec htab hbij j').2.2 u] at hu'
      exact Set.disjoint_left.1 (sd_foliation_disjoint (by have := rec.hk; omega) hne') hu hu'
    have hf_gal : ∀ π ∈ GalLab f ℓ, TupleFamilyStable fFam π := by
      intro π hπ S hS
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hS
      obtain ⟨s, β, τ, hπ_eq⟩ := hTop ⟨π, hπ, rfl⟩
      refine ⟨sdFoliationList rec (τ i), List.mem_map.2 ⟨τ i, List.mem_finRange _, rfl⟩, fun u => ?_⟩
      rw [(sdFoliationList_spec rec htab hbij i).2.2 u,
        (sdFoliationList_spec rec htab hbij (τ i)).2.2 (fun r => π (u r))]
      have hperm_eq : (fun r => ι (π (u r))) = fun r => (ι.permCongr π) (ι (u r)) := by
        funext r; simp
      change ι.permCongr π = sdPerm s β τ at hπ_eq
      rw [hperm_eq, hπ_eq, sd_perm_sdFoliationSet]
    obtain ⟨wsF, hwsF_run, -, -, hwsF_sep⟩ := multilinearSepFamilyP_complete hO hg 2 rec.k
      fFam pairsF hf_len hf_nd hf_max hf_mem hf_hne hf_gal
    let qReps := sdQuotientReps rec aut.outReps
    let N := qReps.length
    have hN : 0 < N := by change 0 < (sdQuotientReps rec aut.outReps).length; rw [sdQuotientReps_length]; omega
    obtain ⟨lam₀, hlam₀_mem, hlam₀_inj⟩ :=
      exists_lam_sdTheta_injective ℓ htab hbij aut hout_all wsO hwsO_sep wsF hwsF_sep
    let stepLam : Option (List (Perm (Fin f.natDegree))) → ℤ →
        GProg (Option (List (Perm (Fin f.natDegree)))) := fun acc lam =>
      match acc with
      | some _ => pure acc
      | none => do
        let θ := (sdThetaE rec aut.t₁ aut.t₂ wsO wsF lam).toSLP
        let E : Fin N → SLP f.natDegree := fun q => θ.relabel (qReps.get q)
        match ← Core.labResP f a N E with
        | none => pure none
        | some (R, b) =>
          match ← Core.landauLabP R b N with
          | none => pure none
          | some els =>
            if hR : 0 < R.natDegree then
              let qEls := els.map fun σ => qReps.getD (σ ⟨0, hR⟩).1 1
              pure (some (sdNormalCoreGens rec aut.t₁ aut.t₂ ++ qEls))
            else pure none
    have hstep_lam0 : ∃ g, (stepLam none lam₀).run O = some g := by
      let θ₀ := (sdThetaE rec aut.t₁ aut.t₂ wsO wsF lam₀).toSLP
      let E₀ : Fin N → SLP f.natDegree := fun q => θ₀.relabel (qReps.get q)
      have hstab₀ := sdStep_hstab ℓ htab hbij aut hgen hhead hreps huniq hout_all hTop hN wsO wsF lam₀
      obtain ⟨hRinj_iff, -⟩ := Core.labRes_spec hO hg N E₀ hstab₀
      have hne_none : (Core.labResP f a N E₀).run O ≠ none := fun h => hRinj_iff.1 h hlam₀_inj
      obtain ⟨⟨R, b⟩, hR⟩ := Option.ne_none_iff_exists'.1 hne_none
      obtain ⟨⟨els, hels⟩, hsound⟩ := sdStep_tower_spec hO hg htab hbij aut hgen hhead
        hreps huniq hout_all hCore hTop hN wsO wsF lam₀ hR
      obtain ⟨hRpos, -⟩ := hsound els hels
      refine ⟨sdNormalCoreGens rec aut.t₁ aut.t₂ ++
        els.map fun σ => qReps.getD (σ ⟨0, hRpos⟩).1 1, ?_⟩
      dsimp only [stepLam]
      rw [Prog.run_bind, hR]
      dsimp only
      rw [Prog.run_bind, hels]
      dsimp only
      rw [dite_eq_left hRpos]
      rfl
    obtain ⟨gens, hgens⟩ := foldlM_lam_complete stepLam (fun _ _ => rfl) hlam₀_mem hstep_lam0
    refine ⟨gens, ?_⟩
    unfold phaseASDProg
    dsimp only
    rw [Prog.run_bind, hnone_lan]
    dsimp only
    rw [Prog.run_bind]
    change (sdRelRecoverP n graphs >>= _).run O = _
    rw [Prog.run_bind, hrec]
    dsimp only
    rw [Prog.run_bind, haut]
    dsimp only
    rw [Prog.run_bind, Prog.run_bind, hwsO_run]
    dsimp only
    rw [Prog.run_bind, Prog.run_bind, hwsF_run]
    dsimp only
    split_ifs
    · exact hgens
    · omega
private theorem slpMeasure_relabel {n : ℕ} (P : SLP n) (π : Perm (Fin n)) :
    slpMeasure (P.relabel π) = slpMeasure P := by
  have hcb : ∀ (g : SLPGate n), (g.relabel π).constBits = g.constBits := by
    intro g; cases g <;> rfl
  have hsz : (P.relabel π).size = P.size := by
    simp only [SLP.size, SLP.relabel, List.length_map, List.map_map]
    congr 1; congr 1; exact List.map_congr_left fun g _ => hcb g
  have hd : ∀ (es : List ℕ) (g : SLPGate n), (g.relabel π).deg es = g.deg es := by
    intro es g; cases g <;> rfl
  have hdegs : (P.relabel π).degs = P.degs := by
    unfold SLP.degs SLP.relabel
    have hscan : ∀ (gs : List (SLPGate n)) (acc : List ℕ),
        slpScan (fun es g => g.deg es) (gs.map (SLPGate.relabel π)) acc =
          slpScan (fun es g => g.deg es) gs acc := by
      intro gs
      induction gs with
      | nil => intro acc; rfl
      | cons g gs ih => intro acc; simp only [List.map_cons, slpScan_cons, hd]; exact ih _
    exact hscan P.gates []
  have hdeg : (P.relabel π).deg = P.deg := by simp only [SLP.deg, hdegs]
  simp only [slpMeasure, hsz, hdeg]

private theorem nodes_comboMultilinearE_le {n d M L : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) (hM : ws.length ≤ M) (hL : S.length ≤ L) :
    (comboMultilinearE n d ws S).nodes ≤ M * (L * (d * (2 * n + 2) + 2) + 5) + 1 := by
  unfold comboMultilinearE
  rw [SExpr.nodes_sumE]
  have hn : ∀ x ∈ ws.map (fun p => SExpr.mul (.const p.1) (multilinearSumE n d p.2 S)),
      x.nodes + 1 ≤ S.length * (d * (2 * n + 2) + 2) + 5 := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    simp only [SExpr.nodes, multilinearSumE, SExpr.nodes_sumE]
    have hm := SExpr.sum_map_le (S.map (monomTupleE n d p.2)) (fun (y : SExpr n) => y.nodes + 1)
      (d * (2 * n + 2) + 2) fun y hy => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
        have := nodes_monomTupleE_le p.2 u
        omega
    rw [List.length_map] at hm; omega
  have hns := SExpr.sum_map_le _ (fun (y : SExpr n) => y.nodes + 1)
    (S.length * (d * (2 * n + 2) + 2) + 5) hn
  rw [List.length_map] at hns
  have hm : ws.length * (S.length * (d * (2 * n + 2) + 2) + 5) ≤
      M * (L * (d * (2 * n + 2) + 2) + 5) :=
    Nat.mul_le_mul hM (Nat.add_le_add_right (Nat.mul_le_mul_right _ hL) 5)
  omega

private theorem cbits_comboMultilinearE_le {n d M L W : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) (hM : ws.length ≤ M) (hL : S.length ≤ L)
    (hW : ∀ p ∈ ws, p.1.natAbs ≤ W) :
    (comboMultilinearE n d ws S).cbits ≤ M * (L * (2 * d + 2) + (W + 2)) + 1 := by
  unfold comboMultilinearE
  rw [SExpr.cbits_sumE]
  have hc : ∀ x ∈ ws.map (fun p => SExpr.mul (.const p.1) (multilinearSumE n d p.2 S)),
      x.cbits ≤ S.length * (2 * d + 2) + (W + 2) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    simp only [SExpr.cbits, multilinearSumE, SExpr.cbits_sumE]
    have hm := SExpr.sum_map_le (S.map (monomTupleE n d p.2)) SExpr.cbits (2 * d + 2) fun y hy => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
      exact cbits_monomTupleE_le p.2 u
    rw [List.length_map] at hm
    have hbl : bitLen p.1 ≤ W + 1 := (bitLen_le_natAbs_add_one p.1).trans (by have := hW p hp; omega)
    omega
  have hcs := SExpr.sum_map_le _ SExpr.cbits (S.length * (2 * d + 2) + (W + 2)) hc
  rw [List.length_map] at hcs
  have hm : ws.length * (S.length * (2 * d + 2) + (W + 2)) ≤ M * (L * (2 * d + 2) + (W + 2)) :=
    Nat.mul_le_mul hM (Nat.add_le_add_right (Nat.mul_le_mul_right _ hL) (W + 2))
  omega

private theorem tdeg_comboMultilinearE_le {n d M L : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) (hM : ws.length ≤ M) (hL : S.length ≤ L) :
    (comboMultilinearE n d ws S).tdeg ≤ d * (n + 1) + L + M + 4 := by
  unfold comboMultilinearE
  have htd : ∀ x ∈ ws.map (fun p => SExpr.mul (.const p.1) (multilinearSumE n d p.2 S)),
      x.tdeg ≤ d * (n + 1) + L + 3 := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    simp only [SExpr.tdeg, multilinearSumE]
    have hm := SExpr.tdeg_sumE_le (S.map (monomTupleE n d p.2)) (d * (n + 1) + 1) fun y hy => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
      exact tdeg_monomTupleE_le p.2 u
    rw [List.length_map] at hm
    omega
  have hs := SExpr.tdeg_sumE_le _ (d * (n + 1) + L + 3) htd
  rw [List.length_map] at hs
  omega

private theorem slpMeasure_sdThetaE_le {m : ℕ} (rec : SDRecovery m) (t₁ t₂ : Fin rec.t)
    (wsO : List (ℤ × (Fin 3 → Fin m))) (wsF : List (ℤ × (Fin 2 → Fin m))) (lam : ℤ)
    {MO MF LO LF W X : ℕ} (hlam : lam.natAbs ≤ W)
    (hmX : m ≤ X) (hkX : rec.k ≤ X)
    (hMO : wsO.length ≤ MO) (hLO : (sdOGenOfAut rec t₁ t₂ ((List.finRange rec.t).map id).toArray).length ≤ LO)
    (hWO : ∀ p ∈ wsO, p.1.natAbs ≤ W)
    (hMF : wsF.length ≤ MF) (hLF : ∀ i : Fin rec.k, (sdFoliationList rec i).length ≤ LF)
    (hWF : ∀ p ∈ wsF, p.1.natAbs ≤ W) :
    slpMeasure (sdThetaE rec t₁ t₂ wsO wsF lam).toSLP ≤
      (MO * (LO * (3 * (2 * X + 2) + 2) + 5) + 1 +
        (X * X * (2 * (MF * (LF * (2 * (2 * X + 2) + 2) + 5) + 1) + 2) + 1) + 3) +
      (MO * (LO * 8 + (W + 2)) + 1 +
        (X * X * (2 * (MF * (LF * 6 + (W + 2)) + 1)) + 2) + (W + 1)) +
      ((3 * (X + 1) + LO + MO + 4) +
        (X * X * (2 * (X + 1) + LF + MF + 5) + 1) + 2) := by
  let idArr : Array (Fin rec.t) := ((List.finRange rec.t).map id).toArray
  let eO := sdThetaOutE rec t₁ t₂ wsO
  let eS := sdThetaSgnE rec wsF
  have h1 := nodes_comboMultilinearE_le (n := m) (d := 3) (M := MO) (L := LO) wsO _ hMO hLO
  have h1' : eO.nodes ≤ MO * (LO * (3 * (2 * X + 2) + 2) + 5) + 1 := by
    refine h1.trans ?_; gcongr
  have h2 := cbits_comboMultilinearE_le (n := m) (d := 3) (M := MO) (L := LO) (W := W) wsO _ hMO hLO hWO
  have h3 := tdeg_comboMultilinearE_le (n := m) (d := 3) (M := MO) (L := LO) wsO _ hMO hLO
  have h3' : eO.tdeg ≤ 3 * (X + 1) + LO + MO + 4 := by refine h3.trans ?_; gcongr
  let pairsK := pairsLT (List.finRange rec.k)
  have hpk_len : pairsK.length ≤ X * X := by
    have hnd := nodup_pairsLT (List.nodup_finRange rec.k)
    have hsub : pairsK.toFinset ⊆ (Finset.univ : Finset (Fin rec.k × Fin rec.k)) := fun _ _ => Finset.mem_univ _
    have hc : pairsK.length ≤ (Finset.univ : Finset (Fin rec.k × Fin rec.k)).card := by
      rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    exact hc.trans (Nat.mul_le_mul hkX hkX)
  have hs_n : eS.nodes ≤ X * X * (2 * (MF * (LF * (2 * (2 * X + 2) + 2) + 5) + 1) + 2) + 1 := by
    dsimp only [eS]; unfold sdThetaSgnE
    rw [SExpr.nodes_prodE]
    refine Nat.add_le_add_right
      ((SExpr.sum_map_le _ _ (2 * (MF * (LF * (2 * (2 * X + 2) + 2) + 5) + 1) + 2) fun x hx => ?_).trans ?_) 1
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      have hn1 := nodes_comboMultilinearE_le (n := m) (d := 2) (M := MF) (L := LF) wsF (sdFoliationList rec p.1) hMF (hLF p.1)
      have hn2 := nodes_comboMultilinearE_le (n := m) (d := 2) (M := MF) (L := LF) wsF (sdFoliationList rec p.2) hMF (hLF p.2)
      simp only [SExpr.nodes]
      have : MF * (LF * (2 * (2 * m + 2) + 2) + 5) ≤ MF * (LF * (2 * (2 * X + 2) + 2) + 5) := by gcongr
      omega
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ hpk_len
  have hs_c : eS.cbits ≤ X * X * (2 * (MF * (LF * 6 + (W + 2)) + 1)) + 2 := by
    dsimp only [eS]; unfold sdThetaSgnE
    rw [SExpr.cbits_prodE]
    refine Nat.add_le_add_right
      ((SExpr.sum_map_le _ _ (2 * (MF * (LF * 6 + (W + 2)) + 1)) fun x hx => ?_).trans ?_) 2
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      have hc1 := cbits_comboMultilinearE_le (n := m) (d := 2) (M := MF) (L := LF) (W := W) wsF (sdFoliationList rec p.1) hMF (hLF p.1) hWF
      have hc2 := cbits_comboMultilinearE_le (n := m) (d := 2) (M := MF) (L := LF) (W := W) wsF (sdFoliationList rec p.2) hMF (hLF p.2) hWF
      have h222 : 2 * 2 + 2 = 6 := rfl
      rw [h222] at hc1 hc2
      simp only [SExpr.cbits] at *; omega
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ hpk_len
  have hs_t : eS.tdeg ≤ X * X * (2 * (X + 1) + LF + MF + 5) + 1 := by
    dsimp only [eS]; unfold sdThetaSgnE
    rw [SExpr.tdeg_prodE]
    refine Nat.add_le_add_right
      ((SExpr.sum_map_le _ _ (2 * (X + 1) + LF + MF + 5) fun x hx => ?_).trans ?_) 1
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      have ht1 := tdeg_comboMultilinearE_le (n := m) (d := 2) (M := MF) (L := LF) wsF (sdFoliationList rec p.1) hMF (hLF p.1)
      have ht2 := tdeg_comboMultilinearE_le (n := m) (d := 2) (M := MF) (L := LF) wsF (sdFoliationList rec p.2) hMF (hLF p.2)
      simp only [SExpr.tdeg]
      have : 2 * (m + 1) + LF + MF + 4 ≤ 2 * (X + 1) + LF + MF + 4 := by gcongr
      omega
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ hpk_len
  have h2' : eO.cbits ≤ MO * (LO * 8 + (W + 2)) + 1 := by
    rwa [show 2 * 3 + 2 = 8 from rfl] at h2
  have hsz : (SExpr.add eO (SExpr.mul (.const lam) eS)).toSLP.size =
      (SExpr.add eO (SExpr.mul (.const lam) eS)).nodes +
      (SExpr.add eO (SExpr.mul (.const lam) eS)).cbits := SExpr.size_toSLP _
  have hdg : (SExpr.add eO (SExpr.mul (.const lam) eS)).toSLP.deg ≤
      (SExpr.add eO (SExpr.mul (.const lam) eS)).tdeg := SExpr.deg_toSLP_le _
  have hbl : bitLen lam ≤ W + 1 := (bitLen_le_natAbs_add_one lam).trans (by omega)
  change slpMeasure (SExpr.add eO (SExpr.mul (.const lam) eS)).toSLP ≤ _
  simp only [slpMeasure, hsz, SExpr.nodes, SExpr.cbits] at *
  have htdeg_top : (SExpr.add eO (SExpr.mul (.const lam) eS)).tdeg ≤
      (3 * (X + 1) + LO + MO + 4) + (X * X * (2 * (X + 1) + LF + MF + 5) + 1) + 2 := by
    simp only [SExpr.tdeg]; omega
  omega

private theorem sd_rec_params_le {m : ℕ} (rec : SDRecovery m) :
    rec.t ≤ m ∧ rec.k ≤ m + 1 := by
  have ht : 60 ≤ rec.t := rec.ht
  have hk : 5 ≤ rec.k := rec.hk
  have hm : rec.t ^ (rec.k - 1) = m := rec.hm
  have ht_le : rec.t ≤ m := by
    calc rec.t = rec.t ^ 1 := (pow_one _).symm
      _ ≤ rec.t ^ (rec.k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = m := hm
  have h2k : rec.k - 1 ≤ m := by
    have h1 : rec.k - 1 < 2 ^ (rec.k - 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (rec.k - 1) ≤ rec.t ^ (rec.k - 1) := Nat.pow_le_pow_left (by omega) (rec.k - 1)
    omega
  exact ⟨ht_le, by omega⟩

private theorem sd_outReps_len_le {m : ℕ} {rec : SDRecovery m} {O : GOracle} {aut : SDAutData rec.t}
    (haut : (sdAutP rec).run O = some aut) :
    aut.outReps.length ≤ rec.t * rec.t + 1 := by
  unfold sdAutP at haut
  simp only [Prog.run_bind] at haut
  cases hf : findGenPair rec.t (by have := rec.ht; omega) rec.mulT with
  | none => rw [hf] at haut; cases haut
  | some p =>
    rw [hf] at haut; simp only [Prog.run_pure', Option.some.injEq] at haut
    subst haut
    let rawAuts := (List.finRange rec.t).flatMap fun y₁ =>
      (List.finRange rec.t).filterMap fun y₂ =>
        extendAutMap rec.t (by have := rec.ht; omega) rec.mulT p.1 p.2 y₁ y₂
    have hfold : ∀ (l : List (Array (Fin rec.t))) (acc : List (Array (Fin rec.t))),
        (l.foldl (fun reps α =>
          if reps.any (sameOutCoset rec.t (by have := rec.ht; omega) rec.mulT rec.invT p.1 p.2 α)
          then reps else reps ++ [α]) acc).length ≤ acc.length + l.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons a l ih =>
        intro acc; rw [List.foldl_cons]
        split_ifs
        · exact (ih acc).trans (by simp)
        · exact (ih (acc ++ [a])).trans (by simp; omega)
    have hraw : rawAuts.length ≤ rec.t * rec.t := by
      dsimp only [rawAuts]
      rw [List.length_flatMap]
      refine (List.sum_le_length_nsmul _ rec.t fun x hx => ?_).trans (by simp)
      obtain ⟨y₁, -, rfl⟩ := List.mem_map.1 hx
      exact (List.length_filterMap_le _ _).trans (by simp)
    exact (hfold rawAuts [((List.finRange rec.t).map id).toArray]).trans (by simp; omega)

private theorem sdOGenOfAut_len_le {m : ℕ} (rec : SDRecovery m) (t₁ t₂ : Fin rec.t)
    (α : Array (Fin rec.t)) : (sdOGenOfAut rec t₁ t₂ α).length ≤ m * rec.k * rec.t := by
  unfold sdOGenOfAut
  refine (length_dedupFirst_le _).trans ?_
  simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_assoc]

private theorem sdFoliationList_len_le {m : ℕ} (rec : SDRecovery m) (i : Fin rec.k) :
    (sdFoliationList rec i).length ≤ m * rec.t := by
  unfold sdFoliationList
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ rec.t fun x hx => ?_).trans (by simp)
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)
private theorem multilinearSepFamilyP_shape {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ))
    (d M : ℕ) (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
    (ws : List (ℤ × (Fin d → Fin f.natDegree)))
    (hws : (multilinearSepFamilyP f a d M pairs).run O = some ws) :
    ws.length = pairs.length ∧ ∀ q ∈ ws, q.1.natAbs ≤ pairs.length := by
  unfold multilinearSepFamilyP multilinearSepWithPrecP at hws
  dsimp only at hws
  rw [Prog.run_bind] at hws
  have hs := multilinearSepFromApproxP_spec f.natDegree d _ _ ((labApproxP f a _).run O) pairs ws hws
  exact ⟨hs.1, hs.2.1⟩

private theorem symOrbitalGraphsP_length_le {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      ((symOrbitalGraphsP f a).run O).length ≤ K * (f.natDegree ^ 2 + inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := tupleOrbFastP_size hO hA 2
  refine ⟨K, fun f a => ?_⟩
  unfold symOrbitalGraphsP
  simp only [Prog.run_bind, Prog.run_pure', List.length_map]
  have hle : ∀ l : List (List (Fin 2 ↪ Fin f.natDegree)),
      (l.filterMap List.head?).length ≤ (l.map List.length).sum := by
    intro l; induction l with
    | nil => simp
    | cons x l ih =>
      cases x with
      | nil => exact ih.trans (by simp)
      | cons h t => simp [List.head?]; omega
  exact (hle _).trans (hK f a)

private theorem pairsLT_length_le {α : Type*} (l : List α) :
    (pairsLT l).length ≤ l.length * l.length := by
  induction l with
  | nil => simp [pairsLT, pairsLT.go]
  | cons x xs ih =>
    change ((xs.map (x, ·)) ++ pairsLT xs).length ≤ (xs.length + 1) * (xs.length + 1)
    rw [List.length_append, List.length_map]
    have : xs.length * xs.length ≤ (xs.length + 1) * (xs.length + 1) := by nlinarith
    nlinarith

private theorem maxPairLen_pairsLT_le {α : Type*} {l : List (List α)} {L : ℕ}
    (hL : ∀ S ∈ l, S.length ≤ L) :
    maxPairLen (pairsLT l) ≤ L := by
  have hgen : ∀ (ps : List (List α × List α)) (m₀ : ℕ), m₀ ≤ L →
      (∀ p ∈ ps, p.1.length ≤ L ∧ p.2.length ≤ L) →
      ps.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ ≤ L := by
    intro ps
    induction ps with
    | nil => intro m₀ hm₀ _; simpa using hm₀
    | cons p ps ih =>
      intro m₀ hm₀ hps
      rw [List.foldl_cons]
      have hp := hps p List.mem_cons_self
      exact ih _ (max_le hm₀ (max_le hp.1 hp.2)) (fun q hq => hps q (List.mem_cons_of_mem _ hq))
  refine hgen (pairsLT l) 0 (Nat.zero_le L) fun p hp => ?_
  obtain ⟨i, j, -, rfl⟩ := (mem_pairsLT_iff l p).1 hp
  exact ⟨hL _ (List.get_mem l i), hL _ (List.get_mem l j)⟩
theorem phaseASDProg_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (phaseASDProg f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Cstep := K₀ * 3 ^ K₀
  obtain ⟨K_ll, hK_ll⟩ := Core.landauLab_cost hO hA
  obtain ⟨K_sg, hK_sg⟩ := symOrbitalGraphsP_cost hO hA
  obtain ⟨K_gl, hK_gl⟩ := symOrbitalGraphsP_length_le hO hA
  obtain ⟨K_sr, hK_sr⟩ := sdRelRecoverP_cost hO
  obtain ⟨K_au, hK_au⟩ := sdAutP_cost hO
  obtain ⟨K_ms, hK_ms⟩ := cost_multilinearSepFamilyP hO hA
  obtain ⟨K_lr, hK_lr⟩ := Core.labRes_cost hO hA
  let GLB : ℕ → ℕ := fun X => K_gl * (X ^ 2 + X + 2) ^ K_gl
  let OR : ℕ → ℕ := fun X => X * X + 1
  let PO : ℕ → ℕ := fun X => OR X * OR X
  let PF : ℕ → ℕ := fun X => (X + 1) * (X + 1)
  let N_B : ℕ → ℕ := fun X => 2 * OR X
  let LO : ℕ → ℕ := fun X => X * (X + 1) * X
  let LF : ℕ → ℕ := fun X => X * X
  let WB : ℕ → ℕ := fun X => PO X + PF X + (N_B X * N_B X + 1)
  let ΘB : ℕ → ℕ := fun X =>
    (PO X * (LO X * (3 * (2 * X + 2) + 2) + 5) + 1 +
      (X * X * (2 * (PF X * (LF X * (2 * (2 * X + 2) + 2) + 5) + 1) + 2) + 1) + 3) +
    (PO X * (LO X * 8 + (WB X + 2)) + 1 +
      (X * X * (2 * (PF X * (LF X * 6 + (WB X + 2)) + 1)) + 2) + (WB X + 1)) +
    ((3 * (X + 1) + LO X + PO X + 4) +
      (X * X * (2 * (X + 1) + LF X + PF X + 5) + 1) + 2)
  let LR_arg : ℕ → ℕ := fun X => X + X + N_B X + N_B X * ΘB X + 2
  let LR_out : ℕ → ℕ := fun X => K_lr * (LR_arg X) ^ K_lr
  let B_loop : ℕ → ℕ := fun X =>
    (N_B X * N_B X + 1) * (LR_out X + K_ll * (N_B X + LR_out X + 2) ^ K_ll)
  let B_msF : ℕ → ℕ := fun X =>
    K_ms * (X + X ^ 2 + PF X + LF X + 2 + (X + 1) + 2) ^ K_ms
  let B_stF : ℕ → ℕ := fun X => (X * X * (X + 1) + PF X + 1) * Cstep
  let B_msO : ℕ → ℕ := fun X =>
    K_ms * (X + X ^ 3 + PO X + LO X + 3 + OR X + 2) ^ K_ms
  let B_stO : ℕ → ℕ := fun X => (LO X * OR X + PO X + 1) * Cstep
  let B : ℕ → ℕ := fun X =>
    K_ll * (X ^ 4 + X + 2) ^ K_ll +
    (K_sg * (X ^ 2 + X + 2) ^ K_sg +
      (K_sr * (X + GLB X + 2) ^ K_sr +
        (K_au * (X + 2) ^ K_au +
          (B_stO X + (B_msO X + (B_stF X + (B_msF X + B_loop X)))))))
  have hGLB : PolyB GLB := polyB_mul (polyB_const _)
    (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) _)
  have hOR : PolyB OR := polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1)
  have hPO : PolyB PO := polyB_mul hOR hOR
  have hPF : PolyB PF := polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_add polyB_id (polyB_const 1))
  have hNB : PolyB N_B := polyB_mul (polyB_const 2) hOR
  have hLO : PolyB LO := polyB_mul (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) polyB_id
  have hLF : PolyB LF := polyB_mul polyB_id polyB_id
  have hWB : PolyB WB := polyB_add (polyB_add hPO hPF) (polyB_add (polyB_mul hNB hNB) (polyB_const 1))
  have hΘB : PolyB ΘB := by
    have p1 := polyB_mul (polyB_const 2) polyB_id
    have p2 := polyB_add (polyB_mul (polyB_const 3) (polyB_add p1 (polyB_const 2))) (polyB_const 2)
    have p3 := polyB_add (polyB_mul hLO p2) (polyB_const 5)
    have p4 := polyB_add (polyB_mul hPO p3) (polyB_const 1)
    have q2 := polyB_add (polyB_mul (polyB_const 2) (polyB_add p1 (polyB_const 2))) (polyB_const 2)
    have q3 := polyB_add (polyB_mul hLF q2) (polyB_const 5)
    have q4 := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_mul hPF q3) (polyB_const 1))) (polyB_const 2)
    have q5 := polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) q4) (polyB_const 1)
    have r2 := polyB_add (polyB_mul hPO (polyB_add (polyB_mul hLO (polyB_const 8)) (polyB_add hWB (polyB_const 2)))) (polyB_const 1)
    have r3 := polyB_mul (polyB_mul polyB_id polyB_id)
      (polyB_mul (polyB_const 2) (polyB_add (polyB_mul hPF (polyB_add (polyB_mul hLF (polyB_const 6)) (polyB_add hWB (polyB_const 2)))) (polyB_const 1)))
    have s1 := polyB_add (polyB_add (polyB_add (polyB_mul (polyB_const 3) (polyB_add polyB_id (polyB_const 1))) hLO) hPO) (polyB_const 4)
    have s2 := polyB_add (polyB_mul (polyB_mul polyB_id polyB_id)
      (polyB_add (polyB_add (polyB_add (polyB_mul (polyB_const 2) (polyB_add polyB_id (polyB_const 1))) hLF) hPF) (polyB_const 5))) (polyB_const 1)
    exact polyB_add (polyB_add (polyB_add (polyB_add p4 q5) (polyB_const 3))
      (polyB_add (polyB_add r2 (polyB_add r3 (polyB_const 2))) (polyB_add hWB (polyB_const 1))))
      (polyB_add (polyB_add s1 s2) (polyB_const 2))
  have hLRa : PolyB LR_arg := polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hNB) (polyB_mul hNB hΘB)) (polyB_const 2)
  have hLRo : PolyB LR_out := polyB_mul (polyB_const _) (polyB_pow hLRa _)
  have hB : PolyB B := by
    have b1 : PolyB (fun X => K_ll * (X ^ 4 + X + 2) ^ K_ll) :=
      polyB_mul (polyB_const K_ll) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 4) polyB_id) (polyB_const 2)) K_ll)
    have b2 : PolyB (fun X => K_sg * (X ^ 2 + X + 2) ^ K_sg) :=
      polyB_mul (polyB_const K_sg) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) K_sg)
    have b3 : PolyB (fun X => K_sr * (X + GLB X + 2) ^ K_sr) :=
      polyB_mul (polyB_const K_sr) (polyB_pow (polyB_add (polyB_add polyB_id hGLB) (polyB_const 2)) K_sr)
    have b4 : PolyB (fun X => K_au * (X + 2) ^ K_au) :=
      polyB_mul (polyB_const K_au) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K_au)
    have b5 : PolyB B_stO := polyB_mul (polyB_add (polyB_add (polyB_mul hLO hOR) hPO) (polyB_const 1)) (polyB_const _)
    have b6 : PolyB B_msO := polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id (polyB_pow polyB_id 3)) hPO) hLO) (polyB_const 3)) hOR) (polyB_const 2)) _)
    have b7 : PolyB B_stF := polyB_mul (polyB_add (polyB_add (polyB_mul hLF (polyB_add polyB_id (polyB_const 1))) hPF) (polyB_const 1)) (polyB_const _)
    have b8 : PolyB B_msF := polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id (polyB_pow polyB_id 2)) hPF) hLF) (polyB_const 2)) (polyB_add polyB_id (polyB_const 1))) (polyB_const 2)) _)
    have b9 : PolyB B_loop := polyB_mul (polyB_add (polyB_mul hNB hNB) (polyB_const 1))
      (polyB_add hLRo (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add hNB hLRo) (polyB_const 2)) _)))
    exact polyB_add b1 (polyB_add b2 (polyB_add b3 (polyB_add b4 (polyB_add b5 (polyB_add b6 (polyB_add b7 (polyB_add b8 b9)))))))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a => ?_⟩
  set X := inSize f a
  set n := f.natDegree
  have hn_X : n + 2 ≤ X := inSize_ge f a
  have hn_le : n ≤ X := by omega
  refine le_trans ?_ (hK X)
  unfold phaseASDProg; dsimp only; rw [Prog.cost_bind]
  have c_lan1 : (Core.landauLabP f a (n ^ 4)).cost O ≤ K_ll * (X ^ 4 + X + 2) ^ K_ll := by
    refine (hK_ll f a (n ^ 4)).trans ?_; gcongr
  refine Nat.add_le_add c_lan1 ?_
  cases hlan1 : (Core.landauLabP f a (n ^ 4)).run O with
  | some gens => simp
  | none =>
    dsimp only; rw [Prog.cost_bind]
    have c_sym : (symOrbitalGraphsP f a).cost O ≤ K_sg * (X ^ 2 + X + 2) ^ K_sg := by
      refine (hK_sg f a).trans ?_; gcongr
    refine Nat.add_le_add c_sym ?_
    set graphs := (symOrbitalGraphsP f a).run O
    have hglen : graphs.length ≤ GLB X := by
      refine (hK_gl f a).trans ?_; dsimp only [GLB]; gcongr
    rw [Prog.cost_bind]
    have c_sr : (sdRelRecoverP n graphs).cost O ≤ K_sr * (X + GLB X + 2) ^ K_sr := by
      refine (hK_sr n graphs).trans ?_; gcongr
    refine Nat.add_le_add c_sr ?_
    cases hrec : (sdRelRecoverP n graphs).run O with
    | none => simp
    | some rec =>
      dsimp only; rw [Prog.cost_bind]
      obtain ⟨ht_le, hk_le⟩ := sd_rec_params_le rec
      have c_au : (sdAutP rec).cost O ≤ K_au * (X + 2) ^ K_au := by
        refine (hK_au rec).trans ?_; have : rec.t ≤ X := ht_le.trans hn_le; gcongr
      refine Nat.add_le_add c_au ?_
      cases haut : (sdAutP rec).run O with
      | none => simp
      | some aut =>
        dsimp only; rw [Prog.cost_bind]
        have hor : aut.outReps.length ≤ OR X := by
          refine (sd_outReps_len_le haut).trans ?_
          have : rec.t ≤ X := ht_le.trans hn_le
          dsimp only [OR]; gcongr
        let oFam := aut.outReps.map (sdOGenOfAut rec aut.t₁ aut.t₂)
        let pairsO := pairsLT oFam
        have hpo : pairsO.length ≤ PO X := by
          refine (pairsLT_length_le oFam).trans ?_
          simp only [oFam, List.length_map]; dsimp only [PO]; exact Nat.mul_le_mul hor hor
        have hlo : ∀ S ∈ oFam, S.length ≤ LO X := by
          intro S hS; obtain ⟨α, -, rfl⟩ := List.mem_map.1 hS
          refine (sdOGenOfAut_len_le rec aut.t₁ aut.t₂ α).trans ?_
          have htX : rec.t ≤ X := ht_le.trans hn_le
          have hkX : rec.k ≤ X + 1 := by omega
          dsimp only [LO]; exact Nat.mul_le_mul (Nat.mul_le_mul hn_le hkX) htX
        have hmpo : maxPairLen pairsO ≤ LO X := maxPairLen_pairsLT_le hlo
        have c_stO : (stepsLinP (n * rec.k * rec.t * aut.outReps.length + pairsO.length + 1)).cost O ≤
            B_stO X := by
          refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right Cstep ?_)
          have htX : rec.t ≤ X := ht_le.trans hn_le
          have hkX : rec.k ≤ X + 1 := by omega
          have h1 : n * rec.k * rec.t ≤ LO X := by
            dsimp only [LO]; exact Nat.mul_le_mul (Nat.mul_le_mul hn_le hkX) htX
          exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h1 hor) hpo) le_rfl
        refine Nat.add_le_add c_stO ?_
        rw [Prog.cost_bind]
        have c_msO : (multilinearSepFamilyP f a 3 aut.outReps.length pairsO).cost O ≤ B_msO X := by
          refine (hK_ms f a 3 aut.outReps.length pairsO).trans ?_
          have hn3 : n ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hn_le 3
          dsimp only [B_msO]; gcongr
        refine Nat.add_le_add c_msO ?_
        cases hwsO : (multilinearSepFamilyP f a 3 aut.outReps.length pairsO).run O with
        | none => simp
        | some wsO =>
          dsimp only; rw [Prog.cost_bind]
          obtain ⟨hwsO_len, hwsO_w⟩ := multilinearSepFamilyP_shape f a 3 aut.outReps.length pairsO wsO hwsO
          let fFam := (List.finRange rec.k).map (sdFoliationList rec)
          let pairsF := pairsLT fFam
          have hpf : pairsF.length ≤ PF X := by
            refine (pairsLT_length_le fFam).trans ?_
            simp only [fFam, List.length_map, List.length_finRange]
            have hkX : rec.k ≤ X + 1 := by omega
            dsimp only [PF]; exact Nat.mul_le_mul hkX hkX
          have hlf : ∀ S ∈ fFam, S.length ≤ LF X := by
            intro S hS; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hS
            refine (sdFoliationList_len_le rec i).trans ?_
            exact Nat.mul_le_mul hn_le (ht_le.trans hn_le)
          have hmpf : maxPairLen pairsF ≤ LF X := maxPairLen_pairsLT_le hlf
          have c_stF : (stepsLinP (n * rec.t * rec.k + pairsF.length + 1)).cost O ≤ B_stF X := by
            refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right Cstep ?_)
            have htX : rec.t ≤ X := ht_le.trans hn_le
            have hkX : rec.k ≤ X + 1 := by omega
            have h1 : n * rec.t * rec.k ≤ X * X * (X + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul hn_le htX) hkX
            omega
          refine Nat.add_le_add c_stF ?_
          rw [Prog.cost_bind]
          have c_msF : (multilinearSepFamilyP f a 2 rec.k pairsF).cost O ≤ B_msF X := by
            refine (hK_ms f a 2 rec.k pairsF).trans ?_
            have hn2 : n ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hn_le 2
            have hkX : rec.k ≤ X + 1 := by omega
            dsimp only [B_msF]; gcongr
          refine Nat.add_le_add c_msF ?_
          cases hwsF : (multilinearSepFamilyP f a 2 rec.k pairsF).run O with
          | none => simp
          | some wsF =>
            dsimp only
            obtain ⟨hwsF_len, hwsF_w⟩ := multilinearSepFamilyP_shape f a 2 rec.k pairsF wsF hwsF
            split_ifs with hN
            · let qReps := sdQuotientReps rec aut.outReps
              let N := qReps.length
              have hN_le : N ≤ N_B X := by
                change (sdQuotientReps rec aut.outReps).length ≤ N_B X
                rw [sdQuotientReps_length]; dsimp only [N_B]; exact Nat.mul_le_mul_left 2 hor
              refine (Prog.cost_foldlM_le (c := LR_out X + K_ll * (N_B X + LR_out X + 2) ^ K_ll)
                (β := Option (List (Perm (Fin f.natDegree)))) O _ _ none fun acc lam hlam => ?_).trans ?_
              · cases acc with
                | some _ => simp
                | none =>
                  dsimp only; rw [Prog.cost_bind]
                  obtain ⟨i, hi_lt, rfl⟩ := List.mem_map.1 hlam
                  rw [List.mem_range] at hi_lt
                  have hlam_abs : ((i : ℤ) + 1).natAbs ≤ WB X := by
                    change i < N * N + 1 at hi_lt
                    have h1 : ((i : ℤ) + 1).natAbs = i + 1 := by omega
                    have h2 : N * N + 1 ≤ N_B X * N_B X + 1 := Nat.add_le_add_right (Nat.mul_le_mul hN_le hN_le) 1
                    have h3 : N_B X * N_B X + 1 ≤ WB X := by dsimp only [WB]; omega
                    omega
                  let θ := (sdThetaE rec aut.t₁ aut.t₂ wsO wsF ((i : ℤ) + 1)).toSLP
                  let E : Fin N → SLP n := fun q => θ.relabel (qReps.get q)
                  have hWO' : ∀ q ∈ wsO, q.1.natAbs ≤ WB X := fun q hq =>
                    (hwsO_w q hq).trans (hpo.trans (by dsimp only [WB]; omega))
                  have hWF' : ∀ q ∈ wsF, q.1.natAbs ≤ WB X := fun q hq =>
                    (hwsF_w q hq).trans (hpf.trans (by dsimp only [WB]; omega))
                  have hθ_m : slpMeasure θ ≤ ΘB X := by
                    have hlo' : (sdOGenOfAut rec aut.t₁ aut.t₂ ((List.finRange rec.t).map id).toArray).length ≤ LO X := by
                      refine (sdOGenOfAut_len_le rec aut.t₁ aut.t₂ _).trans ?_
                      have htX : rec.t ≤ X := ht_le.trans hn_le
                      have hkX : rec.k ≤ X + 1 := by omega
                      dsimp only [LO]; exact Nat.mul_le_mul (Nat.mul_le_mul hn_le hkX) htX
                    have hlf' : ∀ j : Fin rec.k, (sdFoliationList rec j).length ≤ LF X := fun j =>
                      (sdFoliationList_len_le rec j).trans (Nat.mul_le_mul hn_le (ht_le.trans hn_le))
                    exact slpMeasure_sdThetaE_le (MO := PO X) (MF := PF X) (LO := LO X) (LF := LF X) (W := WB X) (X := X)
                      rec aut.t₁ aut.t₂ wsO wsF ((i : ℤ) + 1)
                      hlam_abs hn_le (by omega) (hwsO_len.symm ▸ hpo) hlo' hWO'
                      (hwsF_len.symm ▸ hpf) hlf' hWF'
                  have hsum_E : ∑ q : Fin N, slpMeasure (E q) ≤ N_B X * ΘB X := by
                    calc ∑ q : Fin N, slpMeasure (E q)
                        = ∑ _q : Fin N, slpMeasure θ := by
                            refine Finset.sum_congr rfl fun q _ => slpMeasure_relabel θ (qReps.get q)
                      _ = N * slpMeasure θ := by simp [N]
                      _ ≤ N_B X * ΘB X := Nat.mul_le_mul hN_le hθ_m
                  have harg : n + inSize f a + N + ∑ q : Fin N, slpMeasure (E q) + 2 ≤ LR_arg X := by
                    have hmul : N + ∑ q : Fin N, slpMeasure (E q) ≤ N_B X + N_B X * ΘB X :=
                      Nat.add_le_add hN_le hsum_E
                    dsimp only [LR_arg]; omega
                  obtain ⟨hLR1, hLR2⟩ := hK_lr f a N E
                  have c_lr : (Core.labResP f a N E).cost O ≤ LR_out X := by
                    refine hLR2.trans ?_; dsimp only [LR_out]
                    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                  have c_lr' := c_lr
                  dsimp only [N, qReps, E, θ] at c_lr'
                  refine Nat.add_le_add c_lr' ?_
                  cases hR : (Core.labResP f a N E).run O with
                  | none => simp
                  | some Rb =>
                    rcases Rb with ⟨R, b⟩
                    dsimp only
                    have hinRb : inSize R b ≤ LR_out X := by
                      change polySize R + approxListSize b ≤ LR_out X
                      refine (hLR1 R b hR).trans ?_; dsimp only [LR_out]
                      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                    have c_lan2 : (Core.landauLabP R b N).cost O ≤ K_ll * (N_B X + LR_out X + 2) ^ K_ll := by
                      refine (hK_ll R b N).trans ?_
                      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
                        (Nat.add_le_add_right (Nat.add_le_add hN_le hinRb) 2) _)
                    rw [Prog.cost_bind]
                    have htail : (match (Core.landauLabP R b N).run O with
                        | none => (pure none : GProg (Option (List (Perm (Fin n)))))
                        | some els => if hR' : 0 < R.natDegree then
                            pure (some (sdNormalCoreGens rec aut.t₁ aut.t₂ ++
                              els.map fun (σ : Perm (Fin R.natDegree)) => qReps.getD (σ ⟨0, hR'⟩).1 1))
                          else pure none).cost O = 0 := by
                      cases (Core.landauLabP R b N).run O with
                      | none => simp
                      | some els => split_ifs <;> simp
                    dsimp only [N, qReps] at c_lan2 htail
                    rw [htail, add_zero]
                    exact c_lan2
              · have hlen_cands : ((List.range ((sdQuotientReps rec aut.outReps).length *
                    (sdQuotientReps rec aut.outReps).length + 1)).map (fun i : ℕ => ((i : ℤ) + 1))).length ≤
                    N_B X * N_B X + 1 := by
                  simp only [List.length_map, List.length_range]
                  exact Nat.add_le_add_right (Nat.mul_le_mul hN_le hN_le) 1
                exact Nat.mul_le_mul_right _ hlen_cands
            · simp

theorem phaseASDProg_isSDBranchAlg : IsSDBranchAlg phaseASDProg := by
  intro O hO
  refine ⟨fun hLit hPrimLit f a ℓ hg hprim =>
    ⟨fun gens hrun => phaseASDProg_sound hO hLit hPrimLit hg hprim hrun,
     fun hSD => phaseASDProg_complete hO hLit hPrimLit hg hprim hSD⟩,
    fun hA => phaseASDProg_cost hO hA⟩

end SDBranchProofs

end GaloisGroups.E2E.Primitive
