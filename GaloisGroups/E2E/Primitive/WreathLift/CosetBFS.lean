import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSpec
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCost
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotients

/-!
# Frontier-Indexed Coset BFS and Preimage Subgroup Construction (`CosetBFS`)

Provides computable coset enumeration and Schreier generators for arbitrary subgroups specified by a
membership oracle with a known index bound:
1. `cosetSubgroupBFSP`: frontier-indexed BFS coset enumeration and reduced Schreier generators for
   any `K ≤ ⟨A_gens⟩` with known `[A : K] ≤ cap`.
2. `homPreimageP`: preimage subgroup `{g ∈ ⟨A_gens⟩ : φ g ∈ ⟨H_gens⟩}` and left transversal via
   one `stabChainP` call and `memChainP` queries.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section CosetBFS

/-- Find a coset representative `q ∈ orb` with `(memK (normPerm (q⁻¹ * y))).run O = true`. -/
def cosetFindRepP {n : ℕ} (memK : Perm (Fin n) → GProg Bool)
    (orb : List (Perm (Fin n))) (y : Perm (Fin n)) : GProg (Option (Perm (Fin n))) :=
  orb.findSomeM? fun q => do
    let ok ← memK (normPerm (q⁻¹ * y))
    pure (if ok then some q else none)

/-- Expand `orb` by testing neighbors `s * orb[i]` for `newIdx ≤ i < orb.length`, adding unseen
coset representatives up to total length `cap`. -/
def cosetExpandFrontierP {n : ℕ} (memK : Perm (Fin n) → GProg Bool)
    (syms : List (Perm (Fin n))) (cap : ℕ) (orb : List (Perm (Fin n)))
    (newIdx : ℕ) : GProg (List (Perm (Fin n)) × ℕ) := do
  let nextIdx := orb.length
  let frontier := orb.drop newIdx
  let orb' ← frontier.foldlM (fun (acc : List (Perm (Fin n))) (p : Perm (Fin n)) =>
    syms.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
      if acc'.length < cap then do
        let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
        pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
      else pure acc') acc) orb
  pure (orb', nextIdx)

/-- Iterated frontier-indexed coset BFS for at most `k` rounds. -/
def cosetBFSIterP {n : ℕ} (memK : Perm (Fin n) → GProg Bool)
    (syms : List (Perm (Fin n))) (cap : ℕ) :
    ℕ → List (Perm (Fin n)) → ℕ → GProg (List (Perm (Fin n)))
  | 0, orb, _ => pure orb
  | k + 1, orb, newIdx => do
    if orb.length ≤ newIdx then pure orb
    else do
      let st ← cosetExpandFrontierP memK syms cap orb newIdx
      cosetBFSIterP memK syms cap k st.1 st.2

/-- Build raw Schreier generators `q⁻¹ * s * p` from a coset transversal `orb` and `reds`. -/
def cosetSchreierGensP {n : ℕ} (memK : Perm (Fin n) → GProg Bool)
    (reds orb : List (Perm (Fin n))) : GProg (List (Perm (Fin n))) := do
  let nested ← orb.mapM fun p => do
    let row ← reds.mapM fun s => do
      let rep? ← cosetFindRepP memK orb (normPerm (s * p))
      pure (rep?.map fun q => normPerm (q⁻¹ * s * p))
    pure (row.filterMap id)
  pure nested.flatten

/-- Compute reduced generators of `K ≤ A = ⟨A_gens⟩` (length `≤ n²`) and a left-coset transversal
`cosets` of `K` in `A` (`cosets.head? = some 1`, `cosets.length ≤ max cap 1`) whenever `[A : K] ≤ cap`. -/
def cosetSubgroupBFSP (n : ℕ) (A_gens : List (Perm (Fin n)))
    (memK : Perm (Fin n) → GProg Bool) (cap : ℕ) :
    GProg (List (Perm (Fin n)) × List (Perm (Fin n))) := do
  let reds ← simsReduceP A_gens
  let syms := reds ++ reds.map fun g => normPerm g⁻¹
  let cosets ← cosetBFSIterP memK syms (max cap 1) (max cap 1) [1] 0
  let sch ← cosetSchreierGensP memK reds cosets
  let kReds ← simsReduceP sch
  pure (kReds, cosets)

/-- Compute the preimage subgroup `K = {g ∈ A : φ g ∈ ⟨H_gens⟩}` and left transversal `A / K`
using one `stabChainP d H_gens` call and `memChainP` queries inside `cosetSubgroupBFSP`. -/
def homPreimageP (n d : ℕ) (A_gens : List (Perm (Fin n))) (φ : Perm (Fin n) → Perm (Fin d))
    (H_gens : List (Perm (Fin d))) (cap : ℕ) :
    GProg (List (Perm (Fin n)) × List (Perm (Fin n))) := do
  let chain ← stabChainP d H_gens
  cosetSubgroupBFSP n A_gens (fun g => memChainP chain (φ g)) cap

#assert_computable GaloisGroups.E2E.Primitive.cosetFindRepP
#assert_computable GaloisGroups.E2E.Primitive.cosetExpandFrontierP
#assert_computable GaloisGroups.E2E.Primitive.cosetBFSIterP
#assert_computable GaloisGroups.E2E.Primitive.cosetSchreierGensP
#assert_computable GaloisGroups.E2E.Primitive.cosetSubgroupBFSP
#assert_computable GaloisGroups.E2E.Primitive.homPreimageP

section CosetBFSProofs

private lemma cosetFindRepP_spec (O : GOracle) {n : ℕ}
    {memK : Perm (Fin n) → GProg Bool} {A K : Subgroup (Perm (Fin n))}
    (hmem : ∀ g ∈ A, (memK g).run O = true ↔ g ∈ K)
    (orb : List (Perm (Fin n))) (horbA : ∀ q ∈ orb, q ∈ A)
    (y : Perm (Fin n)) (hyA : y ∈ A) :
    (∀ q, (cosetFindRepP memK orb y).run O = some q → q ∈ orb ∧ q⁻¹ * y ∈ K) ∧
    ((cosetFindRepP memK orb y).run O = none → ∀ q ∈ orb, q⁻¹ * y ∉ K) := by
  induction orb with
  | nil => simp [cosetFindRepP]
  | cons a tl ih =>
    have haA : a ∈ A := horbA a List.mem_cons_self
    have htlA : ∀ q ∈ tl, q ∈ A := fun q hq => horbA q (List.mem_cons_of_mem _ hq)
    have hnyA : normPerm (a⁻¹ * y) ∈ A := by rw [normPerm_eq]; exact A.mul_mem (A.inv_mem haA) hyA
    have ih' := ih htlA
    simp only [cosetFindRepP, List.findSomeM?_cons, Prog.run_bind, Prog.run_pure']
    cases hok : (memK (normPerm (a⁻¹ * y))).run O with
    | true =>
      simp only [↓reduceIte, Prog.run_pure']
      have haK : a⁻¹ * y ∈ K := by
        have h1 := (hmem _ hnyA).1 hok
        rwa [normPerm_eq] at h1
      constructor
      · intro q hq
        have hqa := Option.some.inj hq
        subst hqa
        exact ⟨List.mem_cons_self, haK⟩
      · intro h; cases h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ha_notK : a⁻¹ * y ∉ K := by
        intro haK
        have h1 : (memK (normPerm (a⁻¹ * y))).run O = true := (hmem _ hnyA).2 (by rwa [normPerm_eq])
        rw [h1] at hok; cases hok
      constructor
      · intro q hq
        have h1 := ih'.1 q hq
        exact ⟨List.mem_cons_of_mem _ h1.1, h1.2⟩
      · intro hq q hmem_q
        rcases List.mem_cons.1 hmem_q with rfl | hmem_tl
        · exact ha_notK
        · exact ih'.2 hq q hmem_tl

private lemma cosetFindRepP_cost_le (O : GOracle) {n : ℕ}
    {memK : Perm (Fin n) → GProg Bool} {M_mem : ℕ}
    (hcost : ∀ g, (memK g).cost O ≤ M_mem) :
    ∀ (orb : List (Perm (Fin n))) (y : Perm (Fin n)),
      (cosetFindRepP memK orb y).cost O ≤ orb.length * M_mem := by
  intro orb y
  induction orb with
  | nil => simp [cosetFindRepP]
  | cons a tl ih =>
    simp only [cosetFindRepP, List.findSomeM?_cons, Prog.cost_bind, Prog.run_bind, Prog.run_pure',
      Prog.cost_pure', add_zero, List.length_cons, Nat.succ_mul]
    have hm := hcost (normPerm (a⁻¹ * y))
    cases hok : (memK (normPerm (a⁻¹ * y))).run O with
    | true =>
      simp only [↓reduceIte, Prog.cost_pure', add_zero]
      exact hm.trans (Nat.le_add_left _ _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (Nat.add_le_add hm ih).trans_eq (add_comm _ _)

private structure CosetBFSInv {n : ℕ} (A K : Subgroup (Perm (Fin n)))
    (syms : List (Perm (Fin n))) (cap newIdx : ℕ) (orb : List (Perm (Fin n))) : Prop where
  head : orb.head? = some 1
  mem_A : ∀ q ∈ orb, q ∈ A
  disj : ∀ (i j : Fin orb.length), i ≠ j → (orb[i])⁻¹ * orb[j] ∉ K
  len_le : orb.length ≤ cap
  idx_le : newIdx ≤ orb.length
  explored : ∀ (i : ℕ) (_ : i < newIdx) (_ : i < orb.length), ∀ s ∈ syms,
    ∃ q ∈ orb, q⁻¹ * normPerm (s * orb[i]) ∈ K

private lemma cosetBFSInv_init {n : ℕ} {A K : Subgroup (Perm (Fin n))}
    {syms : List (Perm (Fin n))} {cap : ℕ} (hcap : 1 ≤ cap) :
    CosetBFSInv A K syms cap 0 [1] :=
  ⟨rfl, fun q hq => by simp at hq; subst hq; exact A.one_mem,
    fun i j hij => by
      exfalso
      have hi := i.isLt
      have hj := j.isLt
      simp only [List.length_singleton] at hi hj
      exact hij (Fin.ext (by omega)),
    by simpa using hcap, by omega, fun _ hi => by omega⟩

private lemma cosetBFSInv_pair_ne_of_disj {n : ℕ} {K : Subgroup (Perm (Fin n))}
    {orb : List (Perm (Fin n))}
    (hdisj : ∀ (i j : Fin orb.length), i ≠ j → (orb[i])⁻¹ * orb[j] ∉ K) :
    ∀ x ∈ orb, ∀ y ∈ orb, x ≠ y → x⁻¹ * y ∉ K := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  exact hdisj ⟨i, hi⟩ ⟨j, hj⟩ fun hij => hxy (congrArg (fun k : Fin orb.length => orb[k]) hij)

private lemma cosetBFSInv_card_le_index {n : ℕ} {A K : Subgroup (Perm (Fin n))}
    {syms : List (Perm (Fin n))} {cap newIdx : ℕ} {orb : List (Perm (Fin n))}
    (hinv : CosetBFSInv A K syms cap newIdx orb) :
    orb.length ≤ K.relIndex A := by
  classical
  let φ : Fin orb.length → (A ⧸ K.subgroupOf A) := fun i =>
    QuotientGroup.mk ⟨orb[i], hinv.mem_A _ (List.getElem_mem _)⟩
  have hinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hq : (⟨orb[i], hinv.mem_A _ (List.getElem_mem _)⟩ : A)⁻¹ *
        ⟨orb[j], hinv.mem_A _ (List.getElem_mem _)⟩ ∈ K.subgroupOf A :=
      QuotientGroup.eq.1 hij
    exact hinv.disj i j hne hq
  calc orb.length = Fintype.card (Fin orb.length) := (Fintype.card_fin _).symm
    _ ≤ Fintype.card (A ⧸ K.subgroupOf A) := Fintype.card_le_of_injective φ hinj
    _ = Nat.card (A ⧸ K.subgroupOf A) := (Nat.card_eq_fintype_card).symm
    _ = K.relIndex A := rfl

private lemma exists_rep_of_card_eq_relIndex {n : ℕ} {A K : Subgroup (Perm (Fin n))}
    {orb : List (Perm (Fin n))}
    (hmemA : ∀ q ∈ orb, q ∈ A)
    (hdisj : ∀ (i j : Fin orb.length), i ≠ j → (orb[i])⁻¹ * orb[j] ∉ K)
    (hcard : orb.length = K.relIndex A) :
    ∀ g ∈ A, ∃ q ∈ orb, q⁻¹ * g ∈ K := by
  classical
  let φ : Fin orb.length → (A ⧸ K.subgroupOf A) := fun i =>
    QuotientGroup.mk ⟨orb[i], hmemA _ (List.getElem_mem _)⟩
  have hinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hq : (⟨orb[i], hmemA _ (List.getElem_mem _)⟩ : A)⁻¹ *
        ⟨orb[j], hmemA _ (List.getElem_mem _)⟩ ∈ K.subgroupOf A :=
      QuotientGroup.eq.1 hij
    exact hdisj i j hne hq
  have hcards : Fintype.card (Fin orb.length) = Fintype.card (A ⧸ K.subgroupOf A) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact hcard
  have hsurj : Function.Surjective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcards⟩ |>.2
  intro g hgA
  obtain ⟨i, hi⟩ := hsurj (QuotientGroup.mk ⟨g, hgA⟩)
  dsimp only [φ] at hi
  have hi' : (QuotientGroup.mk (⟨orb[i], hmemA _ (List.getElem_mem _)⟩ : A) : A ⧸ K.subgroupOf A) =
      QuotientGroup.mk (⟨g, hgA⟩ : A) := hi
  have hmemK : (⟨orb[i], hmemA _ (List.getElem_mem _)⟩ : A)⁻¹ * ⟨g, hgA⟩ ∈ K.subgroupOf A :=
    QuotientGroup.eq.1 hi'
  exact ⟨orb[i], List.getElem_mem _, hmemK⟩

private lemma cosetBFSInv_append_new {n : ℕ} {A K : Subgroup (Perm (Fin n))}
    {syms : List (Perm (Fin n))} {cap idx : ℕ} {acc : List (Perm (Fin n))} {y : Perm (Fin n)}
    (hinv : CosetBFSInv A K syms cap idx acc) (hyA : y ∈ A) (hlt : acc.length < cap)
    (hnone : ∀ q ∈ acc, q⁻¹ * y ∉ K) :
    CosetBFSInv A K syms cap idx (acc ++ [y]) := by
  have hpos : 0 < acc.length := by
    have hh := hinv.head
    cases hacc : acc with
    | nil => simp [hacc] at hh
    | cons _ _ => simp
  refine ⟨?_, ?_, ?_, by simp; omega, by simp; exact hinv.idx_le.trans (Nat.le_succ _), ?_⟩
  · cases acc with
    | nil => simp at hpos
    | cons a l => simpa using hinv.head
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hinv.mem_A q hq
    · exact hyA
  · intro i j hij
    simp only [Fin.getElem_fin]
    by_cases hi : i.1 < acc.length <;> by_cases hj : j.1 < acc.length
    · rw [List.getElem_append_left hi, List.getElem_append_left hj]
      exact hinv.disj ⟨i.1, hi⟩ ⟨j.1, hj⟩ fun he => hij (Fin.ext (Fin.mk.inj he))
    · have hj_len : j.1 < (acc ++ [y]).length := j.isLt
      simp only [List.length_append, List.length_singleton] at hj_len
      have hj_eq : j.1 = acc.length := by omega
      rw [List.getElem_append_left hi, List.getElem_append_right (by omega)]
      simp only [hj_eq, Nat.sub_self, List.getElem_singleton]
      exact hnone _ (List.getElem_mem _)
    · have hi_len : i.1 < (acc ++ [y]).length := i.isLt
      simp only [List.length_append, List.length_singleton] at hi_len
      have hi_eq : i.1 = acc.length := by omega
      rw [List.getElem_append_right (by omega), List.getElem_append_left hj]
      simp only [hi_eq, Nat.sub_self, List.getElem_singleton]
      intro hmem
      have hinvK : (acc[j.1]'hj)⁻¹ * y ∈ K := by
        have : (acc[j.1]'hj)⁻¹ * y = (y⁻¹ * acc[j.1]'hj)⁻¹ := by group
        rw [this]; exact K.inv_mem hmem
      exact hnone _ (List.getElem_mem _) hinvK
    · have hi_len : i.1 < (acc ++ [y]).length := i.isLt
      have hj_len : j.1 < (acc ++ [y]).length := j.isLt
      simp only [List.length_append, List.length_singleton] at hi_len hj_len
      exact absurd (Fin.ext (by omega : i.1 = j.1)) hij
  · intro i hi1 _ s hs
    have hi_acc : i < acc.length := hi1.trans_le hinv.idx_le
    obtain ⟨q, hq_mem, hqK⟩ := hinv.explored i hi1 hi_acc s hs
    rw [List.getElem_append_left hi_acc]
    exact ⟨q, List.mem_append_left _ hq_mem, hqK⟩

private lemma cosetExpandFrontierP_spec (O : GOracle) {n : ℕ}
    {A K : Subgroup (Perm (Fin n))}
    {memK : Perm (Fin n) → GProg Bool}
    (hmem : ∀ g ∈ A, (memK g).run O = true ↔ g ∈ K)
    {syms : List (Perm (Fin n))} (hsyms : ∀ s ∈ syms, s ∈ A)
    {cap : ℕ} (hIdx : K.relIndex A ≤ cap)
    {orb : List (Perm (Fin n))} {newIdx : ℕ}
    (hinv : CosetBFSInv A K syms cap newIdx orb) :
    let st := (cosetExpandFrontierP memK syms cap orb newIdx).run O
    CosetBFSInv A K syms cap st.2 st.1 ∧
    orb <+: st.1 ∧
    st.2 = orb.length := by
  intro st
  have hinner : ∀ (l : List (Perm (Fin n))) (p : Perm (Fin n)) (hpA : p ∈ A)
      (hl : ∀ s ∈ l, s ∈ syms) (acc : List (Perm (Fin n))) (idx : ℕ)
      (hacc : CosetBFSInv A K syms cap idx acc)
      (hcov : ∀ s ∈ syms, s ∉ l → ∃ q ∈ acc, q⁻¹ * normPerm (s * p) ∈ K),
      let out := (l.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
        let y := normPerm (s * p)
        if acc'.length < cap then do
          let rep? ← cosetFindRepP memK acc' y
          pure (if rep?.isSome then acc' else acc' ++ [y])
        else pure acc') acc).run O
      CosetBFSInv A K syms cap idx out ∧ acc <+: out ∧
      (∀ s ∈ syms, ∃ q ∈ out, q⁻¹ * normPerm (s * p) ∈ K) := by
    intro l
    induction l with
    | nil =>
      intro p _ _ acc idx hacc hcov
      simp only [List.foldlM_nil, Prog.run_pure']
      exact ⟨hacc, List.prefix_refl _, fun s hs => hcov s hs (by simp)⟩
    | cons s ls ih =>
      intro p hpA hl acc idx hacc hcov
      have hs_syms : s ∈ syms := hl s List.mem_cons_self
      have hls : ∀ t ∈ ls, t ∈ syms := fun t ht => hl t (List.mem_cons_of_mem _ ht)
      have hsA : s ∈ A := hsyms s hs_syms
      set y := normPerm (s * p)
      have hyA : y ∈ A := by dsimp only [y]; rw [normPerm_eq]; exact A.mul_mem hsA hpA
      simp only [List.foldlM_cons, Prog.run_bind]
      by_cases hlt : acc.length < cap
      · rw [ite_eq_left hlt, Prog.run_bind, Prog.run_pure']
        cases hrep : (cosetFindRepP memK acc y).run O with
        | some q =>
          obtain ⟨hq_mem, hqK⟩ := (cosetFindRepP_spec O hmem acc hacc.mem_A y hyA).1 q hrep
          have hcov' : ∀ t ∈ syms, t ∉ ls → ∃ r ∈ acc, r⁻¹ * normPerm (t * p) ∈ K := by
            intro t ht htn
            by_cases hts : t = s
            · subst hts; exact ⟨q, hq_mem, hqK⟩
            · exact hcov t ht (by simp [hts, htn])
          have hih := ih p hpA hls acc idx hacc hcov'
          simpa [hrep] using hih
        | none =>
          have hnone := (cosetFindRepP_spec O hmem acc hacc.mem_A y hyA).2 hrep
          have hacc1 := cosetBFSInv_append_new hacc hyA hlt hnone
          have hcov' : ∀ t ∈ syms, t ∉ ls → ∃ r ∈ acc ++ [y], r⁻¹ * normPerm (t * p) ∈ K := by
            intro t ht htn
            by_cases hts : t = s
            · subst hts
              refine ⟨y, by simp, ?_⟩
              rw [inv_mul_cancel]; exact K.one_mem
            · obtain ⟨r, hr_mem, hrK⟩ := hcov t ht (by simp [hts, htn])
              exact ⟨r, List.mem_append_left _ hr_mem, hrK⟩
          have hih := ih p hpA hls (acc ++ [y]) idx hacc1 hcov'
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hih ⊢
          exact ⟨hih.1, (List.prefix_append _ _).trans hih.2.1, hih.2.2⟩
      · rw [ite_eq_right hlt, Prog.run_pure']
        have heq_len : acc.length = K.relIndex A := by
          have h1 := cosetBFSInv_card_le_index hacc
          have h2 := hacc.len_le
          omega
        obtain ⟨q, hq_mem, hqK⟩ := exists_rep_of_card_eq_relIndex hacc.mem_A hacc.disj heq_len y hyA
        have hcov' : ∀ t ∈ syms, t ∉ ls → ∃ r ∈ acc, r⁻¹ * normPerm (t * p) ∈ K := by
          intro t ht htn
          by_cases hts : t = s
          · subst hts; exact ⟨q, hq_mem, hqK⟩
          · exact hcov t ht (by simp [hts, htn])
        exact ih p hpA hls acc idx hacc hcov'
  have houter : ∀ (front : List (Perm (Fin n))) (k : ℕ) (acc : List (Perm (Fin n))),
      newIdx + front.length ≤ orb.length →
      front = orb.drop (orb.length - front.length) →
      orb <+: acc →
      CosetBFSInv A K syms cap k acc →
      k = orb.length - front.length →
      newIdx ≤ k →
      let res := (front.foldlM (fun (acc : List (Perm (Fin n))) (p : Perm (Fin n)) =>
        syms.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
          let y := normPerm (s * p)
          if acc'.length < cap then do
            let rep? ← cosetFindRepP memK acc' y
            pure (if rep?.isSome then acc' else acc' ++ [y])
          else pure acc') acc) acc).run O
      CosetBFSInv A K syms cap orb.length res ∧ acc <+: res := by
    intro front
    induction front with
    | nil =>
      intro k acc hlen _ hpre hacc hk_eq hnk
      simp only [List.foldlM_nil, Prog.run_pure']
      refine ⟨⟨hacc.head, hacc.mem_A, hacc.disj, hacc.len_le, hpre.length_le, ?_⟩, List.prefix_refl _⟩
      intro i hi1 hi2 s hs
      simp only [List.length_nil, Nat.sub_zero] at hk_eq
      have hik : i < k := by rw [hk_eq]; exact hi1
      exact hacc.explored i hik hi2 s hs
    | cons p ps ih =>
      intro k acc hlen hdrop hpre hacc hk_eq_k hnk
      have hp_mem_orb : p ∈ orb := by
        have h1 : p ∈ orb.drop (orb.length - (p :: ps).length) := hdrop ▸ List.mem_cons_self
        exact List.mem_of_mem_drop h1
      have hpA : p ∈ A := hinv.mem_A p hp_mem_orb
      have hstep := hinner syms p hpA (fun _ h => h) acc k hacc fun _ _ hn => absurd ‹_› hn
      simp only [List.foldlM_cons, Prog.run_bind]
      set acc1 := (syms.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
        let y := normPerm (s * p)
        if acc'.length < cap then do
          let rep? ← cosetFindRepP memK acc' y
          pure (if rep?.isSome then acc' else acc' ++ [y])
        else pure acc') acc).run O
      have hpre1 : orb <+: acc1 := hpre.trans hstep.2.1
      have hacc1_exp : CosetBFSInv A K syms cap (orb.length - ps.length) acc1 := by
        refine ⟨hstep.1.head, hstep.1.mem_A, hstep.1.disj, hstep.1.len_le, ?_, ?_⟩
        · have : orb.length - ps.length ≤ orb.length := Nat.sub_le _ _
          exact this.trans hpre1.length_le
        · intro i hi1 hi2 s hs
          by_cases hik : i < k
          · exact hstep.1.explored i hik hi2 s hs
          · simp only [List.length_cons] at hk_eq_k hlen
            have hk_eq : i = k ∧ k = orb.length - (ps.length + 1) := by omega
            have hi_orb : i < orb.length := by omega
            have hp_eq : orb[i]'hi_orb = p := by
              have hlen_drop : 0 < (orb.drop (orb.length - (ps.length + 1))).length := by
                simp; omega
              have hdrop_elem : (orb.drop (orb.length - (ps.length + 1)))[0]'hlen_drop = p := by
                have hd' : p :: ps = orb.drop (orb.length - (ps.length + 1)) := by
                  simpa [List.length_cons] using hdrop
                simp only [← hd', List.getElem_cons_zero]
              simp only [List.getElem_drop, add_zero] at hdrop_elem
              have hidx : orb.length - (ps.length + 1) = i := by omega
              have hidx' : (⟨i, hi_orb⟩ : Fin orb.length) = ⟨orb.length - (ps.length + 1), by omega⟩ :=
                Fin.ext hidx.symm
              calc orb[i]'hi_orb = orb[(⟨i, hi_orb⟩ : Fin orb.length)] := rfl
                _ = orb[(⟨orb.length - (ps.length + 1), by omega⟩ : Fin orb.length)] :=
                    congrArg (fun idx : Fin orb.length => orb[idx]) hidx'
                _ = p := hdrop_elem
            have hi_acc1 : acc1[i]'hi2 = orb[i]'hi_orb := (hpre1.getElem hi_orb).symm
            rw [hi_acc1, hp_eq]
            exact hstep.2.2 s hs
      have hdrop' : ps = orb.drop (orb.length - ps.length) := by
        have hidx_lt : orb.length - (ps.length + 1) < orb.length := by
          simp only [List.length_cons] at hlen; omega
        have h1 := List.drop_eq_getElem_cons hidx_lt
        rw [show orb.length - (ps.length + 1) + 1 = orb.length - ps.length by
          simp only [List.length_cons] at hlen; omega] at h1
        have hdrop2 : p :: ps = orb[orb.length - (ps.length + 1)] :: orb.drop (orb.length - ps.length) := by
          simpa [List.length_cons] using hdrop.trans h1
        exact (List.cons.inj hdrop2).2
      have hrec := ih (orb.length - ps.length) acc1 (by simp only [List.length_cons] at hlen; omega)
        hdrop' hpre1 hacc1_exp rfl (by simp only [List.length_cons] at hlen; omega)
      exact ⟨hrec.1, hstep.2.1.trans hrec.2⟩
  have hfront_drop : orb.drop newIdx = orb.drop (orb.length - (orb.drop newIdx).length) := by
    rw [List.length_drop, show orb.length - (orb.length - newIdx) = newIdx by have := hinv.idx_le; omega]
  have hrun := houter (orb.drop newIdx) newIdx orb (by rw [List.length_drop]; have := hinv.idx_le; omega)
    hfront_drop (List.prefix_refl _) hinv
    (by rw [List.length_drop]; have := hinv.idx_le; omega) le_rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa [st, cosetExpandFrontierP, Prog.run_bind, Prog.run_pure'] using hrun.1
  · simpa [st, cosetExpandFrontierP, Prog.run_bind, Prog.run_pure'] using hrun.2
  · simp [st, cosetExpandFrontierP]

private lemma cosetBFSIterP_spec (O : GOracle) {n : ℕ}
    {A K : Subgroup (Perm (Fin n))}
    {memK : Perm (Fin n) → GProg Bool}
    (hmem : ∀ g ∈ A, (memK g).run O = true ↔ g ∈ K)
    {syms : List (Perm (Fin n))} (hsyms : ∀ s ∈ syms, s ∈ A)
    {cap : ℕ} (hIdx : K.relIndex A ≤ cap) :
    ∀ (k newIdx : ℕ) (orb : List (Perm (Fin n))),
      CosetBFSInv A K syms cap newIdx orb →
      cap ≤ orb.length + k →
      let res := (cosetBFSIterP memK syms cap k orb newIdx).run O
      CosetBFSInv A K syms cap res.length res := by
  intro k
  induction k with
  | zero =>
    intro newIdx orb hinv hsum
    have hcard := cosetBFSInv_card_le_index hinv
    have heq_len : orb.length = K.relIndex A := by omega
    refine ⟨hinv.head, hinv.mem_A, hinv.disj, hinv.len_le, le_rfl, fun i _ _ s hs => ?_⟩
    obtain ⟨q, hq_mem, hqK⟩ := exists_rep_of_card_eq_relIndex hinv.mem_A hinv.disj heq_len
      (normPerm (s * orb[i])) (by rw [normPerm_eq]; exact A.mul_mem (hsyms s hs) (hinv.mem_A _ (List.getElem_mem _)))
    exact ⟨q, hq_mem, hqK⟩
  | succ k ih =>
    intro newIdx orb hinv hsum
    simp only [cosetBFSIterP]
    by_cases hstop : orb.length ≤ newIdx
    · simp only [hstop, ↓reduceIte, Prog.run_pure']
      have heq_idx : newIdx = orb.length := le_antisymm hinv.idx_le hstop
      subst heq_idx
      exact hinv
    · simp only [hstop, ↓reduceIte, Prog.run_bind]
      have hst := cosetExpandFrontierP_spec O hmem hsyms hIdx hinv
      set st := (cosetExpandFrontierP memK syms cap orb newIdx).run O
      by_cases hgrow : orb.length < st.1.length
      · exact ih st.2 st.1 hst.1 (by omega)
      · have hlen_eq : st.1.length = orb.length := le_antisymm (by omega) hst.2.1.length_le
        have hst2_eq : st.2 = st.1.length := by rw [hst.2.2, hlen_eq]
        have hst1 := hst.1
        rw [hst2_eq] at hst1
        have hstop2 : st.1.length ≤ st.2 := by rw [hst2_eq]
        cases k with
        | zero => simp only [cosetBFSIterP, Prog.run_pure']; exact hst1
        | succ k' => simp only [cosetBFSIterP, hstop2, ↓reduceIte, Prog.run_pure']; exact hst1

theorem cosetSubgroupBFSP_spec (O : GOracle) {n : ℕ}
    (A_gens : List (Perm (Fin n))) (memK : Perm (Fin n) → GProg Bool) (cap : ℕ)
    (K : Subgroup (Perm (Fin n))) (hKA : K ≤ genGroup A_gens)
    (hmem : ∀ g ∈ genGroup A_gens, (memK g).run O = true ↔ g ∈ K)
    (hIdx : K.relIndex (genGroup A_gens) ≤ cap) :
    let res := (cosetSubgroupBFSP n A_gens memK cap).run O
    genGroup res.1 = K ∧ res.1.length ≤ n * n ∧
    IsLeftTransversal (genGroup A_gens) K res.2 ∧
    res.2.head? = some 1 ∧ res.2.length ≤ max cap 1 := by
  intro res
  simp only [res, cosetSubgroupBFSP, Prog.run_bind, run_simsReduceP, Prog.run_pure']
  set A := genGroup A_gens
  set reds := tableGens (sims [] A_gens)
  have hreds : genGroup reds = A := by
    simpa [run_simsReduceP, A] using (simsReduceP_spec O A_gens).1
  set syms := reds ++ reds.map fun g => normPerm g⁻¹
  have hsyms : ∀ s ∈ syms, s ∈ A := fun s hs => by
    rcases List.mem_append.1 hs with hs | hs
    · exact hreds ▸ mem_genGroup_of_mem hs
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
      rw [normPerm_eq]; exact A.inv_mem (hreds ▸ mem_genGroup_of_mem hr)
  have hcap1 : 1 ≤ max cap 1 := le_max_right _ _
  have hIdx' : K.relIndex A ≤ max cap 1 := hIdx.trans (le_max_left _ _)
  have hinv_init : CosetBFSInv A K syms (max cap 1) 0 [1] := cosetBFSInv_init hcap1
  have hcos_inv := cosetBFSIterP_spec O hmem hsyms hIdx' (max cap 1) 0 [1] hinv_init (by simp)
  set cosets := (cosetBFSIterP memK syms (max cap 1) (max cap 1) [1] 0).run O
  have hrep_of : ∀ g ∈ A, ∃ q ∈ cosets, q⁻¹ * g ∈ K := by
    have hmul_closed : ∀ (l : List (Perm (Fin n))), (∀ s ∈ l, s ∈ syms) →
        ∀ p ∈ cosets, ∃ q ∈ cosets, q⁻¹ * (l.prod * p) ∈ K := by
      intro l; induction l with
      | nil => intro _ p hp; exact ⟨p, hp, by simp [K.one_mem]⟩
      | cons s tl ih =>
        intro hl p hp
        obtain ⟨r, hr, hrK⟩ := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) p hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
        obtain ⟨q, hq, hqK⟩ := hcos_inv.explored i hi hi s (hl s List.mem_cons_self)
        rw [normPerm_eq] at hqK
        refine ⟨q, hq, ?_⟩
        have heq : q⁻¹ * ((s :: tl).prod * p) =
            (q⁻¹ * (s * cosets[i])) * ((cosets[i])⁻¹ * (tl.prod * p)) := by
          simp only [List.prod_cons]; group
        rw [heq]; exact K.mul_mem hqK hrK
    intro g hgA
    rw [← hreds] at hgA
    have hsym_mem : ∀ x ∈ genGroup reds, ∃ l : List (Perm (Fin n)), (∀ s ∈ l, s ∈ syms) ∧ x = l.prod := by
      intro x hx
      unfold genGroup at hx
      induction hx using Subgroup.closure_induction with
      | mem r hr => exact ⟨[r], ⟨fun s hs => by simp at hs; subst hs; exact List.mem_append_left _ hr, by simp⟩⟩
      | one => exact ⟨[], ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨la, hla, rfl⟩ := iha; obtain ⟨lb, hlb, rfl⟩ := ihb
        exact ⟨la ++ lb, ⟨fun s hs => (List.mem_append.1 hs).elim (hla s) (hlb s), by simp⟩⟩
      | inv a _ iha =>
        obtain ⟨la, hla, rfl⟩ := iha
        have hrev : ∀ l : List (Perm (Fin n)), (∀ s ∈ l, s ∈ syms) →
            ∃ l' : List (Perm (Fin n)), (∀ s ∈ l', s ∈ syms) ∧ l.prod⁻¹ = l'.prod := by
          intro l; induction l with
          | nil => intro _; exact ⟨[], ⟨fun _ h => absurd h List.not_mem_nil, by simp⟩⟩
          | cons s tl ihl =>
            intro hl
            obtain ⟨tl', htl', htlp⟩ := ihl fun t ht => hl t (List.mem_cons_of_mem _ ht)
            have hs_inv_mem : normPerm s⁻¹ ∈ syms := by
              have hs_mem := hl s List.mem_cons_self
              rcases List.mem_append.1 hs_mem with hs_r | hs_m
              · exact List.mem_append_right _ (List.mem_map.2 ⟨s, hs_r, rfl⟩)
              · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs_m
                rw [normPerm_eq]
                show (normPerm r⁻¹)⁻¹ ∈ syms
                rw [normPerm_eq, inv_inv]
                exact List.mem_append_left _ hr
            refine ⟨tl' ++ [normPerm s⁻¹], fun t ht => ?_, ?_⟩
            · rcases List.mem_append.1 ht with ht | ht
              · exact htl' t ht
              · simp only [List.mem_singleton] at ht; subst ht; exact hs_inv_mem
            · simp only [List.prod_cons, mul_inv_rev, List.prod_append, List.prod_nil, htlp, normPerm_eq, mul_one]
        exact hrev la hla
    obtain ⟨l, hl, rfl⟩ := hsym_mem g hgA
    have h1_mem : (1 : Perm (Fin n)) ∈ cosets := by
      cases hhd : cosets with
      | nil => have := hcos_inv.head; simp [hhd] at this
      | cons a tl =>
        have ha : a = 1 := by have := hcos_inv.head; simp [hhd] at this; exact this
        rw [← ha]; exact List.mem_cons_self
    simpa using hmul_closed l hl 1 h1_mem
  have hcos_nd : cosets.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    by_contra hne
    have hne' : (⟨i, hi⟩ : Fin cosets.length) ≠ ⟨j, hj⟩ := fun h => absurd (Fin.ext (Fin.mk.inj h)) hne
    have heq' : cosets[i] = cosets[j] := heq
    exact hcos_inv.disj ⟨i, hi⟩ ⟨j, hj⟩ hne' (by simp [heq', K.one_mem])
  have htr : IsLeftTransversal A K cosets :=
    ⟨hcos_inv.mem_A, hcos_nd,
      fun t₁ h1 t₂ h2 hinv => by_contra fun hne => cosetBFSInv_pair_ne_of_disj hcos_inv.disj t₁ h1 t₂ h2 hne hinv,
      hrep_of⟩
  have hsch_sub : ∀ (l : List (Perm (Fin n))) (_ : ∀ s ∈ l, s ∈ reds)
      (p : Perm (Fin n)) (hp : p ∈ cosets),
      ∀ x ∈ ((l.mapM fun s => do
        let rep? ← cosetFindRepP memK cosets (normPerm (s * p))
        pure (rep?.map fun q => normPerm (q⁻¹ * s * p))).run O).filterMap id,
        x ∈ K := by
    intro l hl p hp x hx
    rw [List.mem_filterMap] at hx
    obtain ⟨opt, hopt_mem, hopt_eq⟩ := hx
    simp only [id_eq] at hopt_eq
    have hmap : ((l.mapM fun s => do
        let rep? ← cosetFindRepP memK cosets (normPerm (s * p))
        pure (rep?.map fun q => normPerm (q⁻¹ * s * p))).run O) =
        l.map fun s => ((cosetFindRepP memK cosets (normPerm (s * p))).run O).map
          fun q => normPerm (q⁻¹ * s * p) := by
      induction l with
      | nil => simp
      | cons s ls _ => simp [Prog.run_bind]
    rw [hmap, List.mem_map] at hopt_mem
    obtain ⟨s, hs_l, hs_eq⟩ := hopt_mem
    have hsA : s ∈ A := hreds ▸ mem_genGroup_of_mem (hl s hs_l)
    have hpA : p ∈ A := hcos_inv.mem_A p hp
    have hspA : normPerm (s * p) ∈ A := by rw [normPerm_eq]; exact A.mul_mem hsA hpA
    cases hr : (cosetFindRepP memK cosets (normPerm (s * p))).run O with
    | none => rw [hr] at hs_eq; simp only [Option.map_none] at hs_eq; rw [hopt_eq] at hs_eq; cases hs_eq
    | some q =>
      rw [hr] at hs_eq
      simp only [Option.map_some] at hs_eq
      have hx_eq : normPerm (q⁻¹ * s * p) = x := Option.some.inj (hs_eq.trans hopt_eq)
      have hqK := (cosetFindRepP_spec O hmem cosets hcos_inv.mem_A (normPerm (s * p)) hspA).1 q hr |>.2
      rw [normPerm_eq] at hqK
      rw [← hx_eq, normPerm_eq]
      simpa [mul_assoc] using hqK
  set sch := (cosetSchreierGensP memK reds cosets).run O
  have h1_mem : (1 : Perm (Fin n)) ∈ cosets := by
    cases hhd : cosets with
    | nil => have := hcos_inv.head; simp [hhd] at this
    | cons a tl =>
      have ha : a = 1 := by have := hcos_inv.head; simp [hhd] at this; exact this
      rw [← ha]; exact List.mem_cons_self
  have hmap_outer : ((cosets.mapM fun p => do
      let r0 ← reds.mapM fun s => do
        let rep? ← cosetFindRepP memK cosets (normPerm (s * p))
        pure (rep?.map fun q => normPerm (q⁻¹ * s * p))
      pure (r0.filterMap id)).run O) =
      cosets.map fun p => ((reds.mapM fun s => do
        let rep? ← cosetFindRepP memK cosets (normPerm (s * p))
        pure (rep?.map fun q => normPerm (q⁻¹ * s * p))).run O).filterMap id := by
    induction cosets with
    | nil => simp
    | cons a tl _ => simp [Prog.run_bind]
  have hsch_sub_all : genGroup sch ≤ K := by
    rw [genGroup_le_iff]
    intro x hx
    simp only [sch, cosetSchreierGensP, Prog.run_bind, Prog.run_pure', List.mem_flatten] at hx
    obtain ⟨row, hrow, hx_row⟩ := hx
    rw [hmap_outer, List.mem_map] at hrow
    obtain ⟨p, hp, rfl⟩ := hrow
    exact hsch_sub reds (fun _ h => h) p hp x hx_row
  have hsch_eq : genGroup sch = K := by
    apply le_antisymm hsch_sub_all
    have hrep_step : ∀ (s : Perm (Fin n)) (p : Perm (Fin n)), s ∈ reds → p ∈ cosets →
        ∃ q ∈ cosets, q⁻¹ * (s * p) ∈ K ∧ q⁻¹ * (s * p) ∈ genGroup sch := by
      intro s p hs hp
      have hsA : s ∈ A := hreds ▸ mem_genGroup_of_mem hs
      have hpA : p ∈ A := hcos_inv.mem_A p hp
      have hspA : normPerm (s * p) ∈ A := by rw [normPerm_eq]; exact A.mul_mem hsA hpA
      obtain ⟨q0, hq0_mem, hq0K⟩ := hrep_of (s * p) (A.mul_mem hsA hpA)
      have hex_some : (cosetFindRepP memK cosets (normPerm (s * p))).run O ≠ none := by
        intro hnone
        exact (cosetFindRepP_spec O hmem cosets hcos_inv.mem_A (normPerm (s * p)) hspA).2 hnone q0 hq0_mem
          (by rwa [normPerm_eq])
      cases hq : (cosetFindRepP memK cosets (normPerm (s * p))).run O with
      | none => exact absurd hq hex_some
      | some q =>
        have hqspec := (cosetFindRepP_spec O hmem cosets hcos_inv.mem_A (normPerm (s * p)) hspA).1 q hq
        rw [normPerm_eq] at hqspec
        refine ⟨q, hqspec.1, by simpa [mul_assoc] using hqspec.2, mem_genGroup_of_mem ?_⟩
        simp only [sch, cosetSchreierGensP, Prog.run_bind, Prog.run_pure']
        refine List.mem_flatten.2 ⟨((reds.mapM fun s0 => do
          let rep? ← cosetFindRepP memK cosets (normPerm (s0 * p))
          pure (rep?.map fun q' => normPerm (q'⁻¹ * s0 * p))).run O).filterMap id, ?_, ?_⟩
        · rw [hmap_outer]; exact List.mem_map.2 ⟨p, hp, rfl⟩
        · simp only [List.mem_filterMap, Prog.run_mapM, List.mem_map, id_eq]
          refine ⟨some (normPerm (q⁻¹ * s * p)), ⟨s, hs, ?_⟩, ?_⟩
          · rw [Prog.run_bind, Prog.run_pure', hq]; rfl
          · simp only [normPerm_eq, mul_assoc]
    have hword : ∀ (w : Perm (Fin n)), w ∈ A → ∀ q ∈ cosets,
        ∃ q' ∈ cosets, q'⁻¹ * (w * q) ∈ genGroup sch := by
      intro w hw
      rw [← hreds] at hw
      unfold genGroup at hw
      induction hw using Subgroup.closure_induction with
      | mem s hs => exact fun q hq => by obtain ⟨q', hq', _, hq's⟩ := hrep_step s q hs hq; exact ⟨q', hq', hq's⟩
      | one => exact fun q hq => ⟨q, hq, by simp [(genGroup sch).one_mem]⟩
      | mul x y _ _ ihx ihy =>
        intro q hq
        obtain ⟨q1, hq1, h1s⟩ := ihy q hq
        obtain ⟨q2, hq2, h2s⟩ := ihx q1 hq1
        refine ⟨q2, hq2, ?_⟩
        have heq : q2⁻¹ * ((x * y) * q) = (q2⁻¹ * (x * q1)) * (q1⁻¹ * (y * q)) := by group
        rw [heq]; exact (genGroup sch).mul_mem h2s h1s
      | inv x _ ihx =>
        intro q hq
        have hxpos : 0 < orderOf x := orderOf_pos x
        have hxpow : x⁻¹ = x ^ (orderOf x - 1) := by
          have := pow_orderOf_eq_one x
          rw [← Nat.sub_add_cancel hxpos, pow_succ] at this
          exact inv_eq_of_mul_eq_one_left this
        have hpow_step : ∀ (k : ℕ) (q0 : Perm (Fin n)), q0 ∈ cosets →
            ∃ q' ∈ cosets, q'⁻¹ * (x ^ k * q0) ∈ genGroup sch := by
          intro k; induction k with
          | zero => exact fun q0 hq0 => ⟨q0, hq0, by simp [(genGroup sch).one_mem]⟩
          | succ k ihk =>
            intro q0 hq0
            obtain ⟨q1, hq1, h1s⟩ := ihk q0 hq0
            obtain ⟨q2, hq2, h2s⟩ := ihx q1 hq1
            refine ⟨q2, hq2, ?_⟩
            have heq : q2⁻¹ * (x ^ (k + 1) * q0) = (q2⁻¹ * (x * q1)) * (q1⁻¹ * (x ^ k * q0)) := by
              rw [pow_succ']; group
            rw [heq]; exact (genGroup sch).mul_mem h2s h1s
        rw [hxpow]; exact hpow_step _ q hq
    intro k hkK
    obtain ⟨q, hq_mem, hq_sch⟩ := hword k (hKA hkK) 1 h1_mem
    rw [mul_one] at hq_sch
    have hq_inv : q⁻¹ * k ∈ K := hsch_sub_all hq_sch
    have hq1K : q⁻¹ * 1 ∈ K := by
      rw [mul_one]; exact K.inv_mem (by
        have heq : q = k * (q⁻¹ * k)⁻¹ := by group
        rw [heq]; exact K.mul_mem hkK (K.inv_mem hq_inv))
    have hq_eq1 : q = 1 := by
      by_contra hne
      exact cosetBFSInv_pair_ne_of_disj hcos_inv.disj q hq_mem 1 h1_mem hne (by simpa using hq1K)
    subst hq_eq1
    simpa using hq_sch
  have hsims := simsReduceP_spec O sch
  rw [run_simsReduceP] at hsims
  exact ⟨hsims.1.trans hsch_eq, hsims.2, htr, hcos_inv.head, hcos_inv.len_le⟩

theorem cosetSubgroupBFSP_cost_le (O : GOracle) {n : ℕ} (A_gens : List (Perm (Fin n)))
    (memK : Perm (Fin n) → GProg Bool) (cap M_mem Kr : ℕ)
    (hKr : ∀ m (gs : List (Perm (Fin m))), (simsReduceP gs).cost O ≤ Kr * (m + gs.length + 2) ^ Kr)
    (hmem_cost : ∀ g, (memK g).cost O ≤ M_mem) :
    let cap' := max cap 1
    let N_sch := n + cap' * (n * n) + 2
    (cosetSubgroupBFSP n A_gens memK cap).cost O ≤
      Kr * (n + A_gens.length + 2) ^ Kr +
      Kr * N_sch ^ Kr +
      (cap' * (2 * (n * n) * (cap' * M_mem)) + cap' * (n * n) * (cap' * M_mem)) := by
  intro cap' N_sch
  simp only [cosetSubgroupBFSP, Prog.cost_bind, run_simsReduceP]
  set reds := tableGens (sims [] A_gens)
  have hreds_len : reds.length ≤ n * n := by
    have := (simsReduceP_spec O A_gens).2; simpa [run_simsReduceP] using this
  set syms := reds ++ reds.map fun g => normPerm g⁻¹
  have hsyms_len : syms.length ≤ 2 * (n * n) := by simp [syms]; omega
  have hc_sims1 : (simsReduceP A_gens).cost O ≤ Kr * (n + A_gens.length + 2) ^ Kr := hKr n A_gens
  have hexpand_cost : ∀ (orb : List (Perm (Fin n))) (newIdx : ℕ),
      orb.length ≤ cap' → newIdx ≤ orb.length →
      (cosetExpandFrontierP memK syms cap' orb newIdx).cost O ≤
        (orb.length - newIdx) * (syms.length * (cap' * M_mem)) ∧
      ((cosetExpandFrontierP memK syms cap' orb newIdx).run O).1.length ≤ cap' := by
    intro orb newIdx horb_le _
    have hinner : ∀ (l : List (Perm (Fin n))) (p : Perm (Fin n)) (acc : List (Perm (Fin n))),
        acc.length ≤ cap' →
        (l.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
          if acc'.length < cap' then do
            let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
            pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
          else pure acc') acc).cost O ≤ l.length * (cap' * M_mem) ∧
        ((l.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
          if acc'.length < cap' then do
            let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
            pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
          else pure acc') acc).run O).length ≤ cap' := by
      intro l; induction l with
      | nil => intro p acc ha; simp [Prog.cost_pure', ha]
      | cons s ls ih =>
        intro p acc ha
        simp only [List.foldlM_cons, Prog.cost_bind, Prog.run_bind, List.length_cons, Nat.succ_mul]
        by_cases hlt : acc.length < cap'
        · rw [ite_eq_left hlt]
          have hrep_c : (do
              let rep? ← cosetFindRepP memK acc (normPerm (s * p))
              pure (if rep?.isSome then acc else acc ++ [normPerm (s * p)])).cost O ≤ cap' * M_mem := by
            rw [Prog.cost_bind]
            have hc1 := cosetFindRepP_cost_le O hmem_cost acc (normPerm (s * p))
            have hpost : ∀ o : Option (Perm (Fin n)),
                (pure (if o.isSome then acc else acc ++ [normPerm (s * p)]) : GProg _).cost O = 0 :=
              fun o => by simp
            rw [hpost, add_zero]
            exact hc1.trans (Nat.mul_le_mul_right _ ha)
          have hnxt_len : ((do
            let rep? ← cosetFindRepP memK acc (normPerm (s * p))
            pure (if rep?.isSome then acc else acc ++ [normPerm (s * p)])).run O).length ≤ cap' := by
            simp only [Prog.run_bind, Prog.run_pure']
            cases (cosetFindRepP memK acc (normPerm (s * p))).run O with
            | none => simp; omega
            | some q => simp; exact ha
          have hih := ih p _ hnxt_len
          have hc_step : (do
              let rep? ← cosetFindRepP memK acc (normPerm (s * p))
              pure (if rep?.isSome then acc else acc ++ [normPerm (s * p)])).cost O +
              (ls.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
                if acc'.length < cap' then do
                  let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
                  pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
                else pure acc')
              ((do
                let rep? ← cosetFindRepP memK acc (normPerm (s * p))
                pure (if rep?.isSome then acc else acc ++ [normPerm (s * p)])).run O)).cost O ≤
              cap' * M_mem + ls.length * (cap' * M_mem) :=
            Nat.add_le_add hrep_c (by simpa using hih.1)
          exact ⟨hc_step.trans_eq (add_comm _ _), by simpa using hih.2⟩
        · rw [ite_eq_right hlt, Prog.cost_pure', zero_add, Prog.run_pure']
          have hih := ih p acc ha
          exact ⟨hih.1.trans (Nat.le_add_right _ _), hih.2⟩
    have houter : ∀ (front : List (Perm (Fin n))) (acc : List (Perm (Fin n))),
        acc.length ≤ cap' →
        (front.foldlM (fun (acc : List (Perm (Fin n))) (p : Perm (Fin n)) =>
          syms.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
            if acc'.length < cap' then do
              let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
              pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
            else pure acc') acc) acc).cost O ≤ front.length * (syms.length * (cap' * M_mem)) ∧
        ((front.foldlM (fun (acc : List (Perm (Fin n))) (p : Perm (Fin n)) =>
          syms.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
            if acc'.length < cap' then do
              let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
              pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
            else pure acc') acc) acc).run O).length ≤ cap' := by
      intro front; induction front with
      | nil => intro acc ha; simp [Prog.cost_pure', ha]
      | cons p ps ih =>
        intro acc ha
        simp only [List.foldlM_cons, Prog.cost_bind, Prog.run_bind, List.length_cons, Nat.succ_mul]
        have hstep := hinner syms p acc ha
        have hih := ih _ hstep.2
        have hstep_b : (syms.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
            if acc'.length < cap' then do
              let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
              pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
            else pure acc') acc).cost O ≤ syms.length * (cap' * M_mem) := by
          simpa using hstep.1
        have hih_b : (ps.foldlM (fun (acc : List (Perm (Fin n))) (p : Perm (Fin n)) =>
            syms.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
              if acc'.length < cap' then do
                let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
                pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
              else pure acc') acc)
            ((syms.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
              if acc'.length < cap' then do
                let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
                pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
              else pure acc') acc).run O)).cost O ≤ ps.length * (syms.length * (cap' * M_mem)) := by
          simpa using hih.1
        exact ⟨Nat.add_le_add hstep_b hih_b |>.trans_eq (add_comm _ _), hih.2⟩
    have hrun := houter (orb.drop newIdx) orb horb_le
    rw [List.length_drop] at hrun
    simp only [cosetExpandFrontierP, Prog.cost_bind, Prog.cost_pure', add_zero, Prog.run_bind,
      Prog.run_pure']
    exact hrun
  have hiter_cost : ∀ (k newIdx : ℕ) (orb : List (Perm (Fin n))),
      orb.length ≤ cap' → newIdx ≤ orb.length →
      (cosetBFSIterP memK syms cap' k orb newIdx).cost O ≤
        (cap' - newIdx) * (syms.length * (cap' * M_mem)) ∧
      ((cosetBFSIterP memK syms cap' k orb newIdx).run O).length ≤ cap' := by
    intro k; induction k with
    | zero => intro newIdx orb horb _; simp [cosetBFSIterP, Prog.cost_pure', horb]
    | succ k ih =>
      intro newIdx orb horb hidx
      simp only [cosetBFSIterP]
      by_cases hstop : orb.length ≤ newIdx
      · simp only [hstop, ↓reduceIte, Prog.cost_pure', Prog.run_pure', Nat.zero_le, horb, and_self]
      · simp only [hstop, ↓reduceIte, Prog.cost_bind, Prog.run_bind]
        have hexp := hexpand_cost orb newIdx horb hidx
        set st := (cosetExpandFrontierP memK syms cap' orb newIdx).run O
        have hst_idx : st.2 = orb.length := by simp [st, cosetExpandFrontierP]
        have hst1 : st.1 = ((orb.drop newIdx).foldlM (fun (acc : List (Perm (Fin n))) (p : Perm (Fin n)) =>
            syms.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
              if acc'.length < cap' then do
                let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
                pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
              else pure acc') acc) orb).run O := by
          simp [st, cosetExpandFrontierP]
        have hst_idx_le : st.2 ≤ st.1.length := by
          have hmono : ∀ (l : List (Perm (Fin n))) (p : Perm (Fin n)) (acc : List (Perm (Fin n))),
              acc.length ≤ ((l.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
                if acc'.length < cap' then do
                  let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
                  pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
                else pure acc') acc).run O).length := by
            intro l; induction l with
            | nil => intro _ acc; simp [Prog.run_pure']
            | cons s ls ih' =>
              intro p acc
              simp only [List.foldlM_cons, Prog.run_bind]
              by_cases hlt : acc.length < cap'
              · rw [ite_eq_left hlt]
                have hlen_a : acc.length ≤ ((do
                    let rep? ← cosetFindRepP memK acc (normPerm (s * p))
                    pure (if rep?.isSome then acc else acc ++ [normPerm (s * p)])).run O).length := by
                  simp only [Prog.run_bind, Prog.run_pure']
                  cases (cosetFindRepP memK acc (normPerm (s * p))).run O with
                  | none => simp
                  | some _ => exact le_rfl
                exact hlen_a.trans (ih' p _)
              · rw [ite_eq_right hlt, Prog.run_pure']; exact ih' p acc
          have hmono2 : ∀ (front : List (Perm (Fin n))) (acc : List (Perm (Fin n))),
              acc.length ≤ ((front.foldlM (fun (acc : List (Perm (Fin n))) (p : Perm (Fin n)) =>
                syms.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
                  if acc'.length < cap' then do
                    let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
                    pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
                  else pure acc') acc) acc).run O).length := by
            intro front; induction front with
            | nil => intro acc; simp [Prog.run_pure']
            | cons _ _ ih' =>
              intro acc; simp only [List.foldlM_cons, Prog.run_bind]
              exact (hmono syms _ acc).trans (ih' _)
          rw [hst_idx, hst1]; exact hmono2 (orb.drop newIdx) orb
        have hih := ih st.2 st.1 hexp.2 hst_idx_le
        refine ⟨?_, hih.2⟩
        have hsub : (orb.length - newIdx) + (cap' - st.2) = cap' - newIdx := by
          rw [hst_idx]; omega
        calc (cosetExpandFrontierP memK syms cap' orb newIdx).cost O +
              (cosetBFSIterP memK syms cap' k st.1 st.2).cost O
            ≤ (orb.length - newIdx) * (syms.length * (cap' * M_mem)) +
              (cap' - st.2) * (syms.length * (cap' * M_mem)) := Nat.add_le_add hexp.1 hih.1
          _ = ((orb.length - newIdx) + (cap' - st.2)) * (syms.length * (cap' * M_mem)) := by
              rw [add_mul]
          _ = (cap' - newIdx) * (syms.length * (cap' * M_mem)) := by rw [hsub]
  have hbfs := hiter_cost cap' 0 [1] (by omega : 1 ≤ cap') (by omega)
  simp only [Nat.sub_zero] at hbfs
  set cosets := (cosetBFSIterP memK syms cap' cap' [1] 0).run O
  have hcos_len : cosets.length ≤ cap' := hbfs.2
  have hsch_cost : (cosetSchreierGensP memK reds cosets).cost O ≤
      cap' * (n * n) * (cap' * M_mem) ∧
      ((cosetSchreierGensP memK reds cosets).run O).length ≤ cap' * (n * n) := by
    have hrow_c : ∀ p : Perm (Fin n),
        (do
          let row ← reds.mapM fun s => do
            let rep? ← cosetFindRepP memK cosets (normPerm (s * p))
            pure (rep?.map fun q => normPerm (q⁻¹ * s * p))
          pure (row.filterMap id)).cost O ≤ reds.length * (cap' * M_mem) ∧
        ((do
          let row ← reds.mapM fun s => do
            let rep? ← cosetFindRepP memK cosets (normPerm (s * p))
            pure (rep?.map fun q => normPerm (q⁻¹ * s * p))
          pure (row.filterMap id)).run O).length ≤ reds.length := by
      intro p
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero, Prog.run_bind, Prog.run_pure']
      have hc : (reds.mapM fun s => do
          let rep? ← cosetFindRepP memK cosets (normPerm (s * p))
          pure (rep?.map fun q => normPerm (q⁻¹ * s * p))).cost O ≤ reds.length * (cap' * M_mem) := by
        refine Prog.cost_mapM_le O _ reds fun s _ => ?_
        rw [Prog.cost_bind]
        have h0 : ∀ o : Option (Perm (Fin n)),
            (pure (o.map fun q => normPerm (q⁻¹ * s * p)) : GProg (Option (Perm (Fin n)))).cost O = 0 :=
          fun o => by simp
        rw [h0, add_zero]
        exact (cosetFindRepP_cost_le O hmem_cost cosets _).trans (Nat.mul_le_mul_right _ hcos_len)
      have hrl : (((reds.mapM fun s => do
          let rep? ← cosetFindRepP memK cosets (normPerm (s * p))
          pure (rep?.map fun q => normPerm (q⁻¹ * s * p))).run O).filterMap id).length ≤ reds.length := by
        refine (List.length_filterMap_le _ _).trans ?_
        rw [Prog.run_mapM, List.length_map]
      exact ⟨hc, hrl⟩
    have hmap_c : (cosets.mapM fun p => do
        let row ← reds.mapM fun s => do
          let rep? ← cosetFindRepP memK cosets (normPerm (s * p))
          pure (rep?.map fun q => normPerm (q⁻¹ * s * p))
        pure (row.filterMap id)).cost O ≤ cosets.length * (reds.length * (cap' * M_mem)) :=
      Prog.cost_mapM_le O _ cosets fun p _ => (hrow_c p).1
    have hflat_len : ((cosetSchreierGensP memK reds cosets).run O).length ≤ cosets.length * reds.length := by
      simp only [cosetSchreierGensP, Prog.run_bind, Prog.run_pure', List.length_flatten]
      rw [Prog.run_mapM]
      have hle_m : ∀ l ∈ cosets.map (fun p => ((do
          let row ← reds.mapM fun s => do
            let rep? ← cosetFindRepP memK cosets (normPerm (s * p))
            pure (rep?.map fun q => normPerm (q⁻¹ * s * p))
          pure (row.filterMap id)).run O)), l.length ≤ reds.length := by
        intro l hl; obtain ⟨p, _, rfl⟩ := List.mem_map.1 hl; exact (hrow_c p).2
      have aux : ∀ ls : List (List (Perm (Fin n))), (∀ l ∈ ls, l.length ≤ reds.length) →
          (ls.map List.length).sum ≤ ls.length * reds.length := by
        intro ls; induction ls with
        | nil => intro _; simp
        | cons a tl ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have := h a List.mem_cons_self
          have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
          omega
      exact (aux _ hle_m).trans (by simp)
    simp only [cosetSchreierGensP, Prog.cost_bind, Prog.cost_pure', add_zero]
    have hmul_b : cosets.length * (reds.length * (cap' * M_mem)) ≤ cap' * (n * n) * (cap' * M_mem) :=
      calc cosets.length * (reds.length * (cap' * M_mem))
          = (cosets.length * reds.length) * (cap' * M_mem) := by ring
        _ ≤ (cap' * (n * n)) * (cap' * M_mem) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hcos_len hreds_len)
        _ = cap' * (n * n) * (cap' * M_mem) := by ring
    exact ⟨hmap_c.trans hmul_b, hflat_len.trans (Nat.mul_le_mul hcos_len hreds_len)⟩
  have hbfs_b : (cosetBFSIterP memK syms cap' cap' [1] 0).cost O ≤
      cap' * (2 * (n * n) * (cap' * M_mem)) :=
    hbfs.1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsyms_len))
  have hc_sims2 : (simsReduceP ((cosetSchreierGensP memK reds cosets).run O)).cost O ≤
      Kr * N_sch ^ Kr := by
    refine (hKr n _).trans (Nat.mul_le_mul_left Kr (Nat.pow_le_pow_left ?_ Kr))
    have h2 := hsch_cost.2
    dsimp only [N_sch]; omega
  dsimp only [cap'] at hbfs_b hsch_cost hc_sims2
  change (simsReduceP A_gens).cost O + ((cosetBFSIterP memK syms (max cap 1) (max cap 1) [1] 0).cost O +
    ((cosetSchreierGensP memK reds cosets).cost O +
      ((simsReduceP ((cosetSchreierGensP memK reds cosets).run O)).cost O +
        (pure (tableGens (sims [] ((cosetSchreierGensP memK reds cosets).run O)), cosets) : GProg _).cost O))) ≤ _
  rw [Prog.cost_pure', add_zero]
  have hsum : (simsReduceP A_gens).cost O + ((cosetBFSIterP memK syms (max cap 1) (max cap 1) [1] 0).cost O +
      ((cosetSchreierGensP memK reds cosets).cost O +
        (simsReduceP ((cosetSchreierGensP memK reds cosets).run O)).cost O)) ≤
      Kr * (n + A_gens.length + 2) ^ Kr + (max cap 1 * (2 * (n * n) * (max cap 1 * M_mem)) +
        (max cap 1 * (n * n) * (max cap 1 * M_mem) + Kr * (n + max cap 1 * (n * n) + 2) ^ Kr)) := by
    refine Nat.add_le_add hc_sims1 (Nat.add_le_add ?_ (Nat.add_le_add ?_ ?_))
    · simpa [cap'] using hbfs_b
    · simpa [cap'] using hsch_cost.1
    · simpa [cap', N_sch] using hc_sims2
  refine hsum.trans_eq ?_
  dsimp only [cap', N_sch]
  ring

theorem homPreimageP_spec (O : GOracle) {n d : ℕ}
    (A_gens : List (Perm (Fin n))) (φ : Perm (Fin n) → Perm (Fin d))
    (hφ : ∀ g₁ ∈ genGroup A_gens, ∀ g₂ ∈ genGroup A_gens, φ (g₁ * g₂) = φ g₁ * φ g₂)
    (H_gens : List (Perm (Fin d))) (cap : ℕ)
    (K : Subgroup (Perm (Fin n))) (hKA : K ≤ genGroup A_gens)
    (hK_iff : ∀ g ∈ genGroup A_gens, g ∈ K ↔ φ g ∈ genGroup H_gens)
    (hIdx : K.relIndex (genGroup A_gens) ≤ cap) :
    let res := (homPreimageP n d A_gens φ H_gens cap).run O
    genGroup res.1 = K ∧ res.1.length ≤ n * n ∧
    IsLeftTransversal (genGroup A_gens) K res.2 ∧
    res.2.head? = some 1 ∧ res.2.length ≤ max cap 1 := by
  intro res
  simp only [res, homPreimageP, Prog.run_bind, run_stabChainP]
  have _ := hφ
  have hmem : ∀ g ∈ genGroup A_gens, (memChainP (stabChain d H_gens) (φ g)).run O = true ↔ g ∈ K := fun g hg => by
    rw [run_memChainP, memChain_iff (stabChain_spec d H_gens) (φ g), hK_iff g hg]
  exact cosetSubgroupBFSP_spec O A_gens (fun g => memChainP (stabChain d H_gens) (φ g)) cap K hKA hmem hIdx

private lemma cost_homPreimageP_combine {Ks Kr K0cap n lenA cap' X C : ℕ}
    (hX1 : 1 ≤ X) (hX2 : 2 ≤ X) (hcap1 : 1 ≤ cap')
    (hnX : n ≤ X) (hn2 : n + 2 ≤ X) (haX : n + lenA + 2 ≤ X)
    (hC_Ks : Ks ≤ C) (hC_3Kr : 3 * Kr ≤ C) (hC_2 : 2 ≤ C) (hC_5 : 5 ≤ C)
    (hC_sum : Ks + Kr + Kr + 3 * K0cap ≤ C)
    {c0 c1 c2 c3 : ℕ}
    (hc0 : c0 ≤ Ks * X ^ Ks)
    (hc1 : c1 ≤ Kr * (n + lenA + 2) ^ Kr)
    (hc2 : c2 ≤ Kr * (n + cap' * (n * n) + 2) ^ Kr)
    (hc3 : c3 ≤ cap' * (2 * (n * n) * (cap' * (X ^ 3 * K0cap))) +
        cap' * (n * n) * (cap' * (X ^ 3 * K0cap))) :
    c0 + (c1 + c2 + c3) ≤ C * cap' ^ C * X ^ C := by
  have hc0' : c0 ≤ Ks * cap' ^ C * X ^ C := by
    have h1 : X ^ Ks ≤ X ^ C := Nat.pow_le_pow_right hX1 hC_Ks
    have h2 : 1 ≤ cap' ^ C := Nat.one_le_pow C cap' hcap1
    calc c0 ≤ Ks * X ^ Ks := hc0
      _ ≤ Ks * X ^ C := Nat.mul_le_mul_left Ks h1
      _ = Ks * 1 * X ^ C := by rw [mul_one]
      _ ≤ Ks * cap' ^ C * X ^ C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Ks h2)
  have hc1' : c1 ≤ Kr * cap' ^ C * X ^ C := by
    have h1 : (n + lenA + 2) ^ Kr ≤ X ^ C :=
      (Nat.pow_le_pow_left haX Kr).trans (Nat.pow_le_pow_right hX1 (by omega))
    have h2 : 1 ≤ cap' ^ C := Nat.one_le_pow C cap' hcap1
    calc c1 ≤ Kr * (n + lenA + 2) ^ Kr := hc1
      _ ≤ Kr * X ^ C := Nat.mul_le_mul_left Kr h1
      _ = Kr * 1 * X ^ C := by rw [mul_one]
      _ ≤ Kr * cap' ^ C * X ^ C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Kr h2)
  have hnsq : n * n ≤ X * X := Nat.mul_le_mul hnX hnX
  have hN_sch : n + cap' * (n * n) + 2 ≤ cap' * (X * (X * X)) := by
    have hcx : X ≤ cap' * X := Nat.le_mul_of_pos_left X hcap1
    have hxx : X ≤ X * X := Nat.le_mul_of_pos_left X hX1
    have h2x3 : 2 * (X * X) ≤ X * (X * X) := Nat.mul_le_mul_right _ hX2
    calc n + cap' * (n * n) + 2 = (n + 2) + cap' * (n * n) := by omega
      _ ≤ X + cap' * (X * X) := Nat.add_le_add hn2 (Nat.mul_le_mul_left cap' hnsq)
      _ ≤ cap' * (X * X) + cap' * (X * X) := Nat.add_le_add_right (hcx.trans (Nat.mul_le_mul_left cap' hxx)) _
      _ = cap' * (2 * (X * X)) := by rw [← mul_add, two_mul]
      _ ≤ cap' * (X * (X * X)) := Nat.mul_le_mul_left cap' h2x3
  have hc2' : c2 ≤ Kr * cap' ^ C * X ^ C := by
    have hpow : (cap' * (X * (X * X))) ^ Kr = cap' ^ Kr * (X ^ (3 * Kr)) := by
      rw [mul_pow, show X * (X * X) = X ^ 3 by ring, ← pow_mul]
    have h1 : (n + cap' * (n * n) + 2) ^ Kr ≤ cap' ^ C * X ^ C :=
      (Nat.pow_le_pow_left hN_sch Kr).trans <| hpow.le.trans <|
        Nat.mul_le_mul (Nat.pow_le_pow_right hcap1 (by omega)) (Nat.pow_le_pow_right hX1 hC_3Kr)
    calc c2 ≤ Kr * (n + cap' * (n * n) + 2) ^ Kr := hc2
      _ ≤ Kr * (cap' ^ C * X ^ C) := Nat.mul_le_mul_left Kr h1
      _ = Kr * cap' ^ C * X ^ C := (mul_assoc _ _ _).symm
  have hc3' : c3 ≤ 3 * K0cap * cap' ^ C * X ^ C := by
    have hx3 : X ^ 3 = X * (X * X) := by ring
    have hx5 : (X * X) * X ^ 3 = X ^ 5 := by rw [hx3]; ring
    have hpow2 : cap' ^ 2 ≤ cap' ^ C := Nat.pow_le_pow_right hcap1 hC_2
    have hpow5 : X ^ 5 ≤ X ^ C := Nat.pow_le_pow_right hX1 hC_5
    have hre : cap' * (2 * (n * n) * (cap' * (X ^ 3 * K0cap))) +
        cap' * (n * n) * (cap' * (X ^ 3 * K0cap)) =
        3 * K0cap * cap' ^ 2 * ((n * n) * X ^ 3) := by ring
    calc c3 ≤ cap' * (2 * (n * n) * (cap' * (X ^ 3 * K0cap))) +
          cap' * (n * n) * (cap' * (X ^ 3 * K0cap)) := hc3
      _ = 3 * K0cap * cap' ^ 2 * ((n * n) * X ^ 3) := hre
      _ ≤ 3 * K0cap * cap' ^ C * ((X * X) * X ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow2) (Nat.mul_le_mul_right _ hnsq)
      _ = 3 * K0cap * cap' ^ C * X ^ 5 := by rw [hx5]
      _ ≤ 3 * K0cap * cap' ^ C * X ^ C := Nat.mul_le_mul_left _ hpow5
  calc c0 + (c1 + c2 + c3)
      ≤ Ks * cap' ^ C * X ^ C + (Kr * cap' ^ C * X ^ C + Kr * cap' ^ C * X ^ C +
          3 * K0cap * cap' ^ C * X ^ C) :=
        Nat.add_le_add hc0' (Nat.add_le_add (Nat.add_le_add hc1' hc2') hc3')
    _ = (Ks + Kr + Kr + 3 * K0cap) * cap' ^ C * X ^ C := by
        simp only [add_mul]
        omega
    _ ≤ C * cap' ^ C * X ^ C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC_sum)

theorem cost_homPreimageP {O : GOracle} (hO : Level0Spec O) :
    ∃ C : ℕ, ∀ (n d : ℕ) (A_gens : List (Perm (Fin n))) (φ : Perm (Fin n) → Perm (Fin d))
      (H_gens : List (Perm (Fin d))) (cap : ℕ),
      (homPreimageP n d A_gens φ H_gens cap).cost O ≤
        C * (max cap 1) ^ C * (n + d + A_gens.length + H_gens.length + 2) ^ C := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Ks, hKs⟩ := cost_stabChainP hO
  have hc_step : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  let C : ℕ := 4 * (max Kr Ks + K₀ * 3 ^ K₀ + 4)
  refine ⟨C, fun n d A_gens φ H_gens cap => ?_⟩
  set cap' := max cap 1
  set X := n + d + A_gens.length + H_gens.length + 2
  have hX1 : 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hcap1 : 1 ≤ cap' := le_max_right _ _
  have hst : (stabChainP d H_gens).cost O ≤ Ks * X ^ Ks :=
    (hKs d H_gens).trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left (by omega) Ks))
  obtain ⟨hlen, hL⟩ := chainInv_length_le (stabChain_spec d H_gens)
  rw [List.length_finRange] at hlen
  have hmem_cost : ∀ g : Perm (Fin n),
      (memChainP (stabChain d H_gens) (φ g)).cost O ≤ X ^ 3 * (K₀ * 3 ^ K₀) := fun g => by
    have h1 := cost_memChainP_le O (stabChain d H_gens) (φ g) hL
    have hd : d ≤ X := by omega
    have hsq : d * d ≤ X * X := Nat.mul_le_mul hd hd
    have hX1sq : 1 ≤ X * X := Nat.mul_le_mul hX1 hX1
    have h3 : X * X + 1 ≤ X * X * X := by
      calc X * X + 1 ≤ X * X + X * X := Nat.add_le_add_left hX1sq _
        _ = 2 * (X * X) := by ring
        _ ≤ X * (X * X) := Nat.mul_le_mul_right _ hX2
        _ = X * X * X := by ring
    have hdX : d * d + 1 ≤ X ^ 3 := by
      calc d * d + 1 ≤ X * X + 1 := Nat.add_le_add_right hsq 1
        _ ≤ X * X * X := h3
        _ = X ^ 3 := by ring
    exact h1.trans (Nat.mul_le_mul (by rw [hlen]; exact hdX) hc_step)
  have hbfs := cosetSubgroupBFSP_cost_le O A_gens (fun g => memChainP (stabChain d H_gens) (φ g))
    cap (X ^ 3 * (K₀ * 3 ^ K₀)) Kr hKr hmem_cost
  simp only [homPreimageP, Prog.cost_bind, run_stabChainP]
  have hsplit := hbfs
  generalize hs1 : (stabChainP d H_gens).cost O = c0 at hst ⊢
  set rest := (cosetSubgroupBFSP n A_gens (fun g => memChainP (stabChain d H_gens) (φ g)) cap).cost O
  have : ∃ c1 c2 c3, rest ≤ c1 + c2 + c3 ∧
      c1 ≤ Kr * (n + A_gens.length + 2) ^ Kr ∧
      c2 ≤ Kr * (n + cap' * (n * n) + 2) ^ Kr ∧
      c3 ≤ cap' * (2 * (n * n) * (cap' * (X ^ 3 * (K₀ * 3 ^ K₀)))) +
        cap' * (n * n) * (cap' * (X ^ 3 * (K₀ * 3 ^ K₀))) :=
    ⟨_, _, _, hsplit, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨c1, c2, c3, hrest, hc1, hc2, hc3⟩ := this
  refine (Nat.add_le_add_left hrest c0).trans ?_
  exact cost_homPreimageP_combine hX1 hX2 hcap1 (by omega) (by omega) (by omega)
    (by dsimp only [C]; omega) (by dsimp only [C]; omega) (by dsimp only [C]; omega)
    (by dsimp only [C]; omega) (by dsimp only [C]; omega) hst hc1 hc2 hc3

end CosetBFSProofs

end CosetBFS

end GaloisGroups.E2E.Primitive
