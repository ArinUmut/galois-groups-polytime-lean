import GaloisGroups.E2E.Primitive.Main.Common
import GaloisGroups.E2E.Primitive.Main.Combinators

/-!
# Unconditional Polynomial Generator-Length Bounds (`FullProgLen`)

Proves unconditional polynomial generator-count bounds (for arbitrary `O : GOracle` and
arbitrary `(f, a)`, without assuming `GoodInput` or `IsPrimitiveGal`) for every branch in
`qrhFreeEntries` and the assembled `primitiveQRHFreeProg`:

* `landauLabP_len_le`, `landauLabRelP_len_le`, `firstSomeM_run_eq_some`;
* pure list length bounds (`giantGens_len_le`, `aglGens_len_le`, `qGens_len_le`,
  `gens2_len_le`, `tlistA_len_le`, `transA_len_le`, `sympL_len_le`, `sdNormalCoreGens_len_le`);
* per-branch generator-length bounds for all 11 entries of `qrhFreeEntries`;
* `primitiveQRHFreeProg_len_le`: `∃ K, ∀ g a, ((primitiveQRHFreeProg g a).run O).length ≤ K * (inSize g a + 2) ^ K`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.Main

open Polynomial Equiv GaloisGroups GaloisGroups.E2E Core
open GaloisGroups.E2E.Primitive

/-! ### 1. Generic combinator & Landau length lemmas -/

lemma orElseBranch_len_le {O : GOracle} {b₁ b₂ : BranchProg} {B₁ B₂ : ℤ[X] → ℕ}
    (h₁ : ∀ f a gens, (b₁ f a).run O = some gens → gens.length ≤ B₁ f)
    (h₂ : ∀ f a gens, (b₂ f a).run O = some gens → gens.length ≤ B₂ f)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {gens : List (Perm (Fin f.natDegree))}
    (hrun : (orElseBranch b₁ b₂ f a).run O = some gens) :
    gens.length ≤ B₁ f + B₂ f := by
  unfold orElseBranch at hrun
  rw [Prog.run_bind] at hrun
  cases hr : (b₁ f a).run O with
  | some gs =>
    rw [hr] at hrun
    simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    exact (h₁ f a gs hr).trans (Nat.le_add_right _ _)
  | none =>
    rw [hr] at hrun
    exact (h₂ f a gens hrun).trans (Nat.le_add_left _ _)

lemma firstBranchP_len_le {O : GOracle}
    (entries : List ((∀ f : ℤ[X], Labelling f → Prop) × BranchProg))
    (B : ℤ[X] → ℕ)
    (hB : ∀ e ∈ entries, ∀ f a gens, (e.2 f a).run O = some gens → gens.length ≤ B f)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {gens : List (Perm (Fin f.natDegree))}
    (hrun : (firstBranchP (entries.map Prod.snd) f a).run O = some gens) :
    gens.length ≤ B f := by
  induction entries with
  | nil =>
    simp only [List.map_nil, firstBranchP, Prog.run_pure'] at hrun
    cases hrun
  | cons hd tl ih =>
    simp only [List.map_cons, firstBranchP] at hrun
    unfold orElseBranch at hrun
    rw [Prog.run_bind] at hrun
    cases hr : (hd.2 f a).run O with
    | some gs =>
      rw [hr] at hrun
      simp only [Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      exact hB hd List.mem_cons_self f a gs hr
    | none =>
      rw [hr] at hrun
      exact ih (fun e he => hB e (List.mem_cons_of_mem _ he)) hrun

lemma branchWithFallbackP_len_le {O : GOracle} {b : BranchProg} {fb : PrimProg} {B₁ B₂ : ℤ[X] → ℕ}
    (h₁ : ∀ f a gens, (b f a).run O = some gens → gens.length ≤ B₁ f)
    (h₂ : ∀ f a, ((fb f a).run O).length ≤ B₂ f)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    ((branchWithFallbackP b fb f a).run O).length ≤ B₁ f + B₂ f := by
  unfold branchWithFallbackP
  rw [Prog.run_bind]
  cases hr : (b f a).run O with
  | some gs =>
    simp only [Prog.run_pure']
    exact (h₁ f a gs hr).trans (Nat.le_add_right _ _)
  | none =>
    exact (h₂ f a).trans (Nat.le_add_left _ _)

lemma firstSomeM_run_eq_some {α β : Type} {O : GOracle}
    {g : α → GProg (Option β)} {l : List α} {b : β}
    (h : (firstSomeM g l).run O = some b) :
    ∃ x ∈ l, (g x).run O = some b := by
  rw [run_firstSomeM] at h
  exact findSome?_eq_some_mem h

theorem landauLabP_len_le (O : GOracle) (g : ℤ[X]) (a : List (ℚ × ℚ)) (b : ℕ)
    {gens : List (Perm (Fin g.natDegree))}
    (h : (Core.landauLabP g a b).run O = some gens) :
    gens.length ≤ b := by
  cases ho : ansLandau O ratNF (fNF g) b with
  | none =>
    rw [run_landauLabP_none (O := O) ho] at h
    cases h
  | some out =>
    rw [run_landauLabP_some (O := O) ho] at h
    unfold assemble at h
    split_ifs at h
    rw [Option.some.injEq] at h
    rw [← h, List.length_map]
    exact List.length_take_le _ _

theorem landauLabRelP_len_le (O : GOracle) (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (b : ℕ)
    {gens : List (Perm (Fin a.length))}
    (h : (landauLabRelP K g a b).run O = some gens) :
    gens.length ≤ b := by
  cases ho : ansLandau O K g b with
  | none =>
    rw [run_landauLabRelP_none (O := O) ho] at h
    cases h
  | some out =>
    rw [run_landauLabRelP_some (O := O) ho] at h
    dsimp only at h
    unfold assembleRel at h
    split_ifs at h
    rw [Option.some.injEq] at h
    rw [← h, List.length_map]
    exact List.length_take_le _ _

/-! ### 2. Pure data list length bounds -/

private lemma nat_log_le_self (b n : ℕ) : Nat.log b n ≤ n := by
  by_cases hb : b ≤ 1
  · rw [Nat.log_of_left_le_one hb]; exact Nat.zero_le _
  · by_cases hn : n = 0
    · subst hn; simp
    · have h2 : 2 ≤ b := by omega
      have h1 : Nat.log b n < 2 ^ Nat.log b n := Nat.lt_two_pow_self
      have h3 : 2 ^ Nat.log b n ≤ b ^ Nat.log b n := Nat.pow_le_pow_left h2 _
      have h4 : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b hn
      omega

private lemma swapGens_len_le (n : ℕ) : (swapGens n).length ≤ n * n := by
  unfold swapGens
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ n fun l hl => ?_).trans (by
    simp [List.length_finRange])
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hl
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp [List.length_finRange])

private lemma dswapGens_len_le (n : ℕ) : (dswapGens n).length ≤ n ^ 4 := by
  unfold dswapGens
  rw [List.length_flatMap]
  have hs := swapGens_len_le n
  refine (List.sum_le_length_nsmul _ (n * n) fun l hl => ?_).trans ?_
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
    rw [List.length_map]; exact hs
  · rw [List.length_map, smul_eq_mul]
    calc (swapGens n).length * (n * n) ≤ (n * n) * (n * n) := Nat.mul_le_mul_right _ hs
      _ = n ^ 4 := by ring

lemma giantGens_len_le (n : ℕ) (b : Bool) : (giantGens n b).length ≤ n ^ 4 := by
  unfold giantGens
  cases b
  · exact dswapGens_len_le n
  · refine (swapGens_len_le n).trans ?_
    calc n * n ≤ n * n * (n * n) := by
          cases n with
          | zero => simp
          | succ k => exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
      _ = n ^ 4 := by ring

private lemma greedyStep_fst_len_le {n : ℕ} (o : Fin n) (W : Fin n → Fin n → Fin n → Fin n)
    (st : List (Fin n) × List (Fin n)) (x : Fin n) :
    (greedyStep o W st x).1.length ≤ st.1.length + 1 := by
  unfold greedyStep
  split_ifs
  · omega
  · simp

private lemma greedyBasis_len_le {n : ℕ} (o : Fin n) (W : Fin n → Fin n → Fin n → Fin n) :
    (greedyBasis o W).length ≤ n := by
  unfold greedyBasis greedyRun
  have hfold : ∀ (l : List (Fin n)) (st : List (Fin n) × List (Fin n)),
      (l.foldl (greedyStep o W) st).1.length ≤ st.1.length + l.length := by
    intro l
    induction l with
    | nil => intro st; simp
    | cons x xs ih =>
      intro st
      rw [List.foldl_cons, List.length_cons]
      have h1 := ih (greedyStep o W st x)
      have h2 := greedyStep_fst_len_le o W st x
      omega
  have := hfold (List.finRange n) ([], [o])
  simpa [List.length_finRange] using this

private lemma stdGens_len_le (d : ℕ) : (stdGens d).length ≤ d + d * d := by
  unfold stdGens
  rw [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
  refine Nat.add_le_add le_rfl ?_
  refine (List.sum_le_length_nsmul _ d fun l hl => ?_).trans (by
    simp [List.length_finRange])
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
  exact (List.length_filterMap_le _ _).trans (by simp [List.length_finRange])

lemma aglGens_len_le {n : ℕ} (o : Fin n) (W : Fin n → Fin n → Fin n → Fin n) :
    (aglGens o W).length ≤ n + n * n := by
  unfold aglGens
  cases encEquiv? o W (greedyBasis o W) with
  | none => simp
  | some e =>
    rw [List.length_map]
    have hd := greedyBasis_len_le o W
    exact (stdGens_len_le _).trans (Nat.add_le_add hd (Nat.mul_le_mul hd hd))

private lemma qGens_len_le {n : ℕ} [NeZero n]
    (outT3 : List (List (Fin 3 ↪ Fin n))) (outT4 : List (List (Fin 4 ↪ Fin n))) :
    (Geometry.qGens outT3 outT4).length ≤ n * n := by
  unfold Geometry.qGens
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ n fun l hl => ?_).trans (by
    simp [List.length_finRange])
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
  exact (List.length_filterMap_le _ _).trans (by simp [List.length_finRange])

private lemma gens2_len_le {n : ℕ} [NeZero n]
    (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) (m : ℕ)
    (outS : List (List (Finset (Fin n)))) (T₀ : Finset (Fin n)) :
    (Geometry.gens2 cp o m outS T₀).length = m + n := by
  unfold Geometry.gens2
  simp [List.length_append, List.length_map, List.length_finRange]

private lemma baseList_len_le_gen (n k : ℕ) [NeZero n]
    (Lb : Fin n → Fin n → Fin n → Bool) (F : Geometry.FrameC n k) :
    (Geometry.baseList Lb F).length ≤ n := by
  unfold Geometry.baseList
  exact (List.length_filter_le _ _).trans (by simp [List.length_finRange])

private lemma hatN_le_two_mul {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) (o : Fin n) :
    Geometry.hatN Lb o ≤ 2 * n := by
  unfold Geometry.hatN Geometry.dirs
  have hdir : ((List.finRange n).filter (Geometry.isRep Lb o)).length ≤ n := by
    simpa [List.length_finRange] using List.length_filter_le (Geometry.isRep Lb o) (List.finRange n)
  omega

private lemma hatN_neZero {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (o : Fin n) :
    NeZero (Geometry.hatN Lb o) :=
  ⟨by unfold Geometry.hatN; exact Nat.ne_of_gt (Nat.add_pos_left (NeZero.pos n) _)⟩

private lemma tlistA_len_le {n k : ℕ} [NeZero n]
    (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) :
    (Geometry.tlistA Lb bs (k := k)).length ≤ 2 * ((k + 2) * n) := by
  have := hatN_neZero Lb (Geometry.affO bs)
  have hhat := hatN_le_two_mul Lb (Geometry.affO bs)
  unfold Geometry.tlistA
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 * n) fun l hl => ?_).trans (by
    simp only [List.length_map, List.length_finRange, smul_eq_mul]
    ring_nf; exact le_rfl)
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
  rw [List.length_map]
  exact (baseList_len_le_gen (Geometry.hatN Lb (Geometry.affO bs)) k
    (Geometry.LHatB Lb (Geometry.affO bs)) (Geometry.affFrame Lb bs k)).trans hhat

private lemma transA_len_le {n k : ℕ} [NeZero n]
    (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) :
    (Geometry.transA Lb bs (k := k)).length ≤ 2 * ((k + 2) * (k + 2) * n) := by
  have := hatN_neZero Lb (Geometry.affO bs)
  have hhat := hatN_le_two_mul Lb (Geometry.affO bs)
  unfold Geometry.transA
  rw [List.length_flatMap]
  have hrow : ∀ i : Fin (k + 2),
      ((List.finRange (k + 2)).flatMap fun j =>
        if i = j then [] else
          (Geometry.baseList (Geometry.LHatB Lb (Geometry.affO bs)) (Geometry.affFrame Lb bs k)).map
            fun a => Geometry.permA Lb bs (Geometry.opElemA Lb bs i j a)).length ≤
        (k + 2) * (2 * n) := fun i => by
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (2 * n) fun l hl => ?_).trans (by
      simp [List.length_finRange])
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
    split_ifs
    · simp
    · rw [List.length_map]
      exact (baseList_len_le_gen (Geometry.hatN Lb (Geometry.affO bs)) k
        (Geometry.LHatB Lb (Geometry.affO bs)) (Geometry.affFrame Lb bs k)).trans hhat
  refine (List.sum_le_length_nsmul _ ((k + 2) * (2 * n)) fun l hl => ?_).trans (by
    simp only [List.length_map, List.length_finRange, smul_eq_mul]
    ring_nf; exact le_rfl)
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
  exact hrow i

private lemma sympL_len_le {n k : ℕ} [NeZero n]
    (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n)
    (β βn : ℕ → Geometry.FeN Lb bs) :
    (Geometry.sympL Lb bs (k := k) β βn).length ≤ 2 * (n * n) := by
  have := hatN_neZero Lb (Geometry.affO bs)
  have hhat := hatN_le_two_mul Lb (Geometry.affO bs)
  unfold Geometry.sympL
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 * n) fun l hl => ?_).trans (by
    simp only [List.length_map, List.length_finRange, smul_eq_mul]
    ring_nf; exact le_rfl)
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
  rw [List.length_map]
  exact (baseList_len_le_gen (Geometry.hatN Lb (Geometry.affO bs)) k
    (Geometry.LHatB Lb (Geometry.affO bs)) (Geometry.affFrame Lb bs k)).trans hhat

private lemma tripleList_len_le (m : ℕ) : (tripleList m).length ≤ m ^ 3 := by
  unfold tripleList
  rw [List.length_flatMap]
  have h1 : ∀ a : Fin m,
      ((List.finRange m).flatMap fun b =>
        ((List.finRange m).filter fun c => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)).map
          fun c => (a, b, c)).length ≤ m * m := fun a => by
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ m fun l hl => ?_).trans (by
      simp [List.length_finRange])
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp [List.length_finRange])
  refine (List.sum_le_length_nsmul _ (m * m) fun l hl => ?_).trans (by
    simp only [List.length_map, List.length_finRange, smul_eq_mul]
    ring_nf; rfl)
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hl
  exact h1 a

private lemma threeCyclesL_len_le (m : ℕ) : (threeCyclesL m).length ≤ m ^ 3 := by
  unfold threeCyclesL
  rw [List.length_map]
  exact tripleList_len_le m

private lemma sdNormalCoreGens_len_le {m : ℕ} (rec : SDRecovery m) (t₁ t₂ : Fin rec.t) :
    (sdNormalCoreGens rec t₁ t₂).length ≤ 2 * rec.k + rec.k ^ 3 := by
  unfold sdNormalCoreGens
  rw [List.length_append, List.length_flatMap, List.length_map]
  let e0 : Fin rec.t := ⟨0, by have := rec.ht; omega⟩
  let idArr : Array (Fin rec.t) := ((List.finRange rec.t).map id).toArray
  have h1 : ((List.finRange rec.k).map fun i =>
      ([sdPermFin rec (fun u => if u == i then t₁ else e0) idArr 1,
        sdPermFin rec (fun u => if u == i then t₂ else e0) idArr 1] :
        List (Perm (Fin m))).length).sum ≤ 2 * rec.k := by
    refine (List.sum_le_length_nsmul _ 2 fun k hk => ?_).trans (by
      simp only [List.length_map, List.length_finRange, smul_eq_mul, mul_comm]; exact le_rfl)
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hk
    simp
  exact Nat.add_le_add h1 (threeCyclesL_len_le rec.k)

/-! ### 3. Per-branch generator-length bounds for `qrhFreeEntries` -/

theorem algA3_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f a).run O = some gens) :
    gens.length ≤ Nat.factorial 24 + f.natDegree ^ 4 + f.natDegree ^ 2 + f.natDegree := by
  unfold algA3 at hrun
  split at hrun
  · have hl := landauLabP_len_le O f a f.natDegree.factorial hrun
    have hfac : f.natDegree.factorial ≤ Nat.factorial 24 := Nat.factorial_le (by omega)
    omega
  · simp only [Prog.run_bind] at hrun
    split at hrun
    · split at hrun
      · rename_i h24
        have hl := landauLabP_len_le O f a f.natDegree.factorial hrun
        have hfac : f.natDegree.factorial ≤ Nat.factorial 24 := Nat.factorial_le h24
        omega
      · rw [Prog.run_bind] at hrun
        split at hrun
        · rw [Prog.run_pure', Option.some.injEq] at hrun
          subst hrun
          exact (giantGens_len_le _ _).trans (by omega)
        · unfold step34 at hrun
          simp only [Prog.run_bind] at hrun
          split at hrun
          · unfold step4 at hrun
            simp only [Prog.run_bind] at hrun
            split at hrun
            · simp only [Prog.run_pure', Option.some.injEq] at hrun
              subst hrun
              have hsq : f.natDegree * f.natDegree = f.natDegree ^ 2 := by ring
              exact (aglGens_len_le _ _).trans (by omega)
            · exact (landauLabP_len_le O f a (f.natDegree ^ 4) hrun).trans (by omega)
          · exact (landauLabP_len_le O f a (f.natDegree ^ 4) hrun).trans (by omega)
    · rw [Prog.run_pure'] at hrun
      cases hrun

theorem frontEndP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (frontEndP f a).run O = some gens) :
    gens.length ≤ Nat.factorial 24 + f.natDegree ^ 8 + f.natDegree ^ 4 + f.natDegree ^ 2 + f.natDegree := by
  unfold frontEndP at hrun
  split at hrun
  · rename_i h24
    have hl := landauLabP_len_le O f a f.natDegree.factorial hrun
    have hfac : f.natDegree.factorial ≤ Nat.factorial 24 := Nat.factorial_le h24
    omega
  · rw [Prog.run_bind] at hrun
    split at hrun
    · rw [Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      exact (giantGens_len_le _ _).trans (by omega)
    · rw [Prog.run_bind] at hrun
      cases h8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
      | some gs =>
        rw [h8, Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        exact (landauLabP_len_le O f a (f.natDegree ^ 8) h8).trans (by omega)
      | none =>
        rw [h8] at hrun
        exact (algA3_len_le O f a hrun).trans (by omega)

theorem frontEndPrimP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    ((frontEndPrimP f a).run O).length ≤
      Nat.factorial 24 + f.natDegree ^ 8 + f.natDegree ^ 4 + f.natDegree ^ 2 + f.natDegree := by
  unfold frontEndPrimP
  rw [Prog.run_bind]
  cases hr : (frontEndP f a).run O with
  | none => simp
  | some gs =>
    simp only [Prog.run_pure', Option.getD_some]
    exact frontEndP_len_le O f a hr

private lemma sd_rec_params_le' {m : ℕ} (rec : SDRecovery m) :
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
    have h2 : 2 ^ (rec.k - 1) ≤ rec.t ^ (rec.k - 1) := Nat.pow_le_pow_left (by omega) _
    omega
  exact ⟨ht_le, by omega⟩

private lemma sd_outReps_len_le' {m : ℕ} {rec : SDRecovery m} {O : GOracle} {aut : SDAutData rec.t}
    (haut : (sdAutP rec).run O = some aut) :
    aut.outReps.length ≤ rec.t * rec.t + 1 := by
  unfold sdAutP at haut
  simp only [Prog.run_bind] at haut
  cases hf : findGenPair rec.t (by have := rec.ht; omega) rec.mulT with
  | none => rw [hf] at haut; simp at haut
  | some p =>
    rw [hf] at haut
    simp only [Prog.run_pure', Option.some.injEq] at haut
    subst haut
    dsimp only
    have hfold : ∀ (l : List (Array (Fin rec.t))) (acc : List (Array (Fin rec.t))),
        (l.foldl (fun reps α =>
          if reps.any (sameOutCoset rec.t (by have := rec.ht; omega) rec.mulT rec.invT p.1 p.2 α)
          then reps else reps ++ [α]) acc).length ≤ acc.length + l.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons a l ih =>
        intro acc
        rw [List.foldl_cons]
        refine (ih _).trans ?_
        (split_ifs <;> simp); omega
    set rawAuts : List (Array (Fin rec.t)) :=
      (List.finRange rec.t).flatMap fun y₁ =>
        (List.finRange rec.t).filterMap fun y₂ =>
          extendAutMap rec.t (by have := rec.ht; omega) rec.mulT p.1 p.2 y₁ y₂
    have hraw : rawAuts.length ≤ rec.t * rec.t := by
      rw [List.length_flatMap]
      refine (List.sum_le_length_nsmul _ rec.t fun l hl => ?_).trans (by
        simp [List.length_finRange])
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
      exact (List.length_filterMap_le _ _).trans (by simp [List.length_finRange])
    have := hfold rawAuts [((List.finRange rec.t).map id).toArray]
    simp only [List.length_singleton] at this
    omega

private lemma sdQuotientReps_len_le {m : ℕ} (rec : SDRecovery m) (outReps : List (Array (Fin rec.t))) :
    (sdQuotientReps rec outReps).length = 2 * outReps.length := by
  unfold sdQuotientReps
  dsimp only
  induction outReps with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, ih]; omega

theorem phaseASDProg_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (phaseASDProg f a).run O = some gens) :
    gens.length ≤ f.natDegree ^ 4 + 2 * (f.natDegree + 1) + (f.natDegree + 1) ^ 3 +
      2 * (f.natDegree * f.natDegree + 1) := by
  unfold phaseASDProg at hrun
  dsimp only at hrun
  rw [Prog.run_bind] at hrun
  cases hlan1 : (Core.landauLabP f a (f.natDegree ^ 4)).run O with
  | some gs =>
    rw [hlan1] at hrun
    simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    exact (landauLabP_len_le O f a (f.natDegree ^ 4) hlan1).trans (by omega)
  | none =>
    rw [hlan1] at hrun
    dsimp only at hrun
    rw [Prog.run_bind, Prog.run_bind] at hrun
    cases hrec : (sdRelRecoverP f.natDegree ((symOrbitalGraphsP f a).run O)).run O with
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
        cases hwsO : (multilinearSepFamilyP f a 3 aut.outReps.length _).run O with
        | none => rw [hwsO] at hrun; simp at hrun
        | some wsO =>
          rw [hwsO] at hrun
          dsimp only at hrun
          rw [Prog.run_bind, Prog.run_bind] at hrun
          cases hwsF : (multilinearSepFamilyP f a 2 rec.k _).run O with
          | none => rw [hwsF] at hrun; simp at hrun
          | some wsF =>
            rw [hwsF] at hrun
            dsimp only at hrun
            split_ifs at hrun with hN
            swap
            · simp at hrun
            obtain ⟨ht_le, hk_le⟩ := sd_rec_params_le' rec
            have hor : aut.outReps.length ≤ f.natDegree * f.natDegree + 1 :=
              (sd_outReps_len_le' haut).trans (Nat.add_le_add_right (Nat.mul_le_mul ht_le ht_le) 1)
            set qReps := sdQuotientReps rec aut.outReps
            set N := qReps.length
            have hN_le : N ≤ 2 * (f.natDegree * f.natDegree + 1) := by
              change (sdQuotientReps rec aut.outReps).length ≤ _
              rw [sdQuotientReps_len_le]
              exact Nat.mul_le_mul_left 2 hor
            have hcore : (sdNormalCoreGens rec aut.t₁ aut.t₂).length ≤
                2 * (f.natDegree + 1) + (f.natDegree + 1) ^ 3 := by
              have h1 := sdNormalCoreGens_len_le rec aut.t₁ aut.t₂
              have h2 := Nat.pow_le_pow_left hk_le 3
              omega
            have hfold : ∀ (Efn : ℤ → Fin (sdQuotientReps rec aut.outReps).length → SLP f.natDegree)
                (l : List ℤ) (acc : Option (List (Perm (Fin f.natDegree)))),
                (∀ g, acc = some g → g.length ≤ 2 * (f.natDegree + 1) + (f.natDegree + 1) ^ 3 +
                  2 * (f.natDegree * f.natDegree + 1)) →
                ∀ g, (l.foldlM (fun acc' lam =>
                  match acc' with
                  | some _ => pure acc'
                  | none => do
                    match ← Core.labResP f a (sdQuotientReps rec aut.outReps).length (Efn lam) with
                    | none => pure none
                    | some (R, b) =>
                      match ← Core.landauLabP R b (sdQuotientReps rec aut.outReps).length with
                      | none => pure none
                      | some els =>
                        if hR : 0 < R.natDegree then
                          pure (some (sdNormalCoreGens rec aut.t₁ aut.t₂ ++
                            els.map fun (σ : Perm (Fin R.natDegree)) =>
                              (sdQuotientReps rec aut.outReps).getD (σ ⟨0, hR⟩).1 1))
                        else pure none) acc).run O = some g →
                  g.length ≤ 2 * (f.natDegree + 1) + (f.natDegree + 1) ^ 3 +
                    2 * (f.natDegree * f.natDegree + 1) := by
              intro Efn l
              induction l with
              | nil => intro acc hacc g hg; exact hacc g hg
              | cons lam l' ih =>
                intro acc hacc g hg
                rw [List.foldlM_cons, Prog.run_bind] at hg
                refine ih _ ?_ g hg
                intro g' hg'
                cases acc with
                | some a0 =>
                  simp only [Prog.run_pure'] at hg'
                  exact hacc g' hg'
                | none =>
                  dsimp only at hg'
                  rw [Prog.run_bind] at hg'
                  cases hR : (Core.labResP f a (sdQuotientReps rec aut.outReps).length (Efn lam)).run O with
                  | none => rw [hR] at hg'; simp at hg'
                  | some Rb =>
                    rw [hR] at hg'; dsimp only at hg'; rw [Prog.run_bind] at hg'
                    cases hels : (Core.landauLabP Rb.1 Rb.2 (sdQuotientReps rec aut.outReps).length).run O with
                    | none => rw [hels] at hg'; simp at hg'
                    | some els =>
                      rw [hels] at hg'; dsimp only at hg'
                      split at hg'
                      · rw [Prog.run_pure', Option.some.injEq] at hg'
                        subst hg'
                        rw [List.length_append, List.length_map]
                        have hels_len := (landauLabP_len_le O Rb.1 Rb.2 (sdQuotientReps rec aut.outReps).length hels).trans hN_le
                        omega
                      · rw [Prog.run_pure'] at hg'; cases hg'
            exact (hfold _ _ none (fun g hg => by cases hg) gens hrun).trans (by omega)

theorem buildPOutGeneralP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (K₀ : NFData)
    (p c b : ℕ) (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (PhaseC_HA.altDim p c * b))
    (φ : Fin f.natDegree → Fin (p ^ (PhaseC_HA.altDim p c * b)))
    (φ_inv : Fin (p ^ (PhaseC_HA.altDim p c * b)) → Fin f.natDegree)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (PhaseC_HA.buildPOutGeneralP f a K₀ p c b hp hc hb hn φ φ_inv).run O = some gens) :
    gens.length ≤ f.natDegree * f.natDegree := by
  unfold PhaseC_HA.buildPOutGeneralP at hrun
  dsimp only at hrun
  split at hrun
  · rw [Prog.run_pure'] at hrun; cases hrun
  · split at hrun
    · rw [Prog.run_pure'] at hrun; cases hrun
    · rw [Prog.run_bind] at hrun
      cases h0 : (PhaseC_HA.findD0P f a p c b hp φ_inv).run O with
      | none => rw [h0] at hrun; rw [Prog.run_pure'] at hrun; cases hrun
      | some d₀ =>
        rw [h0] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
        cases h1 : (PhaseC_HA.findD1P f a p c b hp φ_inv).run O with
        | none => rw [h1] at hrun; rw [Prog.run_pure'] at hrun; cases hrun
        | some d₁ =>
          rw [h1] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
          cases hlam : (PhaseC_HA.findLambdaP f a p c b hp φ_inv d₀ d₁).run O with
          | none => rw [hlam] at hrun; rw [Prog.run_pure'] at hrun; cases hrun
          | some lam =>
            rw [hlam] at hrun; dsimp only at hrun
            rw [Prog.run_bind] at hrun
            rw [Prog.run_bind] at hrun
            rw [Prog.run_bind] at hrun
            split at hrun
            · split at hrun
              · rw [Prog.run_bind] at hrun
                cases hlan : (landauLabRelP K₀ _ _ _).run O with
                | none => rw [hlan] at hrun; rw [Prog.run_pure'] at hrun; cases hrun
                | some gens_out =>
                  rw [hlan] at hrun; dsimp only at hrun
                  rw [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun
                  rw [← hrun]
                  exact (simsReduceP_spec O _).2
              · rw [Prog.run_pure'] at hrun; cases hrun
            · rw [Prog.run_pure'] at hrun; cases hrun

theorem f3AltB1P_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (PhaseC_HA.f3AltB1P frontEndP f a).run O = some gens) :
    gens.length ≤ Nat.factorial 24 + f.natDegree ^ 8 + f.natDegree ^ 4 + f.natDegree ^ 2 + f.natDegree := by
  unfold PhaseC_HA.f3AltB1P at hrun
  rw [Prog.run_bind] at hrun
  cases hfe : (frontEndP f a).run O with
  | some gs =>
    rw [hfe] at hrun
    simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    exact frontEndP_len_le O f a hfe
  | none =>
    rw [hfe] at hrun
    dsimp only at hrun
    cases hpp : PhaseC_HA.primePowerDecomp f.natDegree with
    | none => rw [hpp] at hrun; simp at hrun
    | some pa =>
      rw [hpp] at hrun
      dsimp only at hrun
      rw [Prog.run_bind, Prog.run_bind] at hrun
      obtain ⟨pr, -, hpr⟩ := firstSomeM_run_eq_some hrun
      unfold PhaseC_HA.f3AltB1ModelP at hpr
      cases hpp' : PhaseC_HA.primePowerDecomp f.natDegree with
      | none => rw [hpp'] at hpr; simp at hpr
      | some pa' =>
        rw [hpp'] at hpr
        dsimp only at hpr
        split at hpr
        · split at hpr
          · split at hpr
            · split at hpr
              · split at hpr
                · split at hpr
                  · rw [Prog.run_pure'] at hpr; cases hpr
                  · rw [Prog.run_bind] at hpr
                    cases hrec : PhaseC_HA.reconPGe5B1 pr.1 pa'.1 pr.2 _ _ _ with
                    | none => rw [hrec] at hpr; rw [Prog.run_pure'] at hpr; cases hpr
                    | some rec =>
                      rw [hrec] at hpr; dsimp only at hpr
                      split at hpr
                      · rw [Prog.run_pure'] at hpr; cases hpr
                      · rw [Prog.run_bind] at hpr
                        cases hcert : (PhaseC_HA.certAcVP _ _ _ _ _ _ _ _ _ _ _).run O with
                        | false =>
                          rw [hcert] at hpr
                          simp only [Bool.not_false, ↓reduceIte, Prog.run_pure'] at hpr
                          cases hpr
                        | true =>
                          rw [hcert] at hpr
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpr
                          exact (buildPOutGeneralP_len_le O _ _ _ _ _ _ _ _ _ _ _ _ hpr).trans (by
                            have : f.natDegree * f.natDegree = f.natDegree ^ 2 := by ring
                            omega)
                · rw [Prog.run_pure'] at hpr; cases hpr
              · rw [Prog.run_pure'] at hpr; cases hpr
            · rw [Prog.run_pure'] at hpr; cases hpr
          · rw [Prog.run_pure'] at hpr; cases hpr
        · rw [Prog.run_pure'] at hpr; cases hpr

theorem f3AltBGe2P_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (PhaseC_HA.f3AltBGe2P frontEndP f a).run O = some gens) :
    gens.length ≤ Nat.factorial 24 + f.natDegree ^ 8 + f.natDegree ^ 4 + f.natDegree ^ 2 + f.natDegree := by
  unfold PhaseC_HA.f3AltBGe2P at hrun
  rw [Prog.run_bind] at hrun
  cases hfe : (frontEndP f a).run O with
  | some gs =>
    rw [hfe] at hrun
    simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    exact frontEndP_len_le O f a hfe
  | none =>
    rw [hfe] at hrun
    dsimp only at hrun
    cases hpp : PhaseC_HA.primePowerDecomp f.natDegree with
    | none => rw [hpp] at hrun; simp at hrun
    | some pa =>
      rw [hpp] at hrun
      dsimp only at hrun
      rw [Prog.run_bind, Prog.run_bind] at hrun
      obtain ⟨pr, -, hpr⟩ := firstSomeM_run_eq_some hrun
      unfold PhaseC_HA.f3AltBGe2ModelP at hpr
      cases hpp' : PhaseC_HA.primePowerDecomp f.natDegree with
      | none => rw [hpp'] at hpr; simp at hpr
      | some pa' =>
        rw [hpp'] at hpr
        dsimp only at hpr
        by_cases hp : 2 ≤ pa'.1
        swap
        · simp only [hp, ↓reduceDIte, Prog.run_pure'] at hpr; cases hpr
        by_cases hb : 2 ≤ pr.2.2.1
        swap
        · simp only [hp, hb, ↓reduceDIte, Prog.run_pure'] at hpr; cases hpr
        by_cases hc : 10 ≤ pr.2.2.2
        swap
        · simp only [hp, hb, hc, ↓reduceDIte, Prog.run_pure'] at hpr; cases hpr
        by_cases hdim : PhaseC_HA.altDim pa'.1 pr.2.2.2 * pr.2.2.1 = pa'.2
        swap
        · simp only [hp, hb, hc, hdim, ↓reduceDIte, Prog.run_pure'] at hpr; cases hpr
        by_cases hn : f.natDegree = pa'.1 ^ pa'.2
        swap
        · simp only [hp, hb, hc, hdim, hn, ↓reduceDIte, Prog.run_pure'] at hpr; cases hpr
        by_cases hΓN : pr.1.N = pa'.1 ^ pa'.2
        swap
        · simp only [hp, hb, hc, hdim, hn, hΓN, ↓reduceDIte, Prog.run_pure'] at hpr; cases hpr
        by_cases hΓdN : pr.2.1.N = pa'.1 ^ pa'.2
        swap
        · simp only [hp, hb, hc, hdim, hn, hΓN, hΓdN, ↓reduceDIte, Prog.run_pure'] at hpr; cases hpr
        simp only [hp, hb, hc, hdim, hn, hΓN, hΓdN, ↓reduceDIte] at hpr
        split at hpr
        · rw [Prog.run_pure'] at hpr; cases hpr
        · rw [Prog.run_bind] at hpr
          cases hrec : PhaseC_HA.alignTensorModel pr.1 pr.2.1 pa'.1 pr.2.2.2 pr.2.2.1 hp hc hb (by rw [hdim]; exact hΓN) (by rw [hdim]; exact hΓdN) with
          | none => rw [hrec] at hpr; rw [Prog.run_pure'] at hpr; cases hpr
          | some rec =>
            rw [hrec] at hpr; dsimp only at hpr
            split at hpr
            · rw [Prog.run_pure'] at hpr; cases hpr
            · rw [Prog.run_bind] at hpr
              cases hcert : (PhaseC_HA.certAcVP _ _ _ _ _ _ _ _ _ _ _).run O with
              | false =>
                rw [hcert] at hpr
                simp only [Bool.not_false, ↓reduceIte, Prog.run_pure'] at hpr
                cases hpr
              | true =>
                rw [hcert] at hpr
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpr
                exact (buildPOutGeneralP_len_le O _ _ _ _ _ _ _ _ _ _ _ _ hpr).trans (by
                  have : f.natDegree * f.natDegree = f.natDegree ^ 2 := by ring
                  omega)

theorem solveViaAlpha0P_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (sGens aGens cosets : List (Perm (Fin f.natDegree))) (theta : SLP f.natDegree)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (ComplexA4Bridge.solveViaAlpha0P f a sGens aGens cosets theta).run O = some gens) :
    gens.length ≤ sGens.length + cosets.length := by
  unfold ComplexA4Bridge.solveViaAlpha0P at hrun
  split at hrun
  · rw [Prog.run_bind] at hrun
    rw [Prog.run_bind] at hrun
    rw [Prog.run_bind] at hrun
    rw [Prog.run_bind] at hrun; dsimp only at hrun
    rw [Prog.run_bind] at hrun
    split at hrun
    · rw [Prog.run_pure'] at hrun; cases hrun
    · rw [Prog.run_bind] at hrun
      rw [Prog.run_bind] at hrun
      rw [Prog.run_bind] at hrun
      cases hlan : (landauLabRelP _ _ _ cosets.length).run O with
      | none => rw [hlan] at hrun; rw [Prog.run_pure'] at hrun; cases hrun
      | some qEls =>
        rw [hlan] at hrun; dsimp only at hrun
        split at hrun
        · rw [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun
          subst hrun
          rw [List.length_append, List.length_map]
          exact Nat.add_le_add_left (landauLabRelP_len_le O _ _ _ cosets.length hlan) _
        · rw [Prog.run_pure'] at hrun; cases hrun
  · rw [Prog.run_pure'] at hrun; cases hrun

theorem famYSepP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (out3 : List (List (Finset (Fin f.natDegree))))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (ComplexA4Bridge.famYSepP f a out3).run O = some gens) :
    gens.length ≤ 2 * ((f.natDegree + 2) * f.natDegree) + 2 * (f.natDegree * f.natDegree) + f.natDegree := by
  unfold ComplexA4Bridge.famYSepP at hrun
  split_ifs at hrun with hpos <;> try (simp at hrun; done)
  have : NeZero f.natDegree := ⟨Nat.ne_of_gt hpos⟩
  dsimp only at hrun
  cases hfd : Geometry.foundT out3 (Geometry.affK out3) Geometry.dflt with
  | none =>
    have hfd' : Geometry.foundT out3 (Geometry.affK out3) Geometry.dflt = none := hfd
    rw [hfd'] at hrun; simp at hrun
  | some T₀ =>
    have hfd' : Geometry.foundT out3 (Geometry.affK out3) Geometry.dflt = some T₀ := hfd
    rw [hfd'] at hrun; dsimp only at hrun; rw [Prog.run_bind, Prog.run_bind] at hrun
    cases hcos : (ComplexA4Bridge.cosetsP f.natDegree _ _ f.natDegree).run O with
    | none => rw [hcos] at hrun; simp at hrun
    | some cosets =>
      rw [hcos] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
      cases hws : (multilinearSepFamilyP f a 4 f.natDegree _).run O with
      | none => rw [hws] at hrun; simp at hrun
      | some ws =>
        rw [hws] at hrun; dsimp only at hrun
        split_ifs at hrun <;> try simp at hrun
        have hsol := solveViaAlpha0P_len_le O f a _ _ cosets _ hrun
        have hcos_len : cosets.length ≤ f.natDegree := (ComplexA4Bridge.cosetsP_sound O hcos).1
        have hk : Geometry.affK out3 ≤ f.natDegree := by
          unfold Geometry.affK; exact (Nat.sub_le _ _).trans (nat_log_le_self _ _)
        have hs_len : ∀ {Lb : Fin f.natDegree → Fin f.natDegree → Fin f.natDegree → Bool}
            {bs : ℕ → Fin f.natDegree} {β βn : ℕ → Geometry.FeN Lb bs},
            (Geometry.gensSY Lb bs (k := Geometry.affK out3) β βn).length ≤
            2 * ((f.natDegree + 2) * f.natDegree) + 2 * (f.natDegree * f.natDegree) :=
          fun {Lb bs β βn} => by
          unfold Geometry.gensSY
          rw [List.length_append]
          exact Nat.add_le_add
            ((tlistA_len_le Lb bs).trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))))
            (sympL_len_le Lb bs β βn)
        exact (hsol.trans (Nat.add_le_add
          (hs_len.trans (Nat.add_le_add
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega)))
            le_rfl))
          hcos_len))

theorem famLSepP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (out3 : List (List (Finset (Fin f.natDegree))))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (ComplexA4Bridge.famLSepP f a out3).run O = some gens) :
    gens.length ≤ 2 * ((f.natDegree + 2) * (f.natDegree + 2) * f.natDegree) +
      2 * ((f.natDegree + 2) * f.natDegree) + f.natDegree := by
  unfold ComplexA4Bridge.famLSepP at hrun
  split_ifs at hrun with hn <;> try (simp at hrun; done)
  have : NeZero f.natDegree := ⟨hn⟩
  dsimp only at hrun
  rw [Prog.run_bind, Prog.run_bind] at hrun
  cases hcos : (ComplexA4Bridge.cosetsP f.natDegree _ _ f.natDegree).run O with
  | none => rw [hcos] at hrun; simp at hrun
  | some cosets =>
    rw [hcos] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
    cases hws : (multilinearSepFamilyP f a 4 (2 * f.natDegree) _).run O with
    | none => rw [hws] at hrun; simp at hrun
    | some ws =>
      rw [hws] at hrun; dsimp only at hrun
      split_ifs at hrun <;> try (simp at hrun; done)
      rw [Prog.run_bind] at hrun
      cases hth : (ComplexA4Bridge.famLBoxScanP f a _ cosets _ _).run O with
      | none => rw [hth] at hrun; simp at hrun
      | some theta =>
        rw [hth] at hrun; dsimp only at hrun
        have hsol := solveViaAlpha0P_len_le O f a _ _ cosets theta hrun
        have hcos_len : cosets.length ≤ f.natDegree := (ComplexA4Bridge.cosetsP_sound O hcos).1
        have hk : Geometry.affK out3 ≤ f.natDegree := by
          unfold Geometry.affK; exact (Nat.sub_le _ _).trans (nat_log_le_self _ _)
        have hs_len : ∀ {Lb : Fin f.natDegree → Fin f.natDegree → Fin f.natDegree → Bool}
            {bs : ℕ → Fin f.natDegree},
            (Geometry.gensSA Lb bs (k := Geometry.affK out3)).length ≤
            2 * ((f.natDegree + 2) * (f.natDegree + 2) * f.natDegree) +
            2 * ((f.natDegree + 2) * f.natDegree) :=
          fun {Lb bs} => by
          unfold Geometry.gensSA
          rw [List.length_append]
          exact Nat.add_le_add
            ((transA_len_le Lb bs).trans
              (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))))
            ((tlistA_len_le Lb bs).trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))))
        exact (hsol.trans (Nat.add_le_add
          (hs_len.trans (Nat.add_le_add
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))))
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega)))))
          hcos_len))

theorem complexA4BridgeAffQRHFreeP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (ComplexA4Bridge.complexA4BridgeAffQRHFreeP f a).run O = some gens) :
    gens.length ≤ Nat.factorial 3481 + f.natDegree ^ 4 +
      2 * ((f.natDegree + 2) * (f.natDegree + 2) * f.natDegree) +
      2 * ((f.natDegree + 2) * f.natDegree) + 2 * (f.natDegree * f.natDegree) + 2 * f.natDegree := by
  unfold ComplexA4Bridge.complexA4BridgeAffQRHFreeP at hrun
  split_ifs at hrun with hn h3481
  · simp at hrun
  · have hl := landauLabP_len_le O f a f.natDegree.factorial hrun
    have hfac : f.natDegree.factorial ≤ Nat.factorial 3481 := Nat.factorial_le h3481
    omega
  · have : NeZero f.natDegree := ⟨hn⟩
    rw [Prog.run_bind] at hrun
    split_ifs at hrun
    · simp at hrun
    · rw [Prog.run_bind] at hrun
      split_ifs at hrun
      · simp at hrun
      · rw [Prog.run_bind] at hrun
        cases hsm : (Core.landauLabP f a (f.natDegree ^ 4)).run O with
        | some gs =>
          rw [hsm] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun
          subst hrun
          exact (landauLabP_len_le O f a (f.natDegree ^ 4) hsm).trans (by omega)
        | none =>
          rw [hsm] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
          set rec := (ComplexA4Bridge.recogMainTripleP f a).run O
          cases hopt : rec.recOpt with
          | none => rw [hopt] at hrun; simp at hrun
          | some pr =>
            rw [hopt] at hrun; dsimp only at hrun
            have hrec_eq : rec.recOpt = Geometry.recogLocal f.natDegree rec.out3 rec.outT3 rec.outT4 := by
              dsimp only [rec, ComplexA4Bridge.recogMainTripleP]
              simp only [Prog.run_bind, Prog.run_pure']
            generalize hbr_eq : ComplexA4Bridge.dispatchBranch f.natDegree rec.out3 = br
            cases br with
            | famP => rw [hbr_eq] at hrun; rw [Prog.run_pure'] at hrun; cases hrun
            | famY =>
              rw [hbr_eq] at hrun
              exact (famYSepP_len_le O f a rec.out3 hrun).trans (by omega)
            | famL =>
              rw [hbr_eq] at hrun
              exact (famLSepP_len_le O f a rec.out3 hrun).trans (by omega)
            | famQ =>
              rw [hbr_eq] at hrun
              simp only [Prog.run_pure', Option.some.injEq] at hrun
              subst hrun
              cases hc : Geometry.cstarNEB rec.out3
              · cases hp : Geometry.isPow2 f.natDegree
                · simp only [Geometry.recogLocal, hn, ↓reduceDIte, hc, Bool.false_eq_true, ↓reduceIte, hp] at hrec_eq
                  rw [hopt, Option.some.injEq] at hrec_eq
                  have hpr : pr.1 = Geometry.qGens rec.outT3 rec.outT4 := by
                    have := congrArg Prod.fst hrec_eq; exact this
                  rw [hpr]
                  exact (qGens_len_le rec.outT3 rec.outT4).trans (by omega)
                · simp [ComplexA4Bridge.dispatchBranch, hn, hc, hp] at hbr_eq
              · cases hv : Geometry.vyB (Geometry.lineB rec.out3)
                · simp only [ComplexA4Bridge.dispatchBranch, hn, hc, hv, ↓reduceIte] at hbr_eq
                  cases h0 : (Geometry.foundT rec.out3 (Geometry.affK rec.out3) Geometry.dflt).isSome <;>
                    simp [h0] at hbr_eq
                · simp [ComplexA4Bridge.dispatchBranch, hn, hc, hv] at hbr_eq
            | famY2 =>
              rw [hbr_eq] at hrun
              simp only [Prog.run_pure', Option.some.injEq] at hrun
              subst hrun
              cases hc : Geometry.cstarNEB rec.out3
              · cases hp : Geometry.isPow2 f.natDegree
                · simp [ComplexA4Bridge.dispatchBranch, hn, hc, hp] at hbr_eq
                · simp only [Geometry.recogLocal, hn, ↓reduceDIte, hc, Bool.false_eq_true, ↓reduceIte, hp] at hrec_eq
                  rw [hopt] at hrec_eq
                  unfold Geometry.y2Gens at hrec_eq
                  cases hfd : Geometry.y2Found rec.out3 rec.outT3 rec.outT4 (Nat.log 2 f.natDegree) Geometry.dflt with
                  | none => rw [hfd] at hrec_eq; cases hrec_eq
                  | some T₀ =>
                    rw [hfd] at hrec_eq
                    simp only [Option.some.injEq] at hrec_eq
                    have hpr : pr.1 = Geometry.gens2 (Geometry.complB rec.outT3 rec.outT4) Geometry.dflt
                        (Nat.log 2 f.natDegree) rec.out3 T₀ := by
                      have := congrArg Prod.fst hrec_eq; exact this
                    rw [hpr, gens2_len_le]
                    have hlog := nat_log_le_self 2 f.natDegree
                    omega
              · cases hv : Geometry.vyB (Geometry.lineB rec.out3)
                · simp only [ComplexA4Bridge.dispatchBranch, hn, hc, hv, ↓reduceIte] at hbr_eq
                  cases h0 : (Geometry.foundT rec.out3 (Geometry.affK rec.out3) Geometry.dflt).isSome <;>
                    simp [h0] at hbr_eq
                · simp [ComplexA4Bridge.dispatchBranch, hn, hc, hv] at hbr_eq

theorem f1BranchP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f1BranchP f a).run O = some gens) :
    gens.length ≤ f.natDegree ^ 8 + f.natDegree ^ 4 := by
  unfold f1BranchP at hrun
  rw [Prog.run_bind] at hrun
  cases ho8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
  | some gs =>
    rw [ho8] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    exact (landauLabP_len_le O f a (f.natDegree ^ 8) ho8).trans (Nat.le_add_right _ _)
  | none =>
    rw [ho8] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
    obtain ⟨O_orb, -, hO_orb⟩ := firstSomeM_run_eq_some hrun
    unfold tryF1OrbitP at hO_orb
    rw [Prog.run_bind] at hO_orb
    obtain ⟨Γ, -, hΓ⟩ := firstSomeM_run_eq_some hO_orb
    unfold tryF1GraphP at hΓ
    rw [Prog.run_bind] at hΓ
    dsimp only at hΓ
    split_ifs at hΓ <;> try (simp at hΓ; done)
    rw [Prog.run_bind] at hΓ
    cases hresB : (lemmaBResolventsP f a 3 O_orb _).run O with
    | none => rw [hresB] at hΓ; simp at hΓ
    | some rb =>
      rw [hresB] at hΓ; dsimp only at hΓ; rw [Prog.run_bind] at hΓ
      split_ifs at hΓ <;> try (simp at hΓ; done)
      rw [Prog.run_bind] at hΓ
      split_ifs at hΓ <;> try (simp at hΓ; done)
      rw [Prog.run_bind] at hΓ
      cases hres3 : (tripleLoopP f a _ _ _ _).run O with
      | none => rw [hres3] at hΓ; simp at hΓ
      | some hb3 =>
        rw [hres3] at hΓ; dsimp only at hΓ; rw [Prog.run_bind, Prog.run_bind, Prog.run_pure'] at hΓ
        obtain ⟨O₁, -, hv⟩ := findSome?_eq_some_mem hΓ
        rw [verifyF1Orbit] at hv
        split at hv
        · rename_i hm
          have h_ite3 : ∀ {c₁ c₂ c₃ : Bool} {l r : List (Perm (Fin f.natDegree))},
              (if c₁ = true then none else if c₂ = true then none else if c₃ = true then none else some l) = some r →
              r = l := by
            intro c₁ c₂ c₃ l r h
            (split_ifs at h <;> try cases h)
            exact rfl
          rw [h_ite3 hv]
          refine (List.length_filterMap_le _ _).trans ?_
          rw [List.length_map]
          exact (giantGens_len_le _ _).trans ((Nat.pow_le_pow_left hm.2 4).trans (Nat.le_add_left _ _))
        · cases hv

private lemma tryG5SpaceP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (M : ℕ) (B_dom : Fin M → List (Fin f.natDegree)) (S : SympSpaceData M)
    (hMn : M ≤ f.natDegree) (hqM : S.q ≤ M)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (tryG5SpaceP f a M B_dom S).run O = some gens) :
    gens.length ≤ f.natDegree * f.natDegree + f.natDegree := by
  unfold tryG5SpaceP at hrun
  dsimp only at hrun
  split at hrun
  · rw [Prog.run_pure'] at hrun; cases hrun
  · rw [Prog.run_bind] at hrun
    cases hres : (subsetFamilyResolventP f a M B_dom).run O with
    | none => rw [hres] at hrun; rw [Prog.run_pure'] at hrun; cases hrun
    | some hb =>
      rw [hres] at hrun; rw [Prog.run_bind] at hrun
      split at hrun
      · rw [Prog.run_pure'] at hrun; cases hrun
      · split at hrun
        · rw [Prog.run_bind] at hrun
          split at hrun
          · rw [Prog.run_pure'] at hrun; cases hrun
          · rw [Prog.run_bind] at hrun
            split at hrun
            · rw [Prog.run_pure'] at hrun; cases hrun
            · rw [Prog.run_bind] at hrun
              split at hrun
              · rw [Prog.run_pure'] at hrun; cases hrun
              · rw [Prog.run_bind] at hrun
                split at hrun
                · rw [Prog.run_pure'] at hrun; cases hrun
                · rw [Prog.run_pure', Option.some.injEq] at hrun
                  rw [← hrun]
                  refine (List.length_filterMap_le _ _).trans ?_
                  rw [List.length_map, List.length_append]
                  have htr : ((List.finRange M).flatMap fun y =>
                      ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c =>
                        sympTransvOnM S y c).length ≤ f.natDegree * f.natDegree := by
                    rw [List.length_flatMap]
                    refine (List.sum_le_length_nsmul _ f.natDegree fun l hl => ?_).trans (by
                      simp only [List.length_map, List.length_finRange, smul_eq_mul]
                      exact Nat.mul_le_mul_right _ hMn)
                    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
                    rw [List.length_map]
                    exact (List.length_filter_le _ _).trans (by
                      simp only [List.length_finRange]; omega)
                  refine Nat.add_le_add htr ?_
                  rw [List.length_map]
                  refine (List.length_filter_le _ _).trans ?_
                  unfold findFieldAuts
                  exact (List.length_filterMap_le _ _).trans (by
                    simp only [List.length_finRange]; omega)
        · rw [Prog.run_pure'] at hrun; cases hrun

theorem f2Q_G5BranchP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f2Q_G5BranchP f a).run O = some gens) :
    gens.length ≤ f.natDegree ^ 8 + f.natDegree * f.natDegree + f.natDegree := by
  unfold f2Q_G5BranchP at hrun
  rw [Prog.run_bind] at hrun
  cases ho8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
  | some gs =>
    rw [ho8] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    exact (landauLabP_len_le O f a (f.natDegree ^ 8) ho8).trans (by omega)
  | none =>
    rw [ho8] at hrun; dsimp only at hrun; rw [Prog.run_bind, Prog.run_bind] at hrun
    obtain ⟨p, -, hp⟩ := firstSomeM_run_eq_some hrun
    unfold tryG5PairP at hp
    dsimp only at hp
    split at hp
    · rw [Prog.run_pure'] at hp; cases hp
    · rw [Prog.run_bind] at hp
      split at hp
      · rw [Prog.run_pure'] at hp; cases hp
      · rename_i M B_dom rep hdom
        split at hp
        · rw [Prog.run_pure'] at hp; cases hp
        · rename_i hM_ok
          rw [Prog.run_bind] at hp
          split at hp
          · rw [Prog.run_pure'] at hp; cases hp
          · rename_i S hS
            split at hp
            · rw [Prog.run_pure'] at hp; cases hp
            · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at hM_ok
              have hqM := buildSympSpaceData?_q_le hS
              exact (tryG5SpaceP_len_le O f a M B_dom S hM_ok.2 hqM hp).trans (by omega)

theorem f2LBranchQRHFreeP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f2LBranchQRHFreeP f a).run O = some gens) :
    gens.length ≤ Nat.factorial 24 + f.natDegree ^ 8 + f.natDegree ^ 4 +
      2 * (f.natDegree * f.natDegree) + f.natDegree := by
  unfold f2LBranchQRHFreeP at hrun
  rw [Prog.run_bind] at hrun
  cases hfe : (frontEndP f a).run O with
  | some gs =>
    rw [hfe] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    have h1 : f.natDegree ^ 2 = f.natDegree * f.natDegree := by ring
    exact (frontEndP_len_le O f a hfe).trans (by omega)
  | none =>
    rw [hfe] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
    obtain ⟨Γ, -, hΓ⟩ := firstSomeM_run_eq_some hrun
    rw [Prog.run_bind] at hΓ
    cases hg : (tryF2LGraphP f a Γ).run O with
    | none => rw [hg] at hΓ; simp at hΓ
    | some mdl =>
      rw [hg] at hΓ; dsimp only at hΓ
      unfold f2LOuterQRHFreeP at hΓ
      split_ifs at hΓ <;> try (simp at hΓ; done)
      rw [Prog.run_bind] at hΓ
      cases hpts : (f2LOuterPtsP mdl.h_pts mdl.b_pts _ _ _ f.natDegree).run O with
      | none => rw [hpts] at hΓ; simp at hΓ
      | some gensM' =>
        rw [hpts] at hΓ; dsimp only at hΓ; rw [Prog.run_bind] at hΓ
        split_ifs at hΓ <;> try (simp at hΓ; done)
        rw [Prog.run_pure', Option.some.injEq] at hΓ
        rw [← hΓ]
        refine (List.length_filterMap_le _ _).trans ?_
        rw [List.length_map]
        unfold f2LOuterPtsP at hpts
        dsimp only at hpts
        split_ifs at hpts with hguard
        · rw [Prog.run_bind] at hpts
          cases hcos : (ComplexA4Bridge.cosetsP _ _ _ _).run O with
          | none => rw [hcos] at hpts; simp at hpts
          | some cosets =>
            rw [hcos] at hpts; dsimp only at hpts; rw [Prog.run_bind] at hpts
            cases hJ : (buildFrobSepP _ _ _ _ _).run O with
            | none => rw [hJ] at hpts; simp at hpts
            | some J_frob =>
              rw [hJ] at hpts; dsimp only at hpts; rw [Prog.run_bind] at hpts
              cases hQ : (buildDivSepsP _ _ _ _ _ _).run O with
              | none => rw [hQ] at hpts; simp at hpts
              | some Q_list =>
                rw [hQ] at hpts; dsimp only at hpts; rw [Prog.run_bind] at hpts
                cases hth : (ComplexA4Bridge.p1VandermondeSepP _ _ _ cosets _).run O with
                | none => rw [hth] at hpts; simp at hpts
                | some theta =>
                  rw [hth] at hpts; dsimp only at hpts
                  split_ifs at hpts <;> try (simp at hpts; done)
                  rw [Prog.run_bind] at hpts
                  cases hp1 : (ComplexA4Bridge.p1OuterP _ _ _ cosets theta).run O with
                  | none => rw [hp1] at hpts; simp at hpts
                  | some gensM =>
                    rw [hp1] at hpts; dsimp only at hpts
                    split_ifs at hpts with hlenM
                    · rw [Prog.run_pure', Option.some.injEq] at hpts
                      subst hpts
                      have hcast : ∀ {a b : ℕ} (he : a = b) (l : List (Perm (Fin a))),
                          (he ▸ l : List (Perm (Fin b))).length = l.length := by
                        rintro a _ rfl l; rfl
                      rw [hcast]
                      have hhn : mdl.h_pts.natDegree ≤ f.natDegree := hguard.2.2.2.2.2.1
                      have hlen_mul : 2 * mdl.h_pts.natDegree * mdl.h_pts.natDegree ≤
                          2 * (f.natDegree * f.natDegree) := by
                        rw [mul_assoc]
                        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hhn hhn)
                      exact (hlenM.trans hlen_mul).trans (by omega)
                    · rw [Prog.run_pure'] at hpts; cases hpts
        · simp at hpts

private lemma g3Cosets_len_le {n : ℕ} (m : G3Model n) :
    (g3Cosets m).length ≤ 2 * Nat.gcd (m.kd + 3) (m.q - 1) * m.e := by
  unfold g3Cosets
  dsimp only
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (m.e * 2) fun l hl => ?_).trans (by
    simp only [List.length_map, List.length_finRange, smul_eq_mul]
    ring_nf; exact le_rfl)
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ 2 fun l' hl' => ?_).trans (by
    simp only [List.length_map, List.length_finRange, smul_eq_mul]; ring_nf; exact le_rfl)
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl'
  simp

private lemma p1OuterP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (sGens cosets : List (Perm (Fin f.natDegree))) (theta : SLP f.natDegree)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (ComplexA4Bridge.p1OuterP f a sGens cosets theta).run O = some gens) :
    gens.length ≤ sGens.length + cosets.length := by
  unfold ComplexA4Bridge.p1OuterP at hrun
  split_ifs at hrun with hpos <;> try (simp at hrun; done)
  rw [Prog.run_bind] at hrun; dsimp only at hrun
  cases hres : (Core.labResP f a cosets.length _).run O with
  | none => rw [hres] at hrun; simp at hrun
  | some Rb =>
    rw [hres] at hrun; dsimp only at hrun
    split_ifs at hrun with hdeg <;> try (simp at hrun; done)
    rw [Prog.run_bind] at hrun
    cases hlan : (Core.landauLabP Rb.1 Rb.2 cosets.length).run O with
    | none => rw [hlan] at hrun; simp at hrun
    | some qEls =>
      rw [hlan] at hrun; dsimp only at hrun
      rw [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      rw [List.length_append, List.length_map]
      exact Nat.add_le_add_left (landauLabP_len_le O Rb.1 Rb.2 cosets.length hlan) _

theorem g3BranchQRHFreeP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (g3BranchQRHFreeP f a).run O = some gens) :
    gens.length ≤ Nat.factorial 24 + f.natDegree ^ 8 + f.natDegree ^ 4 +
      f.natDegree ^ 3 + f.natDegree ^ 2 + 5 * f.natDegree := by
  unfold g3BranchQRHFreeP at hrun
  rw [Prog.run_bind] at hrun
  cases hfe : (frontEndP f a).run O with
  | some gs =>
    rw [hfe] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    exact (frontEndP_len_le O f a hfe).trans (by omega)
  | none =>
    rw [hfe] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
    have hloop : ∀ (gs : List GraphData) {r : List (Perm (Fin f.natDegree))},
        (g3BranchQRHFreeLoopP f a gs).run O = some r →
        r.length ≤ f.natDegree ^ 3 + 4 * f.natDegree := by
      intro gs
      induction gs with
      | nil => intro r hr; simp [g3BranchQRHFreeLoopP] at hr
      | cons Γ rest ih =>
        intro r hr
        unfold g3BranchQRHFreeLoopP at hr
        rw [Prog.run_bind] at hr
        cases hg : (tryG3GraphP f a Γ).run O with
        | none => rw [hg] at hr; exact ih hr
        | some m =>
          rw [hg] at hr; dsimp only at hr; rw [Prog.run_bind] at hr
          cases hout : (g3OuterQRHFreeP f a m).run O with
          | none => rw [hout] at hr; exact ih hr
          | some res =>
            rw [hout] at hr; simp only [Prog.run_pure', Option.some.injEq] at hr
            subst hr
            unfold g3OuterQRHFreeP at hout
            dsimp only at hout
            split at hout
            · rename_i hguard
              rw [Prog.run_bind] at hout
              cases hc0 : (findSubsetC0P f a _ _).run O with
              | none => rw [hc0] at hout; rw [Prog.run_pure'] at hout; cases hout
              | some c₀ =>
                rw [hc0] at hout; dsimp only at hout; rw [Prog.run_bind] at hout
                cases hsep : (ComplexA4Bridge.p1VandermondeSepP f a _ _ _).run O with
                | none => rw [hsep] at hout; rw [Prog.run_pure'] at hout; cases hout
                | some theta =>
                  rw [hsep] at hout; dsimp only at hout
                  split at hout
                  · have hp1 := p1OuterP_len_le O f a m.tGens (g3Cosets m) theta hout
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
                    have htlen : m.tGens.length ≤ f.natDegree ^ 3 := hguard.2
                    have hg2 : Nat.gcd (m.kd + 3) (m.q - 1) ≤ 2 := hguard.1.1.1.1.1
                    have hen : m.e ≤ f.natDegree := hguard.1.1.2
                    have hcos := (g3Cosets_len_le m).trans
                      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hg2) hen)
                    omega
                  · rw [Prog.run_pure'] at hout; cases hout
            · rw [Prog.run_pure'] at hout; cases hout
    exact (hloop _ hrun).trans (by omega)

theorem paPSLPSUBoundedProg_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (PhaseB_PA_Classical.paPSLPSUBoundedProg f a).run O = some gens) :
    gens.length ≤ f.natDegree ^ 10 :=
  landauLabP_len_le O f a (f.natDegree ^ 10) hrun

theorem paAffineHAProg_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (PhaseB_PA_Classical.paAffineHAProg f a).run O = some gens) :
    gens.length ≤ Nat.factorial 3481 + f.natDegree ^ 9 + f.natDegree ^ 4 +
      2 * ((f.natDegree + 2) * (f.natDegree + 2) * f.natDegree) +
      2 * ((f.natDegree + 2) * f.natDegree) + 2 * (f.natDegree * f.natDegree) + 2 * f.natDegree := by
  unfold PhaseB_PA_Classical.paAffineHAProg at hrun
  split_ifs at hrun
  · rw [Prog.run_pure'] at hrun; cases hrun
  · rw [Prog.run_bind] at hrun
    cases h9 : (Core.landauLabP f a (f.natDegree ^ 9)).run O with
    | some gs =>
      rw [h9] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      exact (landauLabP_len_le O f a (f.natDegree ^ 9) h9).trans (by omega)
    | none =>
      rw [h9] at hrun
      exact (complexA4BridgeAffQRHFreeP_len_le O f a hrun).trans (by omega)

/-! ### 4. Assembled `primitiveQRHFreeProg` generator-length bound -/

/-- Explicit degree-dependent uniform upper bound across every branch of `qrhFreeEntries`. -/
def qrhFreeLenBound (n : ℕ) : ℕ :=
  Nat.factorial 3481 + n ^ 10 + n ^ 9 + n ^ 8 + n ^ 4 +
    2 * ((n + 2) * (n + 2) * n) + 2 * ((n + 2) * n) + (n + 1) ^ 3 +
    3 * (n * n) + 9 * n + 4

lemma qrhFreeLenBound_polyB : PolyB qrhFreeLenBound := by
  unfold qrhFreeLenBound
  refine polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_const _)
      (polyB_pow polyB_id 10))
      (polyB_pow polyB_id 9))
      (polyB_pow polyB_id 8))
      (polyB_pow polyB_id 4))
      (polyB_mul (polyB_const 2) (polyB_mul (polyB_mul (polyB_add polyB_id (polyB_const 2)) (polyB_add polyB_id (polyB_const 2))) polyB_id)))
      (polyB_mul (polyB_const 2) (polyB_mul (polyB_add polyB_id (polyB_const 2)) polyB_id)))
      (polyB_pow (polyB_add polyB_id (polyB_const 1)) 3))
      (polyB_mul (polyB_const 3) (polyB_mul polyB_id polyB_id)))
      (polyB_mul (polyB_const 9) polyB_id))
      (polyB_const 4)

lemma qrhFreeEntries_len_le (O : GOracle) :
    ∀ e ∈ qrhFreeEntries, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {gens : List (Perm (Fin f.natDegree))},
      (e.2 f a).run O = some gens → gens.length ≤ qrhFreeLenBound f.natDegree := by
  intro e he f a gens hrun
  have hfac24 : Nat.factorial 24 ≤ Nat.factorial 3481 := Nat.factorial_le (by decide)
  have hsq : f.natDegree ^ 2 = f.natDegree * f.natDegree := by ring
  have hcube : f.natDegree ^ 3 ≤ (f.natDegree + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  simp only [qrhFreeEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (frontEndP_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)
  · exact (phaseASDProg_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)
  · exact (f3AltB1P_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)
  · exact (f3AltBGe2P_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)
  · exact (complexA4BridgeAffQRHFreeP_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)
  · exact (f1BranchP_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)
  · exact (f2Q_G5BranchP_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)
  · exact (f2LBranchQRHFreeP_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)
  · exact (g3BranchQRHFreeP_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)
  · exact (paPSLPSUBoundedProg_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)
  · exact (paAffineHAProg_len_le O f a hrun).trans (by dsimp only [qrhFreeLenBound]; omega)

theorem primitiveQRHFreeBranchP_len_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (primitiveQRHFreeBranchP f a).run O = some gens) :
    gens.length ≤ qrhFreeLenBound f.natDegree :=
  firstBranchP_len_le qrhFreeEntries (fun g => qrhFreeLenBound g.natDegree)
    (qrhFreeEntries_len_le O) hrun

theorem primitiveQRHFreeProg_len_le :
    ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ Kl : ℕ, ∀ g a,
        ((primitiveQRHFreeProg g a).run O).length ≤ Kl * (inSize g a + 2) ^ Kl := by
  intro O _ _
  have hpoly : PolyB (fun X => qrhFreeLenBound X + qrhFreeLenBound X) :=
    polyB_add qrhFreeLenBound_polyB qrhFreeLenBound_polyB
  obtain ⟨K, hK⟩ := hpoly
  refine ⟨K, fun g a => ?_⟩
  have hfac24 : Nat.factorial 24 ≤ Nat.factorial 3481 := Nat.factorial_le (by decide)
  have hprog : ((primitiveQRHFreeProg g a).run O).length ≤
      qrhFreeLenBound g.natDegree + qrhFreeLenBound g.natDegree := by
    unfold primitiveQRHFreeProg
    exact branchWithFallbackP_len_le (B₁ := fun f => qrhFreeLenBound f.natDegree)
      (B₂ := fun f => qrhFreeLenBound f.natDegree)
      (fun f a' gs hg => primitiveQRHFreeBranchP_len_le O f a' hg)
      (fun f a' => by
        have hsq : f.natDegree ^ 2 = f.natDegree * f.natDegree := by ring
        exact (frontEndPrimP_len_le O f a').trans (by dsimp only [qrhFreeLenBound]; omega))
      g a
  have hdeg : g.natDegree ≤ inSize g a := (natDegree_le_polySize g).trans (Nat.le_add_right _ _)
  have hmono : qrhFreeLenBound g.natDegree + qrhFreeLenBound g.natDegree ≤
      qrhFreeLenBound (inSize g a) + qrhFreeLenBound (inSize g a) := by
    dsimp only [qrhFreeLenBound]
    have hp10 := Nat.pow_le_pow_left hdeg 10
    have hp9 := Nat.pow_le_pow_left hdeg 9
    have hp8 := Nat.pow_le_pow_left hdeg 8
    have hp4 := Nat.pow_le_pow_left hdeg 4
    have hp3 := Nat.pow_le_pow_left (Nat.add_le_add_right hdeg 1) 3
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hdeg 2) (Nat.add_le_add_right hdeg 2)) hdeg
    have hm2 := Nat.mul_le_mul (Nat.add_le_add_right hdeg 2) hdeg
    have hm3 := Nat.mul_le_mul hdeg hdeg
    omega
  exact hprog.trans (hmono.trans (hK (inSize g a)))

end GaloisGroups.E2E.Primitive.Main
