import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Outer.Cocycle

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP

open scoped Pointwise commutatorElement

noncomputable section

section OuterHelpers

lemma list_foldl_len_le {α β : Type*} (l : List α) (f : β → α → β)
    (m : β → ℕ) (hstep : ∀ acc x, m (f acc x) ≤ m acc + 1) (init : β) :
    m (l.foldl f init) ≤ m init + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons a r ih =>
    simp only [List.foldl_cons, List.length_cons]
    exact (ih (f init a)).trans (by have := hstep init a; omega)

lemma ffFpBasis_length_le {q p : ℕ} (ops : FFOps q) (elems : List (Fin q)) :
    (ffFpBasis p ops elems).length ≤ elems.length := by
  unfold ffFpBasis
  have h := list_foldl_len_le elems (fun acc x => if x ∈ acc.2 then acc else
    (acc.1 ++ [x], (acc.2.flatMap fun y => (List.range p).map fun c =>
      ops.add y (ops.mul ((List.range c).foldl (fun z _ => ops.add z ops.one) ops.zero) x)).dedup))
    (fun acc => acc.1.length) (fun acc x => by split_ifs <;> simp) ([], [ops.zero])
  simpa using h

lemma perpFqBasis_length_le {n : ℕ} (M : F3ClB1Model n) (u : Fin M.a0 → Fin M.q) :
    (perpFqBasis M u).length ≤ n := by
  unfold perpFqBasis
  have h := list_foldl_len_le (List.finRange n)
    (fun (st : List (Fin M.a0 × Array (Fin M.q)) × List (Fin M.a0 → Fin M.q)) x =>
      let w := M.coord x
      if ffPolarBilin M.ops M.qMat u w == M.ops.zero then
        let pivs' := insertRREF (safeOps M.ops) M.a0 st.1 (Array.ofFn w)
        if pivs'.length != st.1.length then (pivs', st.2 ++ [w]) else st
      else st)
    (fun st => st.2.length) (fun st x => by dsimp only; split_ifs <;> simp) ([], [])
  simpa using h

lemma list_mapM_length_le {α β : Type*} (l : List α) (f : α → Option β) (r : List β)
    (h : l.mapM f = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => simp at h; subst h; rfl
  | cons a t ih =>
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      simp only [hfa, Option.bind_some] at h
      cases hft : t.mapM f with
      | none => simp [hft] at h
      | some bs => simp [hft] at h; subst h; simp [ih bs hft]

lemma list_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := hB a List.mem_cons_self
    have ht := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    omega

lemma projLineReps_length_le {n : ℕ} (M : F3ClB1Model n) (ζ : Fin M.q) :
    (projLineReps M ζ).length ≤ n ∧ ∀ P ∈ (projLineReps M ζ).map Prod.snd, P.length = M.q - 1 := by
  refine ⟨(List.length_filterMap_le _ _).trans (by simp), fun P hP => ?_⟩
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.1 hP
  obtain ⟨x, _, hx⟩ := List.mem_filterMap.1 hsp
  dsimp only at hx; split_ifs at hx
  cases hx; simp

lemma singLineReps_length_le {n : ℕ} (M : F3ClB1Model n) (ζ : Fin M.q) :
    (singLineReps M ζ).length ≤ n ∧ ∀ P ∈ (singLineReps M ζ).map Prod.snd, P.length ≤ M.q := by
  refine ⟨(List.length_filter_le _ _).trans (projLineReps_length_le M ζ).1, fun P hP => ?_⟩
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.1 hP
  exact ((projLineReps_length_le M ζ).2 sp.2 (List.mem_map.2 ⟨sp, (List.mem_filter.1 hsp).1, rfl⟩)).le.trans (Nat.sub_le _ _)

lemma recog_model_bounds (O : GOracle) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {M : F3ClB1Model f.natDegree} (hrun : (f3ClB1RecogP f a).run O = some M) :
    2 ≤ f.natDegree ∧ M.p.Prime ∧ 1 ≤ M.fDeg ∧ 1 ≤ M.a0 ∧ M.q = M.p ^ M.fDeg ∧
    f.natDegree = M.q ^ M.a0 ∧ M.q0 ≤ M.q ∧ M.q ≤ f.natDegree ∧ M.a0 ≤ f.natDegree ∧
    M.fDeg ≤ f.natDegree ∧ M.gensV.length ≤ f.natDegree * f.natDegree := by
  obtain ⟨hn2, p, d, hfac, hd14, _, htry⟩ := f3ClB1RecogP_run_some_elim O f a hrun
  obtain ⟨hp, hd1, hpd⟩ := factorPrimePow?_sound hfac
  unfold tryAllCands? at htry
  obtain ⟨fDeg, hfDeg_mem, hbody⟩ := (findSome?_spec _ _).2 _ htry
  have hfDeg_pos : 1 ≤ fDeg := by
    simp only [divisorsOf, List.mem_filter, List.mem_map, List.mem_range] at hfDeg_mem
    obtain ⟨⟨k, _, rfl⟩, _⟩ := hfDeg_mem; omega
  have hfDeg_dvd : fDeg ∣ d := (divisorsOf_mem hfDeg_pos hd1).1 hfDeg_mem
  have hmul_d : fDeg * (d / fDeg) = d := Nat.mul_div_cancel' hfDeg_dvd
  have hlen_mkGensV : ∀ {q0' a0' : ℕ} (ops : FFOps q0') (co : Fin f.natDegree → Fin a0' → Fin q0')
      (uc : (Fin a0' → Fin q0') → Fin f.natDegree), (mkGensV ops co uc).length = a0' * q0' := by
    intro q0' a0' ops co uc
    unfold mkGensV
    have h1 : (List.finRange a0').map (fun i => ((List.finRange q0').map fun _ => (1 : Perm (Fin f.natDegree))).length) =
        List.replicate a0' q0' := List.ext_getElem (by simp) fun _ _ _ => by simp
    calc ((List.finRange a0').flatMap _).length
        = ((List.finRange a0').map (fun i => ((List.finRange q0').map fun c =>
            Geometry.permOfFun (fun x => uc (fun j => if j == i then ops.add (co x j) c else co x j))).length)).sum :=
          List.length_flatMap
      _ = (List.replicate a0' q0').sum := by
          congr 1; exact List.ext_getElem (by simp) fun _ _ _ => by simp
      _ = a0' * q0' := by simp
  dsimp only at hbody
  split at hbody
  · obtain ⟨rfl⟩ := Option.some.inj hbody
    rename_i m horth
    by_cases ha15 : 15 ≤ d / fDeg
    · rw [if_pos ha15] at horth
      split at horth
      · cases horth
      obtain ⟨Z, _, hZbody⟩ := (findSome?_spec _ _).2 _ horth
      cases hQ : solveOrthForm? _ (d / fDeg) _ Z with
      | none => rw [hQ] at hZbody; cases hZbody
      | some qMat =>
        rw [hQ] at hZbody; obtain ⟨rfl⟩ := Option.some.inj hZbody
        have hd_pos : 0 < d / fDeg := Nat.lt_of_lt_of_le (by decide : 0 < 15) ha15
        have hq_le : p ^ fDeg ≤ f.natDegree := by
          rw [← hpd, ← hmul_d, pow_mul]; exact Nat.le_self_pow hd_pos.ne' _
        have ha_le : d / fDeg ≤ f.natDegree := by
          have h1 : d / fDeg ≤ 2 ^ (d / fDeg) := Nat.lt_two_pow_self.le
          have h2 : 2 ^ (d / fDeg) ≤ (p ^ fDeg) ^ (d / fDeg) := Nat.pow_le_pow_left
            (Nat.succ_le_of_lt (one_lt_pow₀ hp.one_lt (by omega : fDeg ≠ 0))) _
          rw [← pow_mul, hmul_d, hpd] at h2; exact h1.trans h2
        have hf_le : fDeg ≤ f.natDegree :=
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le fDeg)).trans hq_le
        refine ⟨hn2, hp, hfDeg_pos, hd_pos, rfl, by rw [← pow_mul, hmul_d, hpd], le_rfl, hq_le, ha_le, hf_le, ?_⟩
        dsimp only; rw [hlen_mkGensV]; exact Nat.mul_le_mul ha_le hq_le
    · rw [if_neg ha15] at horth; cases horth
  · by_cases huc : 14 ≤ d / fDeg ∧ (fDeg % 2 == 0) = true
    · rw [if_pos huc] at hbody
      cases hAc : extractAffGeom3? (by omega : 0 < f.natDegree) (p ^ fDeg) (d / fDeg) (Prog.run O (setOrbP f a 3)) with
      | none => rw [hAc] at hbody; cases hbody
      | some ac =>
        rw [hAc] at hbody; dsimp only at hbody
        by_cases hck : (!checkFrobAut (p ^ fDeg) ac.ops fun x => ac.ops.pow x (p ^ (fDeg / 2))) = true
        · rw [if_pos hck] at hbody; cases hbody
        · rw [if_neg hck] at hbody
          obtain ⟨Z, _, hZbody⟩ := (findSome?_spec _ _).2 _ hbody
          cases hH : solveUnitaryForm? _ _ (d / fDeg) _ Z with
          | none => rw [hH] at hZbody; cases hZbody
          | some hMat =>
            rw [hH] at hZbody; obtain ⟨rfl⟩ := Option.some.inj hZbody
            have hd_pos : 0 < d / fDeg := Nat.lt_of_lt_of_le (by decide : 0 < 14) huc.1
            have hq_le : p ^ fDeg ≤ f.natDegree := by
              rw [← hpd, ← hmul_d, pow_mul]; exact Nat.le_self_pow hd_pos.ne' _
            have ha_le : d / fDeg ≤ f.natDegree := by
              have h1 : d / fDeg ≤ 2 ^ (d / fDeg) := Nat.lt_two_pow_self.le
              have h2 : 2 ^ (d / fDeg) ≤ (p ^ fDeg) ^ (d / fDeg) := Nat.pow_le_pow_left
                (Nat.succ_le_of_lt (one_lt_pow₀ hp.one_lt (by omega : fDeg ≠ 0))) _
              rw [← pow_mul, hmul_d, hpd] at h2; exact h1.trans h2
            have hf_le : fDeg ≤ f.natDegree :=
              (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le fDeg)).trans hq_le
            have hq0_le : p ^ (fDeg / 2) ≤ p ^ fDeg := Nat.pow_le_pow_right hp.pos (Nat.div_le_self fDeg 2)
            refine ⟨hn2, hp, hfDeg_pos, hd_pos, rfl, by rw [← pow_mul, hmul_d, hpd], hq0_le, hq_le, ha_le, hf_le, ?_⟩
            dsimp only; rw [hlen_mkGensV]; exact Nat.mul_le_mul ha_le hq_le
    · rw [if_neg huc] at hbody; cases hbody

lemma unitaryS0Gens?_length_le {n : ℕ} {M : F3ClB1Model n} {ζ : Fin M.q}
    {s0Gens : List (Perm (Fin n))} (hs : unitaryS0Gens? M ζ = some s0Gens) :
    s0Gens.length ≤ n * M.q := by
  unfold unitaryS0Gens? at hs
  cases hc : (List.finRange M.q).find? fun c => c != M.ops.zero && M.ops.add (M.frob c) c == M.ops.zero with
  | none => simp [hc] at hs
  | some c0 =>
    simp only [hc, Option.bind_some] at hs
    have hl := list_mapM_length_le _ _ _ hs
    rw [hl]
    have hfp : (ffFpBasis M.p M.ops ((List.finRange M.q).filter fun x => M.frob x == x)).length ≤ M.q :=
      (ffFpBasis_length_le _ _).trans ((List.length_filter_le _ _).trans (by simp))
    refine (list_flatMap_length_le ((singLineReps M ζ).map Prod.fst) _ M.q fun s _ => by simp [hfp]).trans ?_
    simp only [List.length_map]
    exact Nat.mul_le_mul_right M.q (singLineReps_length_le M ζ).1

lemma orthS0Gens?_length_le {n : ℕ} {M : F3ClB1Model n} {ζ : Fin M.q} {b : Bool}
    {s0Gens : List (Perm (Fin n))} (hs : orthS0Gens? M ζ b = some s0Gens) :
    s0Gens.length ≤ n * n * M.q + 1 := by
  unfold orthS0Gens? at hs
  let fpB := ffFpBasis M.p M.ops (List.finRange M.q)
  let raw := ((singLineReps M ζ).map Prod.fst).flatMap fun u => (perpFqBasis M u).flatMap fun w => fpB.map fun μ => (u, vScale M.ops μ w)
  have hfp : fpB.length ≤ M.q := (ffFpBasis_length_le _ _).trans (by simp)
  have hraw : raw.length ≤ n * n * M.q := by
    refine (list_flatMap_length_le _ _ (n * M.q) fun u _ => ?_).trans ?_
    · refine (list_flatMap_length_le _ _ M.q fun _ _ => by simp [hfp]).trans ?_
      exact Nat.mul_le_mul_right M.q (perpFqBasis_length_le M u)
    · rw [List.length_map]; exact (Nat.mul_le_mul_right _ (singLineReps_length_le M ζ).1).trans (by rw [mul_assoc])
  by_cases hb : b = true
  · rw [if_pos hb] at hs
    rcases Option.bind_eq_some_iff.1 hs with ⟨es, he, hs⟩
    rcases Option.map_eq_some_iff.1 hs with ⟨negI, -, rfl⟩
    have hes : es.length = raw.length := list_mapM_length_le _ _ _ he
    simp only [List.length_append, List.length_singleton]; omega
  · rw [if_neg hb] at hs
    have hes : s0Gens.length = raw.length := list_mapM_length_le _ _ _ hs
    omega

lemma unitaryCosets?_length_le {n : ℕ} {M : F3ClB1Model n}
    {es : List (Fin M.a0 → Fin M.q)} {u0 : Fin M.q} {rc cosetsA0 : List (Perm (Fin n))}
    (hc : unitaryCosets? M es u0 = some (rc, cosetsA0)) :
    rc.length ≤ M.fDeg * M.q ∧ cosetsA0.length ≤ M.fDeg * M.q * (M.q0 + 1) := by
  unfold unitaryCosets? at hc
  rcases Option.bind_eq_some_iff.1 hc with ⟨φp, -, hc⟩
  rcases Option.bind_eq_some_iff.1 hc with ⟨lams, hlams, hc⟩
  rcases Option.bind_eq_some_iff.1 hc with ⟨lamP, hlamP, hc⟩
  rcases Option.map_eq_some_iff.1 hc with ⟨dP, hdP, heq⟩
  obtain ⟨rfl, rfl⟩ := heq
  have hl1 : lams.length ≤ M.q := (list_mapM_length_le _ _ _ hlams).le.trans ((List.length_filter_le _ _).trans (by simp))
  have hl2 : lamP.length ≤ M.q := (list_mapM_length_le _ _ _ hlamP).le.trans hl1
  have hd1 : dP.length = M.q0 + 1 := (list_mapM_length_le _ _ _ hdP).trans (by simp)
  have hrc : ((List.range M.fDeg).flatMap fun r => lamP.map fun s => φp ^ r * s).length ≤ M.fDeg * M.q := by
    refine (list_flatMap_length_le _ _ M.q fun _ _ => by simp [hl2]).trans (by simp)
  refine ⟨hrc, (list_flatMap_length_le _ _ (M.q0 + 1) fun _ _ => by simp [hd1]).trans ?_⟩
  exact Nat.mul_le_mul_right _ hrc

lemma orthOddCosets?_cosets_and_length {n : ℕ} {M : F3ClB1Model n}
    {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q} {rc : List (Perm (Fin n))}
    {gSO : Perm (Fin n)} {cosetsA0 : List (Perm (Fin n))}
    (hc : orthOddCosets? M es d δ₀ = some (rc, gSO, cosetsA0)) :
    cosetsA0 = (rc.flatMap fun g0 => [g0, g0 * gSO]) ∧
    rc.length ≤ M.fDeg * (2 * (M.q + 1)) ∧ cosetsA0.length ≤ M.fDeg * (4 * (M.q + 1)) := by
  unfold orthOddCosets? at hc
  rcases Option.bind_eq_some_iff.1 hc with ⟨γ, -, hc⟩
  rcases Option.bind_eq_some_iff.1 hc with ⟨φp, -, hc⟩
  rcases Option.bind_eq_some_iff.1 hc with ⟨xw, -, hc⟩
  rcases Option.bind_eq_some_iff.1 hc with ⟨gSO', -, hc⟩
  by_cases hpar : (M.a0 % 2 == 1) = true
  · rw [if_pos hpar] at hc
    rcases Option.bind_eq_some_iff.1 hc with ⟨sP, hsP, hc⟩
    rcases Option.map_eq_some_iff.1 hc with ⟨negI, -, heq⟩
    obtain ⟨rfl, rfl, rfl⟩ := heq
    let nz := (List.finRange M.q).filter fun x => x != M.ops.zero
    let sqReps := nz.foldl (fun acc x => if x == M.ops.one || ffNeg M.ops x ∈ acc then acc else acc ++ [x]) [M.ops.one]
    have hsq : sqReps.length ≤ M.q + 1 := by
      have h := list_foldl_len_le nz (fun acc x => if x == M.ops.one || ffNeg M.ops x ∈ acc then acc else acc ++ [x])
        List.length (fun acc x => by split_ifs <;> simp) [M.ops.one]
      have hnz : nz.length ≤ M.q := (List.length_filter_le _ _).trans (by simp)
      dsimp only [sqReps]; simp only [List.length_singleton] at h; omega
    have hsPl : sP.length ≤ M.q + 1 := (list_mapM_length_le _ _ _ hsP).le.trans hsq
    have hrc : ((List.range M.fDeg).flatMap fun r => sP.flatMap fun s => [φp ^ r * s, φp ^ r * s * negI]).length ≤
        M.fDeg * (2 * (M.q + 1)) := by
      refine (list_flatMap_length_le _ _ (2 * (M.q + 1)) fun r _ => ?_).trans (by simp)
      exact (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans (by rw [mul_comm 2]; exact Nat.mul_le_mul_right 2 hsPl)
    have hcos : (((List.range M.fDeg).flatMap fun r => sP.flatMap fun s => [φp ^ r * s, φp ^ r * s * negI]).flatMap
        fun g0 => [g0, g0 * gSO]).length ≤ M.fDeg * (4 * (M.q + 1)) :=
      (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans
        ((Nat.mul_le_mul_right 2 hrc).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)))
    exact ⟨rfl, hrc, hcos⟩
  · rw [if_neg hpar] at hc
    rcases Option.bind_eq_some_iff.1 hc with ⟨mP, hmP, hc⟩
    rcases Option.map_eq_some_iff.1 hc with ⟨r0, -, heq⟩
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hmPl : mP.length ≤ M.q := (list_mapM_length_le _ _ _ hmP).le.trans ((List.length_filter_le _ _).trans (by simp))
    have hrc : ((List.range M.fDeg).flatMap fun r => mP.flatMap fun m => [φp ^ r * m, φp ^ r * m * r0]).length ≤
        M.fDeg * (2 * (M.q + 1)) := by
      refine (list_flatMap_length_le _ _ (2 * (M.q + 1)) fun r _ => ?_).trans (by simp)
      exact (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans (by omega)
    have hcos : (((List.range M.fDeg).flatMap fun r => mP.flatMap fun m => [φp ^ r * m, φp ^ r * m * r0]).flatMap
        fun g0 => [g0, g0 * gSO]).length ≤ M.fDeg * (4 * (M.q + 1)) :=
      (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans
        ((Nat.mul_le_mul_right 2 hrc).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)))
    exact ⟨rfl, hrc, hcos⟩

lemma orthEvenCosets?_length_le {n : ℕ} {M : F3ClB1Model n}
    {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))} {rc : List (Perm (Fin n))}
    {tw0 : Perm (Fin n)} {cosetsA0 : List (Perm (Fin n))}
    (hc : orthEvenCosets? M ps = some (rc, tw0, cosetsA0)) :
    rc.length ≤ M.fDeg * M.q ∧ cosetsA0.length ≤ M.fDeg * (2 * M.q) := by
  unfold orthEvenCosets? at hc
  rcases Option.bind_eq_some_iff.1 hc with ⟨shifts, -, hc⟩
  rcases Option.bind_eq_some_iff.1 hc with ⟨φp, -, hc⟩
  rcases Option.bind_eq_some_iff.1 hc with ⟨scalP, hsc, hc⟩
  rcases Option.bind_eq_some_iff.1 hc with ⟨xw0, -, hc⟩
  rcases Option.map_eq_some_iff.1 hc with ⟨tw0', -, heq⟩
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have hscL : scalP.length ≤ M.q := (list_mapM_length_le _ _ _ hsc).le.trans ((List.length_filter_le _ _).trans (by simp))
  have hrc : ((List.range M.fDeg).flatMap fun r => scalP.map fun s => φp ^ r * s).length ≤ M.fDeg * M.q :=
    (list_flatMap_length_le _ _ M.q fun _ _ => by simp [hscL]).trans (by simp)
  have hcos : (((List.range M.fDeg).flatMap fun r => scalP.map fun s => φp ^ r * s).flatMap
      fun g0 => [g0, g0 * tw0]).length ≤ M.fDeg * (2 * M.q) :=
    (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans
      ((Nat.mul_le_mul_right 2 hrc).trans (by rw [mul_assoc, mul_comm M.q 2]))
  exact ⟨hrc, hcos⟩

lemma orthOdd_negI_mem_omegaV_iff {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : OrthCtx ℓ M) (hp2 : M.p ≠ 2) (hLit : PrimitiveLiterature)
    {es : List (Fin M.a0 → Fin M.q)} {d δ₀ : Fin M.q}
    (hδ₀ : C.ρ δ₀ ≠ 0 ∧ ¬ IsSquare (C.ρ δ₀)) (hes : orthOddOrthoBasis? M δ₀ = some (es, d)) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    ((scalarHom K V (-1) : GammaL K V) : Perm V) ∈ OmegaV K V Q ↔ (M.a0 % 2 = 0 ∧ d = M.ops.one) := by
  classical
  intro K V Q
  letI : Fintype K := Fintype.ofFinite K
  let B := QuadraticMap.polarBilin Q
  have htwoNe : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2)
    (Fact.out : M.p.Prime).ne_one).1 ((CharP.cast_eq_zero_iff K M.p 2).1 h)).symm
  let negI : Perm V := ((scalarHom K V (-1) : GammaL K V) : Perm V)
  have hnegI_apply : ∀ v : V, negI v = -v := fun v => by
    change ((-1 : Kˣ) : K) • v = -v; simp
  have hba := (orthOddOrthoBasis?_spec C hp2 hδ₀).2 es d hes
  obtain ⟨he_len, hd_or, horth, hQ_all⟩ := hba
  let negL : V ≃ₗ[K] V :=
    { toFun := fun v => -v
      invFun := fun v => -v
      map_add' := neg_add
      map_smul' := fun c v => by simp
      left_inv := neg_neg
      right_inv := neg_neg }
  have hnegL_det : LinearEquiv.det negL = (-1 : Kˣ) ^ M.a0 := by
    apply Units.ext
    have hmap : negL.toLinearMap = (-1 : K) • LinearMap.id := LinearMap.ext fun v => by simp [negL]
    rw [LinearEquiv.coe_det, hmap, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  by_cases ha_par : M.a0 % 2 = 1
  · constructor
    · intro hOm
      obtain ⟨L, hdet, hL⟩ := (OmegaV_le_SOV Q hOm).2
      have hL_neg : L = negL := LinearEquiv.ext fun v => by
        have h := congrArg (fun p : Perm V => p v) hL
        exact h.trans (hnegI_apply v)
      have hdet_eq : LinearEquiv.det L = (-1 : Kˣ) ^ M.a0 := hL_neg ▸ hnegL_det
      have hodd : (-1 : Kˣ) ^ M.a0 = -1 := by
        rw [show M.a0 = 2 * (M.a0 / 2) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have hm1 : (1 : K) = -1 := congrArg Units.val (hdet.symm.trans (hdet_eq.trans hodd))
      exact absurd (by linear_combination hm1 : (2 : K) = 0) htwoNe
    · intro h; omega
  · have ha_even : M.a0 % 2 = 0 := by omega
    let S₁ : Finset V := Finset.univ.filter fun v => Q v = 1
    have hS₁_mem : ∀ v, v ∈ S₁ ↔ Q v = 1 := fun v => by simp [S₁]
    have hneg_S₁ : ∀ v : S₁, negI v.1 ∈ S₁ := fun v => by
      rw [hS₁_mem, hnegI_apply, Q.map_neg]; exact (hS₁_mem v.1).1 v.2
    let σneg : Perm S₁ :=
      { toFun := fun v => ⟨negI v.1, hneg_S₁ v⟩
        invFun := fun v => ⟨negI v.1, hneg_S₁ v⟩
        left_inv := fun v => Subtype.ext (by simp [hnegI_apply])
        right_inv := fun v => Subtype.ext (by simp [hnegI_apply]) }
    have hsq_neg : σneg ^ 2 = 1 := Equiv.ext fun v => Subtype.ext (by change negI (negI v.1) = v.1; simp [hnegI_apply])
    have hfix_neg : #{v : S₁ | σneg v = v} = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun v hv => by
      have hveq : -v.1 = v.1 := by simpa [σneg, hnegI_apply, Subtype.ext_iff] using (Finset.mem_filter.1 hv).2
      have hv0 : v.1 = 0 := by
        have h2v : (2 : K) • v.1 = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 hveq.symm
        exact (smul_eq_zero.1 h2v).resolve_left htwoNe
      have hQ1 : Q v.1 = 1 := (hS₁_mem v.1).1 v.2
      rw [hv0, QuadraticMap.map_zero] at hQ1; exact zero_ne_one hQ1)
    let eVec : Fin M.a0 → V := fun i => vecOf C.ρ (es[i.1]'(by omega))
    let cVec : Fin M.a0 → K := fun i => Q (eVec i)
    have hc_eq : ∀ i : Fin M.a0, cVec i = if i.1 + 1 = M.a0 then C.ρ d else 1 := fun i =>
      hQ_all ⟨i.1, by omega⟩
    have hc0 : ∀ i : Fin M.a0, cVec i ≠ 0 := fun i => by
      rw [hc_eq i]; split_ifs
      · rcases hd_or with rfl | rfl
        · rw [C.h1]; exact one_ne_zero
        · exact hδ₀.1
      · exact one_ne_zero
    have he_ind : LinearIndependent K eVec := by
      refine linearIndependent_iff'.2 fun s g hsum i hi => ?_
      have hBi : B (eVec i) (∑ j ∈ s, g j • eVec j) = 0 := by rw [hsum, map_zero]
      rw [map_sum] at hBi
      have hterm : ∀ j ∈ s, B (eVec i) (g j • eVec j) = if j = i then g i * (2 * cVec i) else 0 := fun j _ => by
        rw [LinearMap.map_smul_of_tower, smul_eq_mul]
        have hB := horth ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
        by_cases hji : j = i
        · rcases hji with rfl; simp only [↓reduceIte] at hB ⊢
          change g j * B (eVec j) (eVec j) = _; rw [hB, mul_comm]
        · have hij : (⟨i.1, by omega⟩ : Fin es.length) ≠ ⟨j.1, by omega⟩ := fun h => hji (Fin.ext (congrArg Fin.val h).symm)
          rw [if_neg hij] at hB; rw [if_neg hji]; change g j * B (eVec i) (eVec j) = 0; rw [hB, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hi] at hBi
      exact mul_left_cancel₀ (mul_ne_zero htwoNe (hc0 i)) (by linear_combination hBi)
    haveI : Nonempty (Fin M.a0) := ⟨⟨0, by have := C.ha15; omega⟩⟩
    let he_basis : Module.Basis (Fin M.a0) K V :=
      Module.Basis.mk he_ind (he_ind.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Module.finrank_fin_fun])).ge
    have he_basis_apply : ∀ i : Fin M.a0, he_basis i = eVec i := Module.Basis.mk_apply he_ind _
    let equivX : (Fin M.a0 → K) ≃ V :=
      { toFun := fun x => ∑ i, x i • eVec i
        invFun := fun v i => he_basis.repr v i
        left_inv := fun x => funext fun i => by
          dsimp only
          have hsum : (∑ j, x j • eVec j) = ∑ j, x j • he_basis j :=
            Finset.sum_congr rfl fun j _ => by rw [he_basis_apply]
          have hrepr : ∀ s : Finset (Fin M.a0),
              (he_basis.repr (∑ j ∈ s, x j • he_basis j)) i = if i ∈ s then x i else 0 := fun s => by
            induction s using Finset.induction with
            | empty => simp
            | @insert a s has ih =>
              rw [Finset.sum_insert has, map_add, LinearEquiv.map_smul, he_basis.repr_self,
                Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, ih]
              by_cases hia : i = a
              · subst hia; simp [has]
              · have hai : a ≠ i := Ne.symm hia
                simp [hia, hai]
          rw [hsum, hrepr Finset.univ, if_pos (Finset.mem_univ i)]
        right_inv := fun v => by
          dsimp only
          have hsum : (∑ i, (he_basis.repr v i) • eVec i) = ∑ i, (he_basis.repr v i) • he_basis i :=
            Finset.sum_congr rfl fun i _ => by rw [he_basis_apply]
          rw [hsum]; simpa [Finsupp.linearCombination_apply] using he_basis.total_repr v }
    have hQ_sum : ∀ x : Fin M.a0 → K, Q (equivX x) = ∑ i, cVec i * x i ^ 2 := fun x => by
      dsimp only [equivX, Equiv.coe_fn_mk]
      have hrec : ∀ s : Finset (Fin M.a0),
          Q (∑ i ∈ s, x i • eVec i) = ∑ i ∈ s, cVec i * x i ^ 2 := fun s => by
        induction s using Finset.induction with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, QuadraticMap.map_add Q, ih, QuadraticMap.map_smul, smul_eq_mul]
          have hBa : QuadraticMap.polarBilin Q (x a • eVec a) (∑ i ∈ s, x i • eVec i) = 0 := by
            rw [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj => ?_)
            rw [LinearMap.map_smul_of_tower, smul_eq_mul]
            have haj : (⟨a.1, by omega⟩ : Fin es.length) ≠ ⟨j.1, by omega⟩ := fun h =>
              has (by have haeq : a = j := Fin.ext (Fin.mk.inj h); rw [haeq]; exact hj)
            have hB := horth ⟨a.1, by omega⟩ ⟨j.1, by omega⟩
            rw [if_neg haj] at hB; change x j * B (eVec a) (eVec j) = 0; rw [hB, mul_zero]
          change _ + _ + QuadraticMap.polarBilin Q _ _ = _; rw [hBa, add_zero]; simp only [cVec]; ring
      exact hrec Finset.univ
    have hS₁_card : S₁.card = #{x : Fin M.a0 → K | ∑ i, cVec i * x i ^ 2 = 1} := by
      refine Finset.card_bij (fun v _ => equivX.symm v)
        (fun v hv => by rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [← hQ_sum, equivX.apply_symm_apply]; exact (hS₁_mem v).1 hv)
        (fun _ _ _ _ h => equivX.symm.injective h)
        (fun x hx => ⟨equivX x, (hS₁_mem _).2 (by rw [hQ_sum]; exact (Finset.mem_filter.1 hx).2), equivX.symm_apply_apply x⟩)
    have hmod4 := orth_sols_card_mod4 htwoNe cVec hc0
    rw [← hS₁_card] at hmod4
    have hsq_card : #{i : Fin M.a0 | IsSquare (cVec i)} = if d = M.ops.one then M.a0 else M.a0 - 1 := by
      split_ifs with hd1
      · have hall : (Finset.univ.filter fun i : Fin M.a0 => IsSquare (cVec i)) = Finset.univ :=
          Finset.filter_true_of_mem fun i _ => by rw [hc_eq i]; split_ifs <;> simp [hd1, C.h1, IsSquare.one]
        rw [hall, Finset.card_univ, Fintype.card_fin]
      · have hall : (Finset.univ.filter fun i : Fin M.a0 => IsSquare (cVec i)) =
            Finset.univ.erase ⟨M.a0 - 1, by have := C.ha15; omega⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]
          rw [hc_eq i]; split_ifs with hi
          · refine ⟨fun h => absurd h (by rcases hd_or with rfl | rfl; exact absurd rfl hd1; exact hδ₀.2), fun h => absurd (by omega) h⟩
          · exact ⟨fun _ => by omega, fun _ => IsSquare.one⟩
        rw [hall, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hsign_neg : ∀ r : ℤ, S₁.card % 4 = r → σneg.sign = if r = 0 then 1 else -1 := fun r hr => by
      have hsup : σneg.support.card = S₁.card := by
        rw [support_eq_filter]
        have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun v : S₁ => σneg v ≠ v)
        simp only [not_not, hfix_neg, add_zero, Finset.card_univ, Fintype.card_coe] at hsum
        exact hsum
      rw [sign_of_sq_eq_one hsq_neg, hsup]
      have h2d : 2 ∣ S₁.card := by omega
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [if_pos rfl]
        obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hr
        have hsc : S₁.card = 4 * m.toNat := by omega
        rw [hsc, show 4 * m.toNat / 2 = 2 * m.toNat by omega, pow_mul, neg_one_sq, one_pow]
      · rw [if_neg hr0]
        have hr2 : (S₁.card : ℤ) % 4 = 2 := by
          rcases hd_or with rfl | rfl
          · exfalso; rw [if_pos rfl] at hsq_card; rw [hsq_card] at hmod4; omega
          · rw [if_neg (by intro heq; rw [heq, C.h1] at hδ₀; exact hδ₀.2 IsSquare.one)] at hsq_card
            rw [hsq_card] at hmod4; omega
        obtain ⟨m, hm⟩ : ∃ m : ℕ, S₁.card = 4 * m + 2 := ⟨S₁.card / 4, by omega⟩
        rw [hm, show (4 * m + 2) / 2 = 2 * m + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    constructor
    · intro hOm
      refine ⟨ha_even, ?_⟩
      by_contra hd1
      have hsq_c : #{i : Fin M.a0 | IsSquare (cVec i)} = M.a0 - 1 := by rw [hsq_card, if_neg hd1]
      have ha15 := C.ha15
      have hr2 : (S₁.card : ℤ) % 4 = 2 := by rw [hsq_c] at hmod4; omega
      have hneg_sign : σneg.sign = -1 := by simpa using hsign_neg 2 hr2
      let actS : SOV K V Q →* Perm S₁ :=
        { toFun := fun g =>
            { toFun := fun v => ⟨g.1 v.1, (hS₁_mem _).2 (by obtain ⟨L, hL, hQL⟩ := g.2.1; rw [hL]; change Q (L v.1) = 1; rw [hQL]; exact (hS₁_mem v.1).1 v.2)⟩
              invFun := fun v => ⟨g.1.symm v.1, (hS₁_mem _).2 (by obtain ⟨L, hL, hQL⟩ := g.2.1; have h := hQL (L.symm v.1); simp only [LinearEquiv.apply_symm_apply] at h; rw [show (g.1.symm : Perm V) = L.symm.toEquiv from by rw [hL]; rfl]; change Q (L.symm v.1) = 1; rw [← h]; exact (hS₁_mem v.1).1 v.2)⟩
              left_inv := fun v => Subtype.ext (g.1.symm_apply_apply v.1)
              right_inv := fun v => Subtype.ext (g.1.apply_symm_apply v.1) }
          map_one' := Equiv.ext fun v => Subtype.ext rfl
          map_mul' := fun g₁ g₂ => Equiv.ext fun v => Subtype.ext rfl }
      have hact_eq : actS ⟨negI, OmegaV_le_SOV Q hOm⟩ = σneg := Equiv.ext fun v => Subtype.ext rfl
      have hs1 := omegaV_act_sign_one actS hOm
      rw [hact_eq, hneg_sign] at hs1
      exact absurd hs1 (by decide)
    · rintro ⟨_, rfl⟩
      have hsq_c : #{i : Fin M.a0 | IsSquare (cVec i)} = M.a0 := by rw [hsq_card, if_pos rfl]
      have hr0 : (S₁.card : ℤ) % 4 = 0 := by rw [hsq_c] at hmod4; omega
      have hneg_sign : σneg.sign = 1 := by simpa using hsign_neg 0 hr0
      by_contra hNotOm
      obtain ⟨rc, gSO, cosetsA0, hcos⟩ := (orthOddCosets?_spec C hp2 hLit es M.ops.one δ₀ hδ₀ hes).1
      have hcos_p := (orthOddCosets?_spec C hp2 hLit es M.ops.one δ₀ hδ₀ hes).2 rc gSO cosetsA0 hcos
      obtain ⟨hgSO_SO, _, ⟨e0, w, he0, hw, hgSO_refl⟩, hcos_mem, _, h1_cos, _, hcos_cov, _, _, _, hcos_sep⟩ := hcos_p
      have hneg_SOV : negI ∈ SOV K V Q := by
        refine ⟨⟨negL, Equiv.ext fun v => hnegI_apply v, fun v => by change Q (-v) = Q v; simp⟩, ?_⟩
        refine ⟨negL, ?_, Equiv.ext fun v => (hnegI_apply v).symm⟩
        apply Units.ext
        rw [hnegL_det, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
          show M.a0 = 2 * (M.a0 / 2) by omega, pow_mul, neg_one_sq, one_pow]
      have hneg_Gam : C.ι.symm.permCongr negI ∈ Geometry.tr C.ι.symm (GammaOV K V Q) :=
        ⟨negI, GOV_le_GammaOV Q ((inf_le_left : SOV K V Q ≤ GOV K V Q) hneg_SOV), rfl⟩
      obtain ⟨c, hc_mem, s, hs_mem, hcs⟩ := hcos_cov _ hneg_Gam
      have hc_ne1 : c ≠ 1 := by
        intro hc1; subst hc1; rw [one_mul] at hcs
        obtain ⟨s', hs', hseq⟩ := hs_mem
        have : s' = negI := by
          have h1 := congrArg C.ι.permCongr (hseq.trans hcs.symm)
          simpa using h1
        rw [this] at hs'; exact hNotOm hs'
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc_mem
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 h1_cos
      have hij : i ≠ j := fun hij => hc_ne1 (hij ▸ hj)
      obtain ⟨ri, rj, ci, cj, hri, hrj, hBi, hBj, hdiff⟩ := hcos_sep i j hij
      have hci_SO : cosetsA0.get i ∈ Geometry.tr C.ι.symm (SOV K V Q) := by
        have hs_SO : s ∈ Geometry.tr C.ι.symm (SOV K V Q) := by
          obtain ⟨s', hs', rfl⟩ := hs_mem; exact ⟨s', OmegaV_le_SOV Q hs', rfl⟩
        have hneg_SO : C.ι.symm.permCongr negI ∈ Geometry.tr C.ι.symm (SOV K V Q) := ⟨negI, hneg_SOV, rfl⟩
        have heq : cosetsA0.get i = C.ι.symm.permCongr negI * s⁻¹ := by rw [hcs]; group
        rw [heq]; exact (Geometry.tr C.ι.symm (SOV K V Q)).mul_mem hneg_SO ((Geometry.tr C.ι.symm (SOV K V Q)).inv_mem hs_SO)
      have hB_pres : ∀ (g : Perm (Fin f.natDegree)), g ∈ Geometry.tr C.ι.symm (SOV K V Q) →
          ∀ u v : V, B (C.ι.permCongr g u) (C.ι.permCongr g v) = B u v := fun g ⟨g', hg', hgeq⟩ u v => by
        have hpg : C.ι.permCongr g = g' := by
          rw [← hgeq]; exact Equiv.ext fun z => by simp [Equiv.permCongr_apply]
        rw [hpg]; obtain ⟨L, hL, hQL⟩ := hg'.1
        rw [hL]
        change QuadraticMap.polar Q (L u) (L v) = QuadraticMap.polar Q u v
        simp only [QuadraticMap.polar, ← L.map_add, hQL]
      have hcardK : Fintype.card K = M.q := by rw [← Nat.card_eq_fintype_card, GaloisField.card M.p M.fDeg (by have := C.hfDeg; omega), C.hq]
      let i0 : Fin M.a0 := ⟨0, by have := C.ha15; omega⟩
      have hrc_zero : ∀ (r : ℕ) (c' : Kˣ) (hr : r < M.fDeg) (g : Perm (Fin f.natDegree)),
          g ∈ Geometry.tr C.ι.symm (SOV K V Q) →
          (∀ u v : V, B (C.ι.permCongr g u) (C.ι.permCongr g v) = (c' : K) * (B u v) ^ (M.p ^ r)) →
          r = 0 ∧ c' = 1 := fun r c' hr g hg hBg => by
        have hBe0 : B (eVec i0) (eVec i0) = 2 := by
          have h := horth ⟨0, by have := C.ha15; omega⟩ ⟨0, by have := C.ha15; omega⟩
          simp only [↓reduceIte] at h
          have hc0' : cVec i0 = 1 := by
            rw [hc_eq]; rw [if_neg (by dsimp [i0]; have := C.ha15; omega)]
          change B (eVec i0) (eVec i0) = 2 * cVec i0 at h; rw [hc0', mul_one] at h; exact h
        have hc1' : (c' : K) = 1 := by
          have h1 := (hBg ((1 / 2 : K) • eVec i0) (eVec i0)).symm.trans (hB_pres g hg _ _)
          have hBv : B ((1 / 2 : K) • eVec i0) (eVec i0) = 1 := by
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBe0]; field_simp [htwoNe]
          rw [hBv, one_pow, mul_one] at h1; exact h1
        refine ⟨?_, Units.ext hc1'⟩
        by_contra hr0
        let P : K[X] := Polynomial.X ^ (M.p ^ r) - Polynomial.X
        have hPlt : M.p ^ r < Fintype.card K := by
          rw [hcardK, C.hq]; exact Nat.pow_lt_pow_right (Fact.out : M.p.Prime).one_lt hr
        have hPne : P ≠ 0 := fun h => by
          have h1 := congrArg (fun p : K[X] => p.coeff 1) h
          have hpr1 : M.p ^ r ≠ 1 := Nat.ne_of_gt (one_lt_pow₀ (Fact.out : M.p.Prime).one_lt hr0)
          simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X_one, hpr1.symm] at h1
        have hall : ∀ y : K, y ∈ P.roots.toFinset := fun y => by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
          have h1 := (hBg ((y / 2 : K) • eVec i0) (eVec i0)).symm.trans (hB_pres g hg _ _)
          have hBv : B ((y / 2 : K) • eVec i0) (eVec i0) = y := by
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBe0]; field_simp [htwoNe]
          rw [hBv, hc1', one_mul] at h1
          simp [P, sub_eq_zero.2 h1]
        have hcard := Finset.card_le_card (show Finset.univ ⊆ P.roots.toFinset from fun y _ => hall y)
        rw [Finset.card_univ] at hcard
        have hdeg : P.roots.toFinset.card ≤ M.p ^ r := (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' P).trans ((Polynomial.natDegree_sub_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans
              (Nat.one_le_pow _ _ (Fact.out : M.p.Prime).pos)))))
        omega
      obtain ⟨rfl, hci1⟩ := hrc_zero ri ci hri _ hci_SO hBi
      obtain ⟨rfl, hcj1⟩ := hrc_zero rj cj hrj _ (hj.symm ▸ (Geometry.tr C.ι.symm (SOV K V Q)).one_mem) hBj
      rcases hdiff with hne | hne | ⟨L, hL_eq, _, hL_cases⟩
      · exact absurd rfl hne
      · exact absurd (hci1.trans hcj1.symm) hne
      · rw [hj] at hL_eq
        let actG : GOV K V Q →* Perm S₁ :=
          { toFun := fun g =>
              { toFun := fun v => ⟨g.1 v.1, (hS₁_mem _).2 (by obtain ⟨L', hL', hQL'⟩ := g.2; rw [hL']; change Q (L' v.1) = 1; rw [hQL']; exact (hS₁_mem v.1).1 v.2)⟩
                invFun := fun v => ⟨g.1.symm v.1, (hS₁_mem _).2 (by obtain ⟨L', hL', hQL'⟩ := g.2; have h := hQL' (L'.symm v.1); simp only [LinearEquiv.apply_symm_apply] at h; rw [show (g.1.symm : Perm V) = L'.symm.toEquiv from by rw [hL']; rfl]; change Q (L'.symm v.1) = 1; rw [← h]; exact (hS₁_mem v.1).1 v.2)⟩
                left_inv := fun v => Subtype.ext (g.1.symm_apply_apply v.1)
                right_inv := fun v => Subtype.ext (g.1.apply_symm_apply v.1) }
            map_one' := Equiv.ext fun _ => Subtype.ext rfl
            map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext rfl }
        have hgSO_SOV : C.ι.permCongr gSO ∈ SOV K V Q := by
          obtain ⟨x, hx, hxq⟩ := hgSO_SO
          rw [show C.ι.permCongr gSO = x from by rw [← hxq]; ext z; simp]; exact hx
        have hS₁_sign_gSO : (actG ⟨C.ι.permCongr gSO, (inf_le_left : SOV K V Q ≤ GOV K V Q) hgSO_SOV⟩).sign = -1 := by
          let σe := actG ⟨(reflV Q e0 (he0 ▸ one_ne_zero)).toEquiv, ⟨reflV Q e0 _, rfl, reflV_Q Q e0 _⟩⟩
          let σw := actG ⟨(reflV Q w (hw ▸ hδ₀.1)).toEquiv, ⟨reflV Q w _, rfl, reflV_Q Q w _⟩⟩
          have hmul : actG ⟨C.ι.permCongr gSO, (inf_le_left : SOV K V Q ≤ GOV K V Q) hgSO_SOV⟩ = σe * σw := by
            refine Equiv.ext fun v => Subtype.ext ?_
            exact congrArg (fun p : Perm V => p v.1) hgSO_refl
          rw [hmul]
          exact orthOdd_parity_even C.hfDeg C.hq hp2 (by have := C.ha15; omega) ha_even Q C.hQnd he0 (hw ▸ hδ₀.1) (hw ▸ hδ₀.2) hS₁_mem (fun _ => rfl) (fun _ => rfl)
        have hpc_rl : ∀ x : Perm (Fin f.natDegree), C.ι.symm.permCongr (C.ι.permCongr x) = x := fun x =>
          Equiv.ext fun z => by simp [Equiv.permCongr_apply]
        have hpc_lr : ∀ x : Perm V, C.ι.permCongr (C.ι.symm.permCongr x) = x := fun x =>
          Equiv.ext fun z => by simp [Equiv.permCongr_apply]
        have hpc_lr_hom : ∀ x : Perm V, C.ι.permCongr (C.ι.symm.permCongrHom.toMonoidHom x) = x := hpc_lr
        rcases hL_cases with hdet | hL_g | hL_ginv
        · have hL_SO : L.toEquiv ∈ SOV K V Q := by
            have hinv : (cosetsA0.get i)⁻¹ ∈ Geometry.tr C.ι.symm (SOV K V Q) := (Geometry.tr C.ι.symm (SOV K V Q)).inv_mem hci_SO
            rw [mul_one] at hL_eq; rw [hL_eq] at hinv
            obtain ⟨x, hx, hxeq⟩ := hinv
            have hxL : x = L.toEquiv := by
              have h := congrArg C.ι.permCongr hxeq
              rwa [hpc_lr_hom, hpc_lr] at h
            exact hxL ▸ hx
          obtain ⟨L', hdet', hL'⟩ := hL_SO.2
          have hLL' : L' = L := LinearEquiv.ext fun v => congrArg (fun p : Perm V => p v) hL'
          have hdet1 : LinearMap.det L.toLinearMap = 1 := by
            rw [← hLL']
            exact (LinearEquiv.coe_det L').symm.trans (congrArg Units.val hdet')
          have hm1 : (-1 : K) = 1 := hdet.symm.trans hdet1
          exact absurd (by linear_combination -hm1 : (2 : K) = 0) htwoNe
        · have hgSO_eq : cosetsA0.get i = gSO⁻¹ := by
            rw [mul_one] at hL_eq
            have h1 : (cosetsA0.get i)⁻¹ = gSO := by
              have := hL_eq.trans (congrArg C.ι.symm.permCongr hL_g)
              rwa [hpc_rl] at this
            exact inv_eq_iff_eq_inv.1 h1
          have hneg_eq : negI = ((C.ι.permCongr gSO)⁻¹ * C.ι.permCongr s) := by
            have h1 := congrArg C.ι.permCongr hcs
            have hinv_p : C.ι.permCongr gSO⁻¹ = (C.ι.permCongr gSO)⁻¹ := C.ι.permCongrHom.map_inv gSO
            rw [hgSO_eq, Equiv.permCongr_mul, hinv_p, hpc_lr] at h1
            exact h1
          obtain ⟨s', hs'Om, rfl⟩ := hs_mem
          have hact_s : (actG ⟨s', (inf_le_left : SOV K V Q ≤ GOV K V Q) (OmegaV_le_SOV Q hs'Om)⟩).sign = 1 :=
            omegaV_act_sign_one (actG.comp (Subgroup.inclusion (inf_le_left : SOV K V Q ≤ GOV K V Q))) hs'Om
          have hact_neg : actG ⟨negI, (inf_le_left : SOV K V Q ≤ GOV K V Q) hneg_SOV⟩ = σneg := Equiv.ext fun _ => Subtype.ext rfl
          have hmul_act : actG ⟨negI, (inf_le_left : SOV K V Q ≤ GOV K V Q) hneg_SOV⟩ =
              (actG ⟨C.ι.permCongr gSO, (inf_le_left : SOV K V Q ≤ GOV K V Q) hgSO_SOV⟩)⁻¹ *
                actG ⟨s', (inf_le_left : SOV K V Q ≤ GOV K V Q) (OmegaV_le_SOV Q hs'Om)⟩ := by
            rw [← map_inv, ← map_mul]; congr 1; apply Subtype.ext
            simp only [Subgroup.coe_mul, Subgroup.coe_inv]
            rw [show s' = C.ι.permCongr (C.ι.symm.permCongrHom.toMonoidHom s') from (hpc_lr_hom s').symm]
            exact hneg_eq
          have hs_tot := congrArg Equiv.Perm.sign hmul_act
          rw [hact_neg, map_mul, map_inv, hS₁_sign_gSO, hact_s, hneg_sign] at hs_tot
          norm_num at hs_tot
        · have hgSO_eq : cosetsA0.get i = gSO := by
            rw [mul_one] at hL_eq
            have h1 : (cosetsA0.get i)⁻¹ = gSO⁻¹ := by
              have := hL_eq.trans (congrArg C.ι.symm.permCongr hL_ginv)
              have hinv_p : C.ι.symm.permCongr (C.ι.permCongr gSO)⁻¹ = gSO⁻¹ := by
                change C.ι.symm.permCongrHom (C.ι.permCongr gSO)⁻¹ = gSO⁻¹
                rw [map_inv]; exact congrArg Inv.inv (hpc_rl gSO)
              rwa [hinv_p] at this
            exact inv_injective h1
          have hneg_eq : negI = (C.ι.permCongr gSO * C.ι.permCongr s) := by
            have h1 := congrArg C.ι.permCongr hcs
            rw [hgSO_eq, Equiv.permCongr_mul, hpc_lr] at h1
            exact h1
          obtain ⟨s', hs'Om, rfl⟩ := hs_mem
          have hact_s : (actG ⟨s', (inf_le_left : SOV K V Q ≤ GOV K V Q) (OmegaV_le_SOV Q hs'Om)⟩).sign = 1 :=
            omegaV_act_sign_one (actG.comp (Subgroup.inclusion (inf_le_left : SOV K V Q ≤ GOV K V Q))) hs'Om
          have hact_neg : actG ⟨negI, (inf_le_left : SOV K V Q ≤ GOV K V Q) hneg_SOV⟩ = σneg := Equiv.ext fun _ => Subtype.ext rfl
          have hmul_act : actG ⟨negI, (inf_le_left : SOV K V Q ≤ GOV K V Q) hneg_SOV⟩ =
              actG ⟨C.ι.permCongr gSO, (inf_le_left : SOV K V Q ≤ GOV K V Q) hgSO_SOV⟩ *
                actG ⟨s', (inf_le_left : SOV K V Q ≤ GOV K V Q) (OmegaV_le_SOV Q hs'Om)⟩ := by
            rw [← map_mul]; congr 1; apply Subtype.ext
            simp only [Subgroup.coe_mul]
            rw [show s' = C.ι.permCongr (C.ι.symm.permCongrHom.toMonoidHom s') from (hpc_lr_hom s').symm]
            exact hneg_eq
          have hs_tot := congrArg Equiv.Perm.sign hmul_act
          rw [hact_neg, map_mul, hS₁_sign_gSO, hact_s, hneg_sign] at hs_tot
          norm_num at hs_tot

lemma tr_le_of_le_tr {n : ℕ} {V : Type*} (ι : Fin n ≃ V) {H : Subgroup (Perm V)}
    {G : Subgroup (Perm (Fin n))} (h : H ≤ Geometry.tr ι G) : Geometry.tr ι.symm H ≤ G := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨g, hg, hgy⟩ := h hy
  have : ι.symm.permCongr y = g := by rw [← hgy]; ext z; simp
  exact this ▸ hg

lemma valid_vTrans_le {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    (hV : F3ClB1Model.Valid f ℓ M) : genGroup M.gensV ≤ GalLab f ℓ := by
  rcases hV with ⟨_, _, _, _, _, _, _, _, _, _, _, ι, _, _, _, hGensV, hVT, _⟩
  rw [hGensV]; exact tr_le_of_le_tr ι hVT

lemma tr_vTrans_trans {n p fDeg a0 : ℕ} [Fact p.Prime]
    (ι : Fin n ≃ (Fin a0 → GaloisField p fDeg)) {orig : Fin n} (horig : ι orig = 0)
    (v : Fin n) : ∃ t ∈ Geometry.tr ι.symm (VTrans (GaloisField p fDeg) a0), t orig = v := by
  refine ⟨ι.symm.permCongr (Equiv.addRight (ι v)), ⟨Equiv.addRight (ι v), ⟨ι v, rfl⟩, rfl⟩, ?_⟩
  simp [Equiv.permCongr_apply, horig]

lemma slpMeasure_comboMultilinearSLP_le {n d : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) (W : ℕ) (hW : ∀ p ∈ ws, p.1.natAbs ≤ W) :
    slpMeasure (comboMultilinearSLP n d ws S) ≤
      ws.length * (S.length * (d * (2 * n + 4) + 5) + W + 7) + d * (n + 1) + S.length + ws.length + 6 := by
  have h1 := size_comboMultilinearSLP_le ws S W hW
  have h2 := deg_comboMultilinearSLP_le ws S
  unfold slpMeasure; omega

lemma eval_relabel_combo_of_bij {n d : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    {S₁ S₂ : List (Fin d → Fin n)} (h1 : S₁.Nodup) (h2 : S₂.Nodup) (σ : Perm (Fin n))
    (hbij : ∀ u : Fin d → Fin n, u ∈ S₁ ↔ (fun j => σ (u j)) ∈ S₂) (x : Fin n → ℂ) :
    (comboMultilinearSLP n d ws S₁).eval (x ∘ ⇑σ) = (comboMultilinearSLP n d ws S₂).eval x := by
  rw [eval_comboMultilinearSLP_nodup ws h1, eval_comboMultilinearSLP_nodup ws h2]
  congr 1; refine List.map_congr_left fun p _ => congrArg ((p.1 : ℂ) * ·) ?_
  refine Finset.sum_bij (fun u _ j => σ (u j))
    (fun u hu => List.mem_toFinset.2 ((hbij u).1 (List.mem_toFinset.1 hu)))
    (fun _ _ _ _ heq => funext fun j => σ.injective (congrFun heq j))
    (fun v hv => ⟨fun j => σ.symm (v j), List.mem_toFinset.2 ((hbij _).2 (by simpa using List.mem_toFinset.1 hv)),
      funext fun j => σ.apply_symm_apply (v j)⟩)
    (fun _ _ => rfl)

lemma multilinear_E_cost_le (O : GOracle) (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : F3ClB1Model f.natDegree),
      (f3ClB1RecogP f a).run O = some M →
      let (fam, pairs) := formFamAndPairs M
      (multilinearSepFamilyP f a 2 fam.length pairs).cost O ≤ K * (inSize f a + 2) ^ K ∧
      ∀ ws, (multilinearSepFamilyP f a 2 fam.length pairs).run O = some ws →
        let Em := pairs.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1
        Em.length + (Em.map slpMeasure).sum ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Km, hKm⟩ := cost_multilinearSepFamilyP hO hA
  let deg_bound : ℕ → ℕ := fun X => Km * (X + X ^ 2 + X ^ 2 + X ^ 2 + 2 + X * X + 2) ^ Km
  let em_bound : ℕ → ℕ := fun X =>
    X ^ 2 + X ^ 2 * (X ^ 2 * (X ^ 2 * (2 * (2 * X + 4) + 5) + X ^ 2 + 7) + 2 * (X + 1) + X ^ 2 + X ^ 2 + 6)
  have hPm : PolyB deg_bound :=
    polyB_mul (polyB_const Km) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_add polyB_id (polyB_pow polyB_id 2)) (polyB_pow polyB_id 2)) (polyB_pow polyB_id 2))
      (polyB_const 2)) (polyB_mul polyB_id polyB_id)) (polyB_const 2)) Km)
  have hPe : PolyB em_bound :=
    polyB_add (polyB_pow polyB_id 2) (polyB_mul (polyB_pow polyB_id 2) (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_pow polyB_id 2) (polyB_add (polyB_add (polyB_mul (polyB_pow polyB_id 2)
        (polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 4))) (polyB_const 5)))
        (polyB_pow polyB_id 2)) (polyB_const 7)))
      (polyB_mul (polyB_const 2) (polyB_add polyB_id (polyB_const 1)))) (polyB_pow polyB_id 2)) (polyB_pow polyB_id 2)) (polyB_const 6)))
  obtain ⟨K1, hK1⟩ := hPm; obtain ⟨K2, hK2⟩ := hPe
  let K := max K1 K2 + 1
  refine ⟨K, fun f a M hrec => ?_⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := by
    have h1 : f.natDegree + 1 ≤ polySize f := by
      unfold polySize
      calc f.natDegree + 1 = ∑ _i ∈ Finset.range (f.natDegree + 1), 1 := by simp
        _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) := Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
    unfold X inSize; omega
  obtain ⟨_, _, _, _, _, _, _, hq_le, _, _, _⟩ := recog_model_bounds O hrec
  obtain ⟨hfam, hpairs, hmax⟩ := formFamAndPairs_bounds M
  have hfam_le : (formFamAndPairs M).1.length ≤ X * X := hfam.trans (Nat.mul_le_mul hdeg (hq_le.trans hdeg))
  have hpairs_le : (formFamAndPairs M).2.length ≤ X ^ 2 := hpairs.trans (Nat.pow_le_pow_left (hq_le.trans hdeg) 2)
  have hmax_le : maxPairLen (formFamAndPairs M).2 ≤ X ^ 2 := hmax.trans (Nat.pow_le_pow_left hdeg 2)
  refine ⟨?_, fun ws hws => ?_⟩
  · refine (hKm f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).trans ?_
    have harg : X + f.natDegree ^ 2 + (formFamAndPairs M).2.length + maxPairLen (formFamAndPairs M).2 + 2 +
        (formFamAndPairs M).1.length + 2 ≤ X + X ^ 2 + X ^ 2 + X ^ 2 + 2 + X * X + 2 := by
      have := Nat.pow_le_pow_left hdeg 2; omega
    have h1 := (Nat.mul_le_mul_left Km (Nat.pow_le_pow_left harg Km)).trans (hK1 X)
    exact h1.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
  · unfold multilinearSepFamilyP multilinearSepWithPrecP at hws
    rw [Prog.run_bind] at hws
    obtain ⟨hwlen, hwW, _⟩ := multilinearSepFromApproxP_spec f.natDegree 2 _ _ _ (formFamAndPairs M).2 ws hws
    have hm_each : ∀ p ∈ (formFamAndPairs M).2,
        slpMeasure (comboMultilinearSLP f.natDegree 2 ws p.1) ≤
          X ^ 2 * (X ^ 2 * (2 * (2 * X + 4) + 5) + X ^ 2 + 7) + 2 * (X + 1) + X ^ 2 + X ^ 2 + 6 := fun p hp => by
      have hp1 := (maxPairLen_spec (formFamAndPairs M).2 p hp).1.trans hmax_le
      have hm := slpMeasure_comboMultilinearSLP_le ws p.1 (X ^ 2) fun q hq => (hwW q hq).trans hpairs_le
      have h1 : ws.length * (p.1.length * (2 * (2 * f.natDegree + 4) + 5) + X ^ 2 + 7) ≤
          X ^ 2 * (X ^ 2 * (2 * (2 * X + 4) + 5) + X ^ 2 + 7) := by
        have hws_le : ws.length ≤ X ^ 2 := hwlen.le.trans hpairs_le
        have hd_le : 2 * (2 * f.natDegree + 4) + 5 ≤ 2 * (2 * X + 4) + 5 := by omega
        exact Nat.mul_le_mul hws_le (by have := Nat.mul_le_mul hp1 hd_le; omega)
      omega
    have hsum : (((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1).map slpMeasure).sum ≤
        (formFamAndPairs M).2.length *
          (X ^ 2 * (X ^ 2 * (2 * (2 * X + 4) + 5) + X ^ 2 + 7) + 2 * (X + 1) + X ^ 2 + X ^ 2 + 6) := by
      have hrecL : ∀ l : List (List (Fin 2 → Fin f.natDegree) × List (Fin 2 → Fin f.natDegree)),
          (∀ p ∈ l, p ∈ (formFamAndPairs M).2) →
          ((l.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1).map slpMeasure).sum ≤
            l.length * (X ^ 2 * (X ^ 2 * (2 * (2 * X + 4) + 5) + X ^ 2 + 7) + 2 * (X + 1) + X ^ 2 + X ^ 2 + 6) := fun l => by
        induction l with
        | nil => intro _; simp
        | cons p t ih =>
          intro hl; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hm_each p (hl p List.mem_cons_self)
          have h2 := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
          exact (Nat.add_le_add h1 h2).trans (by ring_nf; exact le_rfl)
      exact hrecL _ fun _ h => h
    have htot : ((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1).length +
        (((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1).map slpMeasure).sum ≤ em_bound X := by
      rw [List.length_map]; dsimp only [em_bound]
      have h3 := Nat.mul_le_mul_right (X ^ 2 * (X ^ 2 * (2 * (2 * X + 4) + 5) + X ^ 2 + 7) + 2 * (X + 1) + X ^ 2 + X ^ 2 + 6) hpairs_le
      omega
    exact htot.trans ((hK2 X).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))))

end OuterHelpers

lemma exists_nz_scale_frob_ne {q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (_hq : q = p ^ fDeg)
    {ops : FFOps q} (ρ : Fin q ≃ GaloisField p fDeg) (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1)
    {ri rj : ℕ} (hri : ri < fDeg) (hrj : rj < fDeg) {sci scj : GaloisField p fDeg}
    (hsci0 : sci ≠ 0) (hdiff : ri ≠ rj ∨ sci ≠ scj) :
    ∃ c₀ : Fin q, ops.zero ≠ c₀ ∧ sci * (ρ c₀) ^ (p ^ ri) ≠ scj * (ρ c₀) ^ (p ^ rj) := by
  classical
  let K := GaloisField p fDeg; letI : Fintype K := Fintype.ofFinite K
  by_cases hsc : sci = scj
  · subst hsc
    have hrr : ri ≠ rj := hdiff.resolve_right (fun h => h rfl)
    let P : K[X] := Polynomial.X ^ (p ^ ri) - Polynomial.X ^ (p ^ rj)
    have hPne : P ≠ 0 := fun h => by
      have hc := congrArg (fun g : K[X] => g.coeff (p ^ ri)) h
      have hne_p : p ^ ri ≠ p ^ rj := fun heq => hrr (Nat.pow_right_injective (Fact.out : p.Prime).two_le heq)
      simp [P, Polynomial.coeff_X_pow, hne_p] at hc
    have hdeg_lt : P.natDegree < Fintype.card K := by
      have hcard : Fintype.card K = p ^ fDeg := by rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega)]
      rw [hcard]
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.natDegree_X_pow_le _).trans_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hri)
      · exact (Polynomial.natDegree_X_pow_le _).trans_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hrj)
    have hex : ∃ y : K, y ≠ 0 ∧ y ^ (p ^ ri) ≠ y ^ (p ^ rj) := by
      by_contra hall; push Not at hall
      have hsub : Finset.univ ⊆ P.roots.toFinset := fun y _ => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
        by_cases hy0 : y = 0
        · subst hy0; simp [P, zero_pow (pow_ne_zero ri (Fact.out : p.Prime).ne_zero),
            zero_pow (pow_ne_zero rj (Fact.out : p.Prime).ne_zero)]
        · simp [P, sub_eq_zero.2 (hall y hy0)]
      have hle := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
      rw [Finset.card_univ] at hle; omega
    obtain ⟨y, hy0, hyne⟩ := hex
    refine ⟨ρ.symm y, fun h => hy0 (by rw [← Equiv.apply_symm_apply ρ y, ← h, h0]), fun heq => ?_⟩
    rw [Equiv.apply_symm_apply] at heq
    exact hyne (mul_left_cancel₀ hsci0 heq)
  · refine ⟨ops.one, fun h => one_ne_zero (by rw [← h1, ← h, h0]), ?_⟩
    simpa [h1] using hsc

lemma unitary_affine_spec (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) [Fact M.p.Prime] (C : UnitaryCtx ℓ M) (hk : M.kind = .unitary)
    {ζ : Fin M.q} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.fDeg, x ≠ 0 → ∃ k < M.q - 1, (C.ρ ζ) ^ k = x)
    {es : List (Fin M.a0 → Fin M.q)} (hes : unitaryOrthoBasis? M = some es)
    {u0 : Fin M.q} (hu0_norm : C.ρ u0 * C.σ (C.ρ u0) = 1)
    (hu0_gen : ∀ y, y * C.σ y = 1 → ∃ k < M.q0 + 1, (C.ρ u0) ^ k = y)
    {s0Gens rc cosetsA0 : List (Perm (Fin f.natDegree))}
    (hs0 : unitaryS0Gens? M ζ = some s0Gens)
    (hcos : unitaryCosets? M es u0 = some (rc, cosetsA0))
    {E0 : List (SLP f.natDegree)}
    (hE0_inv : ∀ Q ∈ E0, ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x) :
    AffineOuterSpec f a ℓ M.origin M.gensV s0Gens cosetsA0 E0
      (Geometry.tr C.ι.symm (GammaUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (hermFormOfMat C.σ C.ρ M.hMat))) := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let B := hermFormOfMat C.σ C.ρ M.hMat
  let S₀ := Geometry.tr C.ι.symm (SUV K V B)
  let A₀ := Geometry.tr C.ι.symm (GammaUV K V B)
  have hs0_eq : genGroup s0Gens = S₀ := ((unitaryS0Gens?_spec C hk hζ0 hζ).2 s0Gens hs0).2 hPrimLit
  have hcos_sp := (unitaryCosets?_spec C hes hu0_norm hu0_gen).2 rc cosetsA0 hcos
  have hOrig0 : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  have hVT_le : genGroup M.gensV ≤ GalLab f ℓ := valid_vTrans_le hV
  have hS0_le : genGroup s0Gens ≤ GalLab f ℓ := by
    rw [hs0_eq]; rintro x ⟨y, hy, rfl⟩
    obtain ⟨g, hg1, hgy⟩ := (C.hSU hy).1
    have : C.ι.symm.permCongr y = g := by rw [← hgy]; ext z; simp
    exact this ▸ hg1
  have hA0_fix : ∀ g ∈ A₀, g M.origin = M.origin := fun g ⟨y, hy, hyeq⟩ => by
    have hy0 : y 0 = 0 := GammaL_map_zero K V hy.1
    rw [← hyeq]; change C.ι.symm (y (C.ι M.origin)) = M.origin
    rw [hOrig0, hy0, ← hOrig0, C.ι.symm_apply_apply]
  have hG0_le : ∀ g ∈ GalLab f ℓ, g M.origin = M.origin → g ∈ A₀ := fun g hg_gal hgf => by
    have hg0 : C.ι.permCongr g ∈ Geometry.tr C.ι (GalLab f ℓ) ⊓ stabilizer (Perm V) (0 : V) :=
      ⟨⟨g, hg_gal, rfl⟩, by change C.ι (g (C.ι.symm 0)) = 0; rw [← hOrig0, C.ι.symm_apply_apply, hgf]⟩
    exact ⟨C.ι.permCongr g, C.hGam hg0, by ext x; simp⟩
  have hnorm : ∀ g ∈ A₀, ∀ s ∈ genGroup s0Gens, g * s * g⁻¹ ∈ genGroup s0Gens := fun g hg s hs => by
    obtain ⟨g', hg', hgeq⟩ := hg; rw [hs0_eq] at hs ⊢; obtain ⟨s', hs', hseq⟩ := hs
    rw [← hgeq, ← hseq, ← map_inv, ← map_mul, ← map_mul]
    exact ⟨g' * s' * g'⁻¹, (normal_GammaUV_SUV (by have := C.ha14; omega) B).conj_mem ⟨s', GUV_le_GammaUV B hs'.1⟩ hs' ⟨g', hg'⟩, rfl⟩
  exact ⟨hg, hVT_le, fun v => by rw [C.hGensV]; exact tr_vTrans_trans C.ι hOrig0 v, hS0_le,
    fun s hs => hA0_fix s (by rw [hs0_eq] at hs; obtain ⟨y, hy, rfl⟩ := hs; exact ⟨y, GUV_le_GammaUV B hy.1, rfl⟩),
    hA0_fix, hG0_le, hnorm, hcos_sp.1, hcos_sp.2.1,
    fun g hg => by obtain ⟨c, hc, s, hs, rfl⟩ := hcos_sp.2.2.2.2.1 g hg; exact ⟨c, hc, s, by show s ∈ genGroup s0Gens; rw [hs0_eq]; exact hs, rfl⟩,
    fun i j s hs => hcos_sp.2.2.2.2.2.1 i j s (by change s ∈ S₀; rw [← hs0_eq]; exact hs), hE0_inv⟩

lemma unitary_E_mult_inv {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : UnitaryCtx ℓ M) (hk : M.kind = .unitary) (ws : List (ℤ × (Fin 2 → Fin f.natDegree)))
    {Q : SLP f.natDegree} (hQ : Q ∈ (formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1)
    {s : Perm (Fin f.natDegree)} (hs : s ∈ Geometry.tr C.ι.symm (SUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (hermFormOfMat C.σ C.ρ M.hMat)))
    (x : Fin f.natDegree → ℂ) : Q.eval (x ∘ ⇑s) = Q.eval x := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hQ
  rw [formFamAndPairs_eq] at hp
  obtain ⟨A, hA, hB⟩ := List.mem_flatMap.1 hp
  obtain ⟨B, _, hif⟩ := List.mem_filterMap.1 hB
  split_ifs at hif; cases hif
  obtain ⟨c₁, _, rfl⟩ := List.mem_map.1 hA
  obtain ⟨s', hs', rfl⟩ := hs
  have hs'_g : s' ∈ GammaUV _ _ (hermFormOfMat C.σ C.ρ M.hMat) := GUV_le_GammaUV _ hs'.1
  obtain ⟨⟨L, v, hL⟩, _, _, _, _, _⟩ := hs'_g
  have hOrig0 : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  have h_bij : ∀ u : Fin 2 → Fin f.natDegree,
      u ∈ formBucket M M.origin c₁ ↔ (fun j => (C.ι.symm.permCongr s') (u j)) ∈ formBucket M M.origin c₁ := by
    intro u; rw [mem_formBucket_unitary C hk M.origin c₁ u, mem_formBucket_unitary C hk M.origin c₁]
    dsimp only
    have hdiff : ∀ z : Fin f.natDegree, C.ι (C.ι.symm.permCongr s' z) - C.ι M.origin = s' (C.ι z - C.ι M.origin) := fun z => by
      rw [hOrig0, sub_zero, sub_zero, Equiv.permCongr_apply, Equiv.symm_symm, C.ι.apply_symm_apply]
    obtain ⟨L', rfl, hBL'⟩ := hs'.1
    simp only [hdiff, LinearEquiv.coe_toEquiv, hBL']
  exact eval_relabel_combo_of_bij ws (formBucket_nodup M M.origin c₁) (formBucket_nodup M M.origin c₁) _ h_bij x

lemma orth_E_mult_inv {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : OrthCtx ℓ M) (hk : M.kind = .orth) (ws : List (ℤ × (Fin 2 → Fin f.natDegree)))
    {Q : SLP f.natDegree} (hQ : Q ∈ (formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1)
    {s : Perm (Fin f.natDegree)} (hs : s ∈ Geometry.tr C.ι.symm (OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat)))
    (x : Fin f.natDegree → ℂ) : Q.eval (x ∘ ⇑s) = Q.eval x := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hQ
  rw [formFamAndPairs_eq] at hp
  obtain ⟨A, hA, hB⟩ := List.mem_flatMap.1 hp
  obtain ⟨B, _, hif⟩ := List.mem_filterMap.1 hB
  split_ifs at hif; cases hif
  obtain ⟨c₁, _, rfl⟩ := List.mem_map.1 hA
  obtain ⟨s', hs', rfl⟩ := hs
  have hs'_g := OmegaV_le_GOV _ hs'
  obtain ⟨L', rfl, hQL'⟩ := hs'_g
  have hOrig0 : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  have hB_eq : ∀ u v : Fin M.a0 → GaloisField M.p M.fDeg,
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (L' u) (L' v) =
        QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) u v := fun u v => by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← L'.map_add, hQL']
  have h_bij : ∀ u : Fin 2 → Fin f.natDegree,
      u ∈ formBucket M M.origin c₁ ↔ (fun j => (C.ι.symm.permCongr L'.toEquiv) (u j)) ∈ formBucket M M.origin c₁ := by
    intro u; rw [mem_formBucket_orth C hk M.origin c₁ u, mem_formBucket_orth C hk M.origin c₁]
    have hdiff : ∀ z : Fin f.natDegree, C.ι (C.ι.symm.permCongr L'.toEquiv z) - C.ι M.origin = L' (C.ι z - C.ι M.origin) := fun z => by
      rw [hOrig0, sub_zero, sub_zero, Equiv.permCongr_apply, C.ι.apply_symm_apply]; rfl
    simp only [hdiff, hQL', hB_eq]
  exact eval_relabel_combo_of_bij ws (formBucket_nodup M M.origin c₁) (formBucket_nodup M M.origin c₁) _ h_bij x

lemma fTheta_slv_inv {n q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    (M : F3ClB1Model n) (hqa : M.q = q) (ha2 : 2 ≤ M.a0) (hq3 : 3 ≤ M.q)
    (ρ : Fin M.q ≃ GaloisField p fDeg) (h0 : ρ M.ops.zero = 0) (h1 : ρ M.ops.one = 1)
    (hadd : ∀ x y, ρ (M.ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y)
    (ι : Fin n ≃ (Fin M.a0 → GaloisField p fDeg))
    (hι : ∀ x j, ι x j = ρ (M.coord x j)) (hUn : ∀ v, M.uncoord v = ι.symm (vecOf ρ v))
    {ζ : Fin M.q} (hζ0 : ρ ζ ≠ 0) (hζ : ∀ x : GaloisField p fDeg, x ≠ 0 → ∃ k < M.q - 1, (ρ ζ) ^ k = x)
    {O : GOracle} (u : ℕ) {Q : SLP n}
    (hQ : Q ∈ (fThetaCycSLPP n (M.q - 1) ((projLineReps M ζ).map Prod.snd) u).run O)
    {s : Perm (Fin n)} (hs : s ∈ Geometry.tr ι.symm (SLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg)))
    (x : Fin n → ℂ) : Q.eval (x ∘ ⇑s) = Q.eval x := by
  obtain ⟨χ, hcyc, _⟩ := projLineReps_cocycle hf hq M hqa ha2 hq3 ρ h0 h1 hadd hmul ι hι hUn hζ0 hζ
  obtain ⟨s', hs', rfl⟩ := hs
  exact fThetaCycSLPP_inv_of_chi_eq_one hf hq M hqa hq3 ρ h0 h1 hmul ι hι hUn hζ0 hζ O u hcyc
    ⟨s', SLV_le_GLV _ _ hs'⟩ (projLineReps_cocycle_slv_triv hf hq M hqa ha2 hq3 χ hs') Q hQ x


lemma find_and_solve_cost_le {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {B_cos B_s0 B_eb B_ub : ℕ → ℕ}
    (hB_cos : PolyB B_cos) (hB_s0 : PolyB B_s0) (hB_eb : PolyB B_eb) (hB_ub : PolyB B_ub) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree) (q : ℕ) (hq : 2 ≤ q)
      (linesPV : List (List (Fin f.natDegree))) (hlen : ∀ P ∈ linesPV, P.length = q - 1)
      (vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree)))
      (E_base : List (SLP f.natDegree)) (uBound : ℕ),
      f.natDegree ≤ inSize f a → q ≤ inSize f a → linesPV.length ≤ inSize f a →
      vTransGens.length ≤ inSize f a ^ 2 → cosetsA0.length ≤ B_cos (inSize f a) →
      s0Gens.length ≤ B_s0 (inSize f a) →
      E_base.length + (E_base.map slpMeasure).sum ≤ B_eb (inSize f a) →
      uBound ≤ B_ub (inSize f a) →
      ((findFThetaU_P f a q linesPV cosetsA0 E_base uBound).bind fun r =>
        match r with
        | none => pure none
        | some E0 => solveAffineOuterK0P f a orig vTransGens s0Gens cosetsA0 E0).cost O ≤
        K * (inSize f a + 2) ^ K := by
  obtain ⟨Kf, hKf⟩ := findFThetaU_P_cost hO hA
  obtain ⟨Ks, hKs⟩ := solveAffineOuterK0P_cost hO hA
  let BX : ℕ → ℕ := fun X => X + X + X + X + B_cos X + B_eb X + B_ub X
  have hBX : PolyB BX := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) polyB_id)
    hB_cos) hB_eb) hB_ub
  let BF : ℕ → ℕ := fun X => Kf * (BX X + 2) ^ Kf
  have hBF : PolyB BF := polyB_mul (polyB_const Kf) (polyB_pow (polyB_add hBX (polyB_const 2)) Kf)
  let Btot : ℕ → ℕ := fun X =>
    BF X + Ks * (X + X + X ^ 2 + B_s0 X + B_cos X + BF X + 2) ^ Ks
  have hBtot : PolyB Btot := polyB_add hBF (polyB_mul (polyB_const Ks)
    (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id)
      (polyB_pow polyB_id 2)) hB_s0) hB_cos) hBF) (polyB_const 2)) Ks))
  obtain ⟨K, hK⟩ := hBtot
  refine ⟨K, fun f a orig q hq linesPV hlen vTransGens s0Gens cosetsA0 E_base uBound
      hdeg hq_le hlines_le hv_le hcos_le hs0_le heb_le hub_le => ?_⟩
  set X := inSize f a
  have hfind := hKf f a q hq linesPV hlen cosetsA0 E_base uBound
  have hBX_arg : f.natDegree + X + q + linesPV.length + cosetsA0.length +
      E_base.length + (E_base.map slpMeasure).sum + uBound ≤ BX X := by
    dsimp [BX]; omega
  have hf_c : (findFThetaU_P f a q linesPV cosetsA0 E_base uBound).cost O ≤ BF X :=
    hfind.1.trans (Nat.mul_le_mul_left Kf (Nat.pow_le_pow_left (by omega) Kf))
  change ((findFThetaU_P f a q linesPV cosetsA0 E_base uBound).bind fun r =>
      match r with
      | none => pure none
      | some E0 => solveAffineOuterK0P f a orig vTransGens s0Gens cosetsA0 E0).cost O ≤ _
  erw [Prog.cost_bind]
  refine (Nat.add_le_add hf_c ?_).trans (hK X)
  cases hfr : (findFThetaU_P f a q linesPV cosetsA0 E_base uBound).run O with
  | none => simp [Prog.cost_pure']
  | some E0 =>
    have hE0_m : E0.length + (E0.map slpMeasure).sum ≤ BF X :=
      (hfind.2 E0 hfr).trans (Nat.mul_le_mul_left Kf (Nat.pow_le_pow_left (by omega) Kf))
    have hsol := hKs f a orig vTransGens s0Gens cosetsA0 E0
    have hs_arg : f.natDegree + X + vTransGens.length + s0Gens.length + cosetsA0.length +
        E0.length + (E0.map slpMeasure).sum + 2 ≤ X + X + X ^ 2 + B_s0 X + B_cos X + BF X + 2 := by
      have hv2 : vTransGens.length ≤ X ^ 2 := hv_le
      omega
    exact hsol.trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left hs_arg Ks))


lemma orthOdd_affine_spec (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) [Fact M.p.Prime] (C : OrthCtx ℓ M) (hk : M.kind = .orth)
    (hp2 : M.p ≠ 2) {δ₀ : Fin M.q} (hδ₀ : C.ρ δ₀ ≠ 0 ∧ ¬ IsSquare (C.ρ δ₀))
    {es : List (Fin M.a0 → Fin M.q)} {d : Fin M.q} (hes : orthOddOrthoBasis? M δ₀ = some (es, d))
    {ζ : Fin M.q} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.fDeg, x ≠ 0 → ∃ k < M.q - 1, (C.ρ ζ) ^ k = x)
    {addNegI : Bool}
    (hAdd : addNegI = true → ((scalarHom (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (-1) : GammaL _ _) : Perm _) ∈
      OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))
    (hNegI : ((scalarHom (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (-1) : GammaL _ _) : Perm _) ∈
      OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat) → addNegI = true ∨ M.p = 2)
    {s0Gens rc : List (Perm (Fin f.natDegree))} {gSO : Perm (Fin f.natDegree)} {cosetsA0 : List (Perm (Fin f.natDegree))}
    (hs0 : orthS0Gens? M ζ addNegI = some s0Gens)
    (hcos : orthOddCosets? M es d δ₀ = some (rc, gSO, cosetsA0))
    {E0 : List (SLP f.natDegree)}
    (hE0_inv : ∀ Q ∈ E0, ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x) :
    AffineOuterSpec f a ℓ M.origin M.gensV s0Gens cosetsA0 E0
      (Geometry.tr C.ι.symm (GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))) := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  let S₀ := Geometry.tr C.ι.symm (OmegaV K V Q)
  let A₀ := Geometry.tr C.ι.symm (GammaOV K V Q)
  have hs0_eq : genGroup s0Gens = S₀ := ((orthS0Gens?_spec C hk hζ0 hζ addNegI hAdd hNegI).2 s0Gens hs0) hPrimLit
  have hcos_sp := (orthOddCosets?_spec C hp2 hPrimLit es d δ₀ hδ₀ hes).2 rc gSO cosetsA0 hcos
  have hOrig0 : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  have hVT_le : genGroup M.gensV ≤ GalLab f ℓ := valid_vTrans_le hV
  have hS0_le : genGroup s0Gens ≤ GalLab f ℓ := by
    rw [hs0_eq]; rintro x ⟨y, hy, rfl⟩
    obtain ⟨g, hg1, hgy⟩ := (C.hOm hy).1
    have : C.ι.symm.permCongr y = g := by rw [← hgy]; ext z; simp
    exact this ▸ hg1
  have hA0_fix : ∀ g ∈ A₀, g M.origin = M.origin := fun g ⟨y, hy, hyeq⟩ => by
    have hy0 : y 0 = 0 := GammaL_map_zero K V hy.1
    rw [← hyeq]; change C.ι.symm (y (C.ι M.origin)) = M.origin
    rw [hOrig0, hy0, ← hOrig0, C.ι.symm_apply_apply]
  have hG0_le : ∀ g ∈ GalLab f ℓ, g M.origin = M.origin → g ∈ A₀ := fun g hg_gal hgf => by
    have hg0 : C.ι.permCongr g ∈ Geometry.tr C.ι (GalLab f ℓ) ⊓ stabilizer (Perm V) (0 : V) :=
      ⟨⟨g, hg_gal, rfl⟩, by change C.ι (g (C.ι.symm 0)) = 0; rw [← hOrig0, C.ι.symm_apply_apply, hgf]⟩
    exact ⟨C.ι.permCongr g, C.hGam hg0, by ext x; simp⟩
  have hnorm : ∀ g ∈ A₀, ∀ s ∈ genGroup s0Gens, g * s * g⁻¹ ∈ genGroup s0Gens := fun g hg s hs => by
    obtain ⟨g', hg', hgeq⟩ := hg; rw [hs0_eq] at hs ⊢; obtain ⟨s', hs', hseq⟩ := hs
    rw [← hgeq, ← hseq, ← map_inv, ← map_mul, ← map_mul]
    exact ⟨g' * s' * g'⁻¹, (normal_GammaOV_OmegaV (by have := C.ha15; omega) Q).conj_mem
      ⟨s', GOV_le_GammaOV Q (OmegaV_le_GOV Q hs')⟩ hs' ⟨g', hg'⟩, rfl⟩
  exact ⟨hg, hVT_le, fun v => by rw [C.hGensV]; exact tr_vTrans_trans C.ι hOrig0 v, hS0_le,
    fun s hs => hA0_fix s (by rw [hs0_eq] at hs; obtain ⟨y, hy, rfl⟩ := hs; exact ⟨y, GOV_le_GammaOV Q (OmegaV_le_GOV Q hy), rfl⟩),
    hA0_fix, hG0_le, hnorm, hcos_sp.2.2.2.1, hcos_sp.2.2.2.2.2.1,
    fun g hg => by obtain ⟨c, hc, s, hs, rfl⟩ := hcos_sp.2.2.2.2.2.2.2.1 g hg; exact ⟨c, hc, s, by show s ∈ genGroup s0Gens; rw [hs0_eq]; exact hs, rfl⟩,
    fun i j s hs => hcos_sp.2.2.2.2.2.2.2.2.1 i j s (by change s ∈ S₀; rw [← hs0_eq]; exact hs), hE0_inv⟩

lemma orthOdd_even_dSLP_props {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : OrthCtx ℓ M) (hp2 : M.p ≠ 2) (ha_even : M.a0 % 2 = 0)
    {δ₀ : Fin M.q} (hδ₀ : C.ρ δ₀ ≠ 0 ∧ ¬ IsSquare (C.ρ δ₀))
    {gSO : Perm (Fin f.natDegree)} {e0 w : Fin M.a0 → GaloisField M.p M.fDeg}
    (he0 : quadFormOfMat C.ρ M.qMat e0 = 1) (hw : quadFormOfMat C.ρ M.qMat w = C.ρ δ₀)
    (hgSO : C.ι.permCongr gSO = (reflV (quadFormOfMat C.ρ M.qMat) e0 (he0 ▸ one_ne_zero)).toEquiv *
      (reflV (quadFormOfMat C.ρ M.qMat) w (hw ▸ hδ₀.1)).toEquiv) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    let pts := (List.finRange f.natDegree).filter fun x => evalQuadMat M.ops M.a0 M.qMat (M.coord x) == M.ops.one
    let dSLP := vandermondeListSLP pts
    (∀ s ∈ Geometry.tr C.ι.symm (OmegaV K V Q), ∀ x : Fin f.natDegree → ℂ, dSLP.eval (x ∘ ⇑s) = dSLP.eval x) ∧
    (∀ x : Fin f.natDegree → ℂ, dSLP.eval (x ∘ ⇑gSO) = -dSLP.eval x) ∧
    (∀ σ : Perm (Fin f.natDegree), dSLP.eval (fun i => (ℓ (σ i) : ℂ)) ≠ 0) := by
  classical
  intro K V Q pts dSLP
  letI : Fintype K := Fintype.ofFinite K
  have hpts_nd : pts.Nodup := (List.nodup_finRange f.natDegree).filter _
  have hpts_iff : ∀ z, z ∈ pts ↔ Q (C.ι z) = 1 := fun z => by
    simp only [pts, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
    constructor
    · intro h
      have h1 := congrArg C.ρ h; rw [C.h1, evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat] at h1
      have hvec : (fun i => C.ρ (M.coord z i)) = C.ι z := funext fun j => (C.hι z j).symm
      rwa [hvec] at h1
    · intro h
      apply C.ρ.injective; rw [C.h1, evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat]
      have hvec : (fun i => C.ρ (M.coord z i)) = C.ι z := funext fun j => (C.hι z j).symm
      rwa [hvec]
  let S₁ : Finset V := Finset.univ.filter fun v => Q v = 1
  have hS₁ : ∀ v, v ∈ S₁ ↔ Q v = 1 := fun v => by simp [S₁]
  let eS : Fin pts.length ≃ S₁ :=
    { toFun := fun i => ⟨C.ι (pts[i.1]'i.2), (hS₁ _).2 ((hpts_iff _).1 (List.getElem_mem i.2))⟩
      invFun := fun v =>
        let x := C.ι.symm v.1
        have hx : x ∈ pts := (hpts_iff x).2 (by simpa [x] using (hS₁ v.1).1 v.2)
        let k := Classical.choose (List.mem_iff_getElem.1 hx)
        ⟨k, (Classical.choose_spec (List.mem_iff_getElem.1 hx)).1⟩
      left_inv := fun i => by
        dsimp only; ext
        let hx : C.ι.symm (C.ι (pts[i.1]'i.2)) ∈ pts := by simp [List.getElem_mem i.2]
        have hspec := Classical.choose_spec (List.mem_iff_getElem.1 hx)
        have heq : pts[Classical.choose (List.mem_iff_getElem.1 hx)]'hspec.1 = pts[i.1]'i.2 := by
          simpa using hspec.2
        exact hpts_nd.getElem_inj_iff.1 heq
      right_inv := fun v => by
        dsimp only; ext j
        let hx : C.ι.symm v.1 ∈ pts := (hpts_iff _).2 (by simpa using (hS₁ v.1).1 v.2)
        have hspec := Classical.choose_spec (List.mem_iff_getElem.1 hx)
        change C.ι (pts[Classical.choose (List.mem_iff_getElem.1 hx)]'hspec.1) j = v.1 j
        rw [hspec.2]; simp }
  let actS : GOV K V Q →* Perm S₁ :=
    { toFun := fun g =>
        { toFun := fun v => ⟨g.1 v.1, (hS₁ _).2 (by obtain ⟨L, hL, hQL⟩ := g.2; rw [hL]; change Q (L v.1) = 1; rw [hQL]; exact (hS₁ v.1).1 v.2)⟩
          invFun := fun v => ⟨g.1.symm v.1, (hS₁ _).2 (by obtain ⟨L, hL, hQL⟩ := g.2; have h := hQL (L.symm v.1); simp only [LinearEquiv.apply_symm_apply] at h; rw [show (g.1.symm : Perm V) = L.symm.toEquiv from by rw [hL]; rfl]; change Q (L.symm v.1) = 1; rw [← h]; exact (hS₁ v.1).1 v.2)⟩
          left_inv := fun v => Subtype.ext (g.1.symm_apply_apply v.1)
          right_inv := fun v => Subtype.ext (g.1.apply_symm_apply v.1) }
      map_one' := Equiv.ext fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext rfl }
  have hact_match : ∀ (g : GOV K V Q) (i : Fin pts.length),
      C.ι.symm.permCongr g.1 (pts[i.1]'i.2) = pts[(eS.symm.permCongr (actS g) i).1]'(eS.symm.permCongr (actS g) i).2 := fun g i => by
    have h1 := congrArg (fun v : S₁ => C.ι.symm v.1) (eS.apply_symm_apply (actS g (eS i)))
    dsimp only [eS, actS] at h1 ⊢
    simpa [Equiv.permCongr_apply] using h1.symm
  refine ⟨fun s hs x => ?_, fun x => ?_, fun σ => ?_⟩
  · obtain ⟨s', hs', hseq⟩ := hs
    rw [← hseq]
    let gG : GOV K V Q := ⟨s', OmegaV_le_GOV Q hs'⟩
    have h1 := vandermondeListSLP_perm x (C.ι.symm.permCongr s') (eS.symm.permCongr (actS gG)) (hact_match gG)
    have hsign : (eS.symm.permCongr (actS gG)).sign = 1 := by
      rw [Equiv.Perm.sign_permCongr]
      exact omegaV_act_sign_one (actS.comp (Subgroup.inclusion (inf_le_left : SOV K V Q ≤ GOV K V Q))) hs'
    dsimp only [dSLP]
    change (vandermondeListSLP pts).eval (x ∘ ⇑(C.ι.symm.permCongr s')) = (vandermondeListSLP pts).eval x
    rw [h1, hsign]; simp
  · have hgG : C.ι.permCongr gSO ∈ GOV K V Q := by
      rw [hgSO]; exact (GOV K V Q).mul_mem ⟨reflV Q e0 _, rfl, reflV_Q Q e0 _⟩ ⟨reflV Q w _, rfl, reflV_Q Q w _⟩
    let gG : GOV K V Q := ⟨C.ι.permCongr gSO, hgG⟩
    have h1 := vandermondeListSLP_perm x gSO (eS.symm.permCongr (actS gG)) (fun i => by
      have := hact_match gG i; simpa [gG] using this)
    have hsign : (eS.symm.permCongr (actS gG)).sign = -1 := by
      rw [Equiv.Perm.sign_permCongr]
      let σe := actS ⟨(reflV Q e0 (he0 ▸ one_ne_zero)).toEquiv, ⟨reflV Q e0 _, rfl, reflV_Q Q e0 _⟩⟩
      let σw := actS ⟨(reflV Q w (hw ▸ hδ₀.1)).toEquiv, ⟨reflV Q w _, rfl, reflV_Q Q w _⟩⟩
      have hmul : actS gG = σe * σw := Equiv.ext fun v => Subtype.ext (congrArg (fun p : Perm V => p v.1) hgSO)
      rw [hmul]
      exact orthOdd_parity_even C.hfDeg C.hq hp2 (by have := C.ha15; omega) ha_even Q C.hQnd he0 (hw ▸ hδ₀.1) (hw ▸ hδ₀.2) hS₁ (fun _ => rfl) (fun _ => rfl)
    dsimp only [dSLP]; rw [h1, hsign]; simp
  · exact vandermondeListSLP_ne_zero hpts_nd (fun i j hij => σ.injective (ℓ.injective (Subtype.ext hij)))

lemma orthOdd_odd_dSLP_props {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [Fact M.p.Prime] (C : OrthCtx ℓ M) (hk : M.kind = .orth) (hp2 : M.p ≠ 2) (ha_odd : M.a0 % 2 = 1)
    {δ₀ : Fin M.q} (hδ₀ : C.ρ δ₀ ≠ 0 ∧ ¬ IsSquare (C.ρ δ₀))
    {ζ : Fin M.q} (hζ0 : C.ρ ζ ≠ 0) (hζ : ∀ x : GaloisField M.p M.fDeg, x ≠ 0 → ∃ k < M.q - 1, (C.ρ ζ) ^ k = x)
    {gSO : Perm (Fin f.natDegree)} {e0 w : Fin M.a0 → GaloisField M.p M.fDeg}
    (he0 : quadFormOfMat C.ρ M.qMat e0 = 1) (hw : quadFormOfMat C.ρ M.qMat w = C.ρ δ₀)
    (hgSO : C.ι.permCongr gSO = (reflV (quadFormOfMat C.ρ M.qMat) e0 (he0 ▸ one_ne_zero)).toEquiv *
      (reflV (quadFormOfMat C.ρ M.qMat) w (hw ▸ hδ₀.1)).toEquiv) :
    let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
    let sLines := (singLineReps M ζ).map Prod.snd
    (∀ (u₀ : ℕ), ∀ s ∈ Geometry.tr C.ι.symm (OmegaV K V Q), ∀ x : Fin f.natDegree → ℂ,
      (deltaProjSLP u₀ sLines).eval (x ∘ ⇑s) = (deltaProjSLP u₀ sLines).eval x) ∧
    (∀ (u₀ : ℕ), ∀ g ∈ Geometry.tr C.ι.symm (GammaOV K V Q), ∀ x : Fin f.natDegree → ℂ,
      (deltaProjSLP u₀ sLines).eval (x ∘ ⇑g) = (deltaProjSLP u₀ sLines).eval x ∨
      (deltaProjSLP u₀ sLines).eval (x ∘ ⇑g) = -(deltaProjSLP u₀ sLines).eval x) ∧
    (∀ (u₀ : ℕ) (x : Fin f.natDegree → ℂ),
      (deltaProjSLP u₀ sLines).eval (x ∘ ⇑gSO) = -(deltaProjSLP u₀ sLines).eval x) ∧
    (∃ u₀ ∈ List.range (sLines.length * sLines.length * M.q + 1),
      (deltaProjSLP u₀ sLines).eval (fun i => (ℓ i : ℂ)) ≠ 0) := by
  classical
  intro K V Q sLines
  have hps := projLineReps_spec C.hfDeg C.hq M rfl C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn hζ0 hζ
  have hs_nd : ((singLineReps M ζ).map Prod.fst).Nodup :=
    hps.1.sublist (List.Sublist.map Prod.fst List.filter_sublist)
  have hs_ne : ∀ (s : Fin M.a0 → Fin M.q) (pts : List (Fin f.natDegree)), (s, pts) ∈ singLineReps M ζ →
      vecOf C.ρ s ≠ 0 ∧ Q (vecOf C.ρ s) = 0 ∧ pts.length = M.q - 1 ∧ pts.Nodup ∧
      ∀ (k : Fin (M.q - 1)) (hk' : k.1 < pts.length), pts[k.1]'hk' = C.ι.symm ((C.ρ ζ) ^ k.1 • vecOf C.ρ s) := fun s pts h => by
    unfold singLineReps at h; rw [hk, List.mem_filter] at h
    have hp := hps.2.1 s pts h.1
    have hQs : Q (vecOf C.ρ s) = 0 := by
      have hb := congrArg C.ρ (beq_iff_eq.1 h.2); rwa [C.h0, evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat] at hb
    exact ⟨hp.1, hQs, hp.2⟩
  have hs_uniq : ∀ v : V, v ≠ 0 → Q v = 0 →
      ∃! sp, sp ∈ singLineReps M ζ ∧ ∃ c : K, c ≠ 0 ∧ v = c • vecOf C.ρ sp.1 := fun v hv0 hQv => by
    obtain ⟨sp, ⟨hsp, c, hc0, heq⟩, huniq⟩ := hps.2.2 v hv0
    have hsp_sing : sp ∈ singLineReps M ζ := by
      unfold singLineReps; rw [hk, List.mem_filter]; refine ⟨hsp, beq_iff_eq.2 (C.ρ.injective ?_)⟩
      rw [C.h0, evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat]
      have h1 : Q (c • vecOf C.ρ sp.1) = 0 := heq ▸ hQv
      rw [Q.map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hc0 hc0)
    exact ⟨sp, ⟨hsp_sing, c, hc0, heq⟩, fun sp' ⟨hsp', hrest⟩ => huniq sp' ⟨(by unfold singLineReps at hsp'; rw [hk, List.mem_filter] at hsp'; exact hsp'.1), hrest⟩⟩
  have hq2 : 2 ≤ M.q := by rw [C.hq]; exact Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : M.p.Prime).one_lt (by have := C.hfDeg; omega))
  have hsLines_disj : ∀ a b : Fin sLines.length, a ≠ b → ∃ v ∈ sLines[a.1]'a.2, v ∉ sLines[b.1]'b.2 := fun a b hab => by
    have ha_len' : a.1 < (singLineReps M ζ).length := by simpa [sLines] using a.2
    have hb_len' : b.1 < (singLineReps M ζ).length := by simpa [sLines] using b.2
    obtain ⟨hva, _, hpa_len, _, hpa_pt⟩ := hs_ne _ _ (List.getElem_mem ha_len')
    have h0lt : 0 < (singLineReps M ζ)[a.1].2.length := hpa_len.symm ▸ (by omega : 0 < M.q - 1)
    refine ⟨((singLineReps M ζ)[a.1]'ha_len').2[0]'h0lt, by simpa [sLines] using List.getElem_mem h0lt, fun hmem => ?_⟩
    have hmem' : ((singLineReps M ζ)[a.1]'ha_len').2[0]'h0lt ∈ ((singLineReps M ζ)[b.1]'hb_len').2 := by simpa [sLines] using hmem
    obtain ⟨k, hk_lt, hkb⟩ := List.getElem_of_mem hmem'
    have hpb := hs_ne _ _ (List.getElem_mem hb_len')
    have hpt1 := hpa_pt ⟨0, by omega⟩ h0lt
    have hpt2 := hpb.2.2.2.2 ⟨k, by rw [← hpb.2.2.1]; exact hk_lt⟩ hk_lt
    have hveq : vecOf C.ρ ((singLineReps M ζ).get ⟨a.1, ha_len'⟩).1 =
        (C.ρ ζ) ^ k • vecOf C.ρ ((singLineReps M ζ).get ⟨b.1, hb_len'⟩).1 := by
      apply C.ι.symm.injective; simpa [List.get_eq_getElem] using hpt1.symm.trans (hkb.symm.trans hpt2)
    have hsp_eq := (hs_uniq _ hva (hs_ne _ _ (List.getElem_mem ha_len')).2.1).unique
      ⟨List.getElem_mem ha_len', 1, one_ne_zero, (one_smul _ _).symm⟩
      ⟨List.getElem_mem hb_len', (C.ρ ζ) ^ k, pow_ne_zero _ hζ0, hveq⟩
    have hfst : (List.map Prod.fst (singLineReps M ζ))[a.1]'(by simpa using ha_len') =
        (List.map Prod.fst (singLineReps M ζ))[b.1]'(by simpa using hb_len') := by
      simp only [List.getElem_map]; exact congrArg Prod.fst hsp_eq
    exact hab (Fin.ext (hs_nd.getElem_inj_iff.1 hfst))
  have hstepG : ∀ (g : GammaOV K V Q) (a : Fin sLines.length), ∃! b : Fin sLines.length,
      (sLines[a.1]'a.2 |>.map ⇑(C.ι.symm.permCongr g.1)).Perm (sLines[b.1]'b.2) := fun g a => by
    have ha_len' : a.1 < (singLineReps M ζ).length := by simpa [sLines] using a.2
    obtain ⟨hsa0, hQsa, hpa_len, hpa_nd, hpa_pt⟩ := hs_ne _ _ (List.getElem_mem ha_len')
    obtain ⟨hg1, σ', c', hc'0, hsm, hgQ⟩ := g.2
    haveI : Nonempty (Fin M.a0) := ⟨⟨0, by have := C.ha15; omega⟩⟩
    have hg0 : g.1 (vecOf C.ρ ((singLineReps M ζ)[a.1]'ha_len').1) ≠ 0 :=
      GammaL_apply_ne_zero (g := ⟨g.1, hg1⟩) hsa0
    have hQg0 : Q (g.1 (vecOf C.ρ ((singLineReps M ζ)[a.1]'ha_len').1)) = 0 := by
      simp only [List.get_eq_getElem] at hQsa
      rw [hgQ, hQsa, map_zero, mul_zero]
    obtain ⟨sp, ⟨hsp, d, hd0, hdeq⟩, _⟩ := hs_uniq _ hg0 hQg0
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hsp
    have hb_len : b < sLines.length := by simpa [sLines] using hb
    have hpb := hs_ne _ _ (List.getElem_mem hb)
    have hg_smul : ∀ (r : K) (v : V), g.1 (r • v) = σ' r • g.1 v := hsm
    have hperm : (sLines[a.1]'a.2 |>.map ⇑(C.ι.symm.permCongr g.1)).Perm (sLines[b]'hb_len) := by
      have hpa_nd' : (sLines[a.1]'a.2).Nodup := by simpa [sLines, List.get_eq_getElem] using hpa_nd
      have hpb_nd' : (sLines[b]'hb_len).Nodup := by simpa [sLines, List.get_eq_getElem] using hpb.2.2.2.1
      refine List.perm_of_nodup_nodup_toFinset_eq (hpa_nd'.map (C.ι.symm.permCongr g.1).injective) hpb_nd' ?_
      have hlen_eq : (sLines[a.1]'a.2 |>.map ⇑(C.ι.symm.permCongr g.1)).length = (sLines[b]'hb_len).length := by
        simpa [sLines] using hpa_len.trans hpb.2.2.1.symm
      ext y; simp only [List.mem_toFinset, List.mem_map]
      have hsub : ∀ z ∈ sLines[a.1]'a.2, C.ι.symm.permCongr g.1 z ∈ sLines[b]'hb_len := fun z hz => by
        have hz' : z ∈ ((singLineReps M ζ)[a.1]'ha_len').2 := by simpa [sLines] using hz
        obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hz'
        have hpa_pt' := hpa_pt ⟨k, by rw [← hpa_len]; exact hk_lt⟩ hk_lt
        simp only [List.get_eq_getElem] at hpa_pt'
        rw [hpa_pt']
        have hnz : σ' ((C.ρ ζ) ^ k) * d ≠ 0 := mul_ne_zero (fun h => pow_ne_zero k hζ0 (σ'.injective (h.trans (map_zero σ').symm))) hd0
        obtain ⟨k', hk', hk'_eq⟩ := hζ _ hnz
        have hpb_len := hpb.2.2.1; simp only [List.get_eq_getElem] at hpb_len
        have hm := List.getElem_mem (show k' < (singLineReps M ζ)[b].2.length by rw [hpb_len]; exact hk')
        have hpb_pt' := hpb.2.2.2.2 ⟨k', hk'⟩ (by simpa [List.get_eq_getElem, hpb_len] using hk')
        simp only [List.get_eq_getElem] at hpb_pt'; rw [hpb_pt'] at hm
        have hpt_eq : C.ι.symm.permCongr g.1 (C.ι.symm ((C.ρ ζ) ^ k • vecOf C.ρ ((singLineReps M ζ)[a.1]'ha_len').1)) =
            C.ι.symm ((C.ρ ζ) ^ k' • vecOf C.ρ ((singLineReps M ζ)[b]'hb).1) := by
          simp only [Equiv.permCongr_apply, Equiv.symm_symm, C.ι.apply_symm_apply]
          rw [hg_smul, hdeq, smul_smul, hk'_eq]
        rw [hpt_eq]; simpa [sLines] using hm
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hsub z hz
      · intro hy
        have hcard : (sLines[a.1]'a.2 |>.map ⇑(C.ι.symm.permCongr g.1)).toFinset.card = (sLines[b]'hb_len).toFinset.card := by
          rw [List.toFinset_card_of_nodup (hpa_nd'.map (C.ι.symm.permCongr g.1).injective),
            List.toFinset_card_of_nodup hpb_nd', hlen_eq]
        have hsub_fs : (sLines[a.1]'a.2 |>.map ⇑(C.ι.symm.permCongr g.1)).toFinset ⊆ (sLines[b]'hb_len).toFinset := by
          intro w hw; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw); exact List.mem_toFinset.2 (hsub z hz)
        rw [← List.mem_toFinset, ← Finset.eq_of_subset_of_card_le hsub_fs hcard.ge, List.mem_toFinset] at hy
        exact List.mem_map.1 hy
    refine ⟨⟨b, hb_len⟩, hperm, fun b' hperm' => ?_⟩
    by_contra hne
    obtain ⟨v, hv1, hv2⟩ := hsLines_disj ⟨b, hb_len⟩ b' (Ne.symm hne)
    exact hv2 (hperm'.mem_iff.1 (hperm.mem_iff.2 hv1))
  let πHom : GammaOV K V Q →* Perm (Fin sLines.length) :=
    { toFun := fun g => Equiv.ofBijective (fun a => Classical.choose (hstepG g a).exists)
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun a₁ a₂ heq => by
          by_contra hne
          have h1 := Classical.choose_spec (hstepG g a₁).exists
          have h2 := Classical.choose_spec (hstepG g a₂).exists
          have heq'' : Classical.choose (hstepG g a₁).exists = Classical.choose (hstepG g a₂).exists := heq
          rw [heq''] at h1
          obtain ⟨v, hv1, hv2⟩ := hsLines_disj a₁ a₂ hne
          obtain ⟨z, hz, hz_eq⟩ := List.mem_map.1 (h2.mem_iff.2 (h1.mem_iff.1 (List.mem_map.2 ⟨v, hv1, rfl⟩)))
          exact hv2 (((C.ι.symm.permCongr g.1).injective hz_eq) ▸ hz), rfl⟩)
      map_one' := Equiv.ext fun a => by
        change Classical.choose (hstepG 1 a).exists = a
        have hrefl : ((sLines[a.1]'a.2).map ⇑(C.ι.symm.permCongr (1 : Perm V))).Perm (sLines[a.1]'a.2) := by
          have h1 : C.ι.symm.permCongr (1 : Perm V) = 1 := Equiv.ext fun z => by simp [Equiv.permCongr_apply]
          rw [h1]; simp [List.Perm.refl]
        exact (hstepG 1 a).unique (Classical.choose_spec (hstepG 1 a).exists) hrefl
      map_mul' := fun g₁ g₂ => Equiv.ext fun a => by
        let b2 := Classical.choose (hstepG g₂ a).exists
        let b1 := Classical.choose (hstepG g₁ b2).exists
        let b12 := Classical.choose (hstepG (g₁ * g₂) a).exists
        change b12 = b1
        have h2 : (sLines[a.1]'a.2 |>.map ⇑(C.ι.symm.permCongr g₂.1)).Perm (sLines[b2.1]'b2.2) := Classical.choose_spec (hstepG g₂ a).exists
        have h1 : (sLines[b2.1]'b2.2 |>.map ⇑(C.ι.symm.permCongr g₁.1)).Perm (sLines[b1.1]'b1.2) := Classical.choose_spec (hstepG g₁ b2).exists
        have h12 : (sLines[a.1]'a.2 |>.map ⇑(C.ι.symm.permCongr (g₁ * g₂).1)).Perm (sLines[b12.1]'b12.2) := Classical.choose_spec (hstepG (g₁ * g₂) a).exists
        have hmul : (sLines[a.1]'a.2 |>.map ⇑(C.ι.symm.permCongr (g₁ * g₂).1)).Perm (sLines[b1.1]'b1.2) := by
          rw [show C.ι.symm.permCongr (g₁ * g₂).1 = C.ι.symm.permCongr g₁.1 * C.ι.symm.permCongr g₂.1 from
            C.ι.symm.permCongrHom.map_mul g₁.1 g₂.1, Equiv.Perm.coe_mul, ← List.map_map]
          exact (h2.map ⇑(C.ι.symm.permCongr g₁.1)).trans h1
        exact (hstepG (g₁ * g₂) a).unique h12 hmul }
  have hπ_perm : ∀ (g : GammaOV K V Q) (a : Fin sLines.length),
      (sLines[a.1]'a.2 |>.map ⇑(C.ι.symm.permCongr g.1)).Perm (sLines[(πHom g a).1]'(πHom g a).2) := fun g a =>
    Classical.choose_spec (hstepG g a).exists
  refine ⟨fun u₀ s hs x => ?_, fun u₀ g hg x => ?_, fun u₀ x => ?_, ?_⟩
  · obtain ⟨s', hs', hseq⟩ := hs
    rw [← hseq]
    let gG : GammaOV K V Q := ⟨s', GOV_le_GammaOV Q (OmegaV_le_GOV Q hs')⟩
    have h1 := deltaProjSLP_perm u₀ x (C.ι.symm.permCongr s') (πHom gG) (hπ_perm gG)
    have hinc : SOV K V Q ≤ GammaOV K V Q := (inf_le_left : SOV K V Q ≤ GOV K V Q).trans (GOV_le_GammaOV Q)
    have hsign : (πHom gG).sign = 1 :=
      omegaV_act_sign_one (πHom.comp (Subgroup.inclusion hinc)) hs'
    change (deltaProjSLP u₀ sLines).eval (x ∘ ⇑(C.ι.symm.permCongr s')) = (deltaProjSLP u₀ sLines).eval x
    rw [h1, hsign]; simp
  · obtain ⟨g', hg', hgeq⟩ := hg
    rw [← hgeq]
    let gG : GammaOV K V Q := ⟨g', hg'⟩
    have h1 := deltaProjSLP_perm u₀ x (C.ι.symm.permCongr g') (πHom gG) (hπ_perm gG)
    change (deltaProjSLP u₀ sLines).eval (x ∘ ⇑(C.ι.symm.permCongr g')) = (deltaProjSLP u₀ sLines).eval x ∨
      (deltaProjSLP u₀ sLines).eval (x ∘ ⇑(C.ι.symm.permCongr g')) = -(deltaProjSLP u₀ sLines).eval x
    rcases Int.units_eq_one_or (πHom gG).sign with h | h
    · left; rw [h1, h]; simp
    · right; rw [h1, h]; simp
  · have hgG : C.ι.permCongr gSO ∈ GammaOV K V Q := by
      rw [hgSO]; exact GOV_le_GammaOV Q ((GOV K V Q).mul_mem ⟨reflV Q e0 _, rfl, reflV_Q Q e0 _⟩ ⟨reflV Q w _, rfl, reflV_Q Q w _⟩)
    let gG : GammaOV K V Q := ⟨C.ι.permCongr gSO, hgG⟩
    have h1 := deltaProjSLP_perm u₀ x gSO (πHom gG) (fun a => by
      have := hπ_perm gG a
      rwa [show C.ι.symm.permCongr gG.1 = gSO by
        dsimp [gG]; exact Equiv.ext fun z => by simp [Equiv.permCongr_apply]] at this)
    have hsign : (πHom gG).sign = -1 := by
      let g_e : GammaOV K V Q := ⟨(reflV Q e0 (he0 ▸ one_ne_zero)).toEquiv, GOV_le_GammaOV Q ⟨reflV Q e0 _, rfl, reflV_Q Q e0 _⟩⟩
      let g_w : GammaOV K V Q := ⟨(reflV Q w (hw ▸ hδ₀.1)).toEquiv, GOV_le_GammaOV Q ⟨reflV Q w _, rfl, reflV_Q Q w _⟩⟩
      let σe := πHom g_e
      let σw := πHom g_w
      have hmul : πHom gG = σe * σw := by
        rw [← map_mul]; congr 1; apply Subtype.ext; exact hgSO
      rw [hmul]
      let sL_V : List V := (singLineReps M ζ).map fun p => vecOf C.ρ p.1
      have hsL_len : sL_V.length = sLines.length := by simp [sL_V, sLines]
      let eL : Fin sLines.length ≃ Fin sL_V.length := finCongr hsL_len.symm
      have h_ne_V : ∀ v ∈ sL_V, v ≠ 0 ∧ Q v = 0 := fun v hv => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
        have := hs_ne p.1 p.2 hp; exact ⟨this.1, this.2.1⟩
      have h_uniq_V : ∀ v : V, v ≠ 0 → Q v = 0 → ∃! i : Fin sL_V.length, ∃ c : K, c ≠ 0 ∧ v = c • sL_V[i.1]'i.2 := fun v hv0 hQv => by
        obtain ⟨sp, ⟨hsp, c, hc0, heq⟩, huq⟩ := hs_uniq v hv0 hQv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsp
        refine ⟨⟨i, by simpa [sL_V] using hi⟩, ⟨c, hc0, by simpa [sL_V] using heq⟩, fun j ⟨c', hc', heq'⟩ => ?_⟩
        have hsp_eq := huq _ ⟨List.getElem_mem (by simpa [sL_V] using j.2), c', hc', by simpa [sL_V] using heq'⟩
        have hfst : (List.map Prod.fst (singLineReps M ζ))[j.1]'(by simpa [sL_V] using j.2) =
            (List.map Prod.fst (singLineReps M ζ))[i]'(by simpa using hi) := by
          simp only [List.getElem_map]; exact congrArg Prod.fst hsp_eq
        exact Fin.ext (hs_nd.getElem_inj_iff.1 hfst)
      have hσ_act : ∀ (u : V) (hu : Q u ≠ 0)
          (σ : Perm (Fin sLines.length))
          (hσ_perm : ∀ a : Fin sLines.length, (sLines[a.1]'a.2 |>.map ⇑(C.ι.symm.permCongr (reflV Q u hu).toEquiv)).Perm (sLines[(σ a).1]'(σ a).2))
          (i : Fin sL_V.length), ∃ c : K, reflV Q u hu (sL_V[i.1]'i.2) = c • sL_V[(eL.permCongr σ i).1]'(eL.permCongr σ i).2 := by
        intro u hu σ hσ_perm i
        have hi' : i.1 < (singLineReps M ζ).length := by simpa [sL_V] using i.2
        have hp_a := hs_ne _ _ (List.getElem_mem hi')
        have h0lt : 0 < ((singLineReps M ζ)[i.1]'hi').2.length := hp_a.2.2.1 ▸ (by omega : 0 < M.q - 1)
        have hb' : (σ (eL.symm i)).1 < (singLineReps M ζ).length := by simpa [sLines] using (σ (eL.symm i)).2
        have hmem_map : C.ι.symm.permCongr (reflV Q u hu).toEquiv (((singLineReps M ζ)[i.1]'hi').2[0]'h0lt) ∈
            ((singLineReps M ζ)[(σ (eL.symm i)).1]'hb').2 := by
          have hm0 : ((singLineReps M ζ)[i.1]'hi').2[0]'h0lt ∈ sLines[(eL.symm i).1]'(eL.symm i).2 := by
            simpa [sLines, eL] using List.getElem_mem h0lt
          have := (hσ_perm (eL.symm i)).mem_iff.1 (List.mem_map.2 ⟨_, hm0, rfl⟩)
          simpa [sLines, eL] using this
        obtain ⟨k, hk_lt, hkeq⟩ := List.getElem_of_mem hmem_map
        have hpt1 := hp_a.2.2.2.2 ⟨0, by omega⟩ h0lt
        have hpb := hs_ne _ _ (List.getElem_mem hb')
        have hpt2 := hpb.2.2.2.2 ⟨k, by rw [← hpb.2.2.1]; exact hk_lt⟩ hk_lt
        simp only [List.get_eq_getElem] at hpt1 hpt2
        refine ⟨(C.ρ ζ) ^ k, ?_⟩
        have heqv : C.ι (C.ι.symm.permCongr (reflV Q u hu).toEquiv (((singLineReps M ζ)[i.1]'hi').2[0]'h0lt)) =
            C.ι (((singLineReps M ζ)[(σ (eL.symm i)).1]'hb').2[k]'hk_lt) := congrArg C.ι hkeq.symm
        rw [hpt1, Equiv.permCongr_apply, Equiv.symm_symm, C.ι.apply_symm_apply, C.ι.apply_symm_apply, hpt2, C.ι.apply_symm_apply] at heqv
        have hsL1 : sL_V[i.1]'i.2 = vecOf C.ρ ((singLineReps M ζ)[i.1]'hi').1 := List.getElem_map _
        have hsL2 : sL_V[(eL.permCongr σ i).1]'(eL.permCongr σ i).2 =
            vecOf C.ρ ((singLineReps M ζ)[(σ (eL.symm i)).1]'hb').1 := by
          simp only [sL_V, List.getElem_map, eL, Equiv.permCongr_apply, finCongr_apply, Fin.coe_cast]
        rw [hsL1, hsL2]
        simpa [one_smul] using heqv
      rw [← Equiv.Perm.sign_permCongr eL (σe * σw), Equiv.permCongr_mul]
      have hσe_act := hσ_act e0 (he0 ▸ one_ne_zero) σe (hπ_perm g_e)
      have hσw_act := hσ_act w (hw ▸ hδ₀.1) σw (hπ_perm g_w)
      exact orthOdd_parity_odd C.hfDeg C.hq hp2 (by have := C.ha15; omega) ha_odd Q C.hQnd he0 (hw ▸ hδ₀.1) (hw ▸ hδ₀.2)
        h_ne_V h_uniq_V hσe_act hσw_act
    rw [h1, hsign]; simp
  · exact deltaProjSLP_exists_u0 sLines (singLineReps_length_le M ζ).2 hsLines_disj
      (fun i j hij => ℓ.injective (Subtype.ext hij))

lemma orthEven_affine_spec (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) [Fact M.p.Prime] (C : OrthCtx ℓ M) (hk : M.kind = .orth)
    (hp2 : M.p = 2) {ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))}
    (hps : orthEvenBasis? M = some ps)
    {ζ : Fin M.q} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.fDeg, x ≠ 0 → ∃ k < M.q - 1, (C.ρ ζ) ^ k = x)
    {s0Gens rc : List (Perm (Fin f.natDegree))} {tw0 : Perm (Fin f.natDegree)} {cosetsA0 : List (Perm (Fin f.natDegree))}
    (hs0 : orthS0Gens? M ζ false = some s0Gens)
    (hcos : orthEvenCosets? M ps = some (rc, tw0, cosetsA0))
    {E0 : List (SLP f.natDegree)}
    (hE0_inv : ∀ Q ∈ E0, ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x) :
    AffineOuterSpec f a ℓ M.origin M.gensV s0Gens cosetsA0 E0
      (Geometry.tr C.ι.symm (GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))) := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  let S₀ := Geometry.tr C.ι.symm (OmegaV K V Q)
  let A₀ := Geometry.tr C.ι.symm (GammaOV K V Q)
  have hAdd : (false : Bool) = true → ((scalarHom (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (-1) : GammaL _ _) : Perm _) ∈
      OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat) :=
    fun h => absurd h (by decide)
  have hNegI : ((scalarHom (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (-1) : GammaL _ _) : Perm _) ∈
      OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat) →
      (false : Bool) = true ∨ M.p = 2 := fun _ => Or.inr hp2
  have hs0_eq : genGroup s0Gens = S₀ := ((orthS0Gens?_spec C hk hζ0 hζ false hAdd hNegI).2 s0Gens hs0) hPrimLit
  have hcos_sp := (orthEvenCosets?_spec C hp2 hPrimLit ps hps).2 rc tw0 cosetsA0 hcos
  have hOrig0 : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  have hVT_le : genGroup M.gensV ≤ GalLab f ℓ := valid_vTrans_le hV
  have hS0_le : genGroup s0Gens ≤ GalLab f ℓ := by
    rw [hs0_eq]; rintro x ⟨y, hy, rfl⟩
    obtain ⟨g, hg1, hgy⟩ := (C.hOm hy).1
    have : C.ι.symm.permCongr y = g := by rw [← hgy]; ext z; simp
    exact this ▸ hg1
  have hA0_fix : ∀ g ∈ A₀, g M.origin = M.origin := fun g ⟨y, hy, hyeq⟩ => by
    have hy0 : y 0 = 0 := GammaL_map_zero K V hy.1
    rw [← hyeq]; change C.ι.symm (y (C.ι M.origin)) = M.origin
    rw [hOrig0, hy0, ← hOrig0, C.ι.symm_apply_apply]
  have hG0_le : ∀ g ∈ GalLab f ℓ, g M.origin = M.origin → g ∈ A₀ := fun g hg_gal hgf => by
    have hg0 : C.ι.permCongr g ∈ Geometry.tr C.ι (GalLab f ℓ) ⊓ stabilizer (Perm V) (0 : V) :=
      ⟨⟨g, hg_gal, rfl⟩, by change C.ι (g (C.ι.symm 0)) = 0; rw [← hOrig0, C.ι.symm_apply_apply, hgf]⟩
    exact ⟨C.ι.permCongr g, C.hGam hg0, by ext x; simp⟩
  have hnorm : ∀ g ∈ A₀, ∀ s ∈ genGroup s0Gens, g * s * g⁻¹ ∈ genGroup s0Gens := fun g hg s hs => by
    obtain ⟨g', hg', hgeq⟩ := hg; rw [hs0_eq] at hs ⊢; obtain ⟨s', hs', hseq⟩ := hs
    rw [← hgeq, ← hseq, ← map_inv, ← map_mul, ← map_mul]
    exact ⟨g' * s' * g'⁻¹, (normal_GammaOV_OmegaV (by have := C.ha15; omega) Q).conj_mem
      ⟨s', GOV_le_GammaOV Q (OmegaV_le_GOV Q hs')⟩ hs' ⟨g', hg'⟩, rfl⟩
  exact ⟨hg, hVT_le, fun v => by rw [C.hGensV]; exact tr_vTrans_trans C.ι hOrig0 v, hS0_le,
    fun s hs => hA0_fix s (by rw [hs0_eq] at hs; obtain ⟨y, hy, rfl⟩ := hs; exact ⟨y, GOV_le_GammaOV Q (OmegaV_le_GOV Q hy), rfl⟩),
    hA0_fix, hG0_le, hnorm, hcos_sp.2.2.1, hcos_sp.2.2.2.2.1,
    fun g hg => by obtain ⟨c, hc, s, hs, rfl⟩ := hcos_sp.2.2.2.2.2.2.1 g hg; exact ⟨c, hc, s, by show s ∈ genGroup s0Gens; rw [hs0_eq]; exact hs, rfl⟩,
    fun i j s hs => hcos_sp.2.2.2.2.2.2.2.1 i j s (by change s ∈ S₀; rw [← hs0_eq]; exact hs), hE0_inv⟩

lemma orth_E_mult_coset_sep {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : OrthCtx ℓ M) (hk : M.kind = .orth)
    (ws : List (ℤ × (Fin 2 → Fin f.natDegree)))
    (hws_sep : ∀ c₁ c₂ : Fin M.q, M.ops.zero ≠ c₁ → M.ops.zero ≠ c₂ → c₁ ≠ c₂ →
      (formBucket M M.origin c₁, formBucket M M.origin c₂) ∈ (formFamAndPairs M).2 ∧
      slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₁)) ≠
        slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₂)))
    (gi gj : Perm (Fin f.natDegree))
    (hgi : gi ∈ Geometry.tr C.ι.symm (GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat)))
    (hgj : gj ∈ Geometry.tr C.ι.symm (GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat)))
    {ri rj : ℕ} (hri : ri < M.fDeg) (hrj : rj < M.fDeg)
    {ci cj : (GaloisField M.p M.fDeg)ˣ} (hdiff : ri ≠ rj ∨ (ci : GaloisField M.p M.fDeg) ≠ (cj : GaloisField M.p M.fDeg))
    (hBi : ∀ u v, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (C.ι.permCongr gi u) (C.ι.permCongr gi v) =
      (ci : GaloisField M.p M.fDeg) * (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) u v) ^ (M.p ^ ri))
    (hBj : ∀ u v, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (C.ι.permCongr gj u) (C.ι.permCongr gj v) =
      (cj : GaloisField M.p M.fDeg) * (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) u v) ^ (M.p ^ rj)) :
    ∃ Q ∈ (formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1,
      slpVal ℓ (Q.relabel ⇑gi) ≠ slpVal ℓ (Q.relabel ⇑gj) := by
  let K := GaloisField M.p M.fDeg; let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  obtain ⟨c₀, hc₀_nz, hc₀_ne⟩ := exists_nz_scale_frob_ne C.hfDeg C.hq C.ρ C.h0 C.h1 hri hrj ci.ne_zero hdiff
  let c1 := C.ρ.symm ((ci : K) * (C.ρ c₀) ^ (M.p ^ ri))
  let c2 := C.ρ.symm ((cj : K) * (C.ρ c₀) ^ (M.p ^ rj))
  have hc1_nz : M.ops.zero ≠ c1 := fun h =>
    mul_ne_zero ci.ne_zero (pow_ne_zero _ fun hc => hc₀_nz (C.ρ.injective (C.h0.symm ▸ hc)).symm)
      (Eq.symm (by have h' := congrArg C.ρ h; rwa [C.h0, Equiv.apply_symm_apply] at h'))
  have hc2_nz : M.ops.zero ≠ c2 := fun h =>
    mul_ne_zero cj.ne_zero (pow_ne_zero _ fun hc => hc₀_nz (C.ρ.injective (C.h0.symm ▸ hc)).symm)
      (Eq.symm (by have h' := congrArg C.ρ h; rwa [C.h0, Equiv.apply_symm_apply] at h'))
  have hc12_ne : c1 ≠ c2 := fun h => hc₀_ne (by simpa [c1, c2] using congrArg C.ρ h)
  have hEm : comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₀) ∈
      (formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1 := by
    by_cases h01 : c₀ = c1
    · exact List.mem_map.2 ⟨_, (hws_sep c₀ c2 hc₀_nz hc2_nz (h01 ▸ hc12_ne)).1, rfl⟩
    · exact List.mem_map.2 ⟨_, (hws_sep c₀ c1 hc₀_nz hc1_nz h01).1, rfl⟩
  refine ⟨comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₀), hEm, ?_⟩
  have hOrig0 : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
  have hbij_g : ∀ (g : Perm (Fin f.natDegree)) (r : ℕ) (c : Kˣ) (c_res : Fin M.q),
      g ∈ Geometry.tr C.ι.symm (GammaOV K (Fin M.a0 → K) Q) →
      (∀ u v, B (C.ι.permCongr g u) (C.ι.permCongr g v) = (c : K) * (B u v) ^ (M.p ^ r)) →
      C.ρ c_res = (c : K) * (C.ρ c₀) ^ (M.p ^ r) →
      ∀ u : Fin 2 → Fin f.natDegree, u ∈ formBucket M M.origin c₀ ↔ (fun k => g (u k)) ∈ formBucket M M.origin c_res := by
    intro g r c c_res hg hBg hcr u
    obtain ⟨g', ⟨_, σ', sc', hsc'0, _, hg'Q⟩, hgeq⟩ := hg
    have hpg : C.ι.permCongr g = g' := by rw [← hgeq]; ext v; simp
    have hpg' : ∀ z, g z = C.ι.symm (g' (C.ι z)) := fun z => by
      simpa [Equiv.permCongr_apply] using congrArg (fun p : Perm (Fin f.natDegree) => p z) (congrArg C.ι.symm.permCongr hpg)
    have hact_d : ∀ z : Fin f.natDegree, C.ι (g z) - C.ι M.origin = g' (C.ι z - C.ι M.origin) := fun z => by
      rw [hOrig0, sub_zero, sub_zero, hpg' z, C.ι.apply_symm_apply]
    have hQ0_iff : ∀ v, Q (g' v) = 0 ↔ Q v = 0 := fun v => by
      rw [hg'Q]; exact ⟨fun h => σ'.injective ((mul_eq_zero.1 h).resolve_left hsc'0 |>.trans (map_zero σ').symm), fun h => by rw [h, map_zero, mul_zero]⟩
    have hBg' : ∀ a b, B (g' a) (g' b) = (c : K) * (B a b) ^ (M.p ^ r) := fun a b => by rw [← hpg]; exact hBg a b
    have hpinj : Function.Injective (fun y : K => y ^ (M.p ^ r)) := by
      rw [show (fun y : K => y ^ (M.p ^ r)) = ⇑(sigmaP (p := M.p) (fDeg := M.fDeg) ^ r) from funext fun y => (sigmaP_pow_apply r y).symm]
      exact (sigmaP (p := M.p) (fDeg := M.fDeg) ^ r).injective
    dsimp only [Q, B] at hQ0_iff hBg'; rw [mem_formBucket_orth C hk M.origin c₀ u, mem_formBucket_orth C hk M.origin c_res]
    dsimp only; simp only [hact_d, hQ0_iff, hBg', hcr]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by rw [h3]⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, hpinj (mul_left_cancel₀ c.ne_zero h3)⟩⟩
  have h1 : slpVal ℓ ((comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₀)).relabel ⇑gi) =
      slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c1)) := by
    simp only [slpVal, SLP.eval_relabel]; exact eval_relabel_combo_of_bij ws (formBucket_nodup M M.origin c₀) (formBucket_nodup M M.origin c1) _ (hbij_g gi ri ci c1 hgi hBi (Equiv.apply_symm_apply _ _)) _
  have h2 : slpVal ℓ ((comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₀)).relabel ⇑gj) =
      slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c2)) := by
    simp only [slpVal, SLP.eval_relabel]; exact eval_relabel_combo_of_bij ws (formBucket_nodup M M.origin c₀) (formBucket_nodup M M.origin c2) _ (hbij_g gj rj cj c2 hgj hBj (Equiv.apply_symm_apply _ _)) _
  rw [h1, h2]; exact (hws_sep c1 c2 hc1_nz hc2_nz hc12_ne).2

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
