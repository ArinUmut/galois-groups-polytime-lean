import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.SocleGens

/-!
# Soundness and Completeness of `g4SocleGensM?` for `.sp` and `.su` (`PhaseD_AS.G4Outer.SocleGensProofs`)

Proves `g4_q_lt_M`, matrix-action identities (`ffSympTransMat_eq`, `ffSuTransMat_eq`,
`ffOrthEichlerMat_eq`, `ffOrthPerpGens_spec`), shared subgroup pullback helpers,
`g4SocleGensM?_sp`, and `g4SocleGensM?_su` (without `SymplecticTransvectionsGenerate`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open scoped LinearAlgebra.Projectivization

noncomputable section

theorem ffFpBasis_length_le (p : ℕ) {q : ℕ} (ops : FFOps q) (elems : List (Fin q)) :
    (ffFpBasis p ops elems).length ≤ elems.length := by
  unfold ffFpBasis
  let step (acc : List (Fin q) × List (Fin q)) (x : Fin q) : List (Fin q) × List (Fin q) :=
    if x ∈ acc.2 then acc
    else (acc.1 ++ [x], (acc.2.flatMap fun y => (List.range p).map fun c =>
      ops.add y (ops.mul ((List.range c).foldl (fun z _ => ops.add z ops.one) ops.zero) x)).dedup)
  have hinv : ∀ (l : List (Fin q)) (init : List (Fin q) × List (Fin q)),
      (l.foldl step init).1.length ≤ init.1.length + l.length := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; rw [List.foldl_cons, List.length_cons]
      have h1 := ih (step init x)
      have h2 : (step init x).1.length ≤ init.1.length + 1 := by
        dsimp only [step]; split_ifs <;> simp [List.length_append]
      omega
  simpa using hinv elems ([], [ops.zero])

theorem g4_q_lt_M {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) : D.q + 1 ≤ M := by
  haveI : Fact D.p.Prime := G.hp
  haveI : NeZero D.e := ⟨by have := G.he; omega⟩
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  let K := GaloisField D.p D.e
  letI : Fintype K := Fintype.ofFinite K
  let V := Fin D.d → K
  let ρ : Fin D.q → K := fun x => eF ⟨x⟩
  let ρE : Fin D.q ≃ K :=
    { toFun := fun x => eF ⟨x⟩
      invFun := fun y => (eF.symm y).1
      left_inv := fun x => congrArg FFCarrier.val (eF.symm_apply_apply ⟨x⟩)
      right_inv := fun y => eF.apply_symm_apply y }
  have hcard : Fintype.card K = D.q := by
    simpa [Fintype.card_fin] using (Fintype.card_congr ρE).symm
  have hd9 := G.hd9
  have h_inj : ∀ (e0 e1 : V) (hLI : LinearIndependent K ![e0, e1])
      (hSing : ∀ c : K, ∃ s : Fin M, G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ =
        Projectivization.mk K (e0 + c • e1) (fun h0 => by
          have hL := Fintype.linearIndependent_iff.1 hLI ![(1 : K), c] (by
            rw [Fin.sum_univ_two]
            simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, one_smul] using h0)
          have hL0 := hL 0
          simp only [Matrix.cons_val_zero] at hL0
          exact one_ne_zero hL0))
      (he1 : ∃ s : Fin M, G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ =
        Projectivization.mk K e1 (hLI.ne_zero 1)),
      D.q + 1 ≤ M := by
    intro e0 e1 hLI hSing he1
    choose f hf using hSing
    choose s1 hs1 using he1
    let g : K ⊕ Unit → Fin M := Sum.elim f (fun _ => s1)
    have hginj : Function.Injective g := by
      intro x y hxy
      have hι : G.ιPG ⟨(g x).1, Nat.lt_of_lt_of_le (g x).2 G.hMleN⟩ =
          G.ιPG ⟨(g y).1, Nat.lt_of_lt_of_le (g y).2 G.hMleN⟩ :=
        congrArg (fun z : Fin M => G.ιPG ⟨z.1, Nat.lt_of_lt_of_le z.2 G.hMleN⟩) hxy
      rcases x with a | _ <;> rcases y with b | _
      · simp only [g, Sum.elim_inl, hf a, hf b, Projectivization.mk_eq_mk_iff] at hι
        obtain ⟨lam, hlam⟩ := hι
        have hzero : ((lam : K) - 1) • e0 + ((lam : K) * b - a) • e1 = 0 := by
          have hlam' : (lam : K) • (e0 + b • e1) = e0 + a • e1 := hlam
          rw [smul_add, smul_smul] at hlam'
          rw [sub_smul, sub_smul, one_smul]
          rw [show (lam : K) • e0 - e0 + (((lam : K) * b) • e1 - a • e1) =
            ((lam : K) • e0 + ((lam : K) * b) • e1) - (e0 + a • e1) by abel]
          rw [hlam', sub_self]
        have hL := Fintype.linearIndependent_iff.1 hLI ![(lam : K) - 1, (lam : K) * b - a] (by
          rw [Fin.sum_univ_two]; exact hzero)
        have hlam1 : (lam : K) = 1 := sub_eq_zero.1 (by simpa using hL 0)
        have hba : (lam : K) * b = a := sub_eq_zero.1 (by simpa using hL 1)
        rw [hlam1, one_mul] at hba; exact congrArg Sum.inl hba.symm
      · simp only [g, Sum.elim_inl, Sum.elim_inr, hf a, hs1] at hι
        obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hι
        have hzero : (-1 : K) • e0 + ((lam : K) - a) • e1 = 0 := by
          have hlam' : (lam : K) • e1 = e0 + a • e1 := hlam
          rw [sub_smul, neg_smul, one_smul]
          rw [show -e0 + ((lam : K) • e1 - a • e1) = (lam : K) • e1 - (e0 + a • e1) by abel]
          rw [hlam', sub_self]
        have hL := Fintype.linearIndependent_iff.1 hLI ![-1, (lam : K) - a] (by
          rw [Fin.sum_univ_two]; exact hzero)
        have h0 : (-1 : K) = 0 := by simpa using hL 0
        exact absurd h0 (neg_ne_zero.2 one_ne_zero)
      · simp only [g, Sum.elim_inr, Sum.elim_inl, hs1, hf b] at hι
        obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hι
        have hzero : (lam : K) • e0 + ((lam : K) * b - 1) • e1 = 0 := by
          have hlam' : (lam : K) • (e0 + b • e1) = e1 := hlam
          rw [smul_add, smul_smul] at hlam'
          rw [sub_smul, one_smul]
          rw [show (lam : K) • e0 + (((lam : K) * b) • e1 - e1) =
            ((lam : K) • e0 + ((lam : K) * b) • e1) - e1 by abel]
          rw [hlam', sub_self]
        have hL := Fintype.linearIndependent_iff.1 hLI ![(lam : K), (lam : K) * b - 1] (by
          rw [Fin.sum_univ_two]; exact hzero)
        exact absurd (by simpa using hL 0) lam.ne_zero
      · rfl
    have hle := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_sum, Fintype.card_unit, hcard, Fintype.card_fin] at hle
    exact hle
  cases hk : D.kind with
  | sp =>
    have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
    obtain ⟨hNM, _⟩ := hspec
    let e0 : V := Pi.single ⟨0, by omega⟩ 1
    let e1 : V := Pi.single ⟨1, by omega⟩ 1
    have hLI : LinearIndependent K ![e0, e1] := by
      have hstd := (Pi.basisFun K (Fin D.d)).linearIndependent
      have heq : ![e0, e1] = (Pi.basisFun K (Fin D.d)) ∘ ![⟨0, by omega⟩, ⟨1, by omega⟩] := by
        ext i k; fin_cases i
        · change e0 k = Pi.basisFun K (Fin D.d) ⟨0, by omega⟩ k; rw [Pi.basisFun_apply]
        · change e1 k = Pi.basisFun K (Fin D.d) ⟨1, by omega⟩ k; rw [Pi.basisFun_apply]
      rw [heq]; exact hstd.comp _ (fun a b h => by
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by simp [Fin.ext_iff]))
    have hS_all : ∀ (v : V) (hv : v ≠ 0), ∃ s : Fin M,
        G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K v hv := fun v hv => by
      obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K v hv)
      exact ⟨⟨P.1, by omega⟩, by rw [← hP]⟩
    exact h_inj e0 e1 hLI (fun c => hS_all _ _) (hS_all _ _)
  | orth =>
    obtain ⟨⟨hyp, aniso⟩, hbw⟩ := buildOrthWitt?_complete G hk
    have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
    rcases hspec with ⟨_, _, _, hSing_iff, _, _⟩
    have hv := verifyOrthWittB_sound G.hOps eF D.formMat hyp aniso (by
      unfold buildOrthWitt? at hbw; dsimp only at hbw
      cases hnorm : normOrthAniso? D.ops D.p D.formMat _ with
      | none => rw [hnorm] at hbw; cases hbw
      | some a => rw [hnorm] at hbw; dsimp only at hbw; split_ifs at hbw with hvt; · cases Option.some.inj hbw; exact hvt)
    rcases hv with ⟨_, _, hall_len, hLI_all, hpair, hgram, _, _⟩
    rw [List.length_append] at hall_len
    have hhyp6 : 6 ≤ hyp.length := by omega
    let Q := quadFormOfMat ρ D.formMat
    let B := QuadraticMap.polarBilin Q
    let hVec : Fin hyp.length → V := fun i k => ρ ((hyp.getD i.1 (fun _ => D.ops.zero)) k)
    have hVec_eq_all : ∀ j : Fin hyp.length, hVec j = fun k => ρ (((hyp ++ aniso).getD j.1 (fun _ => D.ops.zero)) k) := fun j => by
      ext k; have hj : j.1 < (hyp ++ aniso).length := by rw [List.length_append]; omega
      simp only [hVec, List.getD_eq_getElem _ _ j.2, List.getD_eq_getElem _ _ hj, List.getElem_append_left j.2]
    let e0 := hVec ⟨0, by omega⟩; let e1 := hVec ⟨2, by omega⟩
    have hLI : LinearIndependent K ![e0, e1] := by
      have heq : ![e0, e1] = (fun i : Fin D.d => fun k => ρ (((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) k)) ∘
          ![⟨0, by omega⟩, ⟨2, by omega⟩] := by
        ext i k; fin_cases i
        · exact congrFun (hVec_eq_all ⟨0, by omega⟩) k
        · exact congrFun (hVec_eq_all ⟨2, by omega⟩) k
      rw [heq]; exact hLI_all.comp _ (fun a b h => by
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by simp [Fin.ext_iff]))
    have hS_sing : ∀ (v : V) (hv0 : v ≠ 0), Q v = 0 → ∃ s : Fin M,
        G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K v hv0 := fun v hv0 hQv => by
      obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K v hv0)
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv0).1
        ((Projectivization.mk_rep (G.ιPG P)).trans hP)
      have hQP : Q (G.ιPG P).rep = 0 := by
        have h1 : Q (G.ιPG P).rep = (c : K) ^ 2 * Q v := by
          rw [← hc, show (c • v : V) = (c : K) • v from rfl, QuadraticMap.map_smul, smul_eq_mul, sq]
        rw [h1, hQv, mul_zero]
      exact ⟨⟨P.1, (hSing_iff P).1 hQP⟩, by rw [← hP]⟩
    have hQe0 : Q e0 = 0 := (hpair 0 (by omega)).1
    have hQe1 : Q e1 = 0 := (hpair 1 (by omega)).1
    have hBe01 : B e0 e1 = 0 := by rw [hgram ⟨0, by omega⟩ ⟨2, by omega⟩]; simp
    refine h_inj e0 e1 hLI (fun c => hS_sing _ _ ?_) (hS_sing _ _ hQe1)
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hQe0, hQe1, smul_eq_mul, mul_zero, zero_add, zero_add]
    change B e0 (c • e1) = 0; rw [map_smul, smul_eq_mul, hBe01, mul_zero]
  | su =>
    obtain ⟨E, hbu⟩ := buildUnitaryBasis?_complete G hk
    have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
    rcases hspec with ⟨f0, hf2, hf0, _, _, σ, hσ2, hσne, hσ_eq, hHerm, hSing_iff, _, _⟩
    have hv := verifyUnitaryBasisB_sound G.hOps D.frob eF σ hσ_eq D.formMat E (by
      unfold buildUnitaryBasis? at hbu; dsimp only at hbu
      split_ifs at hbu with hvt; · cases Option.some.inj hbu; exact hvt)
    rcases hv with ⟨_, hLI_E, hgram_E⟩
    let B := hermFormOfMat σ ρ D.formMat
    obtain ⟨ω, hω⟩ := su_exists_norm_neg_one σ hσ2 hσne
    let eVec : Fin D.d → V := fun i k => ρ ((E.getD i.1 (fun _ => D.ops.zero)) k)
    let s0 := eVec ⟨0, by omega⟩ + ω • eVec ⟨1, by omega⟩
    let s1 := eVec ⟨2, by omega⟩ + ω • eVec ⟨3, by omega⟩
    have hB_sing : ∀ i j : Fin D.d, i ≠ j → B (eVec i + ω • eVec j) (eVec i + ω • eVec j) = 0 := fun i j hij => by
      dsimp only [B]; rw [herm_add_left hHerm, hHerm.1, hHerm.1, herm_smul_left hHerm, herm_smul_left hHerm,
        hHerm.2.1, hHerm.2.1, hgram_E i i, hgram_E i j, hgram_E j i, hgram_E j j]
      simp only [↓reduceIte, hij, hij.symm, mul_zero, add_zero, zero_add, mul_one]; rw [hω]; ring
    have h01 : (⟨0, by omega⟩ : Fin D.d) ≠ ⟨1, by omega⟩ := fun h => by cases h
    have h23 : (⟨2, by omega⟩ : Fin D.d) ≠ ⟨3, by omega⟩ := fun h => by cases h
    have h02 : (⟨0, by omega⟩ : Fin D.d) ≠ ⟨2, by omega⟩ := fun h => by cases h
    have h03 : (⟨0, by omega⟩ : Fin D.d) ≠ ⟨3, by omega⟩ := fun h => by cases h
    have h12 : (⟨1, by omega⟩ : Fin D.d) ≠ ⟨2, by omega⟩ := fun h => by cases h
    have h13 : (⟨1, by omega⟩ : Fin D.d) ≠ ⟨3, by omega⟩ := fun h => by cases h
    have hBs0 : B s0 s0 = 0 := hB_sing ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    have hBs1 : B s1 s1 = 0 := hB_sing ⟨2, by omega⟩ ⟨3, by omega⟩ h23
    have hBs01 : B s0 s1 = 0 := by
      dsimp only [B, s0, s1]
      rw [herm_add_left hHerm, hHerm.1, hHerm.1, herm_smul_left hHerm, herm_smul_left hHerm,
        hHerm.2.1, hHerm.2.1, hgram_E ⟨0, by omega⟩ ⟨2, by omega⟩, hgram_E ⟨0, by omega⟩ ⟨3, by omega⟩,
        hgram_E ⟨1, by omega⟩ ⟨2, by omega⟩, hgram_E ⟨1, by omega⟩ ⟨3, by omega⟩]
      simp only [if_neg h02, if_neg h03, if_neg h12, if_neg h13, mul_zero, add_zero]
    have hLI : LinearIndependent K ![s0, s1] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hc' : (c 0 • eVec ⟨0, by omega⟩ + (c 0 * ω) • eVec ⟨1, by omega⟩) +
          (c 1 • eVec ⟨2, by omega⟩ + (c 1 * ω) • eVec ⟨3, by omega⟩) = 0 := by
        have hc2 := hc
        rw [Fin.sum_univ_two] at hc2
        dsimp only [s0, s1] at hc2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_add, smul_smul] at hc2
        exact hc2
      let cE : Fin D.d → K := fun j =>
        if j.1 = 0 then c 0 else if j.1 = 1 then c 0 * ω else
        if j.1 = 2 then c 1 else if j.1 = 3 then c 1 * ω else 0
      have hcE : (∑ j : Fin D.d, cE j • eVec j) = 0 := by
        rw [← hc']
        have hsum_split : (∑ j : Fin D.d, cE j • eVec j) =
            cE ⟨0, by omega⟩ • eVec ⟨0, by omega⟩ + cE ⟨1, by omega⟩ • eVec ⟨1, by omega⟩ +
            cE ⟨2, by omega⟩ • eVec ⟨2, by omega⟩ + cE ⟨3, by omega⟩ • eVec ⟨3, by omega⟩ := by
          rw [← Finset.sum_subset (Finset.subset_univ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩})]
          · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
              Nat.zero_ne_add_one, Nat.reduceEqDiff, false_or, or_self, not_false_eq_true, Finset.sum_singleton, add_assoc]
          · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
            simp only [cE, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2, ↓reduceIte, zero_smul]
        rw [hsum_split]
        simp only [cE, ↓reduceIte, Nat.zero_ne_add_one, Nat.reduceEqDiff]
        module
      have hL := Fintype.linearIndependent_iff.1 hLI_E cE hcE
      fin_cases i
      · simpa [cE] using hL ⟨0, by omega⟩
      · simpa [cE] using hL ⟨2, by omega⟩
    have hS_sing : ∀ (v : V) (hv0 : v ≠ 0), B v v = 0 → ∃ s : Fin M,
        G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K v hv0 := fun v hv0 hBv => by
      obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K v hv0)
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv0).1
        ((Projectivization.mk_rep (G.ιPG P)).trans hP)
      have hBP : B (G.ιPG P).rep (G.ιPG P).rep = 0 := by
        have h1 : B (G.ιPG P).rep (G.ιPG P).rep = σ c * ((c : K) * B v v) := by
          rw [← hc, show (c • v : V) = (c : K) • v from rfl]; dsimp only [B]
          rw [herm_smul_left hHerm, hHerm.2.1]
        rw [h1, hBv, mul_zero, mul_zero]
      exact ⟨⟨P.1, (hSing_iff P).1 hBP⟩, by rw [← hP]⟩
    refine h_inj s0 s1 hLI (fun c => hS_sing _ _ ?_) (hS_sing _ _ hBs1)
    have hadd : B (s0 + c • s1) (s0 + c • s1) = B s0 s0 + B s0 (c • s1) + (B (c • s1) s0 + B (c • s1) (c • s1)) := by
      dsimp only [B]
      rw [herm_add_left hHerm s0 (c • s1) (s0 + c • s1), hHerm.1 s0 s0 (c • s1), hHerm.1 (c • s1) s0 (c • s1)]
    change B (s0 + c • s1) (s0 + c • s1) = 0
    rw [hadd]
    dsimp only [B]
    rw [hHerm.2.1, herm_smul_left hHerm, herm_smul_left hHerm, hHerm.2.1]
    change B s0 s0 + c * B s0 s1 + (σ c * B s1 s0 + σ c * (c * B s1 s1)) = 0
    have hs10 : B s1 s0 = 0 := by
      have h1 : B s1 s0 = σ (B s0 s1) := hHerm.2.2.1 s1 s0
      rw [h1, hBs01, map_zero]
    rw [hBs0, hBs01, hBs1, hs10]; ring

def g4_rhoE {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] :
    Fin D.q ≃ GaloisField D.p D.e :=
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  { toFun := fun x => eF ⟨x⟩
    invFun := fun y => (eF.symm y).1
    left_inv := fun x => congrArg FFCarrier.val (eF.symm_apply_apply ⟨x⟩)
    right_inv := fun y => eF.apply_symm_apply y }

theorem g4_rhoE_ops {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] :
    let ρ := g4_rhoE G
    ρ D.ops.zero = 0 ∧ ρ D.ops.one = 1 ∧
      (∀ x y, ρ (D.ops.add x y) = ρ x + ρ y) ∧
      (∀ x y, ρ (D.ops.mul x y) = ρ x * ρ y) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  refine ⟨map_zero eF, map_one eF, fun x y => map_add eF ⟨x⟩ ⟨y⟩, fun x y => map_mul eF ⟨x⟩ ⟨y⟩⟩

theorem g4_ffStdVec_eq {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (j : Fin D.d) :
    (fun k => G.eF ⟨ffStdVec D.ops D.d j k⟩) = Pi.single j (1 : GaloisField D.p D.e) := by
  have hρ := g4_rhoE_ops G
  ext k; simp only [ffStdVec]; split_ifs with h
  · rw [Pi.single_apply, if_pos (beq_iff_eq.1 h)]; exact hρ.2.1
  · rw [Pi.single_apply, if_neg (fun hkj => h (beq_iff_eq.2 hkj))]; exact hρ.1

theorem g4_nontrivial_V {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] :
    Nontrivial (Fin D.d → GaloisField D.p D.e) :=
  have hd := G.hd9
  ⟨⟨Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : GaloisField D.p D.e), 0, fun h => by
    have h0 := congrFun h (⟨0, by omega⟩ : Fin D.d)
    simp at h0⟩⟩

lemma matchesOnS_of_forall {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    (τ : Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)))
    (hS : ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩) :
    ∃ σ : Perm (Fin M), MatchesOnS G τ σ := by
  choose f hf using hS
  have hinj : Function.Injective f := fun s1 s2 hs => by
    have h1 : G.ιPG ⟨s1.1, Nat.lt_of_lt_of_le s1.2 G.hMleN⟩ = G.ιPG ⟨s2.1, Nat.lt_of_lt_of_le s2.2 G.hMleN⟩ :=
      τ.injective ((hf s1).trans (by rw [hs]; exact (hf s2).symm))
    exact Fin.ext (Fin.mk.inj (G.ιPG.injective h1))
  refine ⟨permOfFinFun M f, fun s => ?_⟩
  have hp : permOfFinFun M f s = f s := permOfFinFun_apply hinj s
  convert hf s using 2
  exact Fin.ext (by simp [hp])

theorem ffSympTransMat_eq {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    (B : LinearMap.BilinForm (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hB : B = altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat)
    (hAlt : B.IsAlt) (s : Fin D.d → Fin D.q) (μ : Fin D.q) (v : Fin D.d → Fin D.q) :
    (fun i => G.eF ⟨ffMatMulVec D.ops (ffSympTransMat D.ops D.formMat s μ) v i⟩) =
      spTransvection B hAlt (fun k => G.eF ⟨s k⟩) (G.eF ⟨μ⟩) (fun k => G.eF ⟨v k⟩) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  have hρ := g4_rhoE_ops G
  refine ffColsMat_mul_stdVec G.hOps eF _ (by simp) (spTransvection B hAlt (fun k => eF ⟨s k⟩) (eF ⟨μ⟩)).toLinearMap
    (fun j i => ?_) v
  have hlen : j.1 < (List.finRange D.d).length := by simp
  rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map, List.getElem_finRange]
  have hstd : (fun k => eF ⟨ffStdVec D.ops D.d j k⟩) = Pi.single j (1 : GaloisField D.p D.e) := g4_ffStdVec_eq G j
  have halt : eF ⟨evalAltMat D.ops D.formMat (ffStdVec D.ops D.d j) s⟩ =
      B (Pi.single j 1) (fun k => eF ⟨s k⟩) := by
    change eF.toRingHom ⟨evalAltMat D.ops D.formMat (ffStdVec D.ops D.d j) s⟩ = _
    rw [evalAltMat_eq D.ops eF.toRingHom hρ.1 hρ.2.2.1 hρ.2.2.2]
    change altFormOfMat (fun x => eF ⟨x⟩) D.formMat (fun k => eF ⟨ffStdVec D.ops D.d j k⟩) (fun k => eF ⟨s k⟩) = _
    rw [hstd, ← hB]
  have hcast : ∀ (n : ℕ) (hn : n = D.d) (h : j.1 < n), (Fin.cast hn ⟨j.1, h⟩ : Fin D.d) = j :=
    fun _ _ _ => Fin.ext rfl
  have hmul_e : ∀ x y : Fin D.q, eF ⟨D.ops.mul x y⟩ = eF ⟨x⟩ * eF ⟨y⟩ := hρ.2.2.2
  simp only [ffVecAdd_eq G.hOps eF, ffVecSmul_eq G.hOps eF, hmul_e, hcast]
  rw [halt, congrFun hstd i]
  rfl

theorem ffSuTransMat_eq {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    {σ : GaloisField D.p D.e ≃+* GaloisField D.p D.e}
    (hσ : σ.symm = σ) (hσ_eq : ∀ x : Fin D.q, σ (G.eF ⟨x⟩) = G.eF ⟨D.frob x⟩)
    (B : (Fin D.d → GaloisField D.p D.e) → (Fin D.d → GaloisField D.p D.e) → GaloisField D.p D.e)
    (hHerm : IsHermitianForm σ B) (hB : B = hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat)
    (s : Fin D.d → Fin D.q) (lam : Fin D.q)
    (hss : B (fun k => G.eF ⟨s k⟩) (fun k => G.eF ⟨s k⟩) = 0)
    (hlam : G.eF ⟨lam⟩ + σ (G.eF ⟨lam⟩) = 0)
    (v : Fin D.d → Fin D.q) :
    (fun i => G.eF ⟨ffMatMulVec D.ops (ffSuTransMat D.ops D.frob D.formMat s lam) v i⟩) =
      suEichler hσ hHerm (fun k => G.eF ⟨s k⟩) (fun k => G.eF ⟨s k⟩) (G.eF ⟨lam⟩)
        hss hss (by rw [hss, neg_zero]; exact hlam) (fun k => G.eF ⟨v k⟩) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  have hρ := g4_rhoE_ops G
  refine ffColsMat_mul_stdVec G.hOps eF _ (by simp)
    (suEichler hσ hHerm (fun k => eF ⟨s k⟩) (fun k => eF ⟨s k⟩) (eF ⟨lam⟩)
      hss hss (by rw [hss, neg_zero]; exact hlam)).toLinearMap
    (fun j i => ?_) v
  have hlen : j.1 < (List.finRange D.d).length := by simp
  rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map, List.getElem_finRange]
  have hstd : (fun k => eF ⟨ffStdVec D.ops D.d j k⟩) = Pi.single j (1 : GaloisField D.p D.e) := g4_ffStdVec_eq G j
  have hbil : eF ⟨ffHermBilin D.ops D.frob D.formMat s (ffStdVec D.ops D.d j)⟩ =
      B (fun k => eF ⟨s k⟩) (Pi.single j 1) := by
    have h := ffHermBilin_eq (ρ := g4_rhoE G) hρ.1 hρ.2.2.1 hρ.2.2.2 hσ_eq D.formMat s (ffStdVec D.ops D.d j)
    have hstd' : (fun k => g4_rhoE G (ffStdVec D.ops D.d j k)) = Pi.single j (1 : GaloisField D.p D.e) := hstd
    have hsk : (fun k => g4_rhoE G (s k)) = (fun k => eF ⟨s k⟩) := rfl
    rw [hstd', hsk] at h
    rw [hB]; exact h
  have hcast : ∀ (n : ℕ) (hn : n = D.d) (h : j.1 < n), (Fin.cast hn ⟨j.1, h⟩ : Fin D.d) = j :=
    fun _ _ _ => Fin.ext rfl
  have hmul_e : ∀ x y : Fin D.q, eF ⟨D.ops.mul x y⟩ = eF ⟨x⟩ * eF ⟨y⟩ := hρ.2.2.2
  simp only [ffVecAdd_eq G.hOps eF, ffVecSmul_eq G.hOps eF, hmul_e, hcast]
  rw [hbil, congrFun hstd i]
  simp only [suEichler, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem ffOrthEichlerMat_eq {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    (Q : QuadraticForm (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hQ : Q = quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat)
    (s w : Fin D.d → Fin D.q)
    (hQs : Q (fun k => G.eF ⟨s k⟩) = 0)
    (hsw : QuadraticMap.polarBilin Q (fun k => G.eF ⟨s k⟩) (fun k => G.eF ⟨w k⟩) = 0)
    (v : Fin D.d → Fin D.q) :
    (fun i => G.eF ⟨ffMatMulVec D.ops (ffOrthEichlerMat D.ops D.formMat s w) v i⟩) =
      orthEichler Q (fun k => G.eF ⟨s k⟩) (fun k => G.eF ⟨w k⟩) hQs hsw (fun k => G.eF ⟨v k⟩) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  refine ffColsMat_mul_stdVec G.hOps eF _ (by simp)
    (orthEichler Q (fun k => eF ⟨s k⟩) (fun k => eF ⟨w k⟩) hQs hsw).toLinearMap
    (fun j i => ?_) v
  have hlen : j.1 < (List.finRange D.d).length := by simp
  rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map, List.getElem_finRange]
  have hstd : (fun k => eF ⟨ffStdVec D.ops D.d j k⟩) = Pi.single j (1 : GaloisField D.p D.e) := g4_ffStdVec_eq G j
  have hqw : eF ⟨evalQuadMat D.ops D.d D.formMat w⟩ = Q (fun k => eF ⟨w k⟩) := by
    rw [hQ]; exact evalQuadMat_eq G.hOps eF D.formMat w
  have hbxs : eF ⟨evalPolarQuadMat D.ops D.formMat (ffStdVec D.ops D.d j) s⟩ =
      QuadraticMap.polarBilin Q (Pi.single j 1) (fun k => eF ⟨s k⟩) := by
    rw [hQ, evalPolarQuadMat_eq D.ops G.hOps eF D.formMat (ffStdVec D.ops D.d j) s, hstd]
  have hbxw : eF ⟨evalPolarQuadMat D.ops D.formMat (ffStdVec D.ops D.d j) w⟩ =
      QuadraticMap.polarBilin Q (Pi.single j 1) (fun k => eF ⟨w k⟩) := by
    rw [hQ, evalPolarQuadMat_eq D.ops G.hOps eF D.formMat (ffStdVec D.ops D.d j) w, hstd]
  have hρ := g4_rhoE_ops G
  have hcast : ∀ (n : ℕ) (hn : n = D.d) (h : j.1 < n), (Fin.cast hn ⟨j.1, h⟩ : Fin D.d) = j :=
    fun _ _ _ => Fin.ext rfl
  have hadd_e : ∀ x y : Fin D.q, eF ⟨D.ops.add x y⟩ = eF ⟨x⟩ + eF ⟨y⟩ := hρ.2.2.1
  have hmul_e : ∀ x y : Fin D.q, eF ⟨D.ops.mul x y⟩ = eF ⟨x⟩ * eF ⟨y⟩ := hρ.2.2.2
  have hneg_e : ∀ x : Fin D.q, eF ⟨D.ops.neg x⟩ = -eF ⟨x⟩ := fun x => by
    rw [checkFieldOps_neg_eq G.hOps x, map_neg]
  simp only [ffVecSub_eq G.hOps eF, ffVecAdd_eq G.hOps eF, ffVecSmul_eq G.hOps eF,
    hadd_e, hneg_e, hmul_e, hcast]
  rw [hqw, hbxs, hbxw, congrFun hstd i]
  simp only [orthEichler, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem ffOrthPerpGens_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    (Q : QuadraticForm (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hQ : Q = quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat)
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (s : Fin D.d → Fin D.q) (hs0 : (fun k => G.eF ⟨s k⟩) ≠ 0) :
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    (ffOrthPerpGens D.ops D.formMat s).length ≤ D.d ∧
    (∀ u ∈ ffOrthPerpGens D.ops D.formMat s,
      QuadraticMap.polarBilin Q (fun k => G.eF ⟨s k⟩) (fun k => G.eF ⟨u k⟩) = 0) ∧
    (∀ w : V, QuadraticMap.polarBilin Q (fun k => G.eF ⟨s k⟩) w = 0 →
      w ∈ Submodule.span K ((fun u k => G.eF ⟨u k⟩) '' {u | u ∈ ffOrthPerpGens D.ops D.formMat s})) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  let K := GaloisField D.p D.e; let V := Fin D.d → K
  let B := QuadraticMap.polarBilin Q
  let vs : V := fun k => eF ⟨s k⟩
  let coeffs : Fin D.d → Fin D.q := fun i => evalPolarQuadMat D.ops D.formMat s (ffStdVec D.ops D.d i)
  have hcoeffs : ∀ i : Fin D.d, eF ⟨coeffs i⟩ = B vs (Pi.single i 1) := fun i => by
    have hstd : (fun k => eF ⟨ffStdVec D.ops D.d i k⟩) = Pi.single i (1 : K) := g4_ffStdVec_eq G i
    dsimp only [coeffs, B, vs]
    rw [hQ, evalPolarQuadMat_eq D.ops G.hOps eF D.formMat s (ffStdVec D.ops D.d i), hstd]
  have h_ex_piv : ∃ i0 : Fin D.d, (coeffs i0 != D.ops.zero) = true := by
    by_contra hno; push Not at hno
    apply hs0; apply hQnd.1 vs; intro w
    have hw : w = ∑ i : Fin D.d, w i • Pi.single i (1 : K) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul, ← hcoeffs i]
    have hzi : coeffs i = D.ops.zero := by
      have hbf : (coeffs i != D.ops.zero) = false := Bool.eq_false_iff.2 (hno i)
      simpa [bne] using hbf
    rw [hzi, show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, mul_zero]
  have hfind : ∃ i0 : Fin D.d,
      (List.finRange D.d).find? (fun i => coeffs i != D.ops.zero) = some i0 ∧
      coeffs i0 ≠ D.ops.zero := by
    cases hf : (List.finRange D.d).find? (fun i => coeffs i != D.ops.zero) with
    | none =>
      obtain ⟨i0, hi0⟩ := h_ex_piv
      exact absurd (List.find?_eq_none.1 hf i0 (List.mem_finRange i0)) (by simp [hi0])
    | some i0 =>
      exact ⟨i0, rfl, bne_iff_ne.1 (List.find?_some (p := fun i => coeffs i != D.ops.zero) hf)⟩
  obtain ⟨i0, hfind_eq, hi0_ne⟩ := hfind
  have hci0_nz : eF ⟨coeffs i0⟩ ≠ 0 := fun h0 => hi0_ne (congrArg FFCarrier.val (eF.injective (h0.trans (map_zero eF).symm)))
  have hdef : ffOrthPerpGens D.ops D.formMat s =
      ((List.finRange D.d).filter (fun j => j != i0)).map fun j =>
        ffVecSub D.ops (ffVecSmul D.ops (coeffs i0) (ffStdVec D.ops D.d j))
          (ffVecSmul D.ops (coeffs j) (ffStdVec D.ops D.d i0)) := by
    unfold ffOrthPerpGens; dsimp only; rw [hfind_eq]
  rw [hdef]
  have hstd : ∀ idx : Fin D.d, (fun k => eF ⟨ffStdVec D.ops D.d idx k⟩) = Pi.single idx (1 : K) :=
    fun idx => g4_ffStdVec_eq G idx
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  · intro u hu
    rcases List.mem_map.1 hu with ⟨j, _, rfl⟩
    have hu_vec : (fun k => eF ⟨ffVecSub D.ops (ffVecSmul D.ops (coeffs i0) (ffStdVec D.ops D.d j))
          (ffVecSmul D.ops (coeffs j) (ffStdVec D.ops D.d i0)) k⟩) =
        eF ⟨coeffs i0⟩ • Pi.single j (1 : K) - eF ⟨coeffs j⟩ • Pi.single i0 (1 : K) := by
      ext k; simp only [ffVecSub_eq G.hOps eF, ffVecSmul_eq G.hOps eF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [congrFun (hstd j) k, congrFun (hstd i0) k]
    change B vs _ = 0
    rw [show (fun k => G.eF ⟨_⟩) = (fun k => eF ⟨_⟩) from rfl, hu_vec, map_sub, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, ← hcoeffs j, ← hcoeffs i0]; ring
  · intro w hw
    let S := ((fun u k => eF ⟨u k⟩) '' {u | u ∈ ((List.finRange D.d).filter (fun j => j != i0)).map fun j =>
      ffVecSub D.ops (ffVecSmul D.ops (coeffs i0) (ffStdVec D.ops D.d j))
        (ffVecSmul D.ops (coeffs j) (ffStdVec D.ops D.d i0))})
    let w' : V := ∑ j ∈ Finset.univ.erase i0, (w j / eF ⟨coeffs i0⟩) •
      (eF ⟨coeffs i0⟩ • Pi.single j (1 : K) - eF ⟨coeffs j⟩ • Pi.single i0 (1 : K))
    have hw'_mem : w' ∈ Submodule.span K S := by
      apply Submodule.sum_mem; intro j hj
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨ffVecSub D.ops (ffVecSmul D.ops (coeffs i0) (ffStdVec D.ops D.d j))
        (ffVecSmul D.ops (coeffs j) (ffStdVec D.ops D.d i0)), List.mem_map.2 ⟨j, List.mem_filter.2
        ⟨List.mem_finRange j, bne_iff_ne.2 (Finset.ne_of_mem_erase hj)⟩, rfl⟩, ?_⟩
      ext k; simp only [ffVecSub_eq G.hOps eF, ffVecSmul_eq G.hOps eF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [congrFun (hstd j) k, congrFun (hstd i0) k]
    have hdiff_coord : ∀ j : Fin D.d, j ≠ i0 → (w - w') j = 0 := fun j hj => by
      dsimp only [V, w']
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp only [ite_eq_left, ite_eq_right, hj, mul_one, mul_zero, sub_zero,
          div_mul_cancel₀ _ hci0_nz, sub_self, ↓reduceIte]
      · intro k hk hkj
        simp only [if_neg (Ne.symm hkj), if_neg hj, mul_zero, sub_zero]
      · intro hj_nmem; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj_nmem
    have hdiff_eq : w - w' = (w i0 - w' i0) • Pi.single i0 (1 : K) := by
      ext j; by_cases hj : j = i0
      · subst hj; dsimp only [V]; simp [Pi.sub_apply]
      · dsimp only [V]; simp [Pi.sub_apply, hj, hdiff_coord j hj]
    have hBw' : B vs w' = 0 := by
      dsimp only [w']; rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, smul_eq_mul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hcoeffs j, ← hcoeffs i0]
      ring
    have hBdiff : B vs (w - w') = 0 := by rw [map_sub, hw, hBw', sub_zero]
    rw [hdiff_eq, map_smul, smul_eq_mul, ← hcoeffs i0, mul_eq_zero] at hBdiff
    have hwi0 : w i0 - w' i0 = 0 := hBdiff.resolve_right hci0_nz
    have heq : w = w' := sub_eq_zero.1 (by rw [hdiff_eq, hwi0, zero_smul])
    rw [heq]; exact hw'_mem

lemma g4_addSubgroup_closure_eq_top {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (fpB : List (Fin D.q))
    (hfpB : fpB = ffFpBasis D.p D.ops (List.finRange D.q)) :
    ∀ x : GaloisField D.p D.e, x ∈ AddSubgroup.closure ((fun b : Fin D.q => G.eF ⟨b⟩) '' {b | b ∈ fpB}) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  have hρ := g4_rhoE_ops G
  have hspec := ffFpBasis_spec (q := D.q) (p := D.p) (g4_rhoE G) hρ.1 hρ.2.1 hρ.2.2.1 hρ.2.2.2 (List.finRange D.q)
  rw [← hfpB] at hspec
  intro x
  have h1 := hspec.2 ((eF.symm x).1) (List.mem_finRange _)
  have h2 : g4_rhoE G (eF.symm x).1 = x := eF.apply_symm_apply x
  have him : ((⇑(g4_rhoE G) : Fin D.q → GaloisField D.p D.e) '' {b | b ∈ fpB}) =
      ((fun b : Fin D.q => G.eF ⟨b⟩) '' {b | b ∈ fpB}) := rfl
  rwa [h2, him] at h1

lemma g4_normalize_sing {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    (isSing : (Fin D.d → GaloisField D.p D.e) → Prop)
    (hS_sing : ∀ (v : Fin D.d → GaloisField D.p D.e) (hv0 : v ≠ 0), isSing v →
      ∃ s : Fin M, G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk _ v hv0)
    {v : Fin D.d → GaloisField D.p D.e} (hv0 : v ≠ 0) (hv_sing : isSing v) :
    ∃ (s : Fin M) (α : (GaloisField D.p D.e)ˣ),
      v = (α : GaloisField D.p D.e) • fun k => G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k⟩ := by
  obtain ⟨s, hs⟩ := hS_sing v hv0 hv_sing
  obtain ⟨hv_c, hι⟩ := coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
  have hmk : Projectivization.mk _ v hv0 = Projectivization.mk _ (fun k => G.eF ⟨D.coordPG ⟨s.1, _⟩ k⟩) hv_c :=
    hs.symm.trans hι.symm
  obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff _ _ _ hv0 hv_c).1 hmk
  refine ⟨s, α, ?_⟩
  exact hα.symm

lemma g4_mapM_action_spec {α : Type*} {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D)
    (matOf : α → Fin D.d → Fin D.d → Fin D.q)
    (hact : ∀ a : α, ∃ σ : Perm (Fin M), ffMatActionM? D G.hMleN (matOf a) = some σ)
    (l : List α) :
    ∃ gs : List (Perm (Fin M)),
      (l.map matOf).mapM (ffMatActionM? D G.hMleN) = some gs ∧
      gs.length = l.length ∧
      (∀ σ ∈ gs, ∃ a ∈ l, ffMatActionM? D G.hMleN (matOf a) = some σ) ∧
      (∀ a ∈ l, ∃ σ ∈ gs, ffMatActionM? D G.hMleN (matOf a) = some σ) := by
  induction l with
  | nil =>
    refine ⟨[], rfl, rfl, ?_, ?_⟩ <;> intro _ h <;> cases h
  | cons a l' ih =>
    obtain ⟨gs, hgs, hlen, hf, hb⟩ := ih
    obtain ⟨σ, hσ⟩ := hact a
    refine ⟨σ :: gs, ?_, by simp [hlen], ?_, ?_⟩
    · rw [List.map_cons, List.mapM_cons, hσ, hgs]; rfl
    · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨a, List.mem_cons_self, hσ⟩
      · obtain ⟨b, hbl, hbm⟩ := hf x hx; exact ⟨b, List.mem_cons_of_mem _ hbl, hbm⟩
    · intro b hb'; rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨σ, List.mem_cons_self, hσ⟩
      · obtain ⟨σ', hσ', hm'⟩ := hb b hb'; exact ⟨σ', List.mem_cons_of_mem _ hσ', hm'⟩

lemma g4_pullbackS_closure_le {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    [Nontrivial (Fin D.d → GaloisField D.p D.e)]
    (gensM : List (Perm (Fin M)))
    (H_V : Subgroup (Perm (Fin D.d → GaloisField D.p D.e)))
    (PH : Subgroup (Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))))
    (S_gen : Set (Perm (Fin D.d → GaloisField D.p D.e)))
    (hH_GL : H_V ≤ GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hH_cl : H_V = Subgroup.closure S_gen)
    (hPH_def : ∀ τ, τ ∈ PH ↔ ∃ g : GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e),
      g.1 ∈ H_V ∧ projHom _ _ g = τ)
    (hS_all : ∀ τ ∈ PH, ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩)
    (h_base : ∀ g ∈ S_gen, ∀ (hgGL : g ∈ GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
        (σ : Perm (Fin M)), MatchesOnS G (projHom _ _ ⟨g, hgGL⟩) σ → σ ∈ genGroup gensM) :
    pullbackS G PH ≤ genGroup gensM := by
  let K := GaloisField D.p D.e; let V := Fin D.d → K
  rintro σ ⟨τ, hτ, hm⟩
  obtain ⟨g, hgH, rfl⟩ := (hPH_def τ).1 hτ
  have hg_cl : (g : Perm V) ∈ Subgroup.closure S_gen := by rw [← hH_cl]; exact hgH
  have h_ind : ∀ h ∈ Subgroup.closure S_gen,
      ∀ (hg_mem : h ∈ GammaL K V) (σh : Perm (Fin M)),
        MatchesOnS G (projHom K V ⟨h, hg_mem⟩) σh → σh ∈ genGroup gensM := by
    intro h hh; induction hh using Subgroup.closure_induction with
    | mem _ ht => exact h_base _ ht
    | one =>
      intro hg_mem σh hm_h
      have h1 : projHom K V ⟨1, hg_mem⟩ = 1 := (projHom K V).map_one
      have hm_1 : MatchesOnS G 1 σh := h1 ▸ hm_h
      rw [matchesOnS_inj_perm G hm_1 (matchesOnS_one G)]
      exact (genGroup gensM).one_mem
    | mul a b ha_cl hb_cl iha ihb =>
      intro hg_mem σh hm_h
      have ha_H : a ∈ H_V := by rw [hH_cl]; exact ha_cl
      have hb_H : b ∈ H_V := by rw [hH_cl]; exact hb_cl
      have ha_GL : a ∈ GammaL K V := hH_GL ha_H
      have hb_GL : b ∈ GammaL K V := hH_GL hb_H
      obtain ⟨σa, hma⟩ := matchesOnS_of_forall G (projHom K V ⟨a, ha_GL⟩)
        (hS_all _ ((hPH_def _).2 ⟨⟨a, ha_GL⟩, ha_H, rfl⟩))
      obtain ⟨σb, hmb⟩ := matchesOnS_of_forall G (projHom K V ⟨b, hb_GL⟩)
        (hS_all _ ((hPH_def _).2 ⟨⟨b, hb_GL⟩, hb_H, rfl⟩))
      have hmab := matchesOnS_mul G hma hmb
      rw [← (projHom K V).map_mul] at hmab
      have heq_ab : (⟨a, ha_GL⟩ : GammaL K V) * ⟨b, hb_GL⟩ = ⟨a * b, hg_mem⟩ := Subtype.ext rfl
      rw [heq_ab] at hmab
      rw [matchesOnS_inj_perm G hm_h hmab]
      exact (genGroup gensM).mul_mem (iha ha_GL σa hma) (ihb hb_GL σb hmb)
    | inv a ha_cl iha =>
      intro hg_mem σh hm_h
      have ha_H : a ∈ H_V := by rw [hH_cl]; exact ha_cl
      have ha_GL : a ∈ GammaL K V := hH_GL ha_H
      obtain ⟨σa, hma⟩ := matchesOnS_of_forall G (projHom K V ⟨a, ha_GL⟩)
        (hS_all _ ((hPH_def _).2 ⟨⟨a, ha_GL⟩, ha_H, rfl⟩))
      have hmainv := matchesOnS_inv G hma
      rw [← (projHom K V).map_inv] at hmainv
      have heq_inv : (⟨a, ha_GL⟩ : GammaL K V)⁻¹ = ⟨a⁻¹, hg_mem⟩ := Subtype.ext rfl
      rw [heq_inv] at hmainv
      rw [matchesOnS_inj_perm G hm_h hmainv]
      exact (genGroup gensM).inv_mem (iha ha_GL σa hma)
  exact h_ind g.1 hg_cl g.2 σ hm

theorem g4SocleGensM?_sp {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (hk : D.kind = .sp) :
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let B := altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    ∃ gensM : List (Perm (Fin M)),
      g4SocleGensM? D G.hMleN = some gensM ∧
      gensM.length ≤ M * D.d * D.q ∧
      genGroup gensM = pullbackS G (PSp K V B) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  let K := GaloisField D.p D.e; let V := Fin D.d → K
  haveI : Nontrivial (Fin D.d → GaloisField D.p D.e) := g4_nontrivial_V G
  let ρ : Fin D.q → K := fun x => eF ⟨x⟩
  let B := altFormOfMat ρ D.formMat
  have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
  rcases hspec with ⟨hNM, _, _, hAlt, hBnd, _, _⟩
  let fpB := ffFpBasis D.p D.ops (List.finRange D.q)
  let pairs := (List.finRange M).flatMap fun s => fpB.map fun μ => (s, μ)
  let matOf : Fin M × Fin D.q → Fin D.d → Fin D.d → Fin D.q := fun (s, μ) =>
    ffSympTransMat D.ops D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) μ
  let τOf : Fin M × Fin D.q → Perm (ℙ K V) := fun (s, μ) =>
    let L := spTransvection B hAlt (fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)) (ρ μ)
    projHom K V ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩
  have hSp_GL : Sp K V B ≤ GammaL K V := fun _ hg => GLV_le_GammaL K V (Sp_le_GLV K V B hg)
  have hτ_mem : ∀ p, τOf p ∈ PSp K V B := fun ⟨s, μ⟩ => by
    rw [PSp, projImage_eq_map]
    · exact ⟨⟨(spTransvection B hAlt _ _).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩, spTransvection_mem_Sp B hAlt _ _, rfl⟩
    · exact hSp_GL
  have hS_all : ∀ τ ∈ PSp K V B, ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩ := fun τ _ s => by
    obtain ⟨P, hP⟩ := G.ιPG.surjective (τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩))
    exact ⟨⟨P.1, by omega⟩, by rw [← hP]⟩
  have hpair_act : ∀ p : Fin M × Fin D.q, ∃ σ : Perm (Fin M),
      ffMatActionM? D G.hMleN (matOf p) = some σ ∧ MatchesOnS G (τOf p) σ := fun ⟨s, μ⟩ => by
    refine ffMatActionM?_spec G (matOf (s, μ)) (spTransvection B hAlt _ _) (fun v => ?_) (hS_all _ (hτ_mem (s, μ)))
    exact ffSympTransMat_eq G B rfl hAlt _ μ v
  obtain ⟨gensM, hgensM_eq, hlen, hf_gen, hb_gen⟩ :=
    g4_mapM_action_spec G matOf (fun p => let ⟨σ, hσ, _⟩ := hpair_act p; ⟨σ, hσ⟩) pairs
  have hdef : g4SocleGensM? D G.hMleN = (pairs.map matOf).mapM (ffMatActionM? D G.hMleN) := by
    unfold g4SocleGensM?; rw [hk]; dsimp only
    rw [List.map_flatMap]; congr 1
    exact congrArg List.flatten (List.map_congr_left fun s _ => by simp [List.map_map, matOf, fpB])
  refine ⟨gensM, hdef.trans hgensM_eq, ?_, ?_⟩
  · rw [hlen]
    have hfp_len := ffFpBasis_length_le D.p D.ops (List.finRange D.q)
    have hpairs_len : pairs.length ≤ M * fpB.length := by
      have : ∀ l : List (Fin M), (l.flatMap fun s => fpB.map fun μ => (s, μ)).length ≤ l.length * fpB.length := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih => rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_one_mul]; omega
      simpa only [List.length_finRange] using this (List.finRange M)
    have hqd : fpB.length ≤ D.q := hfp_len.trans (by simp)
    have hd1 : 1 ≤ D.d := by have := G.hd9; omega
    calc pairs.length ≤ M * fpB.length := hpairs_len
      _ ≤ M * (D.d * D.q) := Nat.mul_le_mul_left M (le_trans hqd (Nat.le_mul_of_pos_left D.q hd1))
      _ = M * D.d * D.q := (Nat.mul_assoc _ _ _).symm
  · apply le_antisymm
    · rw [genGroup, Subgroup.closure_le]
      intro σ hσ; obtain ⟨p, _, hp⟩ := hf_gen σ hσ
      obtain ⟨σ', hσ', hm'⟩ := hpair_act p
      exact ⟨τOf p, hτ_mem p, (Option.some.inj (hp.symm.trans hσ')) ▸ hm'⟩
    · refine g4_pullbackS_closure_le G gensM (Sp K V B) (PSp K V B)
        {t | ∃ (v : V) (c : K), ∀ x, t x = x + (c * B v x) • v}
        (fun _ hg => GLV_le_GammaL K V (Sp_le_GLV K V B hg))
        (Sp_eq_closure_symplecticTransvections_proved B hAlt hBnd)
        (fun τ => by rw [PSp, projImage_eq_map]; rfl; exact hSp_GL) hS_all ?_
      rintro g ⟨v, c, htx⟩ hg_mem σh hm_h
      by_cases hv0 : v = 0
      · subst hv0
        have h1 : projHom K V ⟨_, hg_mem⟩ = 1 := by
          ext P; induction P using Projectivization.ind with
          | h u hu =>
            rw [Perm.one_apply]
            have h0 : g u = u := by simpa using htx u
            exact (Projectivization.mk_eq_mk_iff K _ _ _ hu).2 ⟨1, by
              rw [one_smul]; exact h0.symm⟩
        have hm_1 : MatchesOnS G 1 σh := h1 ▸ hm_h
        rw [matchesOnS_inj_perm G hm_1 (matchesOnS_one G)]; exact (genGroup gensM).one_mem
      · have hS_all' : ∀ (u : V) (hu0 : u ≠ 0), True → ∃ s : Fin M,
            G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K u hu0 := fun u hu0 _ => by
          obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K u hu0)
          exact ⟨⟨P.1, by omega⟩, by rw [← hP]⟩
        obtain ⟨s, α, rfl⟩ := g4_normalize_sing G (fun _ => True) hS_all' hv0 trivial
        let vs : V := fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)
        let t := (-c) * (α : K) ^ 2
        have hadd_cl : ∀ y ∈ AddSubgroup.closure ((fun b : Fin D.q => G.eF ⟨b⟩) '' {b | b ∈ fpB}),
            ∀ (hgL : (spTransvection B hAlt vs y).toEquiv ∈ GammaL K V) (σy : Perm (Fin M)),
              MatchesOnS G (projHom K V ⟨(spTransvection B hAlt vs y).toEquiv, hgL⟩) σy →
              σy ∈ genGroup gensM := by
          intro y hy
          induction hy using AddSubgroup.closure_induction with
          | mem _ hmy =>
            rcases hmy with ⟨μ, hμ, rfl⟩
            intro hgL σy hm_y
            obtain ⟨σ', hσ', hσ_eq⟩ := hb_gen (s, μ) (List.mem_flatMap.2 ⟨s, List.mem_finRange s, List.mem_map.2 ⟨μ, hμ, rfl⟩⟩)
            obtain ⟨σ'', hσ'', hm''⟩ := hpair_act (s, μ)
            rw [matchesOnS_inj_perm G hm_y (Option.some.inj (hσ_eq.symm.trans hσ'') ▸ hm'')]
            exact Subgroup.subset_closure hσ'
          | zero =>
            intro hgL σy hm_y
            have h1 : projHom K V ⟨_, hgL⟩ = 1 := by
              ext P; induction P using Projectivization.ind with
              | h u hu =>
                rw [Perm.one_apply]
                exact (Projectivization.mk_eq_mk_iff K _ _ _ hu).2 ⟨1, by
                  change (1 : K) • u = (spTransvection B hAlt vs 0) u
                  simp [spTransvection]⟩
            have hm_1 : MatchesOnS G 1 σy := h1 ▸ hm_y
            rw [matchesOnS_inj_perm G hm_1 (matchesOnS_one G)]; exact (genGroup gensM).one_mem
          | add y1 y2 _ _ hy1 hy2 =>
            intro hgL σy hm_y
            let L1 := spTransvection B hAlt vs y1
            let L2 := spTransvection B hAlt vs y2
            have hBvs : B vs vs = 0 := hAlt vs
            have hL12 : (spTransvection B hAlt vs (y1 + y2)).toEquiv = L1.toEquiv * L2.toEquiv := by
              apply Equiv.ext; intro x; simp only [Perm.mul_apply, LinearEquiv.coe_toEquiv]
              change x + ((y1 + y2) * B x vs) • vs =
                (x + (y2 * B x vs) • vs) + (y1 * B (x + (y2 * B x vs) • vs) vs) • vs
              rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hBvs, mul_zero, add_zero]
              rw [add_mul, add_smul]; abel
            have hGL1 : L1.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨L1, rfl⟩
            have hGL2 : L2.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨L2, rfl⟩
            obtain ⟨σ1, hm1⟩ := matchesOnS_of_forall G (projHom K V ⟨L1.toEquiv, hGL1⟩)
              (hS_all _ (by rw [PSp, projImage_eq_map]; exact ⟨_, spTransvection_mem_Sp B hAlt _ _, rfl⟩; exact hSp_GL))
            obtain ⟨σ2, hm2⟩ := matchesOnS_of_forall G (projHom K V ⟨L2.toEquiv, hGL2⟩)
              (hS_all _ (by rw [PSp, projImage_eq_map]; exact ⟨_, spTransvection_mem_Sp B hAlt _ _, rfl⟩; exact hSp_GL))
            have hmul_hom : projHom K V ⟨_, hgL⟩ = projHom K V ⟨L1.toEquiv, hGL1⟩ * projHom K V ⟨L2.toEquiv, hGL2⟩ := by
              rw [← (projHom K V).map_mul]; congr 1; exact Subtype.ext hL12
            have hm12 := matchesOnS_mul G hm1 hm2
            rw [← hmul_hom] at hm12
            rw [matchesOnS_inj_perm G hm_y hm12]
            exact (genGroup gensM).mul_mem (hy1 hGL1 σ1 hm1) (hy2 hGL2 σ2 hm2)
          | neg y1 _ hy1 =>
            intro hgL σy hm_y
            let L1 := spTransvection B hAlt vs y1
            have hGL1 : L1.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨L1, rfl⟩
            have hBvs : B vs vs = 0 := hAlt vs
            have hinv : (spTransvection B hAlt vs (-y1)).toEquiv = L1.toEquiv⁻¹ := by
              apply Equiv.ext; intro x; apply Equiv.injective L1.toEquiv
              rw [perm_apply_inv_self]; simp only [LinearEquiv.coe_toEquiv]
              change (x + (-y1 * B x vs) • vs) + (y1 * B (x + (-y1 * B x vs) • vs) vs) • vs = x
              rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hBvs, mul_zero, add_zero]
              rw [neg_mul, neg_smul]; abel
            obtain ⟨σ1, hm1⟩ := matchesOnS_of_forall G (projHom K V ⟨L1.toEquiv, hGL1⟩)
              (hS_all _ (by rw [PSp, projImage_eq_map]; exact ⟨_, spTransvection_mem_Sp B hAlt _ _, rfl⟩; exact hSp_GL))
            have hinv_hom : projHom K V ⟨_, hgL⟩ = (projHom K V ⟨L1.toEquiv, hGL1⟩)⁻¹ := by
              rw [← (projHom K V).map_inv]; congr 1; exact Subtype.ext hinv
            have hm1inv := matchesOnS_inv G hm1
            rw [← hinv_hom] at hm1inv
            rw [matchesOnS_inj_perm G hm_y hm1inv]
            exact (genGroup gensM).inv_mem (hy1 hGL1 σ1 hm1)
        have heq_t : ⟨_, hg_mem⟩ = (⟨(spTransvection B hAlt vs t).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) := by
          apply Subtype.ext; apply Equiv.ext; intro x; rw [htx x]
          change x + (c * B ((α : K) • vs) x) • ((α : K) • vs) = x + (t * B x vs) • vs
          have hsum : B (vs + x) (vs + x) = 0 := hAlt (vs + x)
          rw [map_add B vs x, LinearMap.add_apply, map_add, map_add, hAlt vs, hAlt x, zero_add, add_zero] at hsum
          have hBxvs : B vs x = -B x vs := eq_neg_of_add_eq_zero_left hsum
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul, hBxvs]
          congr 2; simp only [t]; ring
        have hm_t : MatchesOnS G (projHom K V ⟨(spTransvection B hAlt vs t).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩) σh := by
          rwa [← heq_t]
        exact hadd_cl t (g4_addSubgroup_closure_eq_top G fpB rfl t) (GLV_le_GammaL K V ⟨_, rfl⟩) σh hm_t

private lemma g4_su_transv_mem {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    [Nontrivial (Fin D.d → GaloisField D.p D.e)]
    {σ : GaloisField D.p D.e ≃+* GaloisField D.p D.e}
    (hσ2 : σ.symm = σ) (hσ_eq : ∀ x : Fin D.q, σ (g4_rhoE G x) = g4_rhoE G (D.frob x))
    (B : (Fin D.d → GaloisField D.p D.e) → (Fin D.d → GaloisField D.p D.e) → GaloisField D.p D.e)
    (hHerm : IsHermitianForm σ B)
    (hSing_iff : ∀ P : Fin D.N_pg, B (G.ιPG P).rep (G.ιPG P).rep = 0 ↔ P.1 < M)
    (c0 : Fin D.q) (hc0_ne : g4_rhoE G c0 ≠ 0) (hc0_anti : σ (g4_rhoE G c0) + g4_rhoE G c0 = 0)
    (fpB : List (Fin D.q)) (hfpB_def : fpB = ffFpBasis D.p D.ops ((List.finRange D.q).filter fun x => D.frob x == x))
    (hfpB_fix : ∀ μ ∈ fpB, D.frob μ = μ)
    (gensM : List (Perm (Fin M)))
    (hvs_sing : ∀ s : Fin M, B (fun k => g4_rhoE G (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k))
      (fun k => g4_rhoE G (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)) = 0)
    (hS_all : ∀ τ ∈ PSU (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e) B, ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩)
    (hgen_mem : ∀ (s : Fin M) (μ : Fin D.q), μ ∈ fpB →
      (hanti : g4_rhoE G (D.ops.mul μ c0) + σ (g4_rhoE G (D.ops.mul μ c0)) = 0) →
      ∃ σm ∈ genGroup gensM, MatchesOnS G (projHom (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)
        ⟨(suEichler hσ2 hHerm _ _ (g4_rhoE G (D.ops.mul μ c0)) (hvs_sing s) (hvs_sing s)
          (by rw [hvs_sing s, neg_zero]; exact hanti)).toEquiv,
         GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) σm)
    {s' : Fin D.d → GaloisField D.p D.e} {c : GaloisField D.p D.e}
    (hs'0 : s' ≠ 0) (hBs'0 : B s' s' = 0) (hsc_anti : σ c + c = 0)
    {g : Perm (Fin D.d → GaloisField D.p D.e)} (hgx : ∀ x, g x = x + (c * B s' x) • s')
    (hg_mem : g ∈ GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (σh : Perm (Fin M)) (hm_h : MatchesOnS G (projHom _ _ ⟨g, hg_mem⟩) σh) :
    σh ∈ genGroup gensM := by
  let K := GaloisField D.p D.e; let V := Fin D.d → K
  have hρ := g4_rhoE_ops G
  have hσ_sub : ∀ x : K, σ (σ x) = x := fun x => by have h := σ.symm_apply_apply x; rwa [hσ2] at h
  have hSUV_GL : SUV K V B ≤ GammaL K V := fun _ hg => GLV_le_GammaL K V (SLV_le_GLV K V hg.2)
  have hS_sing : ∀ (v : V) (hv0 : v ≠ 0), B v v = 0 → ∃ s : Fin M,
      G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K v hv0 := fun v hv0 hBv => by
    obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K v hv0)
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv0).1
      ((Projectivization.mk_rep (G.ιPG P)).trans hP)
    have hBP : B (G.ιPG P).rep (G.ιPG P).rep = 0 := by
      rw [← hα]
      change B ((α : K) • v) ((α : K) • v) = 0
      rw [herm_smul_left hHerm, hHerm.2.1, hBv, mul_zero, mul_zero]
    exact ⟨⟨P.1, (hSing_iff P).1 hBP⟩, by rw [← hP]⟩
  obtain ⟨s, α, hs_eq⟩ := g4_normalize_sing G (fun v => B v v = 0) hS_sing hs'0 hBs'0
  let vs : V := fun k => g4_rhoE G (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)
  let t := c * (α : K) * σ (α : K)
  have ht_anti : t + σ t = 0 := by
    dsimp only [t]; rw [map_mul, map_mul, hσ_sub]
    calc c * (α : K) * σ (α : K) + σ c * σ (α : K) * (α : K)
        = (σ c + c) * ((α : K) * σ (α : K)) := by ring
      _ = 0 := by rw [hsc_anti, zero_mul]
  let z := t / g4_rhoE G c0
  have hz_fix : σ z = z := by
    dsimp only [z]; rw [map_div₀]
    rw [eq_neg_of_add_eq_zero_right ht_anti, eq_neg_of_add_eq_zero_left hc0_anti, neg_div_neg_eq]
  have hz_mem : z ∈ AddSubgroup.closure ((fun b => g4_rhoE G b) '' {b | b ∈ fpB}) := by
    have hspec_f := ffFpBasis_spec (q := D.q) (p := D.p) (g4_rhoE G) hρ.1 hρ.2.1 hρ.2.2.1 hρ.2.2.2
      ((List.finRange D.q).filter fun x => D.frob x == x)
    let bz := (g4_rhoE G).symm z
    have hbz_mem : bz ∈ (List.finRange D.q).filter fun x => D.frob x == x := by
      rw [List.mem_filter]; refine ⟨List.mem_finRange bz, beq_iff_eq.2 ?_⟩
      apply (g4_rhoE G).injective
      rw [← hσ_eq, show g4_rhoE G bz = z from (g4_rhoE G).apply_symm_apply z, hz_fix]
    have h1 := hspec_f.2 bz hbz_mem
    have h2 : g4_rhoE G bz = z := (g4_rhoE G).apply_symm_apply z
    rw [h2, ← hfpB_def] at h1
    exact h1
  have hy_fix : ∀ y ∈ AddSubgroup.closure ((fun b => g4_rhoE G b) '' {b | b ∈ fpB}), σ y = y := fun y hy' => by
    let fixSub : AddSubgroup K :=
      { carrier := {x : K | σ x = x}
        zero_mem' := map_zero σ
        add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
        neg_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_neg, ha] }
    have h_sub : AddSubgroup.closure ((fun b => g4_rhoE G b) '' {b | b ∈ fpB}) ≤ fixSub := by
      rw [AddSubgroup.closure_le]; rintro x ⟨μ, hμ, rfl⟩
      change σ (g4_rhoE G μ) = g4_rhoE G μ; rw [hσ_eq, hfpB_fix μ hμ]
    exact h_sub hy'
  have h_scale_cl : ∀ y ∈ AddSubgroup.closure ((fun b => g4_rhoE G b) '' {b | b ∈ fpB}),
      (hy_anti : y * g4_rhoE G c0 + σ (y * g4_rhoE G c0) = 0) →
      ∀ (hgL : (suEichler hσ2 hHerm vs vs (y * g4_rhoE G c0) (hvs_sing s) (hvs_sing s)
          (by rw [hvs_sing s, neg_zero]; exact hy_anti)).toEquiv ∈ GammaL K V)
        (σy : Perm (Fin M)),
        MatchesOnS G (projHom K V ⟨_, hgL⟩) σy → σy ∈ genGroup gensM := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem _ hmy =>
      rcases hmy with ⟨μ, hμ, rfl⟩
      intro hy_anti hgL σy hm_y
      have heq_y : g4_rhoE G μ * g4_rhoE G c0 = g4_rhoE G (D.ops.mul μ c0) := (hρ.2.2.2 μ c0).symm
      have hanti' : g4_rhoE G (D.ops.mul μ c0) + σ (g4_rhoE G (D.ops.mul μ c0)) = 0 := by
        rw [← heq_y]; exact hy_anti
      obtain ⟨σ', hσ', hm'⟩ := hgen_mem s μ hμ hanti'
      have hσy_eq : σy = σ' := by
        refine matchesOnS_inj_perm G hm_y ?_
        convert hm' using 2
        apply Subtype.ext; apply Equiv.ext; intro x
        simp only [LinearEquiv.coe_toEquiv]; change x + (B vs x + (g4_rhoE G μ * g4_rhoE G c0) * B vs x) • vs - B vs x • vs = _
        rw [heq_y]; rfl
      rwa [hσy_eq]
    | zero =>
      intro _ hgL σy hm_y
      have h1 : projHom K V ⟨_, hgL⟩ = 1 := by
        ext P; induction P using Projectivization.ind with
        | h u hu =>
          rw [Perm.one_apply]
          exact (Projectivization.mk_eq_mk_iff K _ _ _ hu).2 ⟨1, by
            rw [one_smul]
            change u = u + (B vs u + (0 * g4_rhoE G c0) * B vs u) • vs - B vs u • vs; simp⟩
      have hm_1 : MatchesOnS G 1 σy := h1 ▸ hm_y
      rw [matchesOnS_inj_perm G hm_1 (matchesOnS_one G)]; exact (genGroup gensM).one_mem
    | add y1 y2 hy1_mem hy2_mem hy1 hy2 =>
      intro hy_anti hgL σy hm_y
      have ha1 : y1 * g4_rhoE G c0 + σ (y1 * g4_rhoE G c0) = 0 := by
        rw [map_mul, hy_fix y1 hy1_mem]; calc y1 * g4_rhoE G c0 + y1 * σ (g4_rhoE G c0) = y1 * (σ (g4_rhoE G c0) + g4_rhoE G c0) := by ring
          _ = 0 := by rw [hc0_anti, mul_zero]
      have ha2 : y2 * g4_rhoE G c0 + σ (y2 * g4_rhoE G c0) = 0 := by
        rw [map_mul, hy_fix y2 hy2_mem]; calc y2 * g4_rhoE G c0 + y2 * σ (g4_rhoE G c0) = y2 * (σ (g4_rhoE G c0) + g4_rhoE G c0) := by ring
          _ = 0 := by rw [hc0_anti, mul_zero]
      let L1 := suEichler hσ2 hHerm vs vs (y1 * g4_rhoE G c0) (hvs_sing s) (hvs_sing s) (by rw [hvs_sing s, neg_zero]; exact ha1)
      let L2 := suEichler hσ2 hHerm vs vs (y2 * g4_rhoE G c0) (hvs_sing s) (hvs_sing s) (by rw [hvs_sing s, neg_zero]; exact ha2)
      have hL12 : (suEichler hσ2 hHerm vs vs ((y1 + y2) * g4_rhoE G c0) (hvs_sing s) (hvs_sing s)
          (by rw [hvs_sing s, neg_zero]; exact hy_anti)).toEquiv = L1.toEquiv * L2.toEquiv := by
        apply Equiv.ext; intro x; simp only [Perm.mul_apply, LinearEquiv.coe_toEquiv]
        change x + (B vs x + ((y1 + y2) * g4_rhoE G c0) * B vs x) • vs - B vs x • vs =
          (x + (B vs x + (y2 * g4_rhoE G c0) * B vs x) • vs - B vs x • vs) +
            (B vs (x + (B vs x + (y2 * g4_rhoE G c0) * B vs x) • vs - B vs x • vs) +
              (y1 * g4_rhoE G c0) * B vs (x + (B vs x + (y2 * g4_rhoE G c0) * B vs x) • vs - B vs x • vs)) • vs -
            B vs (x + (B vs x + (y2 * g4_rhoE G c0) * B vs x) • vs - B vs x • vs) • vs
        have hBadd : B vs (x + (B vs x + (y2 * g4_rhoE G c0) * B vs x) • vs - B vs x • vs) = B vs x := by
          rw [sub_eq_add_neg, ← neg_smul, hHerm.1, hHerm.1,
            hHerm.2.1, hHerm.2.1, hvs_sing s, mul_zero, mul_zero, add_zero, add_zero]
        rw [hBadd, add_mul, add_mul, add_smul, add_smul]; module
      have hGL1 : L1.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨L1, rfl⟩
      have hGL2 : L2.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨L2, rfl⟩
      obtain ⟨σ1, hm1⟩ := matchesOnS_of_forall G (projHom K V ⟨L1.toEquiv, hGL1⟩)
        (hS_all _ (by rw [PSU, projImage_eq_map]; exact ⟨_, suEichler_mem_SUV hσ2 hHerm _ _ _ _ _ _, rfl⟩; exact hSUV_GL))
      obtain ⟨σ2, hm2⟩ := matchesOnS_of_forall G (projHom K V ⟨L2.toEquiv, hGL2⟩)
        (hS_all _ (by rw [PSU, projImage_eq_map]; exact ⟨_, suEichler_mem_SUV hσ2 hHerm _ _ _ _ _ _, rfl⟩; exact hSUV_GL))
      have hmul_hom : projHom K V ⟨_, hgL⟩ = projHom K V ⟨L1.toEquiv, hGL1⟩ * projHom K V ⟨L2.toEquiv, hGL2⟩ := by
        rw [← (projHom K V).map_mul]; congr 1; exact Subtype.ext hL12
      have hm12 := matchesOnS_mul G hm1 hm2
      rw [← hmul_hom] at hm12
      rw [matchesOnS_inj_perm G hm_y hm12]
      exact (genGroup gensM).mul_mem (hy1 ha1 hGL1 σ1 hm1) (hy2 ha2 hGL2 σ2 hm2)
    | neg y1 hy1_mem hy1 =>
      intro hy_anti hgL σy hm_y
      have ha1 : y1 * g4_rhoE G c0 + σ (y1 * g4_rhoE G c0) = 0 := by
        rw [map_mul, hy_fix y1 hy1_mem]; calc y1 * g4_rhoE G c0 + y1 * σ (g4_rhoE G c0) = y1 * (σ (g4_rhoE G c0) + g4_rhoE G c0) := by ring
          _ = 0 := by rw [hc0_anti, mul_zero]
      let L1 := suEichler hσ2 hHerm vs vs (y1 * g4_rhoE G c0) (hvs_sing s) (hvs_sing s) (by rw [hvs_sing s, neg_zero]; exact ha1)
      have hGL1 : L1.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨L1, rfl⟩
      have hinv : (suEichler hσ2 hHerm vs vs ((-y1) * g4_rhoE G c0) (hvs_sing s) (hvs_sing s)
          (by rw [hvs_sing s, neg_zero]; exact hy_anti)).toEquiv = L1.toEquiv⁻¹ := by
        apply Equiv.ext; intro x; apply Equiv.injective L1.toEquiv
        rw [perm_apply_inv_self]; simp only [LinearEquiv.coe_toEquiv]
        let x' := x + (B vs x + ((-y1) * g4_rhoE G c0) * B vs x) • vs - B vs x • vs
        have hBx' : B vs x' = B vs x := by
          dsimp only [x']; rw [sub_eq_add_neg, ← neg_smul, hHerm.1, hHerm.1,
            hHerm.2.1, hHerm.2.1, hvs_sing s, mul_zero, mul_zero, add_zero, add_zero]
        change x' + (B vs x' + (y1 * g4_rhoE G c0) * B vs x') • vs - B vs x' • vs = x
        rw [hBx']; dsimp only [x']; simp only [neg_mul, add_smul, neg_smul, sub_eq_add_neg]; abel
      obtain ⟨σ1, hm1⟩ := matchesOnS_of_forall G (projHom K V ⟨L1.toEquiv, hGL1⟩)
        (hS_all _ (by rw [PSU, projImage_eq_map]; exact ⟨_, suEichler_mem_SUV hσ2 hHerm _ _ _ _ _ _, rfl⟩; exact hSUV_GL))
      have hinv_hom : projHom K V ⟨_, hgL⟩ = (projHom K V ⟨L1.toEquiv, hGL1⟩)⁻¹ := by
        rw [← (projHom K V).map_inv]; congr 1; exact Subtype.ext hinv
      have hm1inv := matchesOnS_inv G hm1
      rw [← hinv_hom] at hm1inv
      rw [matchesOnS_inj_perm G hm_y hm1inv]
      exact (genGroup gensM).inv_mem (hy1 ha1 hGL1 σ1 hm1)
  have hz_c0 : z * g4_rhoE G c0 = t := div_mul_cancel₀ t hc0_ne
  have ht_anti' : z * g4_rhoE G c0 + σ (z * g4_rhoE G c0) = 0 := by rw [hz_c0]; exact ht_anti
  let Lz := suEichler hσ2 hHerm vs vs (z * g4_rhoE G c0) (hvs_sing s) (hvs_sing s)
    (by rw [hvs_sing s, neg_zero]; exact ht_anti')
  have hGLz : Lz.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨Lz, rfl⟩
  have heq_t : (⟨g, hg_mem⟩ : GammaL K V) = ⟨Lz.toEquiv, hGLz⟩ := by
    apply Subtype.ext; apply Equiv.ext; intro x; rw [hgx x, hs_eq]
    change x + (c * B ((α : K) • vs) x) • ((α : K) • vs) = x + (B vs x + (z * g4_rhoE G c0) * B vs x) • vs - B vs x • vs
    rw [hz_c0, herm_smul_left hHerm, smul_smul]; simp only [t, add_smul]; module
  have hm_t : MatchesOnS G (projHom K V ⟨Lz.toEquiv, hGLz⟩) σh := by rwa [← heq_t]
  exact h_scale_cl z hz_mem ht_anti' hGLz σh hm_t

private lemma g4_su_closure_eq_of_e {p e f0 d : ℕ} [Fact p.Prime] (he : e = 2 * f0)
    (hPrimLit : PrimitiveLiterature)
    (σ : GaloisField p e ≃+* GaloisField p e)
    (B : (Fin d → GaloisField p e) → (Fin d → GaloisField p e) → GaloisField p e)
    (hf0 : 1 ≤ f0) (hd : 4 ≤ d) (hσ2 : σ.symm = σ) (hσne : σ ≠ RingEquiv.refl _)
    (hHerm : IsHermitianForm σ B) :
    SUV (GaloisField p e) (Fin d → GaloisField p e) B =
      Subgroup.closure {g : Perm (Fin d → GaloisField p e) |
        ∃ (s : Fin d → GaloisField p e) (c : GaloisField p e),
          s ≠ 0 ∧ B s s = 0 ∧ σ c + c = 0 ∧ ∀ x, g x = x + (c * B s x) • s} := by
  subst he
  exact (hPrimLit.classicalPolarTrans.1 p f0 d σ B hf0 hd hσ2 hσne hHerm).2.1

theorem g4SocleGensM?_su {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (hPrimLit : PrimitiveLiterature) (hk : D.kind = .su) :
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    ∃ σ : K ≃+* K, σ.symm = σ ∧ σ ≠ RingEquiv.refl K ∧
      (∀ x : Fin D.q, σ (G.eF ⟨x⟩) = G.eF ⟨D.frob x⟩) ∧
      let B := hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat
      IsHermitianForm σ B ∧
      ∃ gensM : List (Perm (Fin M)),
        g4SocleGensM? D G.hMleN = some gensM ∧
        gensM.length ≤ M * D.d * D.q ∧
        genGroup gensM = pullbackS G (PSU K V B) := by
  let K := GaloisField D.p D.e; let V := Fin D.d → K
  haveI : Nontrivial (Fin D.d → GaloisField D.p D.e) := g4_nontrivial_V G
  let ρ : Fin D.q → K := g4_rhoE G
  have hρ := g4_rhoE_ops G
  have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
  rcases hspec with ⟨f0, hf2, hf0, _, _, σ, hσ2, hσne, hσ_eq, hHerm, hSing_iff, _, _⟩
  let B := hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat
  have hσ_eq' : ∀ x : Fin D.q, σ (ρ x) = ρ (D.frob x) := hσ_eq
  have hσ_sub : ∀ x : K, σ (σ x) = x := fun x => by have h := σ.symm_apply_apply x; rwa [hσ2] at h
  have h_ex_c0 : ∃ c0 : Fin D.q,
      (List.finRange D.q).find? (fun c => c != D.ops.zero && D.ops.add (D.frob c) c == D.ops.zero) = some c0 ∧
      c0 ≠ D.ops.zero ∧ D.ops.add (D.frob c0) c0 = D.ops.zero := by
    cases hf : (List.finRange D.q).find? (fun c => c != D.ops.zero && D.ops.add (D.frob c) c == D.ops.zero) with
    | some c0 =>
      have hp := List.find?_some (p := fun c => c != D.ops.zero && D.ops.add (D.frob c) c == D.ops.zero) hf
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hp
      exact ⟨c0, rfl, hp.1, hp.2⟩
    | none =>
      exfalso
      have h_ex_K : ∃ c : K, c ≠ 0 ∧ σ c + c = 0 := by
        by_cases hp2 : D.p = 2
        · haveI : CharP K 2 := by rw [← hp2]; infer_instance
          exact ⟨1, one_ne_zero, by rw [map_one, CharTwo.add_self_eq_zero]⟩
        · obtain ⟨z, hz⟩ : ∃ z : K, σ z ≠ z := by
            by_contra h; push Not at h; exact hσne (RingEquiv.ext h)
          exact ⟨z - σ z, sub_ne_zero.2 hz.symm, by rw [map_sub, hσ_sub]; ring⟩
      obtain ⟨c, hc0, hcs⟩ := h_ex_K
      let c' := (g4_rhoE G).symm c
      have hc'0 : c' ≠ D.ops.zero := fun h => hc0 (by
        have h1 : g4_rhoE G c' = c := (g4_rhoE G).apply_symm_apply c
        rw [h, hρ.1] at h1; exact h1.symm)
      have hc's : D.ops.add (D.frob c') c' = D.ops.zero := by
        apply (g4_rhoE G).injective
        dsimp only [ρ] at *
        rw [hρ.2.2.1, hρ.1, ← hσ_eq', show g4_rhoE G c' = c from (g4_rhoE G).apply_symm_apply c, hcs]
      have hmem := List.find?_eq_none.1 hf c' (List.mem_finRange c')
      simp [hc'0, hc's] at hmem
  obtain ⟨c0, hc0_find, hc0_ne, hc0_add⟩ := h_ex_c0
  have hc0_K_ne : ρ c0 ≠ 0 := fun h0 => hc0_ne ((g4_rhoE G).injective (h0.trans hρ.1.symm))
  have hc0_anti : σ (ρ c0) + ρ c0 = 0 := by
    have h1 : g4_rhoE G (D.ops.add (D.frob c0) c0) = g4_rhoE G D.ops.zero := congrArg (g4_rhoE G) hc0_add
    rw [hρ.2.2.1, hρ.1] at h1
    change G.eF ⟨D.frob c0⟩ + G.eF ⟨c0⟩ = 0 at h1
    rwa [← hσ_eq c0] at h1
  let fixElems := (List.finRange D.q).filter fun x => D.frob x == x
  let fpB := ffFpBasis D.p D.ops fixElems
  let pairs := (List.finRange M).flatMap fun s => fpB.map fun μ => (s, μ)
  let matOf : Fin M × Fin D.q → Fin D.d → Fin D.d → Fin D.q := fun (s, μ) =>
    ffSuTransMat D.ops D.frob D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) (D.ops.mul μ c0)
  have hvs_sing : ∀ s : Fin M, B (fun k => g4_rhoE G (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k))
      (fun k => g4_rhoE G (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)) = 0 := fun s => by
    obtain ⟨hv_c, hι⟩ := coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
    have hP := (hSing_iff ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).2 s.2
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG _).rep_ne_zero hv_c).1
      ((Projectivization.mk_rep (G.ιPG _)).trans hι.symm)
    have hB0 : B ((α : K) • fun k => g4_rhoE G (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k))
        ((α : K) • fun k => g4_rhoE G (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)) = 0 := by
      have hα' : (α : K) • (fun k => g4_rhoE G (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)) =
          (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep := hα
      rw [hα']; exact hP
    dsimp only [B] at hB0 ⊢
    rw [herm_smul_left hHerm, hHerm.2.1, mul_eq_zero, mul_eq_zero] at hB0
    rcases hB0 with h | h | h
    · exact absurd h ((map_ne_zero σ).2 α.ne_zero)
    · exact absurd h α.ne_zero
    · exact h
  have hfpB_fix : ∀ μ ∈ fpB, D.frob μ = μ := fun μ hμ => by
    have hspec_f := ffFpBasis_spec (q := D.q) (p := D.p) (g4_rhoE G) hρ.1 hρ.2.1 hρ.2.2.1 hρ.2.2.2 fixElems
    have hmem := hspec_f.1 μ hμ
    rw [List.mem_filter] at hmem
    exact beq_iff_eq.1 hmem.2
  have hμc0_anti : ∀ μ ∈ fpB, g4_rhoE G (D.ops.mul μ c0) + σ (g4_rhoE G (D.ops.mul μ c0)) = 0 := fun μ hμ => by
    have hmul : g4_rhoE G (D.ops.mul μ c0) = g4_rhoE G μ * g4_rhoE G c0 := hρ.2.2.2 μ c0
    have hσμ : σ (g4_rhoE G μ) = g4_rhoE G μ := by rw [hσ_eq', hfpB_fix μ hμ]
    rw [hmul, map_mul, hσμ]
    calc g4_rhoE G μ * g4_rhoE G c0 + g4_rhoE G μ * σ (g4_rhoE G c0) =
          g4_rhoE G μ * (σ (g4_rhoE G c0) + g4_rhoE G c0) := by ring
      _ = 0 := by rw [hc0_anti, mul_zero]
  have hSUV_GL : SUV K V B ≤ GammaL K V := fun _ hg => GLV_le_GammaL K V (SLV_le_GLV K V hg.2)
  have hS_all : ∀ τ ∈ PSU K V B, ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩ := fun τ hτ s => by
    rw [PSU, projImage_eq_map] at hτ
    case hS => exact hSUV_GL
    rcases hτ with ⟨⟨g, hgGL⟩, hgSUV, rfl⟩
    let pt := G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
    have hv' : g pt.rep ≠ 0 := fun h => pt.rep_ne_zero (g.injective (h.trans (GammaL_map_zero K V hgGL).symm))
    have hP0 : B pt.rep pt.rep = 0 := (hSing_iff ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).2 s.2
    have hg0 : B (g pt.rep) (g pt.rep) = 0 := by
      rcases hgSUV.1 with ⟨L, hL_eq, hL_B⟩
      have h0 : B (L pt.rep) (L pt.rep) = B pt.rep pt.rep := hL_B pt.rep pt.rep
      have hgpt : g pt.rep = L pt.rep := by
        change (GammaL K V).subtype ⟨g, hgGL⟩ pt.rep = L pt.rep
        rw [hL_eq]; rfl
      rw [hgpt]; exact h0.trans hP0
    obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K (g pt.rep) hv')
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv').1
      ((Projectivization.mk_rep (G.ιPG P)).trans hP)
    have hBP : B (G.ιPG P).rep (G.ιPG P).rep = 0 := by
      rw [← hα]
      change B ((α : K) • (g pt.rep)) ((α : K) • (g pt.rep)) = 0
      dsimp only [B] at hg0 ⊢
      rw [herm_smul_left hHerm, hHerm.2.1, hg0, mul_zero, mul_zero]
    refine ⟨⟨P.1, (hSing_iff P).1 hBP⟩, ?_⟩
    dsimp only [pt] at hv' ⊢
    conv_lhs => rw [← Projectivization.mk_rep (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)]
    change projPerm ⟨g, hgGL⟩ (Projectivization.mk K _ _) = _
    rw [projPerm_mk ⟨g, hgGL⟩ _ _ hv', ← hP]
  have hpair_act : ∀ (p : Fin M × Fin D.q) (hp2 : p.2 ∈ fpB), ∃ σm : Perm (Fin M),
      ffMatActionM? D G.hMleN (matOf p) = some σm ∧ MatchesOnS G (projHom K V
        ⟨(suEichler hσ2 hHerm _ _ (g4_rhoE G (D.ops.mul p.2 c0)) (hvs_sing p.1) (hvs_sing p.1)
          (by have h0 := hvs_sing p.1; dsimp only [B] at h0; rw [h0, neg_zero]; exact hμc0_anti p.2 hp2)).toEquiv,
         GLV_le_GammaL K V ⟨_, rfl⟩⟩) σm := fun ⟨s, μ⟩ hμ => by
    refine ffMatActionM?_spec G (matOf (s, μ)) _ (fun v => ?_) (hS_all _ (by
      rw [PSU, projImage_eq_map]; exact ⟨_, suEichler_mem_SUV hσ2 hHerm _ _ _ _ _ _, rfl⟩; exact hSUV_GL))
    refine ffSuTransMat_eq G hσ2 hσ_eq B hHerm rfl _ (D.ops.mul μ c0) (hvs_sing s) ?_ v
    change g4_rhoE G (D.ops.mul μ c0) + σ _ = 0; exact hμc0_anti μ hμ
  let pairsSub := pairs.attach
  have hact_attach : ∀ a : {p // p ∈ pairs}, ∃ σm : Perm (Fin M),
      ffMatActionM? D G.hMleN (matOf a.1) = some σm := fun ⟨p, hp⟩ => by
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hp
    rcases hp with ⟨s', μ', hμ', rfl⟩
    exact let ⟨σm, hσm, _⟩ := hpair_act (s', μ') hμ'; ⟨σm, hσm⟩
  obtain ⟨gensM, hgensM_eq, hlen, hf_gen, hb_gen⟩ :=
    g4_mapM_action_spec G (fun a : {p // p ∈ pairs} => matOf a.1) hact_attach pairsSub
  have hmap_attach : (pairsSub.map fun a => matOf a.1) = pairs.map matOf := by simp [pairsSub]
  rw [hmap_attach] at hgensM_eq
  have hdef : g4SocleGensM? D G.hMleN = (pairs.map matOf).mapM (ffMatActionM? D G.hMleN) := by
    unfold g4SocleGensM?; rw [hk]; dsimp only; rw [hc0_find]; dsimp only
    rw [List.map_flatMap]; congr 1
    exact congrArg List.flatten (List.map_congr_left fun s _ => by simp [List.map_map, matOf, fpB, fixElems])
  refine ⟨σ, hσ2, hσne, hσ_eq, hHerm, gensM, hdef.trans hgensM_eq, ?_, ?_⟩
  · rw [hlen, List.length_attach]
    have hfp_len := ffFpBasis_length_le D.p D.ops fixElems
    have hfix_len : fixElems.length ≤ D.q := (List.length_filter_le _ _).trans (by simp)
    have hpairs_len : pairs.length ≤ M * fpB.length := by
      have : ∀ l : List (Fin M), (l.flatMap fun s => fpB.map fun μ => (s, μ)).length ≤ l.length * fpB.length := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih => rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_one_mul]; omega
      simpa only [List.length_finRange] using this (List.finRange M)
    have hd1 : 1 ≤ D.d := by have := G.hd9; omega
    calc pairs.length ≤ M * fpB.length := hpairs_len
      _ ≤ M * D.q := Nat.mul_le_mul_left M (hfp_len.trans hfix_len)
      _ ≤ M * (D.d * D.q) := Nat.mul_le_mul_left M (Nat.le_mul_of_pos_left D.q hd1)
      _ = M * D.d * D.q := (Nat.mul_assoc _ _ _).symm
  · have htr_cl := g4_su_closure_eq_of_e hf2 hPrimLit σ B hf0 (by have := G.hd9; omega) hσ2 hσne hHerm
    apply le_antisymm
    · rw [genGroup, Subgroup.closure_le]
      intro σm hσm; obtain ⟨⟨p, hp⟩, _, hp_act⟩ := hf_gen σm hσm
      have hp' := hp
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hp'
      rcases hp' with ⟨s', μ', hμ', rfl⟩
      obtain ⟨σ', hσ', hm'⟩ := hpair_act (s', μ') hμ'
      have hτ_in : projHom K V ⟨(suEichler hσ2 hHerm _ _ (g4_rhoE G (D.ops.mul μ' c0)) (hvs_sing s') (hvs_sing s')
          (by have h0 := hvs_sing s'; dsimp only [B] at h0; rw [h0, neg_zero]; exact hμc0_anti μ' hμ')).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ ∈ PSU K V B := by
        rw [PSU, projImage_eq_map]; exact ⟨_, suEichler_mem_SUV hσ2 hHerm _ _ _ _ _ _, rfl⟩; exact hSUV_GL
      exact ⟨_, hτ_in, (Option.some.inj (hp_act.symm.trans hσ')) ▸ hm'⟩
    · refine g4_pullbackS_closure_le G gensM (SUV K V B) (PSU K V B)
        {g | ∃ (s : V) (c : K), s ≠ 0 ∧ B s s = 0 ∧ σ c + c = 0 ∧ ∀ x, g x = x + (c * B s x) • s}
        hSUV_GL
        htr_cl
        (fun τ => by rw [PSU, projImage_eq_map]; rfl; exact hSUV_GL)
        hS_all ?_
      rintro g ⟨s', c, hs'0, hBs'0, hsc_anti, hgx⟩ hg_mem σh hm_h
      refine g4_su_transv_mem G hσ2 hσ_eq' B hHerm hSing_iff c0 hc0_K_ne hc0_anti fpB rfl hfpB_fix
        gensM hvs_sing hS_all (fun s μ hμ hanti => ?_) hs'0 hBs'0 hsc_anti hgx hg_mem σh hm_h
      have hp_mem : (s, μ) ∈ pairs := List.mem_flatMap.2 ⟨s, List.mem_finRange s, List.mem_map.2 ⟨μ, hμ, rfl⟩⟩
      obtain ⟨σ', hσ', hσ_eq'⟩ := hb_gen ⟨(s, μ), hp_mem⟩ (List.mem_attach pairs ⟨(s, μ), hp_mem⟩)
      obtain ⟨σ'', hσ'', hm''⟩ := hpair_act (s, μ) hμ
      exact ⟨σ', Subgroup.subset_closure hσ', (Option.some.inj (hσ_eq'.symm.trans hσ'')) ▸ hm''⟩

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer
