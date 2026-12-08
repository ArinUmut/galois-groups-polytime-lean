import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterBasis
import GaloisGroups.E2E.Classical.Transvections
import GaloisGroups.E2E.Geometry.PGen1

/-!
# `F3.cl b = 1` affine outer solver core, part A

Shared `List`/field helpers, line representatives (`projLineReps_spec`, `ker_projHom_eq_scalars`),
generator soundness (`unitaryS0Gens?_spec`, `orthS0Gens?_spec`), and the basis/frobenius helpers
through `basisFrobPow_vecOf`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP

open scoped Pointwise commutatorElement Matrix

noncomputable section

section Part1_LinesAndS0Gens

theorem permCongr_one_perm {α β : Type*} (e : α ≃ β) : e.permCongr (1 : Perm α) = 1 := Equiv.permCongr_refl e

theorem list_mapM_length {α β : Type*} (f : α → Option β) (l : List α) (bs : List β)
    (h : l.mapM f = some bs) : bs.length = l.length := by
  induction l generalizing bs with
  | nil => cases h; rfl
  | cons x xs ih =>
      cases hx : f x with
      | none => simp [List.mapM_cons, hx] at h
      | some b =>
          cases hs : xs.mapM f with
          | none => simp [List.mapM_cons, hx, hs] at h
          | some bs' =>
              simp only [List.mapM_cons, hx, hs] at h
              cases h
              simp [ih bs' hs]

theorem list_mapM_map_eq {α β : Type*} (f : α → Option β) (g : β → α) (l : List α) (bs : List β)
    (h : l.mapM f = some bs) (hg : ∀ x ∈ l, ∀ y, f x = some y → g y = x) : bs.map g = l := by
  induction l generalizing bs with
  | nil => cases h; rfl
  | cons x xs ih =>
      cases hx : f x with
      | none => simp [List.mapM_cons, hx] at h
      | some b =>
          cases hs : xs.mapM f with
          | none => simp [List.mapM_cons, hx, hs] at h
          | some bs' =>
              simp only [List.mapM_cons, hx, hs] at h
              cases h
              simp [hg x List.mem_cons_self b hx, ih bs' hs fun a ha => hg a (List.mem_cons_of_mem _ ha)]

theorem list_mapM_nodup {α β : Type*} (f : α → Option β) (l : List α) (bs : List β)
    (hnd : l.Nodup) (h : l.mapM f = some bs)
    (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, ∀ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) : bs.Nodup := by
  have hmem : ∀ (l : List α) (bs : List β), l.mapM f = some bs → ∀ b ∈ bs, ∃ a ∈ l, f a = some b := by
    intro l; induction l with
    | nil => intro bs h b hb; cases h; cases hb
    | cons x xs ih =>
        intro bs h b hb
        cases hx : f x with
        | none => simp [List.mapM_cons, hx] at h
        | some b0 =>
            cases hs : xs.mapM f with
            | none => simp [List.mapM_cons, hx, hs] at h
            | some bs' =>
                simp only [List.mapM_cons, hx, hs] at h
                cases h
                rcases List.mem_cons.1 hb with rfl | hb'
                · exact ⟨x, List.mem_cons_self, hx⟩
                · obtain ⟨a, ha, hfa⟩ := ih bs' hs b hb'; exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
  induction l generalizing bs with
  | nil => cases h; exact List.nodup_nil
  | cons x xs ih =>
      cases hx : f x with
      | none => simp [List.mapM_cons, hx] at h
      | some b =>
          cases hs : xs.mapM f with
          | none => simp [List.mapM_cons, hx, hs] at h
          | some bs' =>
              simp only [List.mapM_cons, hx, hs] at h
              cases h
              rw [List.nodup_cons] at hnd ⊢
              refine ⟨fun hm => ?_, ih bs' hnd.2 hs fun a1 h1 a2 h2 b' hf1 hf2 =>
                hinj a1 (List.mem_cons_of_mem _ h1) a2 (List.mem_cons_of_mem _ h2) b' hf1 hf2⟩
              obtain ⟨y, hy, hfy⟩ := hmem xs bs' hs b hm
              exact hnd.1 ((hinj x List.mem_cons_self y (List.mem_cons_of_mem _ hy) b hx hfy) ▸ hy)

theorem list_mapM_prop {α β : Type*} (f : α → Option β) (P : α → β → Prop) (l : List α)
    (hf : ∀ a ∈ l, ∃ b, f a = some b ∧ P a b) :
    (∃ bs, l.mapM f = some bs) ∧
    ∀ bs, l.mapM f = some bs → (∀ b ∈ bs, ∃ a ∈ l, f a = some b ∧ P a b) ∧ (∀ a ∈ l, ∃ b ∈ bs, f a = some b ∧ P a b) := by
  induction l with
  | nil => exact ⟨⟨[], rfl⟩, fun bs hbs => by simp [List.mapM_nil] at hbs; subst hbs; simp⟩
  | cons x xs ih =>
      obtain ⟨b₀, hb₀, hPb⟩ := hf x List.mem_cons_self
      obtain ⟨⟨bs₀, hbs₀⟩, hall⟩ := ih fun a ha => hf a (List.mem_cons_of_mem _ ha)
      refine ⟨⟨b₀ :: bs₀, by simp [List.mapM_cons, hb₀, hbs₀]⟩, fun bs hbs => ?_⟩
      cases hx : f x with
      | none => simp [List.mapM_cons, hx] at hbs
      | some b =>
          cases hs : xs.mapM f with
          | none => simp [List.mapM_cons, hx, hs] at hbs
          | some bs' =>
              simp only [List.mapM_cons, hx, hs] at hbs
              cases hbs
              have hbs' : bs' = bs₀ := by rw [hs] at hbs₀; exact Option.some.inj hbs₀
              have hb' : b = b₀ := by rw [hx] at hb₀; exact Option.some.inj hb₀
              rw [hbs'] at ⊢
              rw [hb'] at hx ⊢
              obtain ⟨h1, h2⟩ := hall bs₀ hbs₀; constructor
              · intro b hb; rcases List.mem_cons.1 hb with rfl | hbm
                · exact ⟨x, List.mem_cons_self, hx, hPb⟩
                · obtain ⟨a, ha, hfa, hPa⟩ := h1 b hbm; exact ⟨a, List.mem_cons_of_mem _ ha, hfa, hPa⟩
              · intro a ha; rcases List.mem_cons.1 ha with rfl | ham
                · exact ⟨b₀, List.mem_cons_self, hb₀, hPb⟩
                · obtain ⟨b, hb, hfa, hPa⟩ := h2 a ham; exact ⟨b, List.mem_cons_of_mem _ hb, hfa, hPa⟩

theorem ffPrimGen?_ne_zero {q : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h0 : ρ ops.zero = 0) {ζ : Fin q} (hζ : ffPrimGen? q ops = some ζ) : ρ ζ ≠ 0 := by
  have hp := List.find?_some hζ; simp only [Bool.and_eq_true, bne_iff_ne] at hp
  exact fun h => hp.1.1 (ρ.injective (h.trans h0.symm))

private theorem find?_finRange_fst {m : ℕ} (p : Fin m → Bool) {i : Fin m}
    (hi : (List.finRange m).find? p = some i) : p i = true ∧ ∀ j : Fin m, j.1 < i.1 → p j = false := by
  refine ⟨List.find?_some hi, fun j hj => ?_⟩
  have hgen : ∀ (l : List (Fin m)), l.Pairwise (· < ·) → l.find? p = some i → ∀ j ∈ l, j < i → p j = false := by
    intro l; induction l with | nil => intro _ h; cases h | cons x xs ih =>
      intro hp h j hj hlt
      cases hpx : p x with
      | true =>
          rw [List.find?_cons_of_pos hpx] at h
          cases h
          rcases List.mem_cons.1 hj with rfl | hmem
          · exact absurd hlt (lt_irrefl _)
          · exact absurd hlt (not_lt_of_gt (List.rel_of_pairwise_cons hp hmem))
      | false =>
          rw [List.find?_cons_of_neg (by rw [hpx]; simp)] at h
          rcases List.mem_cons.1 hj with rfl | hmem
          · exact hpx
          · exact ih (List.pairwise_cons.1 hp).2 h j hmem hlt
  exact hgen (List.finRange m) (List.pairwise_iff_getElem.2 fun a b _ _ hab => by simpa [Fin.lt_def] using hab)
    hi j (List.mem_finRange j) hj

private theorem polarBilin_self' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v : V) :
    QuadraticMap.polarBilin Q v v = 2 * Q v := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self]
  simp

theorem projLineReps_spec {n q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    (M : F3ClB1Model n) (hqa : M.q = q)
    (ρ : Fin M.q ≃ GaloisField p fDeg) (h0 : ρ M.ops.zero = 0) (h1 : ρ M.ops.one = 1)
    (hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y) (ι : Fin n ≃ (Fin M.a0 → GaloisField p fDeg))
    (hι : ∀ x j, ι x j = ρ (M.coord x j)) (hUn : ∀ v, M.uncoord v = ι.symm (vecOf ρ v))
    {ζ : Fin M.q} (hζ0 : ρ ζ ≠ 0) (hζ : ∀ x : GaloisField p fDeg, x ≠ 0 → ∃ k < M.q - 1, (ρ ζ) ^ k = x) :
    ((projLineReps M ζ).map Prod.fst).Nodup ∧
    (∀ s pts, (s, pts) ∈ projLineReps M ζ →
      vecOf ρ s ≠ 0 ∧ pts.length = M.q - 1 ∧ pts.Nodup ∧
      ∀ (k : Fin (M.q - 1)) (hk : k.1 < pts.length), pts[k.1]'hk = ι.symm ((ρ ζ) ^ k.1 • vecOf ρ s)) ∧
    (∀ v : Fin M.a0 → GaloisField p fDeg, v ≠ 0 →
      ∃! sp ∈ projLineReps M ζ, ∃ c : GaloisField p fDeg, c ≠ 0 ∧ v = c • vecOf ρ sp.1) := by
  classical
  let K := GaloisField p fDeg; let _ : Fintype K := Fintype.ofFinite K
  have hq2 : 2 ≤ M.q := by rw [hqa, hq]; exact Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  have hcardU : Fintype.card Kˣ = M.q - 1 := by
    rw [Fintype.card_units]
    congr 1
    rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), ← hq, ← hqa]
  have hζu_inj : Function.Injective (fun k : Fin (M.q - 1) => (Units.mk0 (ρ ζ) hζ0) ^ k.1) :=
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun u => by obtain ⟨k, hk, heq⟩ := hζ u.1 u.ne_zero; exact ⟨⟨k, hk⟩, Units.ext heq⟩, by simpa using hcardU.symm⟩).1
  let isNormB (v : Fin M.a0 → Fin M.q) : Bool :=
    match (List.finRange M.a0).find? (fun i => v i != M.ops.zero) with | none => false | some i0 => v i0 == M.ops.one
  have hisNorm_iff : ∀ v, isNormB v = true ↔ ∃ i0 : Fin M.a0, ρ (v i0) = 1 ∧ ∀ j : Fin M.a0, j.1 < i0.1 → ρ (v j) = 0 := fun v => by
    dsimp only [isNormB]; cases hf0 : (List.finRange M.a0).find? (fun i => v i != M.ops.zero) with
    | none =>
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨i0, hi1, _⟩
        have := List.find?_eq_none.1 hf0 i0 (List.mem_finRange i0); simp only [bne_iff_ne, not_not] at this
        exact one_ne_zero (by rw [← hi1, this, h0])
    | some i0 =>
        have hf0' := find?_finRange_fst (fun i => v i != M.ops.zero) hf0
        have hne0 : ρ (v i0) ≠ 0 := fun h => bne_iff_ne.1 hf0'.1 (ρ.injective (h.trans h0.symm))
        simp only [beq_iff_eq]; constructor
        · intro hi; refine ⟨i0, by rw [hi, h1], fun j hj => ?_⟩
          have hvj : v j = M.ops.zero := by
            have h : (v j != M.ops.zero) = false := hf0'.2 j hj
            simpa [bne_iff_ne] using h
          rw [hvj, h0]
        · rintro ⟨i1, hi1, hbef⟩
          have hi01 : i0 = i1 := Fin.ext (by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
            · exact hne0 (hbef i0 hlt)
            · refine one_ne_zero (hi1.symm.trans ?_)
              have hv : v i1 = M.ops.zero := by
                have h : (v i1 != M.ops.zero) = false := hf0'.2 i1 hlt
                simpa [bne_iff_ne] using h
              rw [hv, h0])
          subst hi01; exact ρ.injective (hi1.trans h1.symm)
  have hmem_iff : ∀ sp ∈ projLineReps M ζ, isNormB sp.1 = true ∧ ∃ x, sp.1 = M.coord x ∧
      sp.2 = (List.range (M.q - 1)).map fun k => M.uncoord (vScale M.ops (M.ops.pow ζ k) sp.1) := fun sp hp => by
    unfold projLineReps at hp; simp only [List.mem_filterMap] at hp; rcases hp with ⟨x, _, hx⟩; split_ifs at hx with hn; cases hx; exact ⟨hn, x, rfl, rfl⟩
  have hline_uniq : ∀ {v₁ v₂ : Fin M.a0 → Fin M.q} {c : K}, isNormB v₁ = true → isNormB v₂ = true → c ≠ 0 →
      vecOf ρ v₁ = c • vecOf ρ v₂ → v₁ = v₂ := fun {v₁ v₂ c} hn1 hn2 hc0 heq => by
    obtain ⟨i1, h11, h1b⟩ := (hisNorm_iff v₁).1 hn1; obtain ⟨i2, h21, h2b⟩ := (hisNorm_iff v₂).1 hn2
    have heq_j : ∀ j, ρ (v₁ j) = c * ρ (v₂ j) := fun j => congrFun heq j
    have hi12 : i1 = i2 := Fin.ext (by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := heq_j i1; rw [h11, h2b i1 hlt, mul_zero] at this; exact one_ne_zero this
      · have := heq_j i2; rw [h1b i2 hlt, h21, mul_one] at this; exact hc0 this.symm)
    subst hi12; have hc1 : c = 1 := by have := heq_j i1; rw [h11, h21, mul_one] at this; exact this.symm
    subst hc1
    funext j
    exact ρ.injective (by simpa using heq_j j)
  refine ⟨?_, fun s pts hs => ?_, fun v hv => ?_⟩
  · unfold projLineReps
    refine List.Nodup.map_on ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨_, x₁, hx₁, hp12⟩ := hmem_iff p₁ (by simpa [projLineReps] using hp₁)
      obtain ⟨_, x₂, hx₂, hp22⟩ := hmem_iff p₂ (by simpa [projLineReps] using hp₂)
      have hx12 : x₁ = x₂ := ι.injective (funext fun j => by rw [hι, hι, ← hx₁, ← hx₂, heq])
      subst hx12
      exact Prod.ext heq (by rw [hp12, hp22, heq])
    · refine List.Nodup.filterMap (fun x₁ x₂ p hx1 hx2 => ?_) (List.nodup_finRange n)
      dsimp only at hx1 hx2
      split_ifs at hx1 with h1
      · split_ifs at hx2 with h2
        · simp only [Option.mem_some] at hx1 hx2
          have hc : M.coord x₁ = M.coord x₂ := congrArg Prod.fst (hx1.trans hx2.symm)
          exact ι.injective (funext fun j => (hι x₁ j).trans ((congrArg ρ (congrFun hc j)).trans (hι x₂ j).symm))
        · exact absurd hx2 (by simp)
      · exact absurd hx1 (by simp)
  · obtain ⟨hn, _, _, hpts⟩ := hmem_iff (s, pts) hs; obtain ⟨i0, hi0, _⟩ := (hisNorm_iff s).1 hn
    have hlen : pts.length = M.q - 1 := by
      have h := congrArg List.length hpts
      simpa using h
    have hget : ∀ (k : Fin (M.q - 1)) (hk : k.1 < pts.length), pts[k.1]'hk = ι.symm ((ρ ζ) ^ k.1 • vecOf ρ s) := fun k hk => by
      have hpts' : pts = (List.range (M.q - 1)).map (fun k => M.uncoord (vScale M.ops (M.ops.pow ζ k) s)) := hpts
      revert hk
      rw [hpts']
      intro hk
      simp only [List.getElem_map, List.getElem_range]
      rw [hUn (vScale M.ops (M.ops.pow ζ k.1) s), vecOf_vScale ρ hmul, ffPow_eq ρ h1 hmul]
    have hnod : pts.Nodup := List.nodup_iff_injective_getElem.2 fun i j heq => by
      have heq' := congrArg ι ((hget ⟨i.1, hlen ▸ i.2⟩ i.2).symm.trans (heq.trans (hget ⟨j.1, hlen ▸ j.2⟩ j.2)))
      simp only [Equiv.apply_symm_apply] at heq'
      have hfin : (⟨i.1, hlen ▸ i.2⟩ : Fin (M.q - 1)) = ⟨j.1, hlen ▸ j.2⟩ :=
        hζu_inj (Units.ext (by have := congrFun heq' i0; simpa [vecOf, hi0] using this))
      have hval : i.1 = j.1 := congrArg (fun x : Fin (M.q - 1) => x.1) hfin
      exact Fin.ext hval
    exact ⟨fun h => one_ne_zero (by rw [← hi0]; exact congrFun h i0), hlen, hnod, hget⟩
  · have hex_i : ∃ i0 : Fin M.a0, v i0 ≠ 0 ∧ ∀ j : Fin M.a0, j.1 < i0.1 → v j = 0 := by
      have hne_list : ∃ i ∈ List.finRange M.a0, decide (v i ≠ 0) = true := by
        by_contra hall; push Not at hall; apply hv; funext i; simpa using hall i (List.mem_finRange i)
      have hexf : ∃ i0, (List.finRange M.a0).find? (fun i => decide (v i ≠ 0)) = some i0 := by
        cases h : (List.finRange M.a0).find? (fun i => decide (v i ≠ 0)) with
        | none =>
            obtain ⟨i, hi, hpi⟩ := hne_list
            have hfalse : decide (v i ≠ 0) = false := by
              have h' := List.find?_eq_none.1 h i hi
              simpa using h'
            rw [hfalse] at hpi
            exact Bool.noConfusion hpi
        | some i0 => exact ⟨i0, rfl⟩
      obtain ⟨i0, hi0⟩ := hexf; have hfst := find?_finRange_fst (fun i => decide (v i ≠ 0)) hi0
      exact ⟨i0, of_decide_eq_true hfst.1, fun j hj => by simpa using hfst.2 j hj⟩
    obtain ⟨i0, hi0, hbef⟩ := hex_i; let sK := (v i0)⁻¹ • v; let x := ι.symm sK
    have hsK : vecOf ρ (M.coord x) = sK := funext fun j => by
      change ρ (M.coord x j) = sK j
      rw [← hι x j]; simp [x]
    have hnx : isNormB (M.coord x) = true :=
      (hisNorm_iff (M.coord x)).2 ⟨i0, by
        have h1 : ρ (M.coord x i0) = sK i0 := congrFun hsK i0
        rw [h1]; simp [sK, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi0],
      by
        intro j hj
        have h1 : ρ (M.coord x j) = sK j := congrFun hsK j
        rw [h1]; simp [sK, Pi.smul_apply, smul_eq_mul, hbef j hj]⟩
    let pts := (List.range (M.q - 1)).map fun k => M.uncoord (vScale M.ops (M.ops.pow ζ k) (M.coord x))
    have hnx' : (match List.find? (fun i => M.coord x i != M.ops.zero) (List.finRange M.a0) with | none => false | some i0 => M.coord x i0 == M.ops.one) = true := by
      simpa [isNormB] using hnx
    refine ⟨(M.coord x, pts), ⟨?_, ⟨v i0, hi0, ?_⟩⟩, ?_⟩
    · unfold projLineReps
      rw [List.mem_filterMap]
      refine ⟨x, List.mem_finRange x, ?_⟩
      dsimp only
      exact if_pos hnx'
    · ext j; simp only [vecOf, hsK, sK, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hi0, one_mul]
    · rintro ⟨s', pts'⟩ ⟨hm', c', hc', hv'⟩; obtain ⟨hn', _, _, hpts'⟩ := hmem_iff (s', pts') hm'
      have hss : s' = M.coord x := hline_uniq hn' hnx (mul_ne_zero (inv_ne_zero hc') hi0) (by
        have hv'' : vecOf ρ s' = c'⁻¹ • v := by
          rw [hv']
          simp only [smul_smul, inv_mul_cancel₀ hc', one_smul]
        rw [hv'', hsK]
        simp only [sK, smul_smul]
        congr 1
        field_simp)
      subst hss
      have hpts'' : pts' = pts := by simpa [pts] using hpts'
      rw [hpts'']

theorem ker_projHom_eq_scalars {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) [Nontrivial (Fin d → K)]
    (g : GammaL K (Fin d → K)) (hg : projHom K (Fin d → K) g = 1) : ∃ c : Kˣ, g = scalarHom K (Fin d → K) c := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  haveI : NeZero d := ⟨by omega⟩
  haveI : Nontrivial (Fin d → K) := by
    refine ⟨⟨0, Pi.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h
    have h1 := congrFun h ⟨0, by omega⟩
    simp at h1
  obtain ⟨σ, hadd, hsmul⟩ := g.2
  have hsc : ∀ v : Fin d → K, v ≠ 0 → ∃ c : Kˣ, (g : Perm (Fin d → K)) v = c • v := fun v hv => by
    have hp := congrArg (· (Projectivization.mk K v hv)) hg
    rw [projHom, MonoidHom.coe_mk, OneHom.coe_mk, projPerm_mk g v hv (GammaL_apply_ne_zero g hv), Perm.one_apply] at hp
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K ((g : Perm (Fin d → K)) v) v (GammaL_apply_ne_zero g hv) hv).1 hp
    exact ⟨c, hc.symm⟩
  let e : Fin d → (Fin d → K) := fun i => Pi.single i 1
  have he0 : ∀ i : Fin d, e i ≠ 0 := fun i h => by
    have h1 : (1 : K) = 0 := by simpa [e] using congrFun h i
    exact (one_ne_zero : (1 : K) ≠ 0) h1
  obtain ⟨c0, hc0⟩ := hsc (e 0) (he0 0)
  have hci : ∀ i : Fin d, (g : Perm (Fin d → K)) (e i) = c0 • e i := fun i => by
    by_cases hi : i = 0; · subst hi; exact hc0
    · obtain ⟨ci, hci⟩ := hsc (e i) (he0 i); obtain ⟨di, hdi⟩ := hsc (e 0 + e i) fun h => by
        have h1 : (1 : K) = 0 := by simpa [e, hi] using congrFun h 0
        exact (one_ne_zero : (1 : K) ≠ 0) h1
      have heq := (hadd (e 0) (e i)).symm.trans hdi; rw [hc0, hci] at heq
      have hd0 : c0.1 = di.1 := by simpa [e, Ne.symm hi, Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun heq 0
      have hdi' : ci.1 = di.1 := by simpa [e, hi, Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun heq i
      rw [hci]; congr 1; exact Units.ext (hdi'.trans hd0.symm)
  have hσid : ∀ a : K, σ a = a := fun a => by
    let i1 : Fin d := ⟨1, by omega⟩
    obtain ⟨d0, hd0⟩ := hsc (a • e 0 + e i1) fun h => by
      have h1 : (1 : K) = 0 := by simpa [e, i1] using congrFun h i1
      exact (one_ne_zero : (1 : K) ≠ 0) h1
    have heq := (hadd (a • e 0) (e i1)).symm.trans hd0; rw [hsmul a (e 0), hc0, hci i1] at heq
    have h1 : c0.1 = d0.1 := by simpa [e, i1, Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun heq i1
    have h0' : σ a * c0.1 = d0.1 * a := by simpa [e, i1, mul_comm, Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun heq 0
    rw [← h1, mul_comm c0.1 a] at h0'; exact mul_right_cancel₀ c0.ne_zero h0'
  refine ⟨c0, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have hlin : ∀ (s : Finset (Fin d)) (y : Fin d → K), (g : Perm (Fin d → K)) (∑ i ∈ s, y i • e i) = c0 • ∑ i ∈ s, y i • e i := fun s y => by
    classical
    induction s using Finset.induction with
    | empty => simp [GammaL_map_zero (K := K) (V := Fin d → K) (g := (g : Perm (Fin d → K))) g.2]
    | @insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, hsmul, hσid, hci a, smul_add, smul_comm c0 (y a)]
  have hx : x = ∑ i : Fin d, x i • e i := funext fun j => by simp [e, Pi.single_apply]
  calc (g : Perm (Fin d → K)) x = (g : Perm (Fin d → K)) (∑ i : Fin d, x i • e i) := congrArg (fun y => (g : Perm (Fin d → K)) y) hx
    _ = c0 • ∑ i : Fin d, x i • e i := hlin Finset.univ x
    _ = c0 • x := congrArg (fun y => c0 • y) hx.symm
    _ = (scalarHom K (Fin d → K) c0 : Perm (Fin d → K)) x := rfl

/-- `SU` is generated by unitary transvections, over `GaloisField p fDeg` with `fDeg = 2 * f0`
(the exponent is transported by `subst`, so that no defeq check between `fDeg` and `2 * f0` is needed). -/
theorem unitary_SUV_eq_closure {p fDeg f0 d : ℕ} [Fact p.Prime] (hLit : PrimitiveLiterature) (hf2 : fDeg = 2 * f0)
    (σ : GaloisField p fDeg ≃+* GaloisField p fDeg)
    (B : (Fin d → GaloisField p fDeg) → (Fin d → GaloisField p fDeg) → GaloisField p fDeg)
    (hf0 : 1 ≤ f0) (hd : 4 ≤ d) (hσ2 : σ.symm = σ) (hσne : σ ≠ RingEquiv.refl _) (hB : IsHermitianForm σ B) :
    SUV (GaloisField p fDeg) (Fin d → GaloisField p fDeg) B = Subgroup.closure
      {g : Perm (Fin d → GaloisField p fDeg) | ∃ (s : Fin d → GaloisField p fDeg) (c : GaloisField p fDeg),
        s ≠ 0 ∧ B s s = 0 ∧ σ c + c = 0 ∧ ∀ x, g x = x + (c * B s x) • s} := by
  subst hf2
  exact (hLit.classicalPolarTrans.1 p f0 d σ B hf0 hd hσ2 hσne hB).2.1

theorem unitaryS0Gens?_spec {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : UnitaryCtx ℓ M) (hk : M.kind = .unitary) {ζ : Fin M.q} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.fDeg, x ≠ 0 → ∃ k < M.q - 1, (C.ρ ζ) ^ k = x) :
    (∃ gens, unitaryS0Gens? M ζ = some gens) ∧
    (∀ gens, unitaryS0Gens? M ζ = some gens →
      genGroup gens ≤ Geometry.tr C.ι.symm (SUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (hermFormOfMat C.σ C.ρ M.hMat)) ∧
      (PrimitiveLiterature →
        genGroup gens = Geometry.tr C.ι.symm (SUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (hermFormOfMat C.σ C.ρ M.hMat)))) := by
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let B := hermFormOfMat C.σ C.ρ M.hMat
  have hσσ : ∀ x, C.σ (C.σ x) = x := fun x => by
    have h := C.σ.symm_apply_apply x; rwa [C.hσ2] at h
  have hc0_ex : ∃ c0 : Fin M.q, ((List.finRange M.q).find? fun c => c != M.ops.zero && M.ops.add (M.frob c) c == M.ops.zero) = some c0 ∧
      C.ρ c0 ≠ 0 ∧ C.σ (C.ρ c0) + C.ρ c0 = 0 := by
    obtain ⟨w, hw0, hws⟩ : ∃ w : K, w ≠ 0 ∧ C.σ w + w = 0 := by
      by_cases hp2 : M.p = 2
      · have hchar2 : CharP K 2 := by rw [← hp2]; infer_instance
        refine ⟨1, one_ne_zero, ?_⟩
        rw [map_one, ← two_mul, show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_mul]
      · have hzex : ∃ z : K, C.σ z ≠ z := by
          by_contra h; push Not at h; exact C.hσne (RingEquiv.ext h)
        obtain ⟨z, hz⟩ := hzex
        refine ⟨z - C.σ z, sub_ne_zero.2 hz.symm, ?_⟩
        have h2z : C.σ (C.σ z) = z := by
          have h := C.σ.symm_apply_apply z
          rwa [C.hσ2] at h
        rw [map_sub, h2z]; ring
    obtain ⟨c0, hc0, hpc⟩ := find?_finRange_some_of_ex
      (p := fun c => c != M.ops.zero && M.ops.add (M.frob c) c == M.ops.zero) ⟨C.ρ.symm w, by
      change (C.ρ.symm w != M.ops.zero && M.ops.add (M.frob (C.ρ.symm w)) (C.ρ.symm w) == M.ops.zero) = true
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; refine ⟨fun h => hw0 (by simpa [C.h0] using congrArg C.ρ h), ?_⟩
      apply C.ρ.injective; rw [C.hadd, ← C.hσ, Equiv.apply_symm_apply, C.h0]; exact hws⟩
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hpc
    exact ⟨c0, hc0, fun h => hpc.1 (C.ρ.injective (h.trans C.h0.symm)), by rw [C.hσ, ← C.hadd, hpc.2, C.h0]⟩
  let uTrans (s : V) (c : K) (hss : B s s = 0) (_hcc : C.σ c + c = 0) : Perm V :=
    let L : V ≃ₗ[K] V :=
      { toFun := fun x => x + (c * B s x) • s, invFun := fun x => x + ((-c) * B s x) • s,
        map_add' := fun x y => by
          rw [show B s (x + y) = B s x + B s y from C.hHerm.1 s x y]
          simp only [mul_add, add_smul]; abel,
        map_smul' := fun a x => by
          rw [show B s (a • x) = a * B s x from C.hHerm.2.1 a s x]
          simp only [smul_add, smul_smul, RingHom.id_apply]; ring_nf,
        left_inv := fun x => by
          have hBx : B s (x + (c * B s x) • s) = B s x := by
            rw [show B s (x + (c * B s x) • s) = B s x + B s ((c * B s x) • s) from C.hHerm.1 s x ((c * B s x) • s),
              show B s ((c * B s x) • s) = (c * B s x) * B s s from C.hHerm.2.1 (c * B s x) s s, hss, mul_zero, add_zero]
          change x + (c * B s x) • s + ((-c) * B s (x + (c * B s x) • s)) • s = x
          rw [hBx, show (-c) * B s x = -(c * B s x) by ring, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero],
        right_inv := fun x => by
          have hBx : B s (x + ((-c) * B s x) • s) = B s x := by
            rw [show B s (x + ((-c) * B s x) • s) = B s x + B s (((-c) * B s x) • s) from C.hHerm.1 s x (((-c) * B s x) • s),
              show B s (((-c) * B s x) • s) = ((-c) * B s x) * B s s from C.hHerm.2.1 ((-c) * B s x) s s, hss, mul_zero, add_zero]
          change x + ((-c) * B s x) • s + (c * B s (x + ((-c) * B s x) • s)) • s = x
          rw [hBx, show c * B s x = -((-c) * B s x) by ring, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] }
    L.toEquiv
  have huTrans_SU : ∀ (s : V) (c : K) hss hcc, uTrans s c hss hcc ∈ SUV K V B := fun s c hss hcc => by
    refine ⟨⟨_, rfl, fun x y => ?_⟩, transvections_subset_SLV K V ⟨c •
      { toFun := fun x => B s x, map_add' := C.hHerm.1 s, map_smul' := fun a x => C.hHerm.2.1 a s x }, s, by simp [hss], fun _ => rfl⟩⟩
    change B (x + (c * B s x) • s) (y + (c * B s y) • s) = B x y
    rw [show B (x + (c * B s x) • s) (y + (c * B s y) • s)
        = B x (y + (c * B s y) • s) + B ((c * B s x) • s) (y + (c * B s y) • s) from herm_add_left C.hHerm _ _ _,
      show B ((c * B s x) • s) (y + (c * B s y) • s) = C.σ (c * B s x) * B s (y + (c * B s y) • s) from herm_smul_left C.hHerm _ _ _,
      show B x (y + (c * B s y) • s) = B x y + B x ((c * B s y) • s) from C.hHerm.1 x y _,
      show B x ((c * B s y) • s) = (c * B s y) * B x s from C.hHerm.2.1 _ x s,
      show B s (y + (c * B s y) • s) = B s y + B s ((c * B s y) • s) from C.hHerm.1 s y _,
      show B s ((c * B s y) • s) = (c * B s y) * B s s from C.hHerm.2.1 _ s s,
      hss, mul_zero, add_zero]
    rw [show B x s = C.σ (B s x) from C.hHerm.2.2.1 x s, map_mul,
      show C.σ c = -c from eq_neg_of_add_eq_zero_right (by rw [add_comm]; exact hcc)]
    ring
  have huTrans_add : ∀ s hss c₁ c₂ h1 h2 h12, uTrans s c₁ hss h1 * uTrans s c₂ hss h2 = uTrans s (c₁ + c₂) hss h12 := fun s hss c₁ c₂ _ _ _ => Equiv.ext fun x => by
    change (x + (c₂ * B s x) • s) + (c₁ * B s (x + (c₂ * B s x) • s)) • s = x + ((c₁ + c₂) * B s x) • s
    rw [show B s (x + (c₂ * B s x) • s) = B s x + B s ((c₂ * B s x) • s) from C.hHerm.1 s x ((c₂ * B s x) • s),
      show B s ((c₂ * B s x) • s) = (c₂ * B s x) * B s s from C.hHerm.2.1 (c₂ * B s x) s s,
      hss, mul_zero, add_zero, add_assoc, ← add_smul]
    congr 1
    ring
  have hline_S := projLineReps_spec C.hfDeg C.hq M rfl C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn hζ0 hζ
  let fpB := ffFpBasis M.p M.ops ((List.finRange M.q).filter fun x => M.frob x == x)
  have hfpB := ffFpBasis_spec (p := M.p) C.ρ C.h0 C.h1 C.hadd C.hmul ((List.finRange M.q).filter fun x => M.frob x == x)
  have hfp_fix : ∀ μ ∈ fpB, C.σ (C.ρ μ) = C.ρ μ := fun μ hμ => by have hm := hfpB.1 μ hμ; rw [List.mem_filter] at hm; rw [C.hσ, beq_iff_eq.1 hm.2]
  have hsing_mem : ∀ s pts, (s, pts) ∈ singLineReps M ζ → (s, pts) ∈ projLineReps M ζ ∧ vecOf C.ρ s ≠ 0 ∧ B (vecOf C.ρ s) (vecOf C.ρ s) = 0 := fun s pts hs => by
    unfold singLineReps at hs; rw [hk] at hs; rw [List.mem_filter] at hs
    have hss := congrArg C.ρ (beq_iff_eq.1 hs.2); rw [evalHermMat_eq_B C.h0 C.hadd C.hmul C.hσ M.hMat, C.h0] at hss
    exact ⟨hs.1, (hline_S.2.1 s pts hs.1).1, hss⟩
  obtain ⟨c0, hc0, hc0n, hc0s⟩ := hc0_ex
  let pairs := ((singLineReps M ζ).map Prod.fst).flatMap fun s => fpB.map fun μ => (s, M.ops.mul μ c0)
  have hpairs : ∀ sl ∈ pairs, ∃ p : Perm (Fin f.natDegree),
      affPerm? M (fun x => vAdd M.ops x (vScale M.ops (M.ops.mul sl.2 (ffHermBilin M.ops M.frob M.hMat sl.1 x)) sl.1))
        (fun x => vAdd M.ops x (vScale M.ops (M.ops.mul (ffNeg M.ops sl.2) (ffHermBilin M.ops M.frob M.hMat sl.1 x)) sl.1)) = some p ∧
      ∃ (hss : B (vecOf C.ρ sl.1) (vecOf C.ρ sl.1) = 0) (hcc : C.σ (C.ρ sl.2) + C.ρ sl.2 = 0), p = C.ι.symm.permCongr (uTrans (vecOf C.ρ sl.1) (C.ρ sl.2) hss hcc) := fun ⟨s, lam⟩ hsl => by
    rcases List.mem_flatMap.1 hsl with ⟨s', hs', hμs⟩; rcases List.mem_map.1 hs' with ⟨⟨s'', pts⟩, hsp, rfl⟩
    rcases List.mem_map.1 hμs with ⟨μ, hμ, hlam⟩; cases hlam
    have hss := (hsing_mem s'' pts hsp).2.2
    have hcc : C.σ (C.ρ (M.ops.mul μ c0)) + C.ρ (M.ops.mul μ c0) = 0 := by rw [C.hmul, map_mul, hfp_fix μ hμ]; linear_combination C.ρ μ * hc0s
    refine ⟨C.ι.symm.permCongr (uTrans (vecOf C.ρ s'') (C.ρ (M.ops.mul μ c0)) hss hcc),
      affPerm?_eq_some (T := fun v => vAdd M.ops v (vScale M.ops (M.ops.mul (M.ops.mul μ c0) (ffHermBilin M.ops M.frob M.hMat s'' v)) s''))
        (Tinv := fun v => vAdd M.ops v (vScale M.ops (M.ops.mul (ffNeg M.ops (M.ops.mul μ c0)) (ffHermBilin M.ops M.frob M.hMat s'' v)) s''))
        C.ι M.coord M.uncoord C.hι C.hUn (uTrans (vecOf C.ρ s'') (C.ρ (M.ops.mul μ c0)) hss hcc) (fun v => funext fun j => by
        change vecOf C.ρ v j + (C.ρ (M.ops.mul μ c0) * B (vecOf C.ρ s'') (vecOf C.ρ v)) * vecOf C.ρ s'' j = _
        rw [vAdd, vScale, C.hadd, C.hmul, C.hmul,
          show B (vecOf C.ρ s'') (vecOf C.ρ v) = C.ρ (ffHermBilin M.ops M.frob M.hMat s'' v) from
            (ffHermBilin_eq C.h0 C.hadd C.hmul C.hσ M.hMat s'' v).symm]; simp only [vecOf, C.hmul]) (fun v => funext fun j => by
        change vecOf C.ρ v j + (-C.ρ (M.ops.mul μ c0) * B (vecOf C.ρ s'') (vecOf C.ρ v)) * vecOf C.ρ s'' j = _
        rw [vAdd, vScale, C.hadd, C.hmul, C.hmul,
          show B (vecOf C.ρ s'') (vecOf C.ρ v) = C.ρ (ffHermBilin M.ops M.frob M.hMat s'' v) from
            (ffHermBilin_eq C.h0 C.hadd C.hmul C.hσ M.hMat s'' v).symm]
        simp only [vecOf, C.hmul, ffNeg_eq C.ρ C.h0 C.hadd]), hss, hcc, rfl⟩
  have hmap := list_mapM_prop _ _ pairs hpairs
  refine ⟨by obtain ⟨gens, hg⟩ := hmap.1; exact ⟨gens, by simpa only [unitaryS0Gens?, hc0, Option.bind_some] using hg⟩, fun gens hgens => ?_⟩
  have hgens' : pairs.mapM (fun sl => affPerm? M
      (fun x => vAdd M.ops x (vScale M.ops (M.ops.mul sl.2 (ffHermBilin M.ops M.frob M.hMat sl.1 x)) sl.1))
      (fun x => vAdd M.ops x (vScale M.ops (M.ops.mul (ffNeg M.ops sl.2) (ffHermBilin M.ops M.frob M.hMat sl.1 x)) sl.1))) = some gens := by
    simpa only [unitaryS0Gens?, hc0, Option.bind_some] using hgens
  obtain ⟨hmem, hcov⟩ := hmap.2 gens hgens'
  have hle : genGroup gens ≤ Geometry.tr C.ι.symm (SUV K V B) := by
    rw [genGroup, Subgroup.closure_le]; intro p hp; obtain ⟨⟨s, lam⟩, _, _, hss, hcc, rfl⟩ := hmem p hp; exact ⟨_, huTrans_SU (vecOf C.ρ s) (C.ρ lam) hss hcc, rfl⟩
  refine ⟨hle, fun hLit => le_antisymm hle ?_⟩
  intro g hg
  obtain ⟨L, hLSU, rfl⟩ := hg
  rw [unitary_SUV_eq_closure hLit C.hf2 C.σ B C.hf0 (by have := C.ha14; omega) C.hσ2 C.hσne C.hHerm] at hLSU
  induction hLSU using Subgroup.closure_induction with
  | mem t ht =>
      rcases ht with ⟨s, c, hs0, hss, hcc, htx⟩; obtain ⟨⟨s₀, pts⟩, ⟨hs₀m, α, hα0, rfl⟩, _⟩ := hline_S.2.2 s hs0
      have hσα : C.σ α ≠ 0 := (map_ne_zero C.σ).2 hα0
      have hs₀0 : B (vecOf C.ρ s₀) (vecOf C.ρ s₀) = 0 := by
        have h1 : B (α • vecOf C.ρ s₀) (α • vecOf C.ρ s₀) = C.σ α * (α * B (vecOf C.ρ s₀) (vecOf C.ρ s₀)) :=
          (herm_smul_left C.hHerm α _ _).trans (congrArg (C.σ α * ·) (C.hHerm.2.1 α _ _))
        have h2 : C.σ α * (α * B (vecOf C.ρ s₀) (vecOf C.ρ s₀)) = 0 := h1.symm.trans hss
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h hσα
        · exact (mul_eq_zero.1 h).resolve_left hα0
      let c' := α * C.σ α * c
      have hcc' : C.σ c' + c' = 0 := by
        have := congrArg ((α * C.σ α) * ·) hcc; rw [mul_zero] at this
        rw [show c' = α * C.σ α * c from rfl, map_mul, map_mul, hσσ]; linear_combination this
      have hteq : t = uTrans (vecOf C.ρ s₀) c' hs₀0 hcc' := Equiv.ext fun x => by
        rw [htx x]; change x + (c * B (α • vecOf C.ρ s₀) x) • (α • vecOf C.ρ s₀) = x + (c' * B (vecOf C.ρ s₀) x) • vecOf C.ρ s₀
        rw [show B (α • vecOf C.ρ s₀) x = C.σ α * B (vecOf C.ρ s₀) x from herm_smul_left C.hHerm _ _ _, smul_smul]
        congr 2; simp only [c']; ring
      let lam := c' / C.ρ c0
      have hlam_fix : C.σ lam = lam := by rw [map_div₀, eq_neg_of_add_eq_zero_left hcc', eq_neg_of_add_eq_zero_left hc0s, neg_div_neg_eq]
      have hlam_mem : lam ∈ AddSubgroup.closure (C.ρ '' {b : Fin M.q | b ∈ fpB}) := by
        have h := hfpB.2 (C.ρ.symm lam) (List.mem_filter.2 ⟨List.mem_finRange _, beq_iff_eq.2 (C.ρ.injective (by rw [← C.hσ, Equiv.apply_symm_apply, hlam_fix]))⟩)
        rwa [Equiv.apply_symm_apply] at h
      have hs₀_sing : (s₀, pts) ∈ singLineReps M ζ := by
        unfold singLineReps; rw [hk]; rw [List.mem_filter]; refine ⟨hs₀m, beq_iff_eq.2 (C.ρ.injective ?_)⟩
        rw [evalHermMat_eq_B C.h0 C.hadd C.hmul C.hσ M.hMat, C.h0]; exact hs₀0
      have hcl_gen : ∀ y ∈ AddSubgroup.closure (C.ρ '' {b : Fin M.q | b ∈ fpB}), C.σ y = y ∧
          ∀ hcy : C.σ (y * C.ρ c0) + y * C.ρ c0 = 0,
            C.ι.symm.permCongr (uTrans (vecOf C.ρ s₀) (y * C.ρ c0) hs₀0 hcy) ∈ genGroup gens := by
        intro y hy
        induction hy using AddSubgroup.closure_induction with
        | mem y hmemμ =>
          rcases hmemμ with ⟨μ, hμ, rfl⟩; refine ⟨hfp_fix μ hμ, fun hcy => ?_⟩
          obtain ⟨p, hp, _, _, _, hpeq⟩ := hcov (s₀, M.ops.mul μ c0)
            (List.mem_flatMap.2 ⟨s₀, List.mem_map.2 ⟨⟨s₀, pts⟩, hs₀_sing, rfl⟩, List.mem_map.2 ⟨μ, hμ, rfl⟩⟩)
          have hp_eq : p = C.ι.symm.permCongr (uTrans (vecOf C.ρ s₀) (C.ρ μ * C.ρ c0) hs₀0 hcy) := by
            rw [hpeq]; congr 1; exact Equiv.ext fun x => by simp [uTrans, C.hmul]
          rw [← hp_eq]; exact Subgroup.subset_closure hp
        | zero =>
          refine ⟨map_zero C.σ, fun hcy => ?_⟩
          have : uTrans (vecOf C.ρ s₀) (0 * C.ρ c0) hs₀0 hcy = 1 := Equiv.ext fun x => by simp [uTrans]
          rw [this, permCongr_one_perm]; exact (genGroup gens).one_mem
        | add x y _ _ hx' hy' =>
          obtain ⟨hx, hgx⟩ := hx'; obtain ⟨hy, hgy⟩ := hy'; refine ⟨by rw [map_add, hx, hy], fun hcy => ?_⟩
          have hcx : C.σ (x * C.ρ c0) + x * C.ρ c0 = 0 := by rw [map_mul, hx]; linear_combination x * hc0s
          have hcy' : C.σ (y * C.ρ c0) + y * C.ρ c0 = 0 := by rw [map_mul, hy]; linear_combination y * hc0s
          have h := huTrans_add (vecOf C.ρ s₀) hs₀0 (x * C.ρ c0) (y * C.ρ c0) hcx hcy' (by rw [← add_mul]; exact hcy)
          have heq : uTrans (vecOf C.ρ s₀) ((x + y) * C.ρ c0) hs₀0 hcy = uTrans (vecOf C.ρ s₀) (x * C.ρ c0) hs₀0 hcx * uTrans (vecOf C.ρ s₀) (y * C.ρ c0) hs₀0 hcy' := by
            rw [h]; congr 1; ring
          rw [heq, Equiv.permCongr_mul]; exact (genGroup gens).mul_mem (hgx hcx) (hgy hcy')
        | neg x _ hx' =>
          obtain ⟨hx, hgx⟩ := hx'; refine ⟨by rw [map_neg, hx], fun hcy => ?_⟩
          have hcx : C.σ (x * C.ρ c0) + x * C.ρ c0 = 0 := by rw [map_mul, hx]; linear_combination x * hc0s
          have h := huTrans_add (vecOf C.ρ s₀) hs₀0 ((-x) * C.ρ c0) (x * C.ρ c0) hcy hcx (by rw [← add_mul, neg_add_cancel, zero_mul, map_zero, add_zero])
          have hmul1 : uTrans (vecOf C.ρ s₀) ((-x) * C.ρ c0) hs₀0 hcy * uTrans (vecOf C.ρ s₀) (x * C.ρ c0) hs₀0 hcx = 1 := by
            rw [h]; exact Equiv.ext fun z => by simp [uTrans, ← add_mul]
          have hinv : C.ι.symm.permCongr (uTrans (vecOf C.ρ s₀) ((-x) * C.ρ c0) hs₀0 hcy) =
              (C.ι.symm.permCongr (uTrans (vecOf C.ρ s₀) (x * C.ρ c0) hs₀0 hcx))⁻¹ :=
            eq_inv_of_mul_eq_one_left (by rw [← Equiv.permCongr_mul, hmul1, permCongr_one_perm])
          rw [hinv]; exact (genGroup gens).inv_mem (hgx hcx)
      have hccl : C.σ (lam * C.ρ c0) + lam * C.ρ c0 = 0 := by rw [map_mul, hlam_fix]; linear_combination lam * hc0s
      have hc'_eq : t = uTrans (vecOf C.ρ s₀) (lam * C.ρ c0) hs₀0 hccl := by
        rw [hteq]; congr 1; exact (div_mul_cancel₀ c' hc0n).symm
      rw [hc'_eq]; exact ((hcl_gen lam hlam_mem).2 hccl)
  | one => rw [map_one]; exact (genGroup gens).one_mem
  | mul _ _ _ _ ha hb => rw [map_mul]; exact (genGroup gens).mul_mem ha hb
  | inv _ _ ha => rw [map_inv]; exact (genGroup gens).inv_mem ha

-- Local copy of the private lemma `rrefState_insert` from `F3ClB1Recog/FieldOps.lean`
-- (that lemma is `private` there, so it is not importable).
private theorem rrefState_insert {q : ℕ} (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (M : ℕ) (rowsList : List (Array (Fin q))) {pivs : List (Fin M × Array (Fin q))}
    (hp : RREFState ops hOps M rowsList pivs) (row : Array (Fin q)) :
    RREFState ops hOps M (row :: rowsList) (insertRREF ops M pivs row) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  have hZero : (0 : FFCarrier q ops) = ⟨ops.zero⟩ := rfl
  have hOne : (1 : FFCarrier q ops) = ⟨ops.one⟩ := rfl
  have hsub_val : ∀ a b : Fin q, (⟨ops.sub a b⟩ : FFCarrier q ops) = ⟨a⟩ - ⟨b⟩ := fun _ _ => rfl
  have hmul_val : ∀ a b : Fin q, (⟨ops.mul a b⟩ : FFCarrier q ops) = ⟨a⟩ * ⟨b⟩ := fun _ _ => rfl
  let stepFn : Array (Fin q) → (Fin M × Array (Fin q)) → Array (Fin q) := fun r (pCol, pRow) =>
    let factor := r.getD pCol.1 ops.zero
    if factor == ops.zero then r else ffSubScaledVec ops M r factor pRow
  have hdot_sub : ∀ (r0 pRow : Array (Fin q)) (c : Fin q) (w : Fin M → FFCarrier q ops),
      (∑ k : Fin M, (⟨(ffSubScaledVec ops M r0 c pRow).getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) =
      (∑ k : Fin M, (⟨r0.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) -
        (⟨c⟩ : FFCarrier q ops) * (∑ k : Fin M, (⟨pRow.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) := by
    intro r0 pRow c w
    simp_rw [ffSubScaledVec, getD_ofFn, hsub_val, hmul_val, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  have hred_prop : ∀ (l : List (Fin M × Array (Fin q))) (r0 : Array (Fin q)),
      (l.map Prod.fst).Nodup → (∀ pr ∈ l, pr ∈ pivs) →
      ∀ (done : List (Fin M × Array (Fin q))),
        (∀ p ∈ done, p ∈ pivs) → (∀ p ∈ done, ∀ q' ∈ l, p.1 ≠ q'.1) →
        (∀ p ∈ done, r0.getD p.1.1 ops.zero = ops.zero) →
        let res := l.foldl stepFn r0
        (∀ w : Fin M → FFCarrier q ops,
          (∀ pr ∈ pivs, ∑ k : Fin M, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0) →
          ∑ k : Fin M, (⟨res.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k =
            ∑ k : Fin M, (⟨r0.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) ∧
        (∀ p ∈ done ++ l, res.getD p.1.1 ops.zero = ops.zero) := by
    intro l; induction l with
    | nil => intro r0 _ _ done _ _ hdone; exact ⟨fun _ _ => rfl, by simpa using hdone⟩
    | cons pr ts ih =>
      intro r0 hnod hmem done hdoneMem hdisj hdone0
      obtain ⟨pCol, pRow⟩ := pr
      have hnd_cons := List.nodup_cons.1 hnod
      have hpr : (pCol, pRow) ∈ pivs := hmem _ List.mem_cons_self
      obtain ⟨hp1, hp0⟩ := hp.2.1 pCol pRow hpr
      have hstep_dot : ∀ w : Fin M → FFCarrier q ops,
          (∀ q' ∈ pivs, ∑ k : Fin M, (⟨q'.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0) →
          ∑ k : Fin M, (⟨(stepFn r0 (pCol, pRow)).getD k.1 ops.zero⟩ : FFCarrier q ops) * w k =
            ∑ k : Fin M, (⟨r0.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k := by
        intro w hw; dsimp only [stepFn]; split_ifs
        · rfl
        · rw [hdot_sub, hw _ hpr, mul_zero, sub_zero]
      have hstep_zero : ∀ p ∈ (pCol, pRow) :: done,
          (stepFn r0 (pCol, pRow)).getD p.1.1 ops.zero = ops.zero := by
        intro p hp'; dsimp only [stepFn]; split_ifs with hf
        · exact (List.mem_cons.1 hp').elim (· ▸ beq_iff_eq.1 hf) (hdone0 p)
        · rw [ffSubScaledVec, getD_ofFn]; apply ff_val_eq (ops := ops)
          change (⟨r0.getD p.1.1 ops.zero⟩ : FFCarrier q ops) -
            ⟨r0.getD pCol.1 ops.zero⟩ * ⟨pRow.getD p.1.1 ops.zero⟩ = ⟨ops.zero⟩
          rcases List.mem_cons.1 hp' with rfl | hpDone
          · rw [hp1, ← hOne, mul_one, sub_self, hZero]
          · rw [hdone0 p hpDone, hp0 p.1 p.2 (hdoneMem p hpDone)
              (hdisj p hpDone (pCol, pRow) List.mem_cons_self), ← hZero, mul_zero, sub_zero]
      have hih := ih (stepFn r0 (pCol, pRow)) hnd_cons.2
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) ((pCol, pRow) :: done)
        (fun p hp' => (List.mem_cons.1 hp').elim (· ▸ hpr) (hdoneMem p))
        (fun p hp' q' hq' => (List.mem_cons.1 hp').elim
          (fun hEq => fun h => hnd_cons.1 ((hEq ▸ h) ▸ List.mem_map.2 ⟨q', hq', rfl⟩))
          (fun hpDone => hdisj p hpDone q' (List.mem_cons_of_mem _ hq')))
        hstep_zero
      refine ⟨fun w hw => (hih.1 w hw).trans (hstep_dot w hw), fun p hpMem => hih.2 p ?_⟩
      simp only [List.mem_append, List.mem_cons] at hpMem ⊢; tauto
  obtain ⟨hredDot, hredZero⟩ := hred_prop pivs row hp.1 (fun _ hx => hx) []
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil)
  dsimp only [insertRREF]
  set red := pivs.foldl stepFn row
  cases hfnz : firstNonzeroCol ops M red with
  | none =>
    refine ⟨hp.1, hp.2.1, fun w => ?_⟩
    have hred_all0 : ∀ k : Fin M, red.getD k.1 ops.zero = ops.zero := fun k => by
      simpa using List.find?_eq_none.1 hfnz k (List.mem_finRange k)
    constructor
    · intro hw; exact (hp.2.2 w).1 fun r hr => hw r (List.mem_cons_of_mem _ hr)
    · intro hw r hr
      rcases List.mem_cons.1 hr with rfl | hr'
      · rw [← hredDot w hw]
        exact Finset.sum_eq_zero fun k _ => by rw [hred_all0 k, ← hZero, zero_mul]
      · exact (hp.2.2 w).2 hw r hr'
  | some col =>
    have hred_col_ne : red.getD col.1 ops.zero ≠ ops.zero := by simpa using List.find?_some hfnz
    have hcol_fresh : col ∉ pivs.map Prod.fst := fun hmem => by
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hmem
      exact hred_col_ne (hredZero pr (List.mem_append.2 (Or.inr hpr)))
    set invPiv := ops.inv (red.getD col.1 ops.zero)
    set nRow := ffScaleVec ops invPiv red
    have hinv_ne : (⟨invPiv⟩ : FFCarrier q ops) ≠ 0 := fun h0 => by
      have h1 : (⟨red.getD col.1 ops.zero⟩ : FFCarrier q ops) * ⟨invPiv⟩ = 1 :=
        FFCarrier.ext (checkFieldOps_inv_ne hOps hred_col_ne)
      rw [h0, mul_zero] at h1; exact zero_ne_one h1
    have hnRow_get : ∀ k : Fin M, nRow.getD k.1 ops.zero = ops.mul invPiv (red.getD k.1 ops.zero) := fun k => by
      by_cases hlt : k.1 < red.size
      · simp [nRow, ffScaleVec, Array.getD, hlt]
      · simp [nRow, ffScaleVec, Array.getD, hlt]
        exact (congrArg FFCarrier.val (mul_zero (⟨invPiv⟩ : FFCarrier q ops))).symm
    have hnRow_col : nRow.getD col.1 ops.zero = ops.one := by
      rw [hnRow_get col]; apply ff_val_eq (ops := ops)
      change (⟨invPiv⟩ : FFCarrier q ops) * ⟨red.getD col.1 ops.zero⟩ = 1
      rw [mul_comm]; exact FFCarrier.ext (checkFieldOps_inv_ne hOps hred_col_ne)
    have hnRow_piv0 : ∀ pr ∈ pivs, nRow.getD pr.1.1 ops.zero = ops.zero := fun pr hpr => by
      rw [hnRow_get pr.1, hredZero pr (List.mem_append.2 (Or.inr hpr))]
      exact congrArg FFCarrier.val (mul_zero (⟨invPiv⟩ : FFCarrier q ops))
    have hnRow_dot : ∀ w : Fin M → FFCarrier q ops,
        (∑ k : Fin M, (⟨nRow.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) =
        (⟨invPiv⟩ : FFCarrier q ops) * (∑ k : Fin M, (⟨red.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) := fun w => by
      simp_rw [hnRow_get, hmul_val, mul_assoc, ← Finset.mul_sum]
    set pivs' := pivs.map fun (pCol, pRow) =>
      let factor := pRow.getD col.1 ops.zero
      if factor == ops.zero then (pCol, pRow) else (pCol, ffSubScaledVec ops M pRow factor nRow)
    refine ⟨?_, ?_, fun w => ?_⟩
    · have hmap : (pivs'.map Prod.fst) = pivs.map Prod.fst := by
        simp only [pivs', List.map_map]; congr 1; ext ⟨pCol, pRow⟩; dsimp; split_ifs <;> rfl
      rw [List.map_cons, List.nodup_cons, hmap]; exact ⟨hcol_fresh, hp.1⟩
    · intro qCol qRow hqMem
      rcases List.mem_cons.1 hqMem with hhead | htail
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
        refine ⟨hnRow_col, fun pCol' pRow' hp' hne => ?_⟩
        rcases List.mem_cons.1 hp' with h' | h'
        · exact absurd (Prod.mk.inj h').1 hne
        · obtain ⟨⟨aCol, aRow⟩, haMem, haEq⟩ := List.mem_map.1 h'
          have : aCol = pCol' := by dsimp at haEq; split_ifs at haEq <;> exact (Prod.mk.inj haEq).1
          subst this; exact hnRow_piv0 (aCol, aRow) haMem
      · obtain ⟨⟨pCol, pRow⟩, hprMem, hpEq⟩ := List.mem_map.1 htail
        obtain ⟨hp1, hp0⟩ := hp.2.1 pCol pRow hprMem
        have : pCol = qCol := by dsimp at hpEq; split_ifs at hpEq <;> exact (Prod.mk.inj hpEq).1
        subst this
        have hqRow_val : ∀ k : Fin M, qRow.getD k.1 ops.zero =
            if pRow.getD col.1 ops.zero == ops.zero then pRow.getD k.1 ops.zero
            else ops.sub (pRow.getD k.1 ops.zero) (ops.mul (pRow.getD col.1 ops.zero) (nRow.getD k.1 ops.zero)) := fun k => by
          dsimp at hpEq; split_ifs at hpEq with hf
          · rw [← (Prod.mk.inj hpEq).2, ite_eq_left hf]
          · rw [← (Prod.mk.inj hpEq).2, ite_eq_right hf]; unfold ffSubScaledVec; rw [getD_ofFn]
        refine ⟨?_, fun pCol' pRow' hp' hne => ?_⟩
        · rw [hqRow_val pCol]; split_ifs
          · exact hp1
          · apply ff_val_eq (ops := ops)
            change (⟨pRow.getD pCol.1 ops.zero⟩ : FFCarrier q ops) -
              ⟨pRow.getD col.1 ops.zero⟩ * ⟨nRow.getD pCol.1 ops.zero⟩ = 1
            rw [hp1, hnRow_piv0 (pCol, pRow) hprMem, ← hZero, mul_zero, sub_zero, hOne]
        · rcases List.mem_cons.1 hp' with h' | h'
          · obtain ⟨rfl, _⟩ := Prod.mk.inj h'
            rw [hqRow_val pCol']; split_ifs with hf
            · exact beq_iff_eq.1 hf
            · apply ff_val_eq (ops := ops)
              change (⟨pRow.getD pCol'.1 ops.zero⟩ : FFCarrier q ops) -
                ⟨pRow.getD pCol'.1 ops.zero⟩ * ⟨nRow.getD pCol'.1 ops.zero⟩ = 0
              rw [hnRow_col, ← hOne, mul_one, sub_self, hZero]
          · obtain ⟨⟨aCol, aRow⟩, haMem, haEq⟩ := List.mem_map.1 h'
            have : aCol = pCol' := by dsimp at haEq; split_ifs at haEq <;> exact (Prod.mk.inj haEq).1
            subst this; rw [hqRow_val aCol]; split_ifs
            · exact hp0 aCol aRow haMem hne
            · apply ff_val_eq (ops := ops)
              change (⟨pRow.getD aCol.1 ops.zero⟩ : FFCarrier q ops) -
                ⟨pRow.getD col.1 ops.zero⟩ * ⟨nRow.getD aCol.1 ops.zero⟩ = 0
              rw [hp0 aCol aRow haMem hne, hnRow_piv0 (aCol, aRow) haMem, ← hZero, mul_zero, sub_zero]
    · constructor
      · intro hw
        have hwp : ∀ pr ∈ pivs, ∑ k : Fin M, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0 :=
          (hp.2.2 w).1 fun r hr => hw r (List.mem_cons_of_mem _ hr)
        have hn0 : ∑ k : Fin M, (⟨nRow.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0 := by
          rw [hnRow_dot, hredDot w hwp, hw row List.mem_cons_self, mul_zero]
        intro pr hpr
        rcases List.mem_cons.1 hpr with rfl | htail
        · exact hn0
        · obtain ⟨⟨pCol, pRow⟩, hmem, rfl⟩ := List.mem_map.1 htail
          dsimp only; split_ifs
          · exact hwp (pCol, pRow) hmem
          · rw [hdot_sub, hwp (pCol, pRow) hmem, hn0, mul_zero, sub_zero]
      · intro hw
        have hn0 : ∑ k : Fin M, (⟨nRow.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0 :=
          hw (col, nRow) List.mem_cons_self
        have hwp : ∀ pr ∈ pivs, ∑ k : Fin M, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0 := by
          intro ⟨pCol, pRow⟩ hmem
          have hmem' := hw _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
          dsimp only at hmem'; split_ifs at hmem'
          · exact hmem'
          · rw [hdot_sub, hn0, mul_zero, sub_zero] at hmem'; exact hmem'
        intro r hr
        rcases List.mem_cons.1 hr with rfl | hr'
        · rw [← hredDot w hwp]
          exact mul_left_cancel₀ hinv_ne (by rw [mul_zero, ← hnRow_dot, hn0])
        · exact (hp.2.2 w).2 hwp r hr'


theorem perpFqBasis_spec {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : OrthCtx ℓ M) (u : Fin M.a0 → Fin M.q) :
    (∀ w ∈ perpFqBasis M u, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ u) (vecOf C.ρ w) = 0) ∧
    (∀ v : Fin M.a0 → GaloisField M.p M.fDeg, QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ u) v = 0 →
      v ∈ Submodule.span (GaloisField M.p M.fDeg) (vecOf C.ρ '' {w | w ∈ perpFqBasis M u})) := by
  classical
  let K := GaloisField M.p M.fDeg; let B := QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat)
  let sOps := safeOps M.ops; have hOps := checkFieldOps_safeOps C.ρ C.h0 C.h1 C.hadd C.hmul
  let _ : Field (FFCarrier M.q sOps) := sOps.toField hOps
  let e : FFCarrier M.q sOps ≃+* K :=
    { toFun := fun x => C.ρ x.1, invFun := fun y => ⟨C.ρ.symm y⟩, left_inv := fun ⟨x⟩ => by simp, right_inv := fun y => by simp,
      map_mul' := fun x y => C.hmul x.1 y.1,
      map_add' := fun x y => C.hadd x.1 y.1 }
  let nullK (rows : List (Fin M.a0 → Fin M.q)) : Submodule K (Fin M.a0 → K) :=
    { carrier := {w | ∀ r ∈ rows, ∑ k : Fin M.a0, C.ρ (r k) * w k = 0}, zero_mem' := fun _ _ => by simp,
      add_mem' := fun hx hy r hr => by simp only [Set.mem_setOf_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib, hx r hr, hy r hr, add_zero],
      smul_mem' := fun a x hx r hr => by
        simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul]
        calc ∑ k, C.ρ (r k) * (a * x k) = a * ∑ k, C.ρ (r k) * x k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hx r hr, mul_zero] }
  have rref_null_finrank : ∀ (rows : List (Fin M.a0 → Fin M.q)) (pivs : List (Fin M.a0 × Array (Fin M.q))),
      RREFState sOps hOps M.a0 (rows.map Array.ofFn) pivs → Module.finrank K (nullK rows) + pivs.length = M.a0 := fun rows pivs hp => by
    let evalPivs : (Fin M.a0 → K) →ₗ[K] (Fin pivs.length → K) :=
      { toFun := fun w i => ∑ k : Fin M.a0, e ⟨pivs[i.1].2.getD k.1 sOps.zero⟩ * w k,
        map_add' := fun x y => funext fun i => by simp [mul_add, Finset.sum_add_distrib],
        map_smul' := fun a x => funext fun i => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
    have hker : LinearMap.ker evalPivs = nullK rows := by
      ext w; simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, SetLike.mem_coe, nullK, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
      let wF : Fin M.a0 → FFCarrier M.q sOps := fun k => e.symm (w k)
      have e_apply : ∀ x : FFCarrier M.q sOps, e x = C.ρ x.1 := fun x => rfl
      have hterm : ∀ (r : Array (Fin M.q)) (k : Fin M.a0),
          e ((⟨r.getD k.1 sOps.zero⟩ : FFCarrier M.q sOps) * wF k) = C.ρ (r.getD k.1 sOps.zero) * w k := fun r k => by
        rw [map_mul, e_apply]
        have hw : e (wF k) = w k := by
          simp only [wF]
          exact e.apply_symm_apply (w k)
        rw [hw]
      have hL : (∀ r ∈ rows.map Array.ofFn, ∑ k : Fin M.a0, (⟨r.getD k.1 sOps.zero⟩ : FFCarrier M.q sOps) * wF k = 0) ↔
          (∀ r ∈ rows, ∑ k : Fin M.a0, C.ρ (r k) * w k = 0) := by
        constructor
        · intro h r hr
          have h1 := congrArg e (h (Array.ofFn r) (List.mem_map.mpr ⟨r, hr, rfl⟩))
          rw [map_sum, map_zero] at h1
          have h2 : ∑ x : Fin M.a0, e ((⟨(Array.ofFn r).getD x.1 sOps.zero⟩ : FFCarrier M.q sOps) * wF x)
              = ∑ k : Fin M.a0, C.ρ (r k) * w k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hterm]
            simp
          rw [h2] at h1
          exact h1
        · intro h r hr
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
          apply e.injective
          rw [map_zero]
          have h1 : e (∑ k : Fin M.a0, (⟨(Array.ofFn a).getD k.1 sOps.zero⟩ : FFCarrier M.q sOps) * wF k)
              = ∑ k : Fin M.a0, C.ρ (a k) * w k := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hterm]
            simp
          rw [h1, h a ha]
      have hR : (∀ pr ∈ pivs, ∑ k : Fin M.a0, (⟨pr.2.getD k.1 sOps.zero⟩ : FFCarrier M.q sOps) * wF k = 0) ↔
          (∀ i : Fin pivs.length, evalPivs w i = 0) :=
        ⟨fun h i => by simpa [map_sum, map_mul, map_zero, evalPivs, e, wF, C.h0] using congrArg e (h _ (List.getElem_mem i.2)),
         fun h pr hpr => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr; apply e.injective; simpa [map_sum, map_mul, map_zero, evalPivs, e, wF, C.h0] using h ⟨i, hi⟩⟩
      exact hR.symm.trans ((hp.2.2 wF).symm.trans hL)
    have hsurj : LinearMap.range evalPivs = ⊤ := eq_top_iff.2 fun c _ => by
      refine ⟨(∑ j : Fin pivs.length, c j • (Pi.single pivs[j.1].1 (1 : K) : Fin M.a0 → K)), funext fun i => ?_⟩
      change ∑ k : Fin M.a0, e ⟨pivs[i.1].2.getD k.1 sOps.zero⟩ * (∑ j : Fin pivs.length, c j • (Pi.single pivs[j.1].1 (1 : K) : Fin M.a0 → K)) k = c i
      have hp_i := hp.2.1 pivs[i.1].1 pivs[i.1].2 (List.getElem_mem i.2)
      have h01 : ∀ j : Fin pivs.length, pivs[i.1].2.getD pivs[j.1].1.1 sOps.zero = if j = i then sOps.one else sOps.zero := fun j => by
        split_ifs with hij
        · subst hij; exact hp_i.1
        · have hinj := (List.nodup_iff_injective_getElem).1 hp.1
          exact hp_i.2 pivs[j.1].1 pivs[j.1].2 (List.getElem_mem j.2) fun heq =>
            hij (Fin.ext (by
              have h := congrArg Fin.val (@hinj ⟨j.1, by simp [j.2]⟩ ⟨i.1, by simp [i.2]⟩ (by simpa using heq))
              simpa using h))
      have e_apply : ∀ y : FFCarrier M.q sOps, e y = C.ρ y.val := fun y => rfl
      have hj : ∀ j : Fin pivs.length, ∑ k : Fin M.a0, e ⟨pivs[i.1].2.getD k.1 sOps.zero⟩ * (c j • (Pi.single pivs[j.1].1 (1 : K) : Fin M.a0 → K)) k
          = e ⟨pivs[i.1].2.getD pivs[j.1].1.1 sOps.zero⟩ * c j := fun j => by
        rw [Finset.sum_eq_single pivs[j.1].1]
        · simp
        · intro k _ hk; simp [Pi.single_apply, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hj]
      refine (Finset.sum_eq_single i ?_ ?_).trans ?_
      · intro x _ hx
        have hP : e ⟨pivs[i.1].2.getD pivs[x.1].1.1 sOps.zero⟩ = 0 := by
          rw [e_apply, h01 x, if_neg hx]; exact C.h0
        rw [hP, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
      · have hP : e ⟨pivs[i.1].2.getD pivs[i.1].1.1 sOps.zero⟩ = 1 := by
          rw [e_apply, h01 i, if_pos rfl]; exact C.h1
        rw [hP, one_mul]
    have hrk := LinearMap.finrank_range_add_finrank_ker evalPivs
    rw [hsurj, finrank_top, Module.finrank_fin_fun, hker, Module.finrank_fin_fun] at hrk; omega
  have hnull_eq_span : ∀ (rows : List (Fin M.a0 → Fin M.q)) (w : Fin M.a0 → Fin M.q),
      nullK (w :: rows) = nullK rows → vecOf C.ρ w ∈ Submodule.span K (vecOf C.ρ '' {r | r ∈ rows}) := fun rows w hnq => by
    by_contra hnw; let U := Submodule.span K (vecOf C.ρ '' {r | r ∈ rows})
    have hq0 : U.mkQ (vecOf C.ρ w) ≠ 0 := fun h => hnw ((Submodule.Quotient.mk_eq_zero U).1 h)
    let b := Module.Free.chooseBasis K ((Fin M.a0 → K) ⧸ U)
    obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (U.mkQ (vecOf C.ρ w)) idx ≠ 0 := by
      by_contra hall; push Not at hall; exact hq0 (b.repr.injective (DFunLike.coe_injective (funext hall) |>.trans (map_zero _).symm))
    let ψ : (Fin M.a0 → K) →ₗ[K] K := (b.coord idx).comp U.mkQ; let c : Fin M.a0 → K := fun k => ψ (Pi.single k 1)
    have hc_eval : ∀ z : Fin M.a0 → K, ∑ k : Fin M.a0, z k * c k = ψ z := fun z => by
      have hz : z = ∑ k : Fin M.a0, z k • (Pi.single k (1 : K) : Fin M.a0 → K) := funext fun j => by
        simp [Pi.single_apply]
      conv_rhs => rw [hz, map_sum]; simp [c]
    have hc_null : c ∈ nullK rows := fun r hr => by
      have hcr : ∑ k : Fin M.a0, C.ρ (r k) * c k = ψ (vecOf C.ρ r) := by
        simpa only [vecOf] using hc_eval (vecOf C.ρ r)
      rw [hcr]
      have h0 : U.mkQ (vecOf C.ρ r) = 0 := by
        rw [Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero U).2 (Submodule.subset_span ⟨r, hr, rfl⟩)
      simp [ψ, h0]
    rw [← hnq] at hc_null
    have h2 : ∑ k : Fin M.a0, vecOf C.ρ w k * c k = 0 := by
      simpa only [vecOf] using hc_null w List.mem_cons_self
    rw [hc_eval (vecOf C.ρ w)] at h2
    exact hidx (by simpa [ψ, LinearMap.coe_comp, Function.comp_apply] using h2)
  have hinv_fold : ∀ (l : List (Fin f.natDegree)) (st : List (Fin M.a0 × Array (Fin M.q)) × List (Fin M.a0 → Fin M.q)),
      ((∀ w ∈ st.2, B (vecOf C.ρ u) (vecOf C.ρ w) = 0) ∧ RREFState sOps hOps M.a0 (st.2.map Array.ofFn) st.1) →
      let st' := l.foldl (fun (st : List (Fin M.a0 × Array (Fin M.q)) × List (Fin M.a0 → Fin M.q)) x =>
        let w := M.coord x
        if ffPolarBilin M.ops M.qMat u w == M.ops.zero then
          let pivs' := insertRREF sOps M.a0 st.1 (Array.ofFn w)
          if pivs'.length != st.1.length then (pivs', st.2 ++ [w]) else st
        else st) st
      (∀ w ∈ st'.2, B (vecOf C.ρ u) (vecOf C.ρ w) = 0) ∧
      (∀ x ∈ l, B (vecOf C.ρ u) (vecOf C.ρ (M.coord x)) = 0 → vecOf C.ρ (M.coord x) ∈ Submodule.span K (vecOf C.ρ '' {w | w ∈ st'.2})) ∧
      (∀ w ∈ st.2, w ∈ st'.2) := by
    intro l; induction l with | nil => intro st hst; exact ⟨hst.1, fun _ hx => absurd hx List.not_mem_nil, fun _ hw => hw⟩ | cons x xs ih =>
      intro st hst; dsimp only [List.foldl_cons]; set w := M.coord x
      by_cases hbu : (ffPolarBilin M.ops M.qMat u w == M.ops.zero) = true
      · have hbw0 : B (vecOf C.ρ u) (vecOf C.ρ w) = 0 := by
          change QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (fun i => C.ρ (u i)) (fun i => C.ρ (w i)) = 0
          rw [← ffPolarBilin_eq C.h0 C.hadd C.hmul M.qMat, beq_iff_eq.1 hbu, C.h0]
        set pivs' := insertRREF sOps M.a0 st.1 (Array.ofFn w)
        by_cases hlen : (pivs'.length != st.1.length) = true
        · have hst' : (∀ r ∈ st.2 ++ [w], B (vecOf C.ρ u) (vecOf C.ρ r) = 0) ∧ RREFState sOps hOps M.a0 ((st.2 ++ [w]).map Array.ofFn) pivs' := by
            refine ⟨fun r hr => (List.mem_append.1 hr).elim (hst.1 r) fun h => by rcases List.mem_singleton.1 h with rfl; exact hbw0, ?_⟩
            have hr1 := rrefState_insert sOps hOps M.a0 (st.2.map Array.ofFn) hst.2 (Array.ofFn w)
            refine ⟨hr1.1, hr1.2.1, fun z => by
              have hmem : ∀ r, r ∈ st.2.map Array.ofFn ++ [Array.ofFn w] ↔ r ∈ Array.ofFn w :: st.2.map Array.ofFn := fun r => by simp [or_comm]
              simpa only [List.map_append, List.map_singleton, hmem] using hr1.2.2 z⟩
          have ih1 := ih (pivs', st.2 ++ [w]) (by simpa [hbu, hlen] using hst')
          rw [if_pos hbu, if_pos hlen]
          refine ⟨ih1.1, fun y hy hby => (List.mem_cons.1 hy).elim (fun h => h ▸ Submodule.subset_span ⟨w, ih1.2.2 w (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩)
            fun hym => ih1.2.1 y hym hby, fun r hr => ih1.2.2 r (List.mem_append_left _ hr)⟩
        · have hlen_eq : pivs'.length = st.1.length := by simpa [bne_iff_ne] using hlen
          have hr1 := rrefState_insert sOps hOps M.a0 (st.2.map Array.ofFn) hst.2 (Array.ofFn w)
          have hrk1 := rref_null_finrank (w :: st.2) pivs' (by simpa [List.map_cons] using hr1)
          have hrk0 := rref_null_finrank st.2 st.1 hst.2
          have hw_span := hnull_eq_span st.2 w (Submodule.eq_of_le_of_finrank_eq (fun z hz r hr => hz r (List.mem_cons_of_mem _ hr)) (by omega))
          have ih1 := ih st hst; rw [if_pos hbu, if_neg hlen]
          refine ⟨ih1.1, fun y hy hby => (List.mem_cons.1 hy).elim (fun h => h ▸ Submodule.span_mono (Set.image_mono fun r hr => ih1.2.2 r hr) hw_span)
            fun hym => ih1.2.1 y hym hby, ih1.2.2⟩
      · have ih1 := ih st hst; rw [if_neg hbu]
        refine ⟨ih1.1, fun y hy hby => (List.mem_cons.1 hy).elim (fun h => absurd (by
          subst h; rw [beq_iff_eq]; apply C.ρ.injective; rw [ffPolarBilin_eq C.h0 C.hadd C.hmul M.qMat, C.h0]; exact hby) hbu) fun hym => ih1.2.1 y hym hby, ih1.2.2⟩
  have hres := hinv_fold (List.finRange f.natDegree) ([], []) ⟨fun _ h => absurd h List.not_mem_nil, ⟨List.nodup_nil, fun _ _ h => absurd h List.not_mem_nil, fun _ => by simp⟩⟩
  refine ⟨hres.1, fun v hv => ?_⟩
  have hx := hres.2.1 (C.ι.symm v) (List.mem_finRange _) (by rw [show vecOf C.ρ (M.coord (C.ι.symm v)) = v from funext fun j => by simp only [vecOf]; rw [← C.hι (C.ι.symm v) j]; simp]; exact hv)
  simpa [show vecOf C.ρ (M.coord (C.ι.symm v)) = v from funext fun j => by simp only [vecOf]; rw [← C.hι (C.ι.symm v) j]; simp, perpFqBasis] using hx

theorem vecOf_eichlerVec {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : OrthCtx ℓ M) (u w x : Fin M.a0 → Fin M.q) :
    vecOf C.ρ (eichlerVec M.ops M.qMat u w x) =
      vecOf C.ρ x + (QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ u) (vecOf C.ρ x)) • vecOf C.ρ w
      - ((QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ w) (vecOf C.ρ x)) +
          quadFormOfMat C.ρ M.qMat (vecOf C.ρ w) *
            QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ u) (vecOf C.ρ x)) • vecOf C.ρ u := by
  have hb : ∀ a b, C.ρ (ffPolarBilin M.ops M.qMat a b) =
      QuadraticMap.polarBilin (quadFormOfMat C.ρ M.qMat) (vecOf C.ρ a) (vecOf C.ρ b) :=
    fun a b => ffPolarBilin_eq C.h0 C.hadd C.hmul M.qMat a b
  have hq : ∀ a, C.ρ (evalQuadMat M.ops M.a0 M.qMat a) = quadFormOfMat C.ρ M.qMat (vecOf C.ρ a) :=
    fun a => evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat a
  simp only [eichlerVec, vecOf_vAdd C.ρ C.hadd, vecOf_vScale C.ρ C.hmul, ffNeg_eq C.ρ C.h0 C.hadd, C.hadd, C.hmul, hb, hq]
  simp only [neg_smul, sub_eq_add_neg, add_assoc]
set_option maxHeartbeats 1000000 in
theorem orthS0Gens?_spec {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree} [Fact M.p.Prime]
    (C : OrthCtx ℓ M) (hk : M.kind = .orth) {ζ : Fin M.q} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.fDeg, x ≠ 0 → ∃ k < M.q - 1, (C.ρ ζ) ^ k = x) (addNegI : Bool)
    (hAdd : addNegI = true → ((scalarHom (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (-1) : GammaL _ _) : Perm _) ∈
      OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat))
    (hNegI : ((scalarHom (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (-1) : GammaL _ _) : Perm _) ∈
      OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat) → addNegI = true ∨ M.p = 2) :
    (∃ gens, orthS0Gens? M ζ addNegI = some gens) ∧
    (∀ gens, orthS0Gens? M ζ addNegI = some gens →
      (PrimitiveLiterature → genGroup gens = Geometry.tr C.ι.symm (OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) (quadFormOfMat C.ρ M.qMat)))) := by
  classical
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat; let B := QuadraticMap.polarBilin Q
  haveI : Nonempty (Fin M.a0) := ⟨⟨0, by have := C.ha15; omega⟩⟩
  haveI : Nontrivial V := inferInstanceAs (Nontrivial (Fin M.a0 → GaloisField M.p M.fDeg))
  let eichlerFn (u w x : V) : V := x + B u x • w - (B w x + Q w * B u x) • u
  have heichler_add : ∀ (u w₁ w₂ : V) (hqu : Q u = 0) (hu1 : B u w₁ = 0) (hu2 : B u w₂ = 0) (x : V),
      eichlerFn u w₁ (eichlerFn u w₂ x) = eichlerFn u (w₁ + w₂) x := fun u w₁ w₂ hqu hu1 hu2 x => by
    have huu : B u u = 0 := by rw [polarBilin_self', hqu, mul_zero]
    have hBu : B u (eichlerFn u w₂ x) = B u x := by
      simp only [eichlerFn, map_sub, map_add, map_smul, smul_eq_mul, hu1, hu2, huu, mul_zero, add_zero, sub_zero]
    have hBw : B w₁ (eichlerFn u w₂ x) = B w₁ x + B w₁ w₂ * B u x := by
      simp only [eichlerFn, map_sub, map_add, map_smul, smul_eq_mul, show B w₁ u = B u w₁ from QuadraticMap.polar_comm Q _ _, hu1, mul_zero, sub_zero, mul_comm]
      ring
    have hQw : Q (w₁ + w₂) = Q w₁ + Q w₂ + B w₁ w₂ := by simpa [B, QuadraticMap.polarBilin_apply_apply] using QuadraticMap.map_add Q w₁ w₂
    simp only [eichlerFn, hBu, hBw, hQw, map_add, LinearMap.add_apply]; module
  have heichler_zero : ∀ u x, eichlerFn u 0 x = x := fun u x => by simp [eichlerFn]
  let eichlerL (u w : V) (hqu : Q u = 0) (huw : B u w = 0) : V ≃ₗ[K] V :=
    { toFun := eichlerFn u w, invFun := eichlerFn u (-w),
      map_add' := fun x y => by simp only [eichlerFn, map_add, LinearMap.add_apply]; module,
      map_smul' := fun a x => by simp only [eichlerFn, map_smul, smul_eq_mul, RingHom.id_apply]; module,
      left_inv := fun x => by rw [heichler_add u (-w) w hqu (by simp [huw]) huw x, neg_add_cancel, heichler_zero],
      right_inv := fun x => by rw [heichler_add u w (-w) hqu huw (by simp [huw]) x, add_neg_cancel, heichler_zero] }
  have heichler_Q : ∀ (u w : V) (hqu : Q u = 0) (huw : B u w = 0) (x : V), Q (eichlerFn u w x) = Q x := fun u w hqu huw x => by
    have h1 : Q (eichlerFn u w x) = Q x + Q (B u x • w - (B w x + Q w * B u x) • u) + B x (B u x • w - (B w x + Q w * B u x) • u) := by
      simpa [eichlerFn, add_sub_assoc, B, QuadraticMap.polarBilin_apply_apply] using QuadraticMap.map_add Q x (B u x • w - (B w x + Q w * B u x) • u)
    have h2 : Q (B u x • w - (B w x + Q w * B u x) • u) = B u x ^ 2 * Q w := by
      have h1 : Q (B u x • w - (B w x + Q w * B u x) • u)
          = Q (B u x • w) + Q (-((B w x + Q w * B u x) • u))
          + QuadraticMap.polar Q (B u x • w) (-((B w x + Q w * B u x) • u)) := by
        rw [sub_eq_add_neg, QuadraticMap.map_add Q]
      have h2' : Q (B u x • w) = B u x ^ 2 * Q w := by
        rw [QuadraticMap.map_smul, smul_eq_mul]; ring
      have h3 : Q (-((B w x + Q w * B u x) • u)) = (B w x + Q w * B u x) ^ 2 * Q u := by
        rw [show -((B w x + Q w * B u x) • u) = (-(B w x + Q w * B u x)) • u by rw [neg_smul]]
        rw [QuadraticMap.map_smul, smul_eq_mul]; ring
      have hp : QuadraticMap.polar Q (B u x • w) (-((B w x + Q w * B u x) • u))
          = (B u x) * (-(B w x + Q w * B u x)) * QuadraticMap.polar Q w u := by
        rw [show -((B w x + Q w * B u x) • u) = (-(B w x + Q w * B u x)) • u by rw [neg_smul]]
        rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
        simp only [smul_eq_mul]; ring
      rw [h1, h2', h3, hqu, hp, QuadraticMap.polar_comm Q w u]
      rw [← QuadraticMap.polarBilin_apply_apply Q u w, show QuadraticMap.polarBilin Q u w = B u w from rfl, huw]
      ring
    rw [h1, h2, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      QuadraticMap.polarBilin_apply_apply Q x w, QuadraticMap.polar_comm Q x w, ← QuadraticMap.polarBilin_apply_apply Q w x,
      QuadraticMap.polarBilin_apply_apply Q x u, QuadraticMap.polar_comm Q x u, ← QuadraticMap.polarBilin_apply_apply Q u x]; ring
  have heichler_conj : ∀ (g : Perm V), g ∈ GOV K V Q → ∀ (u w : V) (hqu : Q u = 0) (huw : B u w = 0)
      (hqu' : Q (g u) = 0) (huw' : B (g u) (g w) = 0),
      g * (eichlerL u w hqu huw).toEquiv * g⁻¹ = (eichlerL (g u) (g w) hqu' huw').toEquiv := by
    rintro g ⟨L, rfl, hQL⟩ u w hqu huw hqu' huw'; apply Equiv.ext; intro x
    have hB : ∀ a b, B (L a) (L b) = B a b := fun a b => by
      simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← L.map_add, hQL]
    have hL : ∀ a, L (L.symm a) = a := L.apply_symm_apply
    change L (eichlerFn u w (L.symm x)) = eichlerFn (L u) (L w) x
    simp only [eichlerFn, map_sub, map_add, map_smul, hQL, hL x,
      show B u (L.symm x) = B (L u) x from by rw [← hB u (L.symm x), hL x],
      show B w (L.symm x) = B (L w) x from by rw [← hB w (L.symm x), hL x],
      hB (L u) x, hB (L w) x]
  have perp_nonsing_exists : ∀ u w : V, ∃ z : V, B u z = 0 ∧ B w z = 0 ∧ Q z ≠ 0 := fun u w => by
    let U : Submodule K V := LinearMap.ker (B u) ⊓ LinearMap.ker (B w)
    have hU_ker : U = LinearMap.ker ((B u).prod (B w)) := by ext z; simp [U]
    have hVdim : Module.finrank K V = M.a0 := by
      show Module.finrank (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) = M.a0
      rw [Module.finrank_fin_fun]
    have hfinU : M.a0 ≤ Module.finrank K U + 2 := by
      have hrk : Module.finrank K (LinearMap.range ((B u).prod (B w)))
          + Module.finrank K (LinearMap.ker ((B u).prod (B w))) = M.a0 := by
        have h := LinearMap.finrank_range_add_finrank_ker ((B u).prod (B w))
        rw [hVdim] at h
        exact h
      have hle : Module.finrank K (LinearMap.range ((B u).prod (B w))) ≤ 2 := by
        have h1 : Module.finrank K (LinearMap.range ((B u).prod (B w))) ≤ Module.finrank K (K × K) :=
          Submodule.finrank_le _
        have h2 : Module.finrank K (K × K) = 2 := by
          rw [Module.finrank_prod, Module.finrank_self]
        omega
      have hker : Module.finrank K U = Module.finrank K (LinearMap.ker ((B u).prod (B w))) := by rw [hU_ker]
      rw [hker]
      omega
    have hexB : ∃ x ∈ U, ∃ y ∈ U, B x y ≠ 0 := by
      by_contra hno; push Not at hno
      let φ : U →ₗ[K] Module.Dual K (V ⧸ U) :=
        { toFun := fun x => U.liftQ (B x.1) fun y hy => LinearMap.mem_ker.2 (hno x.1 x.2 y hy),
          map_add' := fun x y => by
            apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on (p := U) q ?_; intro v; simp [Submodule.liftQ_apply],
          map_smul' := fun a x => by
            apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on (p := U) q ?_; intro v; simp [Submodule.liftQ_apply] }
      have hinj : LinearMap.ker φ = ⊥ := eq_bot_iff.2 fun ⟨x, hx⟩ hfx => Subtype.ext (C.hQnd.1 x fun y => by
        have := congrArg (fun f => f (U.mkQ y)) (LinearMap.mem_ker.1 hfx); simpa [φ, B, Submodule.liftQ_apply, Submodule.mkQ_apply, QuadraticMap.polarBilin_apply_apply] using this)
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hinj)
      have hdual : Module.finrank K (Module.Dual K (V ⧸ U)) = Module.finrank K (V ⧸ U) := Subspace.dual_finrank_eq
      have hqdim := Submodule.finrank_quotient_add_finrank U
      rw [hVdim] at hqdim; rw [hdual] at hle
      have := C.ha15
      omega
    obtain ⟨x, hxU, y, hyU, hxy⟩ := hexB
    have hx' : B u x = 0 ∧ B w x = 0 := ⟨hxU.1, hxU.2⟩
    have hy' : B u y = 0 ∧ B w y = 0 := ⟨hyU.1, hyU.2⟩
    by_cases hqx : Q x ≠ 0; · exact ⟨x, hx'.1, hx'.2, hqx⟩
    · by_cases hqy : Q y ≠ 0; · exact ⟨y, hy'.1, hy'.2, hqy⟩
      · refine ⟨x + y, by simp [map_add, hx'.1, hy'.1], by simp [map_add, hx'.2, hy'.2], ?_⟩
        rw [QuadraticMap.map_add Q, not_not.1 hqx, not_not.1 hqy, zero_add, zero_add]; exact hxy
  have eichler_mem_Om : PrimitiveLiterature → ∀ (u w : V) (hqu : Q u = 0) (huw : B u w = 0),
      (eichlerL u w hqu huw).toEquiv ∈ OmegaV K V Q := fun hLit u w hqu huw => by
    have hns : ∀ (w' : V) (huw' : B u w' = 0), Q w' ≠ 0 → (eichlerL u w' hqu huw').toEquiv ∈ OmegaV K V Q := fun w' huw' hqw' => by
      have hQwu : Q (w' + Q w' • u) = Q w' := by
        have hp : QuadraticMap.polar Q w' u = 0 := by
          rw [QuadraticMap.polar_comm Q w' u, ← QuadraticMap.polarBilin_apply_apply Q u w']
          exact huw'
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right, hqu, hp]
        simp
      obtain ⟨_, _, _, _, h2, hodd⟩ := hLit.classicalPolarTrans.2 M.p M.fDeg M.a0 Q C.hfDeg (by have := C.ha15; omega) C.hQnd
      by_cases hp2 : M.p = 2
      · obtain ⟨hidx, htv⟩ := h2 hp2
        obtain ⟨t1, ht1G, ht1n, ht1f⟩ := htv w' hqw'
        obtain ⟨t2, ht2G, ht2n, ht2f⟩ := htv (w' + Q w' • u) (hQwu.symm ▸ hqw')
        have hchar2 : CharP K 2 := by rw [← hp2]; infer_instance
        have h2eq0 : (2 : GaloisField M.p M.fDeg) = 0 := CharP.cast_eq_zero K 2
        have hneg : ∀ a : GaloisField M.p M.fDeg, -a = a := fun a => by
          have h2a : a + a = 0 := by rw [← two_mul, h2eq0, zero_mul]
          exact (eq_neg_of_add_eq_zero_right h2a).symm
        have hN : ((OmegaV K V Q).subgroupOf (GOV K V Q)).Normal := (hLit.classicalPolarTrans.2 M.p M.fDeg M.a0 Q C.hfDeg (by have := C.ha15; omega) C.hQnd).2.2.2.1
        have hcardQ : Nat.card (GOV K V Q ⧸ (OmegaV K V Q).subgroupOf (GOV K V Q)) = 2 := by rw [← Subgroup.index_eq_card, hidx]
        have hfinQ : Finite (GOV K V Q ⧸ (OmegaV K V Q).subgroupOf (GOV K V Q)) := Nat.finite_of_card_ne_zero (by omega)
        let _ := Fintype.ofFinite (GOV K V Q ⧸ (OmegaV K V Q).subgroupOf (GOV K V Q))
        let q1 : GOV K V Q ⧸ (OmegaV K V Q).subgroupOf (GOV K V Q) := QuotientGroup.mk ⟨t1, ht1G⟩
        let q2 : GOV K V Q ⧸ (OmegaV K V Q).subgroupOf (GOV K V Q) := QuotientGroup.mk ⟨t2, ht2G⟩
        have hq1ne : q1 ≠ 1 := fun h => ht1n (by simpa [q1, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] using h)
        have hq2ne : q2 ≠ 1 := fun h => ht2n (by simpa [q2, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] using h)
        have hSu : ({1, q1} : Finset _) = Finset.univ := Finset.eq_univ_of_card _ (by rw [Finset.card_pair hq1ne.symm, ← Nat.card_eq_fintype_card, hcardQ])
        have hq2eq : q2 = q1 := by rcases Finset.mem_insert.1 (hSu ▸ Finset.mem_univ q2) with h | h; exact absurd h hq2ne; exact Finset.mem_singleton.1 h
        have hq1inv : q1⁻¹ = q1 := by rcases Finset.mem_insert.1 (hSu ▸ Finset.mem_univ q1⁻¹) with h | h; exact absurd (inv_eq_one.1 h) hq1ne; exact Finset.mem_singleton.1 h
        have hprod : t1 * t2 ∈ OmegaV K V Q := by
          have : q1 * q2 = 1 := by simpa [hq2eq, hq1inv] using mul_inv_cancel q1
          simpa [q1, q2, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] using this
        have heq_t : t1 * t2 = (eichlerL u w' hqu huw').toEquiv := Equiv.ext fun x => by
          rw [Perm.mul_apply, ht2f, ht1f]; change _ = eichlerFn u w' x
          have hB2 : B x (w' + Q w' • u) = B x w' + Q w' * B x u := by simp [map_add, map_smul, smul_eq_mul]
          have hBw' : B (x + (B x (w' + Q w' • u) / Q w') • (w' + Q w' • u)) w' = B x w' := by
            simp only [B, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, polarBilin_self', huw', show B (w' + Q w' • u) w' = B w' w' + Q w' * B u w' from by simp [map_add, LinearMap.add_apply, map_smul],
              polarBilin_self', huw', mul_zero, add_zero, h2eq0, zero_mul, add_zero]
          have hsym : B u x = B x u := QuadraticMap.polar_comm Q u x
          rw [hQwu, hBw', hB2]
          simp only [eichlerFn, QuadraticMap.polar_comm Q u, QuadraticMap.polar_comm Q w', hneg, hsym, h2eq0]
          rw [show B w' x = B x w' from QuadraticMap.polar_comm Q w' x]
          match_scalars <;> (try field_simp [hqw']) <;> (try simp only [CharTwo.neg_eq, CharTwo.sub_eq_add]) <;>
            (first | done | ring1 | (ring_nf; simp [CharTwo.two_eq_zero]))
        exact heq_t ▸ hprod
      · obtain ⟨_, _, hR⟩ := hodd hp2
        obtain ⟨r, _, hrf, hrm⟩ := hR w' (w' + Q w' • u) hqw' (hQwu.symm ▸ hqw')
        have hrOm : r ∈ OmegaV K V Q := hrm.2 (by rw [hQwu, div_self hqw']; exact ⟨1, (mul_one 1).symm⟩)
        have heq_r : r = (eichlerL u w' hqu huw').toEquiv := Equiv.ext fun x => by
          rw [hrf x]; change _ = eichlerFn u w' x
          have hBw : B (w' + Q w' • u) w' = 2 * Q w' := by simp [B, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, huw', polarBilin_self', mul_zero, add_zero]
          have hBx : B (x - (B x (w' + Q w' • u) / Q w') • (w' + Q w' • u)) w' =
              B x w' - (B x (w' + Q w' • u) / Q w') * (2 * Q w') := by
            simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hBw]
          rw [hQwu, hBx, show B x (w' + Q w' • u) = B x w' + Q w' * B x u from by simp [map_add, map_smul, smul_eq_mul]]
          simp only [eichlerFn, QuadraticMap.polar_comm Q u, QuadraticMap.polar_comm Q w']
          have htw : (B x w' + Q w' * B x u) / Q w' = B x w' / Q w' + B x u := by field_simp [hqw']
          rw [htw]
          have hsym : B u x = B x u := QuadraticMap.polar_comm Q u x
          rw [hsym, show B w' x = B x w' from QuadraticMap.polar_comm Q w' x]
          match_scalars <;> (try field_simp [hqw']) <;> (first | done | ring1)
        exact heq_r ▸ hrOm
    by_cases hqw : Q w ≠ 0
    · exact hns w huw hqw
    · obtain ⟨z, huz, hwz, hqz⟩ := perp_nonsing_exists u w
      have hqwz : Q (w + z) ≠ 0 := by rw [QuadraticMap.map_add Q, not_not.1 hqw, zero_add, ← QuadraticMap.polarBilin_apply_apply, hwz, add_zero]; exact hqz
      have heq : (eichlerL u w hqu huw).toEquiv =
          (eichlerL u (w + z) hqu (by simp [map_add, huw, huz])).toEquiv * (eichlerL u (-z) hqu (by simp [huz])).toEquiv := by
        refine Equiv.ext fun x => ?_
        rw [Perm.mul_apply]
        change eichlerFn u w x = eichlerFn u (w + z) (eichlerFn u (-z) x)
        rw [heichler_add u (w + z) (-z) hqu (by simp [map_add, huw, huz]) (by simp [huz])]; simp
      rw [heq]; exact (OmegaV K V Q).mul_mem (hns (w + z) (by simp [map_add, huw, huz]) hqwz) (hns (-z) (by simp [huz]) (by simpa using hqz))
  have hline_S := projLineReps_spec C.hfDeg C.hq M rfl C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn hζ0 hζ
  let fpB := ffFpBasis M.p M.ops (List.finRange M.q)
  have hfpB := ffFpBasis_spec (p := M.p) C.ρ C.h0 C.h1 C.hadd C.hmul (List.finRange M.q)
  let rawPairs := ((singLineReps M ζ).map Prod.fst).flatMap fun u => (perpFqBasis M u).flatMap fun w => fpB.map fun μ => (u, vScale M.ops μ w)
  have hsing_Q : ∀ u pts, (u, pts) ∈ singLineReps M ζ → Q (vecOf C.ρ u) = 0 := fun u pts hu => by
    unfold singLineReps at hu; rw [hk] at hu; rw [List.mem_filter] at hu
    have hqu := congrArg C.ρ (beq_iff_eq.1 hu.2); rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat, C.h0] at hqu; exact hqu
  have hpairs : ∀ uw ∈ rawPairs, ∃ p : Perm (Fin f.natDegree),
      affPerm? M (eichlerVec M.ops M.qMat uw.1 uw.2) (eichlerVec M.ops M.qMat uw.1 (vNeg M.ops uw.2)) = some p ∧
      ∃ (hqu : Q (vecOf C.ρ uw.1) = 0) (huw : B (vecOf C.ρ uw.1) (vecOf C.ρ uw.2) = 0),
        p = C.ι.symm.permCongr (eichlerL (vecOf C.ρ uw.1) (vecOf C.ρ uw.2) hqu huw).toEquiv := fun ⟨u, w'⟩ huw => by
    rcases List.mem_flatMap.1 huw with ⟨u', hu', hrem⟩; rcases List.mem_map.1 hu' with ⟨⟨u'', pts⟩, hus, rfl⟩
    rcases List.mem_flatMap.1 hrem with ⟨w, hw, hμs⟩; rcases List.mem_map.1 hμs with ⟨μ, _, hw'⟩; cases hw'
    have hqu := hsing_Q u'' pts hus
    have huw₀ := (perpFqBasis_spec C u'').1 w hw
    have huw₁ : B (vecOf C.ρ u'') (vecOf C.ρ (vScale M.ops μ w)) = 0 := by rw [vecOf_vScale C.ρ C.hmul, map_smul, smul_eq_mul, huw₀, mul_zero]
    refine ⟨C.ι.symm.permCongr (eichlerL (vecOf C.ρ u'') (vecOf C.ρ (vScale M.ops μ w)) hqu huw₁).toEquiv,
      affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn _ (fun v => by
        change eichlerFn (vecOf C.ρ u'') (vecOf C.ρ (vScale M.ops μ w)) (vecOf C.ρ v) =
          vecOf C.ρ (eichlerVec M.ops M.qMat u'' (vScale M.ops μ w) v)
        rw [vecOf_eichlerVec]) (fun v => by
        change eichlerFn (vecOf C.ρ u'') (-vecOf C.ρ (vScale M.ops μ w)) (vecOf C.ρ v) =
          vecOf C.ρ (eichlerVec M.ops M.qMat u'' (vNeg M.ops (vScale M.ops μ w)) v)
        rw [vecOf_eichlerVec, vecOf_vNeg C.ρ C.h0 C.hadd]),
      hqu, huw₁, rfl⟩
  have hmap := list_mapM_prop _ _ rawPairs hpairs
  have hnegv : ∀ x : V, ((scalarHom K V (-1) : GammaL K V) : Perm V) x = -x := fun x => by
    rw [scalarHom_apply, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
  have hnegv' : ∀ x : V, ((scalarHom K V (-1) : GammaL K V) : Perm V)⁻¹ x = -x := fun x => by
    rw [Equiv.Perm.inv_eq_iff_eq, hnegv, neg_neg]
  have hneg_some : affPerm? M (vNeg M.ops) (vNeg M.ops) = some (C.ι.symm.permCongr ((scalarHom K V (-1) : GammaL K V) : Perm V)) :=
    affPerm?_eq_some C.ι M.coord M.uncoord C.hι C.hUn _ (fun v => (hnegv (vecOf C.ρ v)).trans (vecOf_vNeg C.ρ C.h0 C.hadd v).symm)
      (fun v => (hnegv' (vecOf C.ρ v)).trans (vecOf_vNeg C.ρ C.h0 C.hadd v).symm)
  obtain ⟨es, hes⟩ := hmap.1
  have hdef : orthS0Gens? M ζ addNegI = some (if addNegI = true then es ++ [C.ι.symm.permCongr ((scalarHom K V (-1) : GammaL K V) : Perm V)] else es) := by
    cases addNegI
    · simpa only [orthS0Gens?, Bool.false_eq_true, ↓reduceIte] using hes
    · simp only [orthS0Gens?, eq_self, ↓reduceIte]
      change (rawPairs.mapM (fun a => affPerm? M (eichlerVec M.ops M.qMat a.1 a.2) (eichlerVec M.ops M.qMat a.1 (vNeg M.ops a.2)))).bind (fun es => Option.map (fun negI => es ++ [negI]) (affPerm? M (vNeg M.ops) (vNeg M.ops))) = _
      rw [hes, hneg_some]; rfl
  refine ⟨⟨_, hdef⟩, fun gens hgens hLit => ?_⟩
  have hgens_eq : gens = if addNegI = true then es ++ [C.ι.symm.permCongr ((scalarHom K V (-1) : GammaL K V) : Perm V)] else es :=
    (Option.some.inj (hdef.symm.trans hgens)).symm
  obtain ⟨hmem, hcov⟩ := hmap.2 es hes
  have hE_le : genGroup es ≤ Geometry.tr C.ι.symm (OmegaV K V Q) := by
    rw [genGroup, Subgroup.closure_le]; intro p hp; obtain ⟨⟨u, w⟩, _, _, hqu, huw, rfl⟩ := hmem p hp
    exact ⟨_, eichler_mem_Om hLit (vecOf C.ρ u) (vecOf C.ρ w) hqu huw, rfl⟩
  let E_all : Subgroup (Perm V) := Subgroup.closure {g | ∃ (u w : V) (hqu : Q u = 0) (huw : B u w = 0), g = (eichlerL u w hqu huw).toEquiv}
  have hE_all_Om : E_all ≤ OmegaV K V Q := by
    refine (Subgroup.closure_le _).2 ?_
    rintro g ⟨u, w, hqu, huw, rfl⟩
    exact eichler_mem_Om hLit u w hqu huw
  have hE_all_tr : Geometry.tr C.ι.symm E_all ≤ genGroup es := by
    rintro _ ⟨g, hg, rfl⟩
    induction hg using Subgroup.closure_induction with
    | mem _ h =>
        rcases h with ⟨u, w, hqu, huw, rfl⟩
        by_cases hu0 : u = 0
        · subst hu0; have : (eichlerL 0 w hqu huw).toEquiv = 1 := Equiv.ext fun x => by simp [eichlerL, eichlerFn]
          rw [this]; convert (genGroup es).one_mem using 1; exact permCongr_one_perm _
        · obtain ⟨⟨u₀, pts⟩, ⟨hu₀m, α, hα0, rfl⟩, _⟩ := hline_S.2.2 u hu0
          have hqu₀ : Q (vecOf C.ρ u₀) = 0 := by
            have := hqu; rw [QuadraticMap.map_smul, smul_eq_mul] at this
            exact mul_left_cancel₀ (pow_ne_zero 2 hα0) (by simpa using this)
          have hu₀_sing : (u₀, pts) ∈ singLineReps M ζ := by
            unfold singLineReps; rw [hk]; rw [List.mem_filter]; refine ⟨hu₀m, beq_iff_eq.2 (C.ρ.injective ?_)⟩
            rw [evalQuadMat_eq_Q C.h0 C.hadd C.hmul M.qMat, C.h0]; exact hqu₀
          have hu₀w : B (vecOf C.ρ u₀) w = 0 := by
            have h := huw; rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
            exact (mul_eq_zero.1 h).resolve_left hα0
          have hdw : B (vecOf C.ρ u₀) (α • w) = 0 := by rw [map_smul, smul_eq_mul, hu₀w, mul_zero]
          have heq_sc : (eichlerL (α • vecOf C.ρ u₀) w hqu huw).toEquiv =
              (eichlerL (vecOf C.ρ u₀) (α • w) hqu₀ hdw).toEquiv :=
            Equiv.ext fun x => by
              change eichlerFn (α • vecOf C.ρ u₀) w x = eichlerFn (vecOf C.ρ u₀) (α • w) x
              have hB1 : B (α • vecOf C.ρ u₀) x = α * B (vecOf C.ρ u₀) x := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
              have hB2 : B (α • w) x = α * B w x := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
              have hQ2 : Q (α • w) = α * α * Q w := by rw [QuadraticMap.map_smul, smul_eq_mul]
              simp only [eichlerFn, hB1, hB2, hQ2]
              module
          rw [heq_sc]
          have hw_sp : w ∈ Submodule.span K (vecOf C.ρ '' {r | r ∈ perpFqBasis M u₀}) :=
            (perpFqBasis_spec C u₀).2 w hu₀w
          have hmem_ind : ∀ y ∈ Submodule.span K (vecOf C.ρ '' {r | r ∈ perpFqBasis M u₀}), ∀ d : K, ∀ hdy : B (vecOf C.ρ u₀) (d • y) = 0,
              C.ι.symm.permCongr (eichlerL (vecOf C.ρ u₀) (d • y) hqu₀ hdy).toEquiv ∈ genGroup es := by
            intro y hy
            induction hy using Submodule.span_induction with
            | mem _ hmemw =>
              rcases hmemw with ⟨w₀, hw₀, rfl⟩; intro d hdy
              have hd_cl : d ∈ AddSubgroup.closure (C.ρ '' {b : Fin M.q | b ∈ fpB}) := by
                simpa using hfpB.2 (C.ρ.symm d) (List.mem_finRange _)
              induction hd_cl using AddSubgroup.closure_induction with
              | mem _ hmemμ =>
                rcases hmemμ with ⟨μ, hμ, rfl⟩
                obtain ⟨p, hp, _, _, _, hpeq⟩ := hcov (u₀, vScale M.ops μ w₀)
                  (List.mem_flatMap.2 ⟨u₀, List.mem_map.2 ⟨⟨u₀, pts⟩, hu₀_sing, rfl⟩,
                    List.mem_flatMap.2 ⟨w₀, hw₀, List.mem_map.2 ⟨μ, hμ, rfl⟩⟩⟩)
                have : p = C.ι.symm.permCongr (eichlerL (vecOf C.ρ u₀) (C.ρ μ • vecOf C.ρ w₀) hqu₀ hdy).toEquiv := by
                  rw [hpeq]; congr 1; exact Equiv.ext fun z => by simp [eichlerL, eichlerFn, vecOf_vScale C.ρ C.hmul]
                rw [← this]; exact Subgroup.subset_closure hp
              | zero =>
                have h0 : (eichlerL (vecOf C.ρ u₀) ((0 : K) • vecOf C.ρ w₀) hqu₀ hdy).toEquiv = 1 := Equiv.ext fun z => by simp [eichlerL, eichlerFn]
                rw [h0]; convert (genGroup es).one_mem using 1; exact permCongr_one_perm _
              | add x y _ _ hx hy =>
                have hx0 : B (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) = 0 := by rw [map_smul, smul_eq_mul, (perpFqBasis_spec C u₀).1 w₀ hw₀, mul_zero]
                have hy0 : B (vecOf C.ρ u₀) (y • vecOf C.ρ w₀) = 0 := by rw [map_smul, smul_eq_mul, (perpFqBasis_spec C u₀).1 w₀ hw₀, mul_zero]
                have heq : (eichlerL (vecOf C.ρ u₀) ((x + y) • vecOf C.ρ w₀) hqu₀ hdy).toEquiv =
                    (eichlerL (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) hqu₀ hx0).toEquiv * (eichlerL (vecOf C.ρ u₀) (y • vecOf C.ρ w₀) hqu₀ hy0).toEquiv :=
                  Equiv.ext fun z => by
                    change eichlerFn (vecOf C.ρ u₀) ((x + y) • vecOf C.ρ w₀) z = eichlerFn (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) (eichlerFn (vecOf C.ρ u₀) (y • vecOf C.ρ w₀) z)
                    rw [heichler_add _ _ _ hqu₀ hx0 hy0, add_smul]
                rw [heq, Equiv.permCongr_mul]; exact (genGroup es).mul_mem (hx hx0) (hy hy0)
              | neg x _ hx =>
                have hx0 : B (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) = 0 := by rw [map_smul, smul_eq_mul, (perpFqBasis_spec C u₀).1 w₀ hw₀, mul_zero]
                have heq : (eichlerL (vecOf C.ρ u₀) ((-x) • vecOf C.ρ w₀) hqu₀ hdy).toEquiv * (eichlerL (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) hqu₀ hx0).toEquiv = 1 :=
                  Equiv.ext fun z => by
                    change eichlerFn (vecOf C.ρ u₀) ((-x) • vecOf C.ρ w₀) (eichlerFn (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) z) = z
                    rw [heichler_add _ _ _ hqu₀ hdy hx0, ← add_smul, neg_add_cancel, zero_smul, heichler_zero]
                have hinv : C.ι.symm.permCongr (eichlerL (vecOf C.ρ u₀) ((-x) • vecOf C.ρ w₀) hqu₀ hdy).toEquiv =
                    (C.ι.symm.permCongr (eichlerL (vecOf C.ρ u₀) (x • vecOf C.ρ w₀) hqu₀ hx0).toEquiv)⁻¹ :=
                  eq_inv_of_mul_eq_one_left (by rw [← Equiv.permCongr_mul, heq, permCongr_one_perm])
                rw [hinv]; exact (genGroup es).inv_mem (hx hx0)
            | zero =>
              intro d hd0
              have h0 : (eichlerL (vecOf C.ρ u₀) (d • (0 : V)) hqu₀ hd0).toEquiv = 1 := Equiv.ext fun z => by simp [eichlerL, eichlerFn]
              rw [h0]; convert (genGroup es).one_mem using 1; exact permCongr_one_perm _
            | add a b ha hb hia hib =>
              intro d hab
              have hbot : ∀ z ∈ Submodule.span K (vecOf C.ρ '' {r | r ∈ perpFqBasis M u₀}), B (vecOf C.ρ u₀) z = 0 := fun z hz => by
                induction hz using Submodule.span_induction with
                | mem _ hm => rcases hm with ⟨r, hr, rfl⟩; exact (perpFqBasis_spec C u₀).1 r hr
                | zero => simp
                | add _ _ _ _ h1 h2 => simp [map_add, h1, h2]
                | smul _ _ _ h1 => simp [map_smul, h1]
              have hda : B (vecOf C.ρ u₀) (d • a) = 0 := by simp [map_smul, hbot a ha]
              have hdb : B (vecOf C.ρ u₀) (d • b) = 0 := by simp [map_smul, hbot b hb]
              have heq : (eichlerL (vecOf C.ρ u₀) (d • (a + b)) hqu₀ hab).toEquiv =
                  (eichlerL (vecOf C.ρ u₀) (d • a) hqu₀ hda).toEquiv * (eichlerL (vecOf C.ρ u₀) (d • b) hqu₀ hdb).toEquiv :=
                Equiv.ext fun z => by
                  change eichlerFn (vecOf C.ρ u₀) (d • (a + b)) z = eichlerFn (vecOf C.ρ u₀) (d • a) (eichlerFn (vecOf C.ρ u₀) (d • b) z)
                  rw [heichler_add _ _ _ hqu₀ hda hdb, smul_add]
              rw [heq, Equiv.permCongr_mul]; exact (genGroup es).mul_mem (hia d hda) (hib d hdb)
            | smul c a _ hia =>
              intro d hca
              have h1 : B (vecOf C.ρ u₀) ((d * c) • a) = 0 := by simpa [mul_smul] using hca
              have heq : (eichlerL (vecOf C.ρ u₀) (d • c • a) hqu₀ hca).toEquiv = (eichlerL (vecOf C.ρ u₀) ((d * c) • a) hqu₀ h1).toEquiv := by
                exact Equiv.ext fun z => by
                  change eichlerFn (vecOf C.ρ u₀) (d • c • a) z = eichlerFn (vecOf C.ρ u₀) ((d * c) • a) z
                  rw [mul_smul]
              rw [heq]; exact hia (d * c) h1
          exact hmem_ind w hw_sp α hdw
    | one => rw [map_one]; exact (genGroup es).one_mem
    | mul _ _ _ _ ha hb => rw [map_mul]; exact (genGroup es).mul_mem ha hb
    | inv _ _ ha => rw [map_inv]; exact (genGroup es).inv_mem ha
  have hle : genGroup gens ≤ Geometry.tr C.ι.symm (OmegaV K V Q) := by
    cases addNegI
    · simp only [Bool.false_eq_true, ↓reduceIte] at hgens_eq; rw [hgens_eq]; exact hE_le
    · simp only [eq_self, ↓reduceIte] at hgens_eq; rw [hgens_eq, genGroup, Subgroup.closure_le]; intro p hp
      rcases List.mem_append.1 hp with h1 | h2
      · exact hE_le (Subgroup.subset_closure h1)
      · rcases List.mem_singleton.1 h2 with rfl; exact ⟨_, hAdd rfl, rfl⟩
  refine le_antisymm hle ?_
  have hes_le_gens : genGroup es ≤ genGroup gens := by
    cases addNegI
    · simp only [Bool.false_eq_true, ↓reduceIte] at hgens_eq; rw [hgens_eq]
    · simp only [eq_self, ↓reduceIte] at hgens_eq; rw [hgens_eq]; exact Subgroup.closure_mono fun p hp => List.mem_append_left _ hp
  have hGOV_B : ∀ g ∈ GOV K V Q, ∀ a b : V, B (g a) (g b) = B a b := by
    rintro g ⟨L, rfl, hQL⟩ a b
    show B (L a) (L b) = B a b
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← L.map_add, hQL]
  have hE_conj : ∀ g ∈ OmegaV K V Q, ∀ x ∈ E_all, g * x * g⁻¹ ∈ E_all := by
    intro g hg x hx'
    induction hx' using Subgroup.closure_induction with
    | mem _ hm =>
        rcases hm with ⟨u, w, hqu, huw, rfl⟩
        have hqu' : Q (g u) = 0 := by
          obtain ⟨L, rfl, hQL⟩ := (OmegaV_le_GOV Q hg : g ∈ GOV K V Q)
          exact (hQL u).trans hqu
        have huw' : B (g u) (g w) = 0 := (hGOV_B g (OmegaV_le_GOV Q hg) u w).trans huw
        rw [heichler_conj g (OmegaV_le_GOV Q hg) u w hqu huw hqu' huw']
        exact Subgroup.subset_closure ⟨g u, g w, hqu', huw', rfl⟩
    | one => simp [E_all.one_mem]
    | mul a b _ _ ha hb => rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]; exact E_all.mul_mem ha hb
    | inv a _ ha => rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]; exact E_all.inv_mem ha
  have hE_norm : (E_all.subgroupOf (OmegaV K V Q)).Normal := ⟨fun ⟨x, hx⟩ hxE ⟨g, hg⟩ => hE_conj g hg x hxE⟩
  have hΩΓ : OmegaV K V Q ≤ GammaL K V := fun g hg => GLV_le_GammaL K V (OmegaV_le_GLV K V Q hg)
  let fOm : OmegaV K V Q →* POmega K V Q :=
    { toFun := fun g => ⟨projHom K V ⟨g.1, GLV_le_GammaL K V (OmegaV_le_GLV K V Q g.2)⟩,
        by rw [POmega, projImage_eq_map _ hΩΓ]; exact ⟨⟨g.1, GLV_le_GammaL K V (OmegaV_le_GLV K V Q g.2)⟩, g.2, rfl⟩⟩,
      map_one' := Subtype.ext (projHom K V).map_one, map_mul' := fun a b => Subtype.ext ((projHom K V).map_mul ⟨a.1, hΩΓ a.2⟩ ⟨b.1, hΩΓ b.2⟩) }
  have hfOm_surj : Function.Surjective fOm := fun ⟨π, hπ⟩ => by
    rw [POmega, projImage_eq_map _ hΩΓ] at hπ; rcases hπ with ⟨g, hg, rfl⟩; exact ⟨⟨g.1, hg⟩, rfl⟩
  have hH_norm : ((E_all.subgroupOf (OmegaV K V Q)).map fOm).Normal := Subgroup.Normal.map hE_norm fOm hfOm_surj
  have hQadd : ∀ a b : V, Q (a + b) = Q a + Q b + B a b := fun a b => by
    simpa [B, QuadraticMap.polarBilin_apply_apply] using QuadraticMap.map_add Q a b
  have hQsm : ∀ (c : K) (a : V), Q (c • a) = c * c * Q a := fun c a => by
    rw [QuadraticMap.map_smul, smul_eq_mul]
  have hH_ne : (E_all.subgroupOf (OmegaV K V Q)).map fOm ≠ ⊥ := by
    have hex_sing : ∃ u₀ : V, u₀ ≠ 0 ∧ Q u₀ = 0 := by
      obtain ⟨e₀, _, _, hqe₀⟩ := perp_nonsing_exists 0 0
      by_cases hp2 : M.p = 2
      · obtain ⟨v, hv⟩ : ∃ v : V, B e₀ v ≠ 0 := by by_contra h; push Not at h; exact (fun h0 => hqe₀ (by simp [h0])) (C.hQnd.1 e₀ fun z => by simpa [B] using h z)
        obtain ⟨e₂, he₀2, hv2, hqe₂⟩ := perp_nonsing_exists e₀ v
        have hchar2 : CharP K 2 := by rw [← hp2]; infer_instance
        letI : Fintype K := Fintype.ofFinite K
        have hcard : Fintype.card K = M.q := by
          rw [← Nat.card_eq_fintype_card, GaloisField.card M.p M.fDeg (by have := C.hfDeg; omega), ← C.hq]
        have hq2 : 2 * (M.q / 2) = M.q := by
          have h2q : 2 ∣ M.q := by rw [C.hq, hp2]; exact dvd_pow_self 2 (by have := C.hfDeg; omega)
          exact Nat.mul_div_cancel' h2q
        let c := (Q e₀ / Q e₂) ^ (M.q / 2)
        have hc2 : c * c = Q e₀ / Q e₂ := by
          have h := FiniteField.pow_card (Q e₀ / Q e₂)
          rw [hcard] at h
          calc c * c = (Q e₀ / Q e₂) ^ (M.q / 2 + M.q / 2) := by rw [pow_add]
            _ = Q e₀ / Q e₂ := by rw [show M.q / 2 + M.q / 2 = M.q by omega]; exact h
        refine ⟨e₀ + c • e₂, fun h0 => ?_, ?_⟩
        · have hv0 : B v (e₀ + c • e₂) = 0 := by rw [h0, map_zero]
          rw [map_add, map_smul, smul_eq_mul, hv2, mul_zero, add_zero] at hv0
          exact hv (by rw [show B e₀ v = B v e₀ from QuadraticMap.polar_comm Q _ _]; exact hv0)
        · rw [hQadd, hQsm, map_smul, smul_eq_mul, he₀2, mul_zero, add_zero, hc2, div_mul_cancel₀ _ hqe₂]
          exact CharTwo.add_self_eq_zero _
      · obtain ⟨e₁, he₀1, _, hqe₁⟩ := perp_nonsing_exists e₀ 0
        obtain ⟨e₂, he₀2, he₁2, hqe₂⟩ := perp_nonsing_exists e₀ e₁
        obtain ⟨x, y, _, hxy⟩ := ffSumSqRep?_exists C.hfDeg C.hq hp2 C.ρ C.hadd C.hmul
          (a := C.ρ.symm (Q e₀)) (b := C.ρ.symm (Q e₁)) (by rw [Equiv.apply_symm_apply]; exact hqe₀)
          (by rw [Equiv.apply_symm_apply]; exact hqe₁) (C.ρ.symm (-Q e₂))
        simp only [Equiv.apply_symm_apply] at hxy
        have h2ne : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) (Fact.out : M.p.Prime).ne_one).1
          ((CharP.cast_eq_zero_iff K M.p 2).1 h)).symm
        have hb20 : B e₂ e₀ = 0 := by rw [show B e₂ e₀ = B e₀ e₂ from QuadraticMap.polar_comm Q _ _]; exact he₀2
        have hb21 : B e₂ e₁ = 0 := by rw [show B e₂ e₁ = B e₁ e₂ from QuadraticMap.polar_comm Q _ _]; exact he₁2
        refine ⟨C.ρ x • e₀ + C.ρ y • e₁ + e₂, fun h0 => ?_, ?_⟩
        · have h2 : B e₂ (C.ρ x • e₀ + C.ρ y • e₁ + e₂) = 0 := by rw [h0, map_zero]
          rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hb20, hb21, polarBilin_self'] at h2
          exact mul_ne_zero h2ne hqe₂ (by linear_combination h2)
        · simp only [hQadd, hQsm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he₀1, he₀2, he₁2]
          linear_combination hxy
    obtain ⟨u₀, hu₀ne, hqu₀⟩ := hex_sing; obtain ⟨w₀, huw₀, _, hqw₀⟩ := perp_nonsing_exists u₀ 0
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, B u₀ v₀ ≠ 0 := by by_contra h; push Not at h; exact hu₀ne (C.hQnd.1 u₀ fun z => by simpa [B] using h z)
    let e := (eichlerL u₀ w₀ hqu₀ huw₀).toEquiv
    have heE : e ∈ E_all := Subgroup.subset_closure ⟨u₀, w₀, hqu₀, huw₀, rfl⟩
    intro hbot; have he1 : fOm ⟨e, hE_all_Om heE⟩ = 1 := by
      have hm : fOm ⟨e, hE_all_Om heE⟩ ∈ (E_all.subgroupOf (OmegaV K V Q)).map fOm := ⟨⟨e, hE_all_Om heE⟩, heE, rfl⟩
      rw [hbot] at hm; exact hm
    haveI : Nonempty (Fin M.a0) := ⟨⟨0, by have := C.ha15; omega⟩⟩
    obtain ⟨c, hc⟩ := ker_projHom_eq_scalars (by have := C.ha15; omega) ⟨e, GLV_le_GammaL K V (OmegaV_le_GLV K V Q (hE_all_Om heE))⟩ (congrArg Subtype.val he1)
    obtain ⟨x₀, hux₀, hwx₀, hqx₀⟩ := perp_nonsing_exists u₀ w₀
    have hx₀ : x₀ ≠ 0 := fun h => hqx₀ (by rw [h, QuadraticMap.map_zero])
    have hex₀ : e x₀ = x₀ := by simp [e, eichlerL, eichlerFn, hux₀, hwx₀]
    have hc1 : c = 1 := by
      have h1 : e x₀ = ((scalarHom K V c : GammaL K V) : Perm V) x₀ := congrArg (fun g : GammaL K V => (g : Perm V) x₀) hc
      rw [scalarHom_apply, hex₀] at h1
      have h2 : (c : K) • x₀ = x₀ := by rw [← Units.smul_def]; exact h1.symm
      exact Units.ext (smul_left_injective K hx₀ (by simpa using h2))
    have hev₀ : e v₀ = v₀ := by
      have := congrArg (fun g : GammaL K V => (g : Perm V) v₀) hc; simpa [scalarHom_apply, hc1] using this
    have hdiff0 : B u₀ v₀ • w₀ - (B w₀ v₀ + Q w₀ * B u₀ v₀) • u₀ = 0 := by simpa [e, eichlerL, eichlerFn, add_sub_assoc] using hev₀
    have hB0 : B w₀ u₀ = 0 := by rw [show B w₀ u₀ = B u₀ w₀ from QuadraticMap.polar_comm Q _ _]; exact huw₀
    have hQdiff : Q (B u₀ v₀ • w₀ - (B w₀ v₀ + Q w₀ * B u₀ v₀) • u₀) = B u₀ v₀ ^ 2 * Q w₀ := by
      rw [sub_eq_add_neg, ← neg_smul, hQadd, hQsm, hQsm, hqu₀]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hB0]
      ring
    have h0q := congrArg Q hdiff0; rw [hQdiff, QuadraticMap.map_zero] at h0q
    exact (mul_ne_zero (pow_ne_zero 2 hv₀) hqw₀) h0q
  have hH_top : (E_all.subgroupOf (OmegaV K V Q)).map fOm = ⊤ := by
    haveI := (hLit.classicalPolarTrans.2 M.p M.fDeg M.a0 Q C.hfDeg (by have := C.ha15; omega) C.hQnd).2.2.1
    haveI := hH_norm
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left hH_ne
  rintro _ ⟨g, hg, rfl⟩
  show C.ι.symm.permCongr g ∈ genGroup gens
  have hf_mem : fOm ⟨g, hg⟩ ∈ (E_all.subgroupOf (OmegaV K V Q)).map fOm := hH_top ▸ Subgroup.mem_top _
  rcases hf_mem with ⟨⟨e, heOm⟩, heE, heq⟩
  have hmem_tr : ∀ e' : Perm V, e' ∈ E_all → C.ι.symm.permCongr e' ∈ genGroup es := fun e' he' => hE_all_tr ⟨e', he', rfl⟩
  have hker : projHom K V ⟨e⁻¹ * g, GLV_le_GammaL K V (OmegaV_le_GLV K V Q ((OmegaV K V Q).mul_mem ((OmegaV K V Q).inv_mem heOm) hg))⟩ = 1 := by
    have h1 : projHom K V ⟨e, hΩΓ heOm⟩ = projHom K V ⟨g, hΩΓ hg⟩ := congrArg Subtype.val heq
    show projHom K V ((⟨e, hΩΓ heOm⟩ : GammaL K V)⁻¹ * ⟨g, hΩΓ hg⟩) = 1
    rw [map_mul, map_inv, h1, inv_mul_cancel]
  haveI : Nonempty (Fin M.a0) := ⟨⟨0, by have := C.ha15; omega⟩⟩
  obtain ⟨c, hc⟩ := ker_projHom_eq_scalars (by have := C.ha15; omega) _ hker
  have hcOm : ((scalarHom K V c : GammaL K V) : Perm V) ∈ OmegaV K V Q := by
    have := congrArg (fun x : GammaL K V => (x : Perm V)) hc
    rw [← this]; exact (OmegaV K V Q).mul_mem ((OmegaV K V Q).inv_mem heOm) hg
  obtain ⟨z, _, _, hqz⟩ := perp_nonsing_exists 0 0
  have hc2 : (c : K) ^ 2 = 1 := by
    obtain ⟨L, hL, hQL⟩ := OmegaV_le_GOV Q hcOm
    have hLz : L z = (c : K) • z := by
      have h : ((scalarHom K V c : GammaL K V) : Perm V) z = L.toEquiv z := congrArg (fun p : Perm V => p z) hL
      rw [scalarHom_apply, Units.smul_def] at h
      exact h.symm
    have h1 : Q ((c : K) • z) = Q z := by rw [← hLz]; exact hQL z
    rw [hQsm] at h1
    rw [sq]; exact mul_right_cancel₀ hqz (by rw [one_mul]; exact h1)
  rcases sq_eq_one_iff.1 hc2 with hc1 | hcn1
  · have hc_one : c = 1 := Units.ext hc1
    have h : e⁻¹ * g = 1 := by
      have := congrArg Subtype.val hc; rw [hc_one, map_one] at this; exact this
    have heg : e = g := inv_mul_eq_one.1 h
    rw [← heg]; exact hes_le_gens (hmem_tr e heE)
  · have hcm1 : c = -1 := Units.ext hcn1
    have hneg_Om : ((scalarHom K V (-1) : GammaL K V) : Perm V) ∈ OmegaV K V Q := hcm1 ▸ hcOm
    have he_tr : C.ι.symm.permCongr e ∈ genGroup gens := hes_le_gens (hmem_tr e heE)
    have h : e⁻¹ * g = ((scalarHom K V (-1) : GammaL K V) : Perm V) := by
      have := congrArg Subtype.val hc; rw [hcm1] at this; exact this
    have hg_eq : g = e * ((scalarHom K V (-1) : GammaL K V) : Perm V) := by
      rw [← h]; exact (mul_inv_cancel_left e g).symm
    rw [hg_eq, Equiv.permCongr_mul]; refine (genGroup gens).mul_mem he_tr ?_
    rcases hNegI hneg_Om with ha | hp2
    · rw [ha] at hgens_eq; simp only [eq_self, ↓reduceIte] at hgens_eq; rw [hgens_eq]; exact Subgroup.subset_closure (List.mem_append_right _ (List.mem_singleton_self _))
    · have hchar2 : CharP K 2 := by rw [← hp2]; infer_instance
      have : ((scalarHom K V (-1) : GammaL K V) : Perm V) = 1 :=
        Equiv.ext fun x => by rw [hnegv, Equiv.Perm.one_apply, ← neg_one_smul K x, CharTwo.neg_eq, one_smul]
      rw [this, permCongr_one_perm]; exact (genGroup gens).one_mem

end Part1_LinesAndS0Gens

section Part1B_Cosets

theorem sigmaP_pow_fDeg {p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (x : GaloisField p fDeg) :
    x ^ (p ^ fDeg) = x := by
  classical
  haveI : Fintype (GaloisField p fDeg) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p fDeg) = p ^ fDeg := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega)]
  simpa [hcard] using FiniteField.pow_card x

def sigmaP {p fDeg : ℕ} [Fact p.Prime] : GaloisField p fDeg ≃+* GaloisField p fDeg :=
  RingEquiv.ofBijective (frobenius (GaloisField p fDeg) p)
    ⟨(frobenius (GaloisField p fDeg) p).injective, Finite.injective_iff_surjective.1 (frobenius (GaloisField p fDeg) p).injective⟩

theorem sigmaP_pow_apply {p fDeg : ℕ} [Fact p.Prime] (r : ℕ) (x : GaloisField p fDeg) :
    ((sigmaP (p := p) (fDeg := fDeg) ^ r : _ ≃+* _)) x = x ^ (p ^ r) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
      rw [pow_succ]
      change ((sigmaP ^ r * sigmaP : _ ≃+* _)) x = x ^ (p ^ (r + 1))
      rw [show ((sigmaP ^ r * sigmaP : _ ≃+* _)) x = (sigmaP ^ r) (sigmaP x) from rfl, ih (sigmaP x),
        show (sigmaP x : GaloisField p fDeg) = x ^ p from frobenius_def (p := p) x,
        ← pow_mul, ← pow_succ']

theorem sigmaP_pow_inj {p fDeg q : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    {ζ : GaloisField p fDeg} (hζ0 : ζ ≠ 0) (hζ : ∀ x : GaloisField p fDeg, x ≠ 0 → ∃ k < q - 1, ζ ^ k = x)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < fDeg) (hr₂ : r₂ < fDeg) (heq : ∀ x : GaloisField p fDeg, x ^ (p ^ r₁) = x ^ (p ^ r₂)) :
    r₁ = r₂ := by
  classical
  wlog hle : r₁ ≤ r₂ with H
  · exact (H hf hq hζ0 hζ hr₂ hr₁ (fun x => (heq x).symm) (by omega)).symm
  have hpow : ζ ^ (p ^ r₂ - p ^ r₁) = 1 := by
    have h1 := heq ζ; have hp_le : p ^ r₁ ≤ p ^ r₂ := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hle
    rw [← Nat.sub_add_cancel hp_le, pow_add] at h1
    exact (mul_eq_right₀ (pow_ne_zero _ hζ0)).1 h1.symm
  have hord : orderOf ζ = q - 1 := by
    let _ : Fintype (GaloisField p fDeg) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField p fDeg)ˣ = q - 1 := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), ← hq]
    have hdvd : orderOf (Units.mk0 ζ hζ0) = q - 1 := Nat.dvd_antisymm
      (hcard ▸ orderOf_dvd_card)
      (by
          by_contra hnd
          have hq1 : 0 < q - 1 := by
            have hfdeg : fDeg ≠ 0 := by omega
            have hlt : 1 < q := by rw [hq]; exact Nat.one_lt_pow hfdeg (Fact.out : p.Prime).one_lt
            omega
          have hdiv : orderOf (Units.mk0 ζ hζ0) ∣ q - 1 := hcard ▸ orderOf_dvd_card
          let u := Units.mk0 ζ hζ0
          exfalso; obtain ⟨g0, hg0⟩ : ∃ x : (GaloisField p fDeg)ˣ, x ∉ Subgroup.zpowers u := by
            by_contra hall; push Not at hall
            have htop : Subgroup.zpowers u = ⊤ := eq_top_iff.2 fun x _ => hall (x : (GaloisField p fDeg)ˣ)
            have h1 := congrArg (fun H : Subgroup (GaloisField p fDeg)ˣ => Nat.card ↥H) htop; rw [Nat.card_zpowers, Subgroup.card_top, Nat.card_eq_fintype_card, hcard] at h1; exact hnd (h1 ▸ dvd_refl (q - 1))
          obtain ⟨k, _, hk⟩ := hζ g0.1 g0.ne_zero
          exact hg0 ⟨(k : ℤ), Units.ext (by simpa [u] using hk)⟩)
    have hou := orderOf_units (y := Units.mk0 ζ hζ0)
    rw [Units.val_mk0] at hou
    rw [hou]; exact hdvd
  have hd := orderOf_dvd_of_pow_eq_one hpow; rw [hord] at hd
  have hlt : p ^ r₂ - p ^ r₁ < q - 1 := by
    rcases Nat.eq_or_lt_of_le hf with hf1 | hf2
    · have hf1' : fDeg = 1 := hf1.symm
      subst hf1'
      have hr2 : r₂ = 0 := by omega
      have hr1 : r₁ = 0 := by omega
      subst hr2; subst hr1
      rw [hq]
      simp
      have := (Fact.out : p.Prime).two_le
      omega
    · have hr₂ : p ^ r₂ ≤ p ^ (fDeg - 1) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      have hle1 : p ^ r₂ - p ^ r₁ ≤ p ^ (fDeg - 1) := (Nat.sub_le _ _).trans hr₂
      have hq_eq : q = p * p ^ (fDeg - 1) := by rw [hq, ← pow_succ', Nat.sub_add_cancel hf]
      have hd2 : 2 ≤ p ^ (fDeg - 1) := by
        calc 2 ≤ p := (Fact.out : p.Prime).two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (fDeg - 1) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      have hpd : p ^ (fDeg - 1) < q - 1 := by
        rw [hq_eq]
        have hmul : 2 * p ^ (fDeg - 1) ≤ p * p ^ (fDeg - 1) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
        omega
      exact hle1.trans_lt hpd
  have hsub0 : p ^ r₂ - p ^ r₁ = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
  have hp_le : p ^ r₁ ≤ p ^ r₂ := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hle
  have heq_p : p ^ r₁ = p ^ r₂ := by omega
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le heq_p

theorem ringAut_eq_sigmaP_pow {p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg)
    (θ : GaloisField p fDeg ≃+* GaloisField p fDeg) :
    ∃ r < fDeg, θ = sigmaP ^ r := by
  obtain ⟨j, hj⟩ := Geometry.ringAut_pow_frob (GaloisField p fDeg) p θ
  refine ⟨j % fDeg, Nat.mod_lt _ (by omega), RingEquiv.ext fun x => ?_⟩
  rw [hj, sigmaP_pow_apply]
  have hpow : ∀ k, x ^ (p ^ (j % fDeg + fDeg * k)) = x ^ (p ^ (j % fDeg)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, pow_add, pow_mul, sigmaP_pow_fDeg hf, ih]
  have hdm := Nat.div_add_mod j fDeg
  conv_lhs => rw [← hdm, add_comm, hpow (j / fDeg)]

theorem flatMap_map_coset_uniq {α β : Type*} {n : ℕ} {S₀ : Subgroup (Perm (Fin n))}
    (as : List α) (bs : α → List β) (g : α → β → Perm (Fin n))
    (has : as.Nodup) (hbs : ∀ a ∈ as, (bs a).Nodup)
    (huniq : ∀ a₁ ∈ as, ∀ b₁ ∈ bs a₁, ∀ a₂ ∈ as, ∀ b₂ ∈ bs a₂,
      ∀ s ∈ S₀, g a₁ b₁ = g a₂ b₂ * s → a₁ = a₂ ∧ b₁ = b₂)
    (i j : Fin (as.flatMap fun a => (bs a).map (g a)).length)
    (s : Perm (Fin n)) (hs : s ∈ S₀)
    (heq : (as.flatMap fun a => (bs a).map (g a))[i.1]'i.2 =
      (as.flatMap fun a => (bs a).map (g a))[j.1]'j.2 * s) : i = j := by
  have hloc : ∀ (l : List α), (∀ a ∈ l, (bs a).Nodup) → l.Nodup →
      (∀ a₁ ∈ l, ∀ b₁ ∈ bs a₁, ∀ a₂ ∈ l, ∀ b₂ ∈ bs a₂, g a₁ b₁ = g a₂ b₂ * s → a₁ = a₂ ∧ b₁ = b₂) →
      ∀ (i' j' : Fin (l.flatMap fun a => (bs a).map (g a)).length),
      (l.flatMap fun a => (bs a).map (g a))[i'.1]'i'.2 = (l.flatMap fun a => (bs a).map (g a))[j'.1]'j'.2 * s → i' = j' := by
    intro l; induction l with
    | nil => intro _ _ _ i'; exact absurd i'.2 (by simp)
    | cons a l ih =>
      intro hbn hln hmem_all i' j' hij
      obtain ⟨ha_not, hl_nd⟩ := List.nodup_cons.1 hln
      have hba : (bs a).Nodup := hbn a List.mem_cons_self
      have hlen_c : ((a :: l).flatMap fun a => (bs a).map (g a)).length =
          (bs a).length + (l.flatMap fun a => (bs a).map (g a)).length := by simp [List.flatMap_cons]
      have hmem_l : ∀ {k : ℕ} (hk : k < (l.flatMap fun a => (bs a).map (g a)).length),
          ∃ a' ∈ l, ∃ b' ∈ bs a', (l.flatMap fun a => (bs a).map (g a))[k]'hk = g a' b' := fun hk => by
        rcases List.mem_flatMap.1 (List.getElem_mem hk) with ⟨a', ha', hm⟩
        rcases List.mem_map.1 hm with ⟨b', hb', hgb⟩; exact ⟨a', ha', b', hb', hgb.symm⟩
      rcases Nat.lt_or_ge i'.1 (bs a).length with hi | hi <;> rcases Nat.lt_or_ge j'.1 (bs a).length with hj | hj
      · have hij' := hij; simp only [List.flatMap_cons, List.getElem_append_left (by simp [hi] : i'.1 < ((bs a).map (g a)).length),
          List.getElem_append_left (by simp [hj] : j'.1 < ((bs a).map (g a)).length), List.getElem_map] at hij'
        have hb12 := (hmem_all a List.mem_cons_self _ (List.getElem_mem hi) a List.mem_cons_self _ (List.getElem_mem hj) hij').2
        have hinj := List.nodup_iff_injective_getElem.1 hba
        have h12 : (⟨i'.1, hi⟩ : Fin (bs a).length) = ⟨j'.1, hj⟩ := @hinj ⟨i'.1, hi⟩ ⟨j'.1, hj⟩ hb12
        have hval : i'.1 = j'.1 := congrArg (fun x : Fin (bs a).length => x.1) h12
        exact Fin.ext hval
      · have hj' : j'.1 - (bs a).length < (l.flatMap fun a => (bs a).map (g a)).length := by have := j'.2; omega
        obtain ⟨a', ha', b', hb', hgb⟩ := hmem_l hj'
        have hij' := hij; simp only [List.flatMap_cons, List.getElem_append_left (by simp [hi] : i'.1 < ((bs a).map (g a)).length),
          List.getElem_append_right (by simp [hj] : ((bs a).map (g a)).length ≤ j'.1), List.length_map, List.getElem_map] at hij'
        rw [hgb] at hij'
        exact absurd (hmem_all a List.mem_cons_self _ (List.getElem_mem hi) a' (List.mem_cons_of_mem _ ha') b' hb' hij').1 (fun he => ha_not (he ▸ ha'))
      · have hi' : i'.1 - (bs a).length < (l.flatMap fun a => (bs a).map (g a)).length := by have := i'.2; omega
        obtain ⟨a', ha', b', hb', hgb⟩ := hmem_l hi'
        have hij' := hij; simp only [List.flatMap_cons, List.getElem_append_right (by simp [hi] : ((bs a).map (g a)).length ≤ i'.1),
          List.getElem_append_left (by simp [hj] : j'.1 < ((bs a).map (g a)).length), List.length_map, List.getElem_map] at hij'
        rw [hgb] at hij'
        exact absurd (hmem_all a' (List.mem_cons_of_mem _ ha') b' hb' a List.mem_cons_self _ (List.getElem_mem hj) hij').1 (fun he => ha_not (he.symm ▸ ha'))
      · have hi' : i'.1 - (bs a).length < (l.flatMap fun a => (bs a).map (g a)).length := by have := i'.2; omega
        have hj' : j'.1 - (bs a).length < (l.flatMap fun a => (bs a).map (g a)).length := by have := j'.2; omega
        have hij' := hij; simp only [List.flatMap_cons, List.getElem_append_right (by simp [hi] : ((bs a).map (g a)).length ≤ i'.1),
          List.getElem_append_right (by simp [hj] : ((bs a).map (g a)).length ≤ j'.1), List.length_map] at hij'
        have hrec := ih (fun x hx => hbn x (List.mem_cons_of_mem _ hx)) hl_nd
          (fun a1 ha1 b1 hb1 a2 ha2 b2 hb2 => hmem_all a1 (List.mem_cons_of_mem _ ha1) b1 hb1 a2 (List.mem_cons_of_mem _ ha2) b2 hb2)
          ⟨_, hi'⟩ ⟨_, hj'⟩ hij'
        exact Fin.ext (by have := congrArg Fin.val hrec; dsimp only at this; omega)
  exact hloc as hbs has (fun a1 h1 b1 hb1 a2 h2 b2 hb2 h => huniq a1 h1 b1 hb1 a2 h2 b2 hb2 s hs h) i j heq

end Part1B_Cosets

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
