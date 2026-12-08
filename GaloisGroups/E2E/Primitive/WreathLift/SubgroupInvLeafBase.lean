import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvPrim

/-!
# Leaf Invariants, Giant-Normal Lemma, and `composeSLPs` Predicates for `NormalSubgroupInv`

This module provides the non-recursive building blocks shared by `NormalSubgroupInv` (`SubgroupInvRec`)
and `ConstructInv` (`SubgroupInvSLP`):

1. `perm_centralizer_eq_bot_of_alt`, `normal_of_giant_eq_bot_or_alt`,
   `alt_of_giant_normal_ne_bot`: for `m ≥ 5` (and centralizer for `m ≥ 4`), any normal subgroup
   of a giant `G ≥ A_m` is either `⊥` or contains `A_m`.
2. `composeSLPs_wellFormed`, `composeSLPs_varsIn`, `composeSLPs_constBitsLe`, and
   `slpMeasure_composeSLPs_le`: DAG invariants and measure bounds for `OuterShared.composeSLPs`.
3. `IsPtsBlockSystem`, block-product relabelling, and `sepBlockProdsP`: block systems on a subset
   `pts ⊆ Fin n` and certified pairwise separation of `blockProdAtSLP`s.
4. `primInvOnPtsP`, `primInvOnPtsP_spec`, and `cost_primInvOnPtsP`: primitive leaf case of
   Theorem 3.1 (`Full_B_Algorithm.md` §3.2) covering giants (`A_d ≤ G_B`) and non-giants
   (`|G_B| ≤ 4^d`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.OuterShared
open GaloisGroups.E2E.Primitive.Omega2fSLP

/-! ## 1. Centralizer and normal subgroups of alternating giants -/

section GiantNormal

/-- The centralizer of `alternatingGroup (Fin m)` inside `Perm (Fin m)` is trivial for `4 ≤ m`. -/
theorem perm_centralizer_eq_bot_of_alt {m : ℕ} (hm : 4 ≤ m) {σ : Perm (Fin m)}
    (hcomm : ∀ a ∈ alternatingGroup (Fin m), σ * a = a * σ) : σ = 1 := by
  by_contra hne
  have hex : ∃ x : Fin m, σ x ≠ x := by
    by_contra h
    push Not at h
    exact hne (Equiv.Perm.ext h)
  obtain ⟨x, hx⟩ := hex
  let S : Finset (Fin m) := Finset.univ.filter fun w => w ≠ x ∧ w ≠ σ x
  have hS_eq : S = (Finset.univ \ ({x, σ x} : Finset (Fin m))) := by
    ext w; simp [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  have hS_card : 2 ≤ S.card := by
    rw [hS_eq]
    have hcard : ({x, σ x} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    have hu : (Finset.univ : Finset (Fin m)).card = m := Fintype.card_fin m
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) {x, σ x}
    have hinter : (Finset.univ ∩ ({x, σ x} : Finset (Fin m))).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hcard
    omega
  obtain ⟨y, hyS, z, hzS, hyz⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have hyx : y ≠ x := (Finset.mem_filter.1 hyS).2.1
  have hyσ : y ≠ σ x := (Finset.mem_filter.1 hyS).2.2
  have hzx : z ≠ x := (Finset.mem_filter.1 hzS).2.1
  have hzσ : z ≠ σ x := (Finset.mem_filter.1 hzS).2.2
  let τ : Perm (Fin m) := Equiv.swap x z * Equiv.swap x y
  have hτ_alt : τ ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap hzx.symm, Equiv.Perm.sign_swap hyx.symm]
    decide
  have hτx : τ x = y := by
    simp only [τ, Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hyx hyz
  have hτσx : τ (σ x) = σ x := by
    simp only [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hyσ.symm,
      Equiv.swap_apply_of_ne_of_ne hx hzσ.symm]
  have heq := congrArg (fun p : Perm (Fin m) => p x) (hcomm τ hτ_alt)
  simp only [Perm.mul_apply, hτx, hτσx] at heq
  exact hyx (σ.injective heq)

/-- Every normal subgroup `N` of a giant `G ≥ A_m` (`5 ≤ m`) is either `⊥` or contains `A_m`. -/
theorem normal_of_giant_eq_bot_or_alt {m : ℕ} (hm : 5 ≤ m) (N G : Subgroup (Perm (Fin m)))
    (hA : alternatingGroup (Fin m) ≤ G) (_hNG : N ≤ G)
    (hNorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) :
    N = ⊥ ∨ alternatingGroup (Fin m) ≤ N := by
  have : IsSimpleGroup (alternatingGroup (Fin m)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
  let I : Subgroup (alternatingGroup (Fin m)) := N.comap (alternatingGroup (Fin m)).subtype
  have hI_norm : I.Normal := by
    refine ⟨fun n hn a => ?_⟩
    change (a.1 * n.1 * a.1⁻¹ : Perm (Fin m)) ∈ N
    exact hNorm a.1 (hA a.2) n.1 hn
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal I with hbot | htop
  · left
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    refine perm_centralizer_eq_bot_of_alt (by omega) fun a ha => ?_
    have hcomm_mem : a * x * a⁻¹ * x⁻¹ ∈ N :=
      N.mul_mem (hNorm a (hA ha) x hx) (N.inv_mem hx)
    have hcomm_alt : a * x * a⁻¹ * x⁻¹ ∈ alternatingGroup (Fin m) := by
      have ha1 : a * x * a⁻¹ * x⁻¹ = a * (x * a⁻¹ * x⁻¹) := by group
      rw [ha1]
      exact (alternatingGroup (Fin m)).mul_mem ha
        ((alternatingGroup.normal).conj_mem _ ((alternatingGroup (Fin m)).inv_mem ha) x)
    have hmemI : (⟨a * x * a⁻¹ * x⁻¹, hcomm_alt⟩ : alternatingGroup (Fin m)) ∈ I := hcomm_mem
    rw [hbot, Subgroup.mem_bot, Subtype.ext_iff] at hmemI
    exact eq_of_div_eq_one (by
      have hinv := inv_eq_one.2 hmemI
      simpa [mul_inv_rev, inv_inv, mul_assoc, div_eq_mul_inv] using hinv)
  · right
    intro a ha
    have hmemI : (⟨a, ha⟩ : alternatingGroup (Fin m)) ∈ I := by rw [htop]; trivial
    exact hmemI

/-- For `5 ≤ m`, if `A_m ≤ G` and `U < G` is normal in `G` and nontrivial, then
`U = A_m` and `G = ⊤`. -/
theorem alt_of_giant_normal_ne_bot {m : ℕ} (hm : 5 ≤ m) {G U : Subgroup (Perm (Fin m))}
    (hA : alternatingGroup (Fin m) ≤ G) (hUG : U ≤ G) (hUne : U ≠ G)
    (hNorm : ∀ g ∈ G, ∀ u ∈ U, g * u * g⁻¹ ∈ U) (hU_ne_bot : U ≠ ⊥) :
    U = alternatingGroup (Fin m) ∧ G = ⊤ := by
  have hAU : alternatingGroup (Fin m) ≤ U :=
    (normal_of_giant_eq_bot_or_alt hm U G hA hUG hNorm).resolve_left hU_ne_bot
  have h2_idx : (alternatingGroup (Fin m)).index = 2 := by
    have hmul := (alternatingGroup (Fin m)).index_mul_card
    have hcard_alt := two_mul_card_alternatingGroup_fin (by omega : 2 ≤ m)
    have hcard_perm : Nat.card (Perm (Fin m)) = m.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    have hpos : 0 < Nat.card (alternatingGroup (Fin m)) := Nat.card_pos
    rw [hcard_perm, ← hcard_alt] at hmul
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hA_rel : (alternatingGroup (Fin m)).relIndex U * U.index =
      (alternatingGroup (Fin m)).index :=
    Subgroup.relIndex_mul_index hAU
  have hU_idx_dvd : U.index ∣ 2 :=
    ⟨(alternatingGroup (Fin m)).relIndex U, by rw [← h2_idx, ← hA_rel, mul_comm]⟩
  have hU_ne1 : U.index ≠ 1 := by
    intro h1
    rw [Subgroup.index_eq_one] at h1
    exact hUne (le_antisymm hUG (h1 ▸ le_top))
  have hU_idx2 : U.index = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hU_idx_dvd with h1 | h2
    · exact absurd h1 hU_ne1
    · exact h2
  have hAU_rel1 : (alternatingGroup (Fin m)).relIndex U = 1 := by nlinarith [hA_rel, h2_idx, hU_idx2]
  have hU_eq_alt : U = alternatingGroup (Fin m) :=
    le_antisymm (Subgroup.relIndex_eq_one.1 hAU_rel1) hAU
  have hUG_rel : U.relIndex G * G.index = U.index := Subgroup.relIndex_mul_index hUG
  have hG_idx_dvd : G.index ∣ 2 := ⟨U.relIndex G, by rw [← hU_idx2, ← hUG_rel, mul_comm]⟩
  have hG_eq_top : G = ⊤ := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hG_idx_dvd with h1 | h2
    · exact Subgroup.index_eq_one.1 h1
    · exfalso
      have h1 : U.relIndex G = 1 := by nlinarith
      exact hUne (le_antisymm hUG (Subgroup.relIndex_eq_one.1 h1))
  exact ⟨hU_eq_alt, hG_eq_top⟩

end GiantNormal

/-! ## 2. `composeSLPs` well-formedness, support, constant bit-length, and measure -/

section ComposeBridges

theorem bitLen_natCast_lt_pow {x b : ℕ} (hx : x < 2 ^ b) : bitLen (x : ℤ) ≤ b + 1 := by
  unfold bitLen
  rw [Int.natAbs_natCast]
  have hsz : Nat.size x ≤ b := Nat.size_le.2 hx
  omega

theorem natDegree_le_inSize (f : ℤ[X]) (a : List (ℚ × ℚ)) : f.natDegree ≤ inSize f a := by
  have h1 : f.natDegree + 1 ≤ polySize f := by
    unfold polySize
    calc f.natDegree + 1 = ∑ _ ∈ Finset.range (f.natDegree + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) :=
          Finset.sum_le_sum fun _ _ => Nat.succ_le_succ (Nat.zero_le _)
  unfold inSize
  omega

private lemma refsLt_mono {n : ℕ} {a b : ℕ} (hab : a ≤ b) :
    ∀ g : SLPGate n, g.refsLt a → g.refsLt b
  | .const _, _ => trivial
  | .var _, _ => trivial
  | .add _ _, h => ⟨lt_of_lt_of_le h.1 hab, lt_of_lt_of_le h.2 hab⟩
  | .sub _ _, h => ⟨lt_of_lt_of_le h.1 hab, lt_of_lt_of_le h.2 hab⟩
  | .mul _ _, h => ⟨lt_of_lt_of_le h.1 hab, lt_of_lt_of_le h.2 hab⟩

private lemma varsIn_relocGate {m n : ℕ} (fVar : Fin m → SLPGate n) (V : List (Fin n))
    (hf : ∀ v : Fin m, (fVar v).varsIn V) (off i : ℕ) :
    ∀ g : SLPGate m, (relocGate fVar off i g).varsIn V
  | .const _ => trivial
  | .var v => hf v
  | .add _ _ => trivial
  | .sub _ _ => trivial
  | .mul j k => by dsimp [relocGate]; split_ifs <;> trivial

private lemma constBitsLe_relocGate {m n : ℕ} (fVar : Fin m → SLPGate n) (B : ℕ)
    (hf : ∀ v : Fin m, (fVar v).constBitsLe B) (off i : ℕ) :
    ∀ g : SLPGate m, g.constBitsLe B → (relocGate fVar off i g).constBitsLe B
  | .const _, h => h
  | .var v, _ => hf v
  | .add _ _, _ => trivial
  | .sub _ _, _ => trivial
  | .mul j k, _ => by dsimp [relocGate]; split_ifs <;> trivial

private lemma refsLt_relocGate {m n : ℕ} (fVar : Fin m → SLPGate n) (off : ℕ)
    (hf : ∀ (i : ℕ) (v : Fin m), (fVar v).refsLt (off + i)) (i : ℕ) :
    ∀ g : SLPGate m, g.refsLt i → (relocGate fVar off i g).refsLt (off + i)
  | .const _, _ => trivial
  | .var v, _ => hf i v
  | .add j k, ⟨hj, hk⟩ => by
    dsimp [relocGate, SLPGate.refsLt]
    rw [ite_eq_left hj, ite_eq_left hk]
    exact ⟨Nat.add_lt_add_left hj off, Nat.add_lt_add_left hk off⟩
  | .sub j k, ⟨hj, hk⟩ => by
    dsimp [relocGate, SLPGate.refsLt]
    rw [ite_eq_left hj, ite_eq_left hk]
    exact ⟨Nat.add_lt_add_left hj off, Nat.add_lt_add_left hk off⟩
  | .mul j k, ⟨hj, hk⟩ => by
    dsimp [relocGate]
    rw [ite_eq_left ⟨hj, hk⟩]
    exact ⟨Nat.add_lt_add_left hj off, Nat.add_lt_add_left hk off⟩

private lemma mapIdxFrom_length' {α β : Type*} (f : ℕ → α → β) :
    ∀ (i : ℕ) (l : List α), (mapIdxFrom f i l).length = l.length
  | _, [] => rfl
  | i, _ :: l => by simp [mapIdxFrom, mapIdxFrom_length' f (i + 1) l]

private lemma getElem_mapIdxFrom {α β : Type*} (f : ℕ → α → β) :
    ∀ (i : ℕ) (l : List α) (k : ℕ) (hk : k < (mapIdxFrom f i l).length),
      (mapIdxFrom f i l)[k] = f (i + k) (l[k]'(by
        have hlen := mapIdxFrom_length' f i l; omega))
  | _, [], k, hk => by simp [mapIdxFrom] at hk
  | i, a :: l, 0, hk => by simp [mapIdxFrom]
  | i, a :: l, k + 1, hk => by
    have hk' : k < (mapIdxFrom f (i + 1) l).length := by
      simpa only [mapIdxFrom, List.length_cons, Nat.add_lt_add_iff_right] using hk
    simp only [mapIdxFrom, List.getElem_cons_succ]
    rw [getElem_mapIdxFrom f (i + 1) l k hk', show i + (k + 1) = (i + 1) + k by omega]

private lemma mem_mapIdxFrom {α β : Type*} (f : ℕ → α → β) :
    ∀ (i : ℕ) (l : List α) (y : β),
      y ∈ mapIdxFrom f i l → ∃ a ∈ l, ∃ idx : ℕ, y = f idx a
  | _, [], _, hy => by simp [mapIdxFrom] at hy
  | i, a :: l, y, hy => by
    simp only [mapIdxFrom, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, i, rfl⟩
    · obtain ⟨a', ha', idx, rfl⟩ := mem_mapIdxFrom f (i + 1) l y hy
      exact ⟨a', List.mem_cons_of_mem _ ha', idx, rfl⟩

private lemma embedSLPInState_length_le {n : ℕ} (zeroIdx : ℕ) (P : SLP n) (st : SLPState n) :
    st.gates.length ≤ (embedSLPInState zeroIdx P st).2.gates.length := by
  dsimp only [embedSLPInState]
  cases P.gates with
  | nil => exact le_rfl
  | cons _ _ => simp

private lemma embedList_length_le {n : ℕ} (zeroIdx : ℕ) :
    ∀ (Ps : List (SLP n)) (st : SLPState n),
      st.gates.length ≤ (embedList zeroIdx Ps st).2.gates.length
  | [], _st => le_rfl
  | P :: Ps, st =>
    (embedSLPInState_length_le zeroIdx P st).trans
      (embedList_length_le zeroIdx Ps (embedSLPInState zeroIdx P st).2)

private lemma embedSLPInState_inv {n : ℕ} (zeroIdx : ℕ) (P : SLP n) (st : SLPState n)
    (hst_ne : st.gates ≠ []) (hst_wf : ∀ m (hm : m < st.gates.length), st.gates[m].refsLt m)
    (hz : zeroIdx < st.gates.length) (hP : P.gates = [] ∨ P.WellFormed) :
    let res := embedSLPInState zeroIdx P st
    res.2.gates ≠ [] ∧
    res.1 < res.2.gates.length ∧
    zeroIdx < res.2.gates.length ∧
    (∀ m (hm : m < res.2.gates.length), res.2.gates[m].refsLt m) ∧
    (∀ g ∈ res.2.gates, g ∈ st.gates ∨
      ∃ g₀ ∈ P.gates, ∃ idx : ℕ, g = relocGate SLPGate.var st.gates.length idx g₀) := by
  dsimp only
  cases hPg : P.gates with
  | nil =>
    simp only [embedSLPInState, hPg]
    exact ⟨hst_ne, hz, hz, hst_wf, fun _ hg => Or.inl hg⟩
  | cons g0 gs =>
    have hPwf : P.WellFormed := hP.resolve_left (by simp [hPg])
    simp only [embedSLPInState, hPg]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hst_ne]
    · simp only [List.length_append, mapIdxFrom_length', List.length_cons]; omega
    · simp only [List.length_append]; omega
    · intro m hm
      rw [List.length_append, mapIdxFrom_length'] at hm
      by_cases hm0 : m < st.gates.length
      · rw [List.getElem_append_left hm0]
        exact hst_wf m hm0
      · have hk : m - st.gates.length < (g0 :: gs).length := by omega
        rw [List.getElem_append_right (by omega), getElem_mapIdxFrom]
        have hPgate : (g0 :: gs)[m - st.gates.length].refsLt (m - st.gates.length) := by
          have := hPwf.2 (m - st.gates.length) (by rw [hPg]; exact hk)
          simpa [hPg] using this
        have hrel := refsLt_relocGate SLPGate.var st.gates.length (fun _ _ => trivial)
          (m - st.gates.length) _ hPgate
        simpa [Nat.zero_add, show st.gates.length + (m - st.gates.length) = m by omega] using hrel
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact Or.inl hg
      · obtain ⟨g₁, hg₁, idx, rfl⟩ := mem_mapIdxFrom _ _ _ _ hg
        exact Or.inr ⟨g₁, hPg.symm ▸ hg₁, idx, rfl⟩

private lemma embedList_inv {n : ℕ} (zeroIdx : ℕ) :
    ∀ (Ps : List (SLP n)) (st : SLPState n),
      st.gates ≠ [] →
      (∀ m (hm : m < st.gates.length), st.gates[m].refsLt m) →
      zeroIdx < st.gates.length →
      (∀ P ∈ Ps, P.gates = [] ∨ P.WellFormed) →
      let res := embedList zeroIdx Ps st
      res.2.gates ≠ [] ∧
      zeroIdx < res.2.gates.length ∧
      (∀ idx ∈ res.1, idx < res.2.gates.length) ∧
      (∀ m (hm : m < res.2.gates.length), res.2.gates[m].refsLt m) ∧
      (∀ g ∈ res.2.gates, g ∈ st.gates ∨
        ∃ P ∈ Ps, ∃ g₀ ∈ P.gates, ∃ off idx : ℕ, g = relocGate SLPGate.var off idx g₀)
  | [], st, hne, hwf, hz, _ =>
    ⟨hne, hz, fun _ h => by simp [embedList] at h, hwf, fun _ hg => Or.inl hg⟩
  | P :: Ps, st, hne, hwf, hz, hPs => by
    have hP0 := hPs P List.mem_cons_self
    have h1 := embedSLPInState_inv zeroIdx P st hne hwf hz hP0
    set r1 := embedSLPInState zeroIdx P st
    have h2 := embedList_inv zeroIdx Ps r1.2 h1.1 h1.2.2.2.1 h1.2.2.1
      fun Q hQ => hPs Q (List.mem_cons_of_mem _ hQ)
    dsimp only [embedList]
    refine ⟨h2.1, h2.2.1, fun idx hidx => ?_, h2.2.2.2.1, fun g hg => ?_⟩
    · simp only [List.mem_cons] at hidx
      rcases hidx with rfl | hidx
      · exact lt_of_lt_of_le h1.2.1 (embedList_length_le zeroIdx Ps r1.2)
      · exact h2.2.2.1 idx hidx
    · rcases h2.2.2.2.2 g hg with hg1 | ⟨Q, hQ, g₀, hg₀, off, idx, rfl⟩
      · rcases h1.2.2.2.2 g hg1 with hgst | ⟨g₀, hg₀, idx, rfl⟩
        · exact Or.inl hgst
        · exact Or.inr ⟨P, List.mem_cons_self, g₀, hg₀, st.gates.length, idx, rfl⟩
      · exact Or.inr ⟨Q, List.mem_cons_of_mem _ hQ, g₀, hg₀, off, idx, rfl⟩

theorem composeSLPs_wellFormed {n S : ℕ} {zs : List (SLP n)} {G : SLP S}
    (hzs : ∀ z ∈ zs, z.WellFormed) (hG : G.WellFormed) :
    (composeSLPs zs G).WellFormed := by
  have h0_ne : ((emitConst (n := n) 0 ⟨[]⟩).2).gates ≠ [] := by
    simp [emitConst, emitGate]
  have h0_lt : (emitConst (n := n) 0 ⟨[]⟩).1 < ((emitConst (n := n) 0 ⟨[]⟩).2).gates.length := by
    simp [emitConst, emitGate]
  have h0_wf : ∀ m (hm : m < ((emitConst (n := n) 0 ⟨[]⟩).2).gates.length),
      ((emitConst (n := n) 0 ⟨[]⟩).2).gates[m].refsLt m := by
    intro m hm
    simp only [emitConst, emitGate, List.nil_append, List.length_singleton] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [emitConst, emitGate, SLPGate.refsLt]
  have hPs : ∀ P ∈ (List.range S).map (fun s => zs.getD s ⟨[]⟩),
      P.gates = [] ∨ P.WellFormed := by
    intro P hP
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hP
    by_cases hs : s < zs.length
    · rw [List.getD_eq_getElem _ _ hs]
      exact Or.inr (hzs _ (List.getElem_mem hs))
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Or.inl rfl
  set z0 := (emitConst (n := n) 0 ⟨[]⟩).1
  set st0 := (emitConst (n := n) 0 ⟨[]⟩).2
  set emb := embedList z0 ((List.range S).map fun s => zs.getD s ⟨[]⟩) st0
  have hemb := embedList_inv z0 _ st0 h0_ne h0_wf h0_lt hPs
  dsimp only [composeSLPs]
  change (substSLP emb.2 z0 emb.1 G).WellFormed
  cases hGg : G.gates with
  | nil => exact absurd hGg hG.1
  | cons g0 gs =>
    have hGwf : ∀ m (hm : m < (g0 :: gs).length), (g0 :: gs)[m].refsLt m := fun m hm => by
      have := hG.2 m (by rw [hGg]; exact hm); simpa [hGg] using this
    simp only [substSLP, hGg]
    refine ⟨List.append_ne_nil_of_left_ne_nil hemb.1 _, fun m hm => ?_⟩
    rw [List.length_append, mapIdxFrom_length'] at hm
    by_cases hm0 : m < emb.2.gates.length
    · rw [List.getElem_append_left hm0]
      exact hemb.2.2.2.1 m hm0
    · have hk : m - emb.2.gates.length < (g0 :: gs).length := by omega
      rw [List.getElem_append_right (by omega), getElem_mapIdxFrom]
      have hgate := hGwf (m - emb.2.gates.length) hk
      have hf : ∀ (i : ℕ) (v : Fin S),
          (SLPGate.add (emb.1.getD v.1 z0) z0 : SLPGate n).refsLt (emb.2.gates.length + i) := by
        intro i v
        have hv1 : emb.1.getD v.1 z0 < emb.2.gates.length := by
          by_cases hv : v.1 < emb.1.length
          · rw [List.getD_eq_getElem _ _ hv]
            exact hemb.2.2.1 _ (List.getElem_mem hv)
          · rw [List.getD_eq_default _ _ (by omega)]
            exact hemb.2.1
        exact ⟨lt_of_lt_of_le hv1 (Nat.le_add_right _ _),
          lt_of_lt_of_le hemb.2.1 (Nat.le_add_right _ _)⟩
      have hrel := refsLt_relocGate _ emb.2.gates.length hf (m - emb.2.gates.length) _ hgate
      simpa [Nat.zero_add, show emb.2.gates.length + (m - emb.2.gates.length) = m by omega] using hrel

theorem composeSLPs_varsIn {n S : ℕ} {zs : List (SLP n)} {G : SLP S} {V : List (Fin n)}
    (hzs : ∀ z ∈ zs, z.VarsIn V) :
    (composeSLPs zs G).VarsIn V := by
  have hPs : ∀ P ∈ (List.range S).map (fun s => zs.getD s ⟨[]⟩), P.VarsIn V := by
    intro P hP
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hP
    by_cases hs : s < zs.length
    · rw [List.getD_eq_getElem _ _ hs]
      exact hzs _ (List.getElem_mem hs)
    · rw [List.getD_eq_default _ _ (by omega)]
      intro g hg; simp at hg
  have hemb : ∀ (Ps : List (SLP n)) (st : SLPState n),
      (∀ g ∈ st.gates, g.varsIn V) → (∀ P ∈ Ps, P.VarsIn V) →
      ∀ g ∈ (embedList (emitConst (n := n) 0 ⟨[]⟩).1 Ps st).2.gates, g.varsIn V := by
    intro Ps
    induction Ps with
    | nil => intro st hst _; exact hst
    | cons P Ps ih =>
      intro st hst hPs_l g hg
      dsimp only [embedList] at hg
      refine ih _ ?_ (fun Q hQ => hPs_l Q (List.mem_cons_of_mem _ hQ)) g hg
      intro g' hg'
      dsimp only [embedSLPInState] at hg'
      cases hPg : P.gates with
      | nil => rw [hPg] at hg'; exact hst g' hg'
      | cons g0 gs =>
        rw [hPg] at hg'
        rcases List.mem_append.1 hg' with hg' | hg'
        · exact hst g' hg'
        · obtain ⟨g₁, hg₁, idx, rfl⟩ := mem_mapIdxFrom _ _ _ _ hg'
          have hg1V : g₁.varsIn V := hPs_l P List.mem_cons_self g₁ (by rw [hPg]; exact hg₁)
          cases g₁ with
          | var v => simpa [relocGate] using hg1V
          | mul j k => dsimp [relocGate]; split_ifs <;> trivial
          | const _ => trivial
          | add _ _ => trivial
          | sub _ _ => trivial
  set z0 := (emitConst (n := n) 0 ⟨[]⟩).1
  set st0 := (emitConst (n := n) 0 ⟨[]⟩).2
  have hst0V : ∀ g ∈ st0.gates, g.varsIn V := by
    intro g hg; simp only [st0, emitConst, emitGate, List.nil_append, List.mem_singleton] at hg
    subst hg; trivial
  have hst1V := hemb ((List.range S).map fun s => zs.getD s ⟨[]⟩) st0 hst0V hPs
  intro g hg
  dsimp only [composeSLPs, substSLP] at hg
  cases hGg : G.gates with
  | nil =>
    simp only [hGg, List.mem_singleton] at hg
    subst hg; trivial
  | cons g0 gs =>
    rw [hGg] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hst1V g hg
    · obtain ⟨g₁, _, idx, rfl⟩ := mem_mapIdxFrom _ _ _ _ hg
      exact varsIn_relocGate _ V (fun _ => by simp [SLPGate.varsIn]) _ idx g₁

theorem composeSLPs_constBitsLe {n S : ℕ} {zs : List (SLP n)} {G : SLP S} {B : ℕ}
    (hB : 1 ≤ B) (hzs : ∀ z ∈ zs, z.ConstBitsLe B) (hG : G.ConstBitsLe B) :
    (composeSLPs zs G).ConstBitsLe B := by
  have hbit0 : bitLen 0 ≤ B := by unfold bitLen; simp; exact hB
  have hPs : ∀ P ∈ (List.range S).map (fun s => zs.getD s ⟨[]⟩), P.ConstBitsLe B := by
    intro P hP
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hP
    by_cases hs : s < zs.length
    · rw [List.getD_eq_getElem _ _ hs]
      exact hzs _ (List.getElem_mem hs)
    · rw [List.getD_eq_default _ _ (by omega)]
      intro g hg; simp at hg
  have hemb : ∀ (Ps : List (SLP n)) (st : SLPState n),
      (∀ g ∈ st.gates, g.constBitsLe B) → (∀ P ∈ Ps, P.ConstBitsLe B) →
      ∀ g ∈ (embedList (emitConst (n := n) 0 ⟨[]⟩).1 Ps st).2.gates, g.constBitsLe B := by
    intro Ps
    induction Ps with
    | nil => intro st hst _; exact hst
    | cons P Ps ih =>
      intro st hst hPs_l g hg
      dsimp only [embedList] at hg
      refine ih _ ?_ (fun Q hQ => hPs_l Q (List.mem_cons_of_mem _ hQ)) g hg
      intro g' hg'
      dsimp only [embedSLPInState] at hg'
      cases hPg : P.gates with
      | nil => rw [hPg] at hg'; exact hst g' hg'
      | cons g0 gs =>
        rw [hPg] at hg'
        rcases List.mem_append.1 hg' with hg' | hg'
        · exact hst g' hg'
        · obtain ⟨g₁, hg₁, idx, rfl⟩ := mem_mapIdxFrom _ _ _ _ hg'
          exact constBitsLe_relocGate _ B (fun _ => by simp [SLPGate.constBitsLe]) _ idx g₁
            (hPs_l P List.mem_cons_self g₁ (by rw [hPg]; exact hg₁))
  set z0 := (emitConst (n := n) 0 ⟨[]⟩).1
  set st0 := (emitConst (n := n) 0 ⟨[]⟩).2
  have hst0C : ∀ g ∈ st0.gates, g.constBitsLe B := by
    intro g hg; simp only [st0, emitConst, emitGate, List.nil_append, List.mem_singleton] at hg
    subst hg; exact hbit0
  have hst1C := hemb ((List.range S).map fun s => zs.getD s ⟨[]⟩) st0 hst0C hPs
  intro g hg
  dsimp only [composeSLPs, substSLP] at hg
  cases hGg : G.gates with
  | nil =>
    simp only [hGg, List.mem_singleton] at hg
    subst hg; exact hbit0
  | cons g0 gs =>
    rw [hGg] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hst1C g hg
    · obtain ⟨g₁, hg₁, idx, rfl⟩ := mem_mapIdxFrom _ _ _ _ hg
      exact constBitsLe_relocGate _ B (fun _ => by simp [SLPGate.constBitsLe]) _ idx g₁
        (hG g₁ (by rw [hGg]; exact hg₁))

theorem slpVal_composeSLPs_relabel {f : ℤ[X]} (ℓ : Labelling f) {S : ℕ}
    (zs : List (SLP f.natDegree)) (G : SLP S) (g : Perm (Fin f.natDegree)) :
    slpVal ℓ ((composeSLPs zs G).relabel g) =
      G.eval (fun s : Fin S => slpVal ℓ ((zs.getD s.1 ⟨[]⟩).relabel g)) := by
  unfold slpVal
  rw [eval_relabel_eq, composeSLPs_eval]
  refine congrArg (G.eval) (funext fun s => ?_)
  rw [eval_relabel_eq]

end ComposeBridges

/-! ## 3. Block systems on `pts`, relabelling, and `sepBlockProdsP` -/

section PtsBlocks

/-- `B` is a `G`-invariant partition of `pts ⊆ Fin n` into nonempty `Nodup` blocks. -/
def IsPtsBlockSystem {n : ℕ} (pts : List (Fin n)) (B : List (List (Fin n)))
    (G : Subgroup (Perm (Fin n))) : Prop :=
  pts.Nodup ∧
  (∀ b ∈ B, b ≠ [] ∧ b.Nodup ∧ ∀ x ∈ b, x ∈ pts) ∧
  (∀ x ∈ pts, ∃! i : Fin B.length, x ∈ B[i]) ∧
  (∀ g ∈ G, ∀ i : Fin B.length, ∃ j : Fin B.length, ∀ x ∈ B[i], g x ∈ B[j])

theorem blockPermOf_pts_spec {n : ℕ} {pts : List (Fin n)} {B : List (List (Fin n))}
    {G : Subgroup (Perm (Fin n))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    {g : Perm (Fin n)} (hg : g ∈ G) (i : Fin B.length) :
    ∀ x ∈ B[i], g x ∈ B[blockPermOf B g i] := by
  obtain ⟨_, hmem_pts, huniq, hstab⟩ := hB
  let mapIdx : Fin B.length → Fin B.length := fun k =>
    match B[k].head? with
    | none => k
    | some x => ((List.finRange B.length).find? fun j => decide (g x ∈ B[j])).getD k
  let invIdx : Fin B.length → Fin B.length := fun j =>
    ((List.finRange B.length).find? fun k : Fin B.length => mapIdx k == j).getD j
  have hmap : ∀ k : Fin B.length, ∀ x ∈ B[k], g x ∈ B[mapIdx k] := by
    intro k x hx
    obtain ⟨j, hj⟩ := hstab g hg k
    obtain ⟨h0, hhead, hB0⟩ : ∃ h0, B[k].head? = some h0 ∧ h0 ∈ B[k] := by
      cases hL : B[k] with
      | nil => exact absurd hL (hmem_pts _ (List.getElem_mem _)).1
      | cons a tl => exact ⟨a, rfl, List.mem_cons_self⟩
    have hgh0_mem : g h0 ∈ B[j] := hj h0 hB0
    have hgh0_pts : g h0 ∈ pts := hGpts g hg h0 ((hmem_pts _ (List.getElem_mem _)).2.2 h0 hB0)
    have hex_some : ∃ j', ((List.finRange B.length).find? fun j1 => decide (g h0 ∈ B[j1])) = some j' := by
      have : ((List.finRange B.length).find? fun j1 => decide (g h0 ∈ B[j1])).isSome := by
        rw [List.find?_isSome]
        exact ⟨j, List.mem_finRange j, by simpa using hgh0_mem⟩
      exact Option.isSome_iff_exists.1 this
    obtain ⟨j', hj'⟩ := hex_some
    have hj'_spec : g h0 ∈ B[j'] := by
      have := List.find?_some hj'
      simpa using this
    have hj_eq : j' = j := (huniq _ hgh0_pts).unique hj'_spec hgh0_mem
    have hmap_eq : mapIdx k = j := by
      have hmap_def : mapIdx k = ((List.finRange B.length).find? fun j1 => decide (g h0 ∈ B[j1])).getD k := by
        dsimp only [mapIdx]; rw [hhead]
      rw [hmap_def, hj', Option.getD_some]
      exact hj_eq
    have hres : g x ∈ B[j] := hj x hx
    exact (congrArg (fun idx : Fin B.length => B[idx]) hmap_eq.symm) ▸ hres
  have hinj_map : Function.Injective mapIdx := by
    intro k1 k2 heq
    obtain ⟨x1, hx1⟩ := List.exists_mem_of_ne_nil B[k1] (hmem_pts _ (List.getElem_mem _)).1
    obtain ⟨x2, hx2⟩ := List.exists_mem_of_ne_nil B[k2] (hmem_pts _ (List.getElem_mem _)).1
    have h1 : g x1 ∈ B[mapIdx k1] := hmap k1 x1 hx1
    have h2 : g x2 ∈ B[mapIdx k1] :=
      (congrArg (fun idx : Fin B.length => B[idx]) heq.symm) ▸ hmap k2 x2 hx2
    obtain ⟨m, hm⟩ := hstab g⁻¹ (G.inv_mem hg) (mapIdx k1)
    have hx1m : x1 ∈ B[m] := by simpa using hm (g x1) h1
    have hx2m : x2 ∈ B[m] := by simpa using hm (g x2) h2
    have hm1 : k1 = m := (huniq x1 ((hmem_pts _ (List.getElem_mem _)).2.2 x1 hx1)).unique hx1 hx1m
    have hm2 : k2 = m := (huniq x2 ((hmem_pts _ (List.getElem_mem _)).2.2 x2 hx2)).unique hx2 hx2m
    exact hm1.trans hm2.symm
  have hsurj_map : Function.Surjective mapIdx := Finite.injective_iff_surjective.1 hinj_map
  have hokL : ((List.finRange B.length).all fun k => invIdx (mapIdx k) == k) = true := by
    rw [List.all_eq_true]
    intro k _
    have hfound : ((List.finRange B.length).find? fun i : Fin B.length => mapIdx i == mapIdx k) = some k := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp, ⟨(List.finRange B.length).take k.1,
        (List.finRange B.length).drop (k.1 + 1), ?_, ?_⟩⟩
      · conv_lhs => rw [← List.take_append_drop k.1 (List.finRange B.length)]
        congr 1
        have hk_len : k.1 < (List.finRange B.length).length := by simp [k.2]
        have hdrop := List.drop_eq_getElem_cons hk_len
        have hget : (List.finRange B.length)[k.1]'hk_len = k := by
          ext; simp
        rw [hdrop, hget]
      · intro i hi
        have hi_lt : i.1 < k.1 := by
          obtain ⟨t, ht, hti⟩ := List.mem_take_iff_getElem.1 hi
          have ht_lt : t < k.1 := lt_of_lt_of_le ht (min_le_left _ _)
          have hti_v : t = i.1 := by
            have := congrArg Fin.val hti
            simpa only [List.getElem_finRange, Fin.val_cast, Fin.val_mk] using this
          omega
        have hne : mapIdx i ≠ mapIdx k := fun hEq => by
          have h := congrArg Fin.val (hinj_map hEq)
          omega
        have hbeq : (mapIdx i == mapIdx k) = false :=
          Bool.eq_false_iff.2 fun h => hne (beq_iff_eq.1 h)
        simp [hbeq]
    simp only [invIdx, hfound, Option.getD_some, beq_self_eq_true]
  have hokR : ((List.finRange B.length).all fun j => mapIdx (invIdx j) == j) = true := by
    rw [List.all_eq_true]
    intro j _
    obtain ⟨k, rfl⟩ := hsurj_map j
    have hk : invIdx (mapIdx k) = k := by
      have := (List.all_eq_true.1 hokL) k (List.mem_finRange k)
      simpa [beq_iff_eq] using this
    simp [hk]
  have hbp : blockPermOf B g =
      ⟨mapIdx, invIdx,
        fun i => by simpa [beq_iff_eq] using (List.all_eq_true.1 hokL) i (List.mem_finRange i),
        fun j => by simpa [beq_iff_eq] using (List.all_eq_true.1 hokR) j (List.mem_finRange j)⟩ := by
    unfold blockPermOf
    exact dite_eq_left ⟨hokL, hokR⟩
  have happly : blockPermOf B g i = mapIdx i := by
    rw [hbp]; rfl
  intro x hx
  exact (congrArg (fun idx : Fin B.length => B[idx]) happly.symm) ▸ hmap i x hx

/-- Homomorphism `G →* Perm (Fin B.length)` induced by a `G`-block system `B` on `pts`. -/
def induceOnPtsBlocksHom {n : ℕ} (pts : List (Fin n)) (B : List (List (Fin n)))
    (G : Subgroup (Perm (Fin n))) (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) : G →* Perm (Fin B.length) where
  toFun g := blockPermOf B g.1
  map_one' := by
    refine Equiv.Perm.ext fun i => ?_
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B[i] (hB.2.1 _ (List.getElem_mem _)).1
    have hmem := blockPermOf_pts_spec hB hGpts G.one_mem i x hx
    simp only [Perm.one_apply] at hmem
    exact (hB.2.2.1 x ((hB.2.1 _ (List.getElem_mem _)).2.2 x hx)).unique hmem hx
  map_mul' g₁ g₂ := by
    refine Equiv.Perm.ext fun i => ?_
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B[i] (hB.2.1 _ (List.getElem_mem _)).1
    have h2 := blockPermOf_pts_spec hB hGpts g₂.2 i x hx
    have h1 := blockPermOf_pts_spec hB hGpts g₁.2 (blockPermOf B g₂.1 i) (g₂.1 x) h2
    have h12 := blockPermOf_pts_spec hB hGpts (G.mul_mem g₁.2 g₂.2) i x hx
    have hgx_pts : (g₁.1 * g₂.1) x ∈ pts :=
      hGpts _ (G.mul_mem g₁.2 g₂.2) x ((hB.2.1 _ (List.getElem_mem _)).2.2 x hx)
    simp only [Perm.mul_apply] at h1 h12 ⊢
    exact (hB.2.2.1 _ hgx_pts).unique h12 h1

theorem slpVal_relabel_blockProdAtSLP_pts {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G : Subgroup (Perm (Fin f.natDegree))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) (t : ℤ)
    {g : Perm (Fin f.natDegree)} (hg : g ∈ G) (i : Fin B.length) :
    slpVal ℓ ((blockProdAtSLP f.natDegree t B[i]).relabel g) =
      slpVal ℓ (blockProdAtSLP f.natDegree t B[blockPermOf B g i]) := by
  unfold slpVal
  rw [eval_relabel_eq, (blockProdAtSLP_spec f.natDegree t B[i]).2.1,
    (blockProdAtSLP_spec f.natDegree t B[blockPermOf B g i]).2.1]
  have hnd1 : (B[i].map g).Nodup := (hB.2.1 _ (List.getElem_mem _)).2.1.map g.injective
  have hnd2 : B[blockPermOf B g i].Nodup := (hB.2.1 _ (List.getElem_mem _)).2.1
  have heqv : ∀ y : Fin f.natDegree, y ∈ B[i].map g ↔ y ∈ B[blockPermOf B g i] := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact blockPermOf_pts_spec hB hGpts hg i x hx
    · intro hy
      have hy_pts := (hB.2.1 _ (List.getElem_mem _)).2.2 y hy
      have hgx_pts : g⁻¹ y ∈ pts := hGpts g⁻¹ (G.inv_mem hg) y hy_pts
      obtain ⟨j, hj, _⟩ := hB.2.2.1 (g⁻¹ y) hgx_pts
      have hmap_j : g (g⁻¹ y) ∈ B[blockPermOf B g j] :=
        blockPermOf_pts_spec hB hGpts hg j (g⁻¹ y) hj
      have hgg : g (g⁻¹ y) = y := g.apply_symm_apply y
      rw [hgg] at hmap_j
      have hj_eq : blockPermOf B g j = blockPermOf B g i :=
        (hB.2.2.1 y hy_pts).unique hmap_j hy
      have hji : j = i := (blockPermOf B g).injective hj_eq
      subst hji
      exact List.mem_map.2 ⟨g⁻¹ y, hj, hgg⟩
  have hperm := (List.perm_ext_iff_of_nodup hnd1 hnd2).2 heqv
  have hmap_eq : (B[i].map fun k => (t : ℂ) - (ℓ (g k) : ℂ)) =
      (B[i].map g).map fun y => (t : ℂ) - (ℓ y : ℂ) := by
    rw [List.map_map]; rfl
  rw [hmap_eq]
  exact (hperm.map _).prod_eq

/-- Finset-level Galois orbit bound for `B.map (blockProdAtSLP f.natDegree t)` when
`U ≤ G ≤ GalLab f ℓ` with `U.relIndex (GalLab f ℓ) ≤ M`. -/
theorem galOrbit_finset_of_ptsBlocks {f : ℤ[X]} {ℓ : Labelling f} {M : ℕ}
    {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G U : Subgroup (Perm (Fin f.natDegree))}
    (hB : IsPtsBlockSystem pts B G) (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    (hGG : G ≤ GalLab f ℓ) (hUG : U ≤ G) (hUidx : U.relIndex (GalLab f ℓ) ≤ M) (t : ℤ) :
    let Es := B.map (blockProdAtSLP f.natDegree t)
    ∃ Eset : Finset ℂ,
      Eset.card ≤ B.length * B.length * M + B.length ∧
      (∀ e ∈ Eset, ∃ E ∈ Es, ∃ π : Perm (Fin f.natDegree), e = slpVal ℓ (E.relabel π)) ∧
      (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ E ∈ Es, ∀ σ : Perm (Fin f.natDegree),
        e = slpVal ℓ (E.relabel σ) → slpVal ℓ (E.relabel ⇑(π * σ)) ∈ Eset) ∧
      (∀ E ∈ Es, slpVal ℓ E ∈ Eset) := by
  classical
  intro Es
  let φ : G →* Perm (Fin B.length) := induceOnPtsBlocksHom pts B G hB hGpts
  have hper_i : ∀ i : Fin B.length,
      ∃ Ei : Finset ℂ,
        Ei.card ≤ B.length * M + 1 ∧
        (∀ e ∈ Ei, ∃ π : Perm (Fin f.natDegree), e = slpVal ℓ ((blockProdAtSLP f.natDegree t B[i]).relabel π)) ∧
        (∀ π ∈ GalLab f ℓ, ∀ e ∈ Ei, ∀ σ : Perm (Fin f.natDegree),
          e = slpVal ℓ ((blockProdAtSLP f.natDegree t B[i]).relabel σ) →
          slpVal ℓ ((blockProdAtSLP f.natDegree t B[i]).relabel ⇑(π * σ)) ∈ Ei) ∧
        slpVal ℓ (blockProdAtSLP f.natDegree t B[i]) ∈ Ei := by
    intro i
    let Si : Subgroup G := Subgroup.comap φ (MulAction.stabilizer (Perm (Fin B.length)) i)
    let SiAmb : Subgroup (Perm (Fin f.natDegree)) := Si.map G.subtype
    let V : Subgroup (Perm (Fin f.natDegree)) := U ⊓ SiAmb
    have hV_le_U : V ≤ U := inf_le_left
    have hV_le_G : V ≤ G := hV_le_U.trans hUG
    have hSi_idx : Si.index ≤ B.length := by
      let mapQ : G ⧸ Si → Fin B.length := Quotient.lift (fun g : G => φ g i) fun a b hab => by
        have hmem : (a⁻¹ * b) ∈ Si := (QuotientGroup.leftRel_apply).1 hab
        change φ (a⁻¹ * b) i = i at hmem
        rw [map_mul, map_inv, Perm.mul_apply] at hmem
        have hmem' := congrArg (φ a) hmem
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at hmem'
        exact hmem'.symm
      have hinj : Function.Injective mapQ := by
        refine Quotient.ind₂ fun a b h => Quotient.sound ((QuotientGroup.leftRel_apply).2 ?_)
        change φ a i = φ b i at h
        change φ (a⁻¹ * b) i = i
        rw [map_mul, map_inv, Perm.mul_apply, ← h, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      calc Si.index = Nat.card (G ⧸ Si) := rfl
        _ ≤ Nat.card (Fin B.length) := Nat.card_le_card_of_injective mapQ hinj
        _ = B.length := Nat.card_fin B.length
    have hSiAmb_idx : SiAmb.relIndex G ≤ B.length := by
      have heq_sub : Si = SiAmb.subgroupOf G := by
        ext g
        simp only [SiAmb, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
        exact ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨g', hg', hg'_eq⟩ => (Subtype.ext hg'_eq) ▸ hg'⟩
      have h1 : SiAmb.relIndex G = Si.index := by
        change Nat.card (G ⧸ SiAmb.subgroupOf G) = Nat.card (G ⧸ Si)
        rw [← heq_sub]
      exact h1 ▸ hSi_idx
    have hV_rel_U : V.relIndex U ≤ B.length := by
      let mapU : U ⧸ V.subgroupOf U → G ⧸ SiAmb.subgroupOf G :=
        Quotient.lift (fun u : U => QuotientGroup.mk ⟨u.1, hUG u.2⟩) fun a b hab => by
          have hmem : (a⁻¹ * b) ∈ V.subgroupOf U := (QuotientGroup.leftRel_apply).1 hab
          exact Quotient.sound ((QuotientGroup.leftRel_apply).2 hmem.2)
      have hinj : Function.Injective mapU := by
        refine Quotient.ind₂ fun a b h => Quotient.sound ((QuotientGroup.leftRel_apply).2 ?_)
        have hq : (⟨a.1, hUG a.2⟩ : G)⁻¹ * ⟨b.1, hUG b.2⟩ ∈ SiAmb.subgroupOf G :=
          QuotientGroup.eq.1 h
        exact ⟨U.mul_mem (U.inv_mem a.2) b.2, hq⟩
      calc V.relIndex U = Nat.card (U ⧸ V.subgroupOf U) := rfl
        _ ≤ Nat.card (G ⧸ SiAmb.subgroupOf G) := Nat.card_le_card_of_injective mapU hinj
        _ = SiAmb.relIndex G := rfl
        _ ≤ B.length := hSiAmb_idx
    have hV_idx : V.relIndex (GalLab f ℓ) ≤ B.length * M := by
      have hVU_le : V ≤ U := inf_le_left
      have hVG : V ≤ GalLab f ℓ := hV_le_G.trans hGG
      have hUGal : U ≤ GalLab f ℓ := hUG.trans hGG
      have hrel := Subgroup.relIndex_mul_relIndex _ _ _ hVU_le hUGal
      calc V.relIndex (GalLab f ℓ)
          = V.relIndex U * U.relIndex (GalLab f ℓ) := hrel.symm
        _ ≤ B.length * M := Nat.mul_le_mul hV_rel_U hUidx
    have hV_fix : ∀ v ∈ V,
        slpVal ℓ ((blockProdAtSLP f.natDegree t B[i]).relabel v) =
          slpVal ℓ (blockProdAtSLP f.natDegree t B[i]) := by
      intro v hv
      obtain ⟨⟨g, hgG⟩, hgSi, hgv⟩ := hv.2
      have hperm_eq : blockPermOf B v i = i := by
        have hv_eq : g = v := hgv
        subst hv_eq
        exact hgSi
      have hrel := slpVal_relabel_blockProdAtSLP_pts ℓ hB hGpts t (hV_le_G hv) i
      simpa only [hperm_eq] using hrel
    have hgal := galOrbit_finset_of_stab (f := f) (ℓ := ℓ) (M := B.length * M)
      (hV_le_G.trans hGG) hV_idx hV_fix (pairs := [(1, 1)]) fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨(GalLab f ℓ).one_mem, (GalLab f ℓ).one_mem⟩
    obtain ⟨Ei, hEi_card, hEi_form, hEi_stab, hEi_p⟩ := hgal
    refine ⟨Ei, hEi_card, hEi_form, hEi_stab, ?_⟩
    have h1 := (hEi_p (1, 1) List.mem_cons_self).1
    rwa [slp_relabel_one] at h1
  choose Ei hEi_card hEi_form hEi_stab hEi_mem using hper_i
  let Eset : Finset ℂ := (Finset.univ : Finset (Fin B.length)).biUnion Ei
  refine ⟨Eset, ?_, ?_, ?_, ?_⟩
  · calc Eset.card ≤ ∑ i : Fin B.length, (Ei i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin B.length, (B.length * M + 1) := Finset.sum_le_sum fun i _ => hEi_card i
      _ = B.length * (B.length * M + 1) := by simp
      _ = B.length * B.length * M + B.length := by ring
  · intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 he
    obtain ⟨π, rfl⟩ := hEi_form i e hi
    exact ⟨blockProdAtSLP f.natDegree t B[i], List.mem_map.2 ⟨B[i], List.getElem_mem _, rfl⟩, π, rfl⟩
  · intro π hπ e he E hE σ hσ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hE
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 he
    obtain ⟨τ, hτ⟩ := hEi_form j e hj
    have heq_rel : slpVal ℓ ((blockProdAtSLP f.natDegree t B[i]).relabel σ) =
        slpVal ℓ ((blockProdAtSLP f.natDegree t B[j]).relabel τ) := hσ.symm.trans hτ
    have hgal_eq := slpVal_relabel_eq_of_mem_galLab hπ heq_rel
    rw [slp_relabel_comp, slp_relabel_comp] at hgal_eq
    rw [hgal_eq]
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hEi_stab j π hπ e hj τ hτ⟩
  · intro E hE
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hE
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    exact Finset.mem_biUnion.2 ⟨⟨i, hi⟩, Finset.mem_univ _, hEi_mem ⟨i, hi⟩⟩

/-- Find a small integer `0 ≤ c ≤ f.natDegree ^ 3` separating `B.map (blockProdAtSLP n c)`. -/
def sepBlockProdsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_orb : ℕ)
    (B : List (List (Fin f.natDegree))) : GProg ℤ :=
  findSepIntP 0 (f.natDegree ^ 3) fun c =>
    sepDistinctSLPsP f a M_orb (B.map (blockProdAtSLP f.natDegree c))

#assert_computable GaloisGroups.E2E.Primitive.sepBlockProdsP

theorem sepBlockProdsP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G U : Subgroup (Perm (Fin f.natDegree))}
    (hB : IsPtsBlockSystem pts B G) (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    (hGG : G ≤ GalLab f ℓ) (hUG : U ≤ G) (hUidx : U.relIndex (GalLab f ℓ) ≤ M) :
    let c₀ := (sepBlockProdsP f a (B.length * B.length * M + B.length) B).run O
    0 ≤ c₀ ∧ c₀ ≤ (f.natDegree ^ 3 : ℤ) ∧
    Function.Injective fun j : Fin B.length =>
      slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[j]) := by
  intro c₀
  let test : ℤ → GProg Bool := fun c =>
    sepDistinctSLPsP f a (B.length * B.length * M + B.length) (B.map (blockProdAtSLP f.natDegree c))
  have hsum_le_n : (B.map List.length).sum ≤ f.natDegree := by
    have hdisj : ∀ (l : List (List (Fin f.natDegree))),
        (∀ b ∈ l, b.Nodup ∧ ∀ x ∈ b, x ∈ pts) →
        (∀ i j : Fin l.length, i ≠ j → ∀ x ∈ l[i], x ∉ l[j]) →
        (l.map List.length).sum ≤ f.natDegree := by
      have hcard_disj : ∀ (l : List (List (Fin f.natDegree))),
          (∀ b ∈ l, b.Nodup) →
          (∀ i j : Fin l.length, i ≠ j → ∀ x ∈ l[i], x ∉ l[j]) →
          (l.map List.length).sum ≤ Fintype.card (Fin f.natDegree) := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons b tl ih =>
          intro hnd hdisj'
          have htl_sum : (tl.map List.length).sum ≤ (tl.flatten).length := by
            have aux : ∀ ll : List (List (Fin f.natDegree)), (ll.map List.length).sum = ll.flatten.length := by
              intro ll; induction ll with
              | nil => rfl
              | cons x xs ihx => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ihx]
            exact (aux tl).le
          have hsum_eq : ((b :: tl).map List.length).sum = (b :: tl).flatten.length := by
            have aux : ∀ ll : List (List (Fin f.natDegree)), (ll.map List.length).sum = ll.flatten.length := by
              intro ll; induction ll with
              | nil => rfl
              | cons x xs ihx => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ihx]
            exact aux (b :: tl)
          have hflat_nd : ∀ (ll : List (List (Fin f.natDegree))),
              (∀ y ∈ ll, y.Nodup) →
              (∀ i j : Fin ll.length, i ≠ j → ∀ x ∈ ll[i], x ∉ ll[j]) →
              ll.flatten.Nodup := by
            intro ll
            induction ll with
            | nil => intro _ _; simp
            | cons x xs ihx =>
              intro hnd' hd'
              rw [List.flatten_cons, List.nodup_append]
              refine ⟨hnd' x List.mem_cons_self, ihx (fun y hy => hnd' y (List.mem_cons_of_mem _ hy))
                (fun i j hij => hd' i.succ j.succ (fun h => hij (Fin.succ_inj.1 h))), fun a ha b' hb' he => ?_⟩
              subst he
              rw [List.mem_flatten] at hb'
              obtain ⟨y, hy, hay⟩ := hb'
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
              exact hd' ⟨0, by simp⟩ ⟨j + 1, by simp; omega⟩ (by simp) a ha hay
          rw [hsum_eq]
          exact (hflat_nd (b :: tl) hnd hdisj').length_le_card
      intro l h1 h2
      simpa [Fintype.card_fin] using hcard_disj l (fun b hb => (h1 b hb).1) h2
    refine hdisj B (fun b hb => ⟨(hB.2.1 b hb).2.1, (hB.2.1 b hb).2.2⟩) ?_
    intro i j hij x hxi hxj
    have hx_pts := (hB.2.1 _ (List.getElem_mem _)).2.2 x hxi
    exact hij ((hB.2.2.1 x hx_pts).unique hxi hxj)
  obtain ⟨t, ht_le, ht_dist⟩ := exists_blockProd_distinct B (fun x => (ℓ x : ℂ))
    (fun x y h => ℓ.injective (Subtype.ext h))
    (fun b hb => (hB.2.1 b hb).1)
    (fun i j hij x hxi hxj =>
      hij ((hB.2.2.1 x ((hB.2.1 _ (List.getElem_mem _)).2.2 x hxi)).unique hxi hxj))
  have ht_n3 : t ≤ f.natDegree ^ 3 := ht_le.trans (Nat.pow_le_pow_left hsum_le_n 3)
  have hex : ∃ k : ℕ, k ≤ f.natDegree ^ 3 ∧ (test ((0 + k : ℕ) : ℤ)).run O = true := by
    refine ⟨t, ht_n3, ?_⟩
    rw [Nat.zero_add]
    obtain ⟨Eset, hEc, hEf, hEs, hEm⟩ :=
      galOrbit_finset_of_ptsBlocks (f := f) (ℓ := ℓ) (M := M) hB hGpts hGG hUG hUidx (t : ℤ)
    rw [sepDistinctSLPsP_spec hO hg ⟨Eset, hEc.trans (Nat.le_succ _), hEf, hEs, hEm⟩]
    intro i j hij
    simp only [slpVal, Fin.getElem_fin, List.getElem_map]
    rw [(blockProdAtSLP_spec f.natDegree (t : ℤ) B[i.1]).2.1,
      (blockProdAtSLP_spec f.natDegree (t : ℤ) B[j.1]).2.1]
    exact ht_dist ⟨i.1, by simpa only [List.length_map] using i.isLt⟩
      ⟨j.1, by simpa only [List.length_map] using j.isLt⟩
      (fun h => hij (Fin.ext (by injection h)))
  have hspec := findSepIntP_spec O 0 (f.natDegree ^ 3) test hex
  have hc0_eq : c₀ = (findSepIntP 0 (f.natDegree ^ 3) test).run O := rfl
  obtain ⟨Eset, hEc, hEf, hEs, hEm⟩ :=
    galOrbit_finset_of_ptsBlocks (f := f) (ℓ := ℓ) (M := M) hB hGpts hGG hUG hUidx c₀
  have htrue : (sepDistinctSLPsP f a (B.length * B.length * M + B.length)
      (B.map (blockProdAtSLP f.natDegree c₀))).run O = true := hspec.2.2
  rw [sepDistinctSLPsP_spec hO hg ⟨Eset, hEc.trans (Nat.le_succ _), hEf, hEs, hEm⟩] at htrue
  refine ⟨hc0_eq ▸ hspec.1, hc0_eq ▸ (by simpa [Nat.zero_add, Nat.cast_pow] using hspec.2.1),
    fun i j hij => ?_⟩
  by_contra hne
  have hi' : slpVal ℓ ((B.map (blockProdAtSLP f.natDegree c₀))[i.1]'(by simp [i.isLt])) =
      slpVal ℓ ((B.map (blockProdAtSLP f.natDegree c₀))[j.1]'(by simp [j.isLt])) := by
    simpa only [List.getElem_map, Fin.getElem_fin] using hij
  exact htrue ⟨i.1, by simp [i.isLt]⟩ ⟨j.1, by simp [j.isLt]⟩
    (fun h => hne (Fin.ext (by injection h))) (by simpa only [Fin.getElem_fin] using hi')

theorem cost_sepBlockProdsP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_orb : ℕ) (B : List (List (Fin f.natDegree))),
      (∀ b ∈ B, b.length ≤ f.natDegree) →
      (sepBlockProdsP f a M_orb B).cost O ≤
        K * (M_orb + B.length + inSize f a + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_sepDistinctSLPsP hO hA
  let C : ℕ := 2 * (Ks * 24 ^ Ks) + 12 * Ks + 10
  refine ⟨C, fun f a M_orb B hBlen => ?_⟩
  let n := f.natDegree
  let X := M_orb + B.length + inSize f a + 2
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hn_X : n ≤ X := (natDegree_le_inSize f a).trans (by omega)
  let test : ℤ → GProg Bool := fun c =>
    sepDistinctSLPsP f a M_orb (B.map (blockProdAtSLP n c))
  have hper : ∀ k ≤ n ^ 3, (test (k : ℤ)).cost O ≤ Ks * (24 ^ Ks) * X ^ (4 * Ks) := by
    intro k hk
    have hbit : bitLen (k : ℤ) ≤ 4 * X := by
      unfold bitLen
      rw [Int.natAbs_natCast]
      have hk_lt : k < 2 ^ (3 * X + 1) := by
        calc k ≤ n ^ 3 := hk
          _ ≤ X ^ 3 := Nat.pow_le_pow_left hn_X 3
          _ < (2 ^ X) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_pow_self (a := 2) (by omega)) (by omega)
          _ = 2 ^ (3 * X) := by rw [← pow_mul]; ring_nf
          _ < 2 ^ (3 * X + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
      have hsz := Nat.size_le.2 hk_lt
      omega
    have hmeas_sum : ((B.map (blockProdAtSLP n (k : ℤ))).map slpMeasure).sum ≤
        B.length * (5 * n + 4 * X + 5) := by
      rw [List.map_map]
      refine (List.sum_le_length_nsmul _ (5 * n + 4 * X + 5) fun x hx => ?_).trans
        (by simp [List.length_map])
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      have hsp := blockProdAtSLP_spec.{0} n (k : ℤ) b
      have hb_len := hBlen b hb
      have hb1 : bitLen (1 : ℤ) = 2 := by unfold bitLen; simp
      have hsz : (blockProdAtSLP n (k : ℤ) b).size = 2 + 3 * b.length + bitLen (k : ℤ) + 2 := by
        simpa [hb1] using hsp.2.2.2.2
      have hdeg := hsp.2.2.2.1
      change (blockProdAtSLP n (k : ℤ) b).size + (blockProdAtSLP n (k : ℤ) b).deg ≤ 5 * n + 4 * X + 5
      omega
    have harg : M_orb + (B.map (blockProdAtSLP n (k : ℤ))).length +
        ((B.map (blockProdAtSLP n (k : ℤ))).map slpMeasure).sum + inSize f a + 2 ≤
        24 * X ^ 4 := by
      have hlen : (B.map (blockProdAtSLP n (k : ℤ))).length = B.length := List.length_map _
      have hB_X : B.length ≤ X := by omega
      have hn_le_X : 5 * n + 4 * X + 5 ≤ 12 * X := by omega
      have hmul1 : B.length * (5 * n + 4 * X + 5) ≤ X * (12 * X) := Nat.mul_le_mul hB_X hn_le_X
      have hX_le_X4 : X ≤ X ^ 4 := by
        calc X = X * 1 := (mul_one X).symm
          _ ≤ X * X ^ 3 := Nat.mul_le_mul_left X (Nat.one_le_pow 3 X hX1)
          _ = X ^ 4 := by ring
      have hXX_le_X4 : X * X ≤ X ^ 4 := by
        calc X * X = X ^ 2 * 1 := by ring
          _ ≤ X ^ 2 * X ^ 2 := Nat.mul_le_mul_left (X ^ 2) (Nat.one_le_pow 2 X hX1)
          _ = X ^ 4 := by ring
      calc M_orb + (B.map (blockProdAtSLP n (k : ℤ))).length +
            ((B.map (blockProdAtSLP n (k : ℤ))).map slpMeasure).sum + inSize f a + 2
          ≤ X + B.length * (5 * n + 4 * X + 5) := by rw [hlen]; omega
        _ ≤ X + X * (12 * X) := Nat.add_le_add_left hmul1 X
        _ = X + 12 * (X * X) := by ring
        _ ≤ X ^ 4 + 12 * X ^ 4 := Nat.add_le_add hX_le_X4 (Nat.mul_le_mul_left 12 hXX_le_X4)
        _ ≤ 24 * X ^ 4 := by omega
    calc (test (k : ℤ)).cost O
        ≤ Ks * (M_orb + (B.map (blockProdAtSLP n (k : ℤ))).length +
            ((B.map (blockProdAtSLP n (k : ℤ))).map slpMeasure).sum + inSize f a + 2) ^ Ks :=
          hKs f a M_orb _
      _ ≤ Ks * (24 * X ^ 4) ^ Ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Ks)
      _ = Ks * (24 ^ Ks) * X ^ (4 * Ks) := by rw [mul_pow, ← pow_mul]; ring
  have hc := cost_findSepIntP_le O 0 (n ^ 3) (Ks * 24 ^ Ks * X ^ (4 * Ks)) test fun k hk =>
    by simpa using hper k hk
  have hn3_X3 : n ^ 3 + 1 ≤ 2 * X ^ 3 := by
    have h1 : n ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hn_X 3
    have h2 : 1 ≤ X ^ 3 := Nat.one_le_pow 3 X hX1
    omega
  have hexp : 4 * Ks + 3 ≤ C := by dsimp only [C]; omega
  calc (sepBlockProdsP f a M_orb B).cost O
      ≤ (n ^ 3 + 1) * (Ks * 24 ^ Ks * X ^ (4 * Ks)) := hc
    _ ≤ (2 * X ^ 3) * (Ks * 24 ^ Ks * X ^ (4 * Ks)) := Nat.mul_le_mul_right _ hn3_X3
    _ = (2 * (Ks * 24 ^ Ks)) * X ^ (4 * Ks + 3) := by ring
    _ ≤ C * X ^ C := by
      refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hX1 hexp)
      dsimp only [C]
      have hpos : 0 ≤ Ks * 24 ^ Ks := Nat.zero_le _
      omega

end PtsBlocks

/-- Shared size+degree bound for composing block products `ys` with `hornerPtsSLP` at any small integer `c₁`. -/
lemma hornerCompose_measure_le {n X : ℕ}
    (B : List (List (Fin n))) (c₀ c₁ : ℤ)
    (hX2 : 2 ≤ X) (hnX : n ≤ X) (hc0_lo : 0 ≤ c₀) (hc0_hi : c₀ ≤ n ^ 3)
    (hd_n : B.length ≤ n) (hBlen : ∀ b ∈ B, b.length ≤ n)
    (hc1_bit : bitLen c₁ ≤ 5 * X) :
    let ys := B.map (blockProdAtSLP n c₀)
    let H := hornerPtsSLP B.length (List.finRange B.length) c₁
    (composeSLPs ys H).size + (composeSLPs ys H).deg ≤ 40 * X ^ 2 := by
  intro ys H
  let d := B.length
  have hX1 : 1 ≤ X := by omega
  have hd_X : d ≤ X := hd_n.trans hnX
  have hc0_bit : bitLen c₀ ≤ 4 * X + 2 := by
    have hc0_nat : c₀.natAbs ≤ n ^ 3 := by
      have hnp : ((n ^ 3 : ℕ) : ℤ) = (n : ℤ) ^ 3 := Nat.cast_pow n 3
      have h1 : (c₀.natAbs : ℤ) ≤ ((n ^ 3 : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hc0_lo, hnp]
        exact hc0_hi
      exact Int.ofNat_le.1 h1
    have hlt : c₀.natAbs < 2 ^ (3 * X + 1) := by
      calc c₀.natAbs ≤ n ^ 3 := hc0_nat
        _ ≤ X ^ 3 := Nat.pow_le_pow_left hnX 3
        _ < (2 ^ X) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_pow_self (a := 2) (by omega)) (by omega)
        _ = 2 ^ (3 * X) := by rw [← pow_mul]; ring_nf
        _ < 2 ^ (3 * X + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    unfold bitLen; have := Nat.size_le.2 hlt; omega
  have hys_g : ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum ≤ 5 * X ^ 2 := by
    have h_each : ∀ s ∈ List.range d, (ys.getD s ⟨[]⟩).gates.length ≤ 3 * n + 2 := by
      intro s hs
      have hsB : s < B.length := List.mem_range.1 hs
      have hsd : s < ys.length := by simpa [ys] using hsB
      rw [List.getD_eq_getElem _ _ hsd, List.getElem_map]
      have hsp := blockProdAtSLP_spec.{0} n c₀ (B[s]'hsB)
      have hb := hBlen _ (List.getElem_mem hsB)
      omega
    have hs1 : ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum ≤ d * (3 * n + 2) := by
      refine (List.sum_le_length_nsmul _ (3 * n + 2) fun v hv => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv; exact h_each s hs).trans (by simp)
    have hm1 : d * (3 * n + 2) ≤ X * (5 * X) := Nat.mul_le_mul hd_X (by omega)
    exact hs1.trans (hm1.trans (by nlinarith))
  have hys_cb : ((List.range d).map fun s => ((ys.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum ≤
      12 * X ^ 2 := by
    have h_each : ∀ s ∈ List.range d, ((ys.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum ≤ 4 * X + 4 := by
      intro s hs
      have hsB : s < B.length := List.mem_range.1 hs
      have hsd : s < ys.length := by simpa [ys] using hsB
      rw [List.getD_eq_getElem _ _ hsd, List.getElem_map]
      have hsp := blockProdAtSLP_spec.{0} n c₀ (B[s]'hsB)
      have hb := hBlen _ (List.getElem_mem hsB)
      have hsz_def : (blockProdAtSLP n c₀ (B[s]'hsB)).size =
          (blockProdAtSLP n c₀ (B[s]'hsB)).gates.length +
          ((blockProdAtSLP n c₀ (B[s]'hsB)).gates.map SLPGate.constBits).sum := rfl
      have hsz_eq := hsp.2.2.2.2
      have hgl_eq := hsp.2.2.1
      have hb1 : bitLen (1 : ℤ) = 2 := by unfold bitLen; simp
      omega
    have hs1 : ((List.range d).map fun s => ((ys.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum ≤
        d * (4 * X + 4) := by
      refine (List.sum_le_length_nsmul _ (4 * X + 4) fun v hv => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv; exact h_each s hs).trans (by simp)
    have hm1 : d * (4 * X + 4) ≤ X * (6 * X) := Nat.mul_le_mul hd_X (by omega)
    exact hs1.trans (hm1.trans (by nlinarith))
  have hys_deg : ((List.range d).map fun s => (ys.getD s ⟨[]⟩).deg).foldr max 1 ≤ 3 * X := by
    have h_each : ∀ s ∈ List.range d, (ys.getD s ⟨[]⟩).deg ≤ 3 * X := by
      intro s hs
      have hsB : s < B.length := List.mem_range.1 hs
      have hsd : s < ys.length := by simpa [ys] using hsB
      rw [List.getD_eq_getElem _ _ hsd, List.getElem_map]
      have hsp := blockProdAtSLP_spec.{0} n c₀ (B[s]'hsB)
      have hb := hBlen _ (List.getElem_mem hsB)
      omega
    have hfold : ∀ l : List ℕ, (∀ v ∈ l, v ≤ 3 * X) → l.foldr max 1 ≤ 3 * X := by
      intro l; induction l with
      | nil => intro _; simp; omega
      | cons v vs ih => intro hv; exact max_le (hv v List.mem_cons_self) (ih fun w hw => hv w (List.mem_cons_of_mem _ hw))
    exact hfold _ fun v hv => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv; exact h_each s hs
  have hH := hornerPtsSLP_spec.{0} (List.finRange d) c₁
  have hH_sz : H.size ≤ 6 * d + bitLen c₁ + 4 := by
    have hs : (hornerPtsSLP d (List.finRange d) c₁).size =
        3 * (List.finRange d).length + 2 + bitLen c₁ + bitLen 0 := hH.2.2.2.2.1
    have hb0 : bitLen (0 : ℤ) = 1 := by unfold bitLen; simp
    rw [List.length_finRange, hb0] at hs
    change H.size = 3 * d + 2 + bitLen c₁ + 1 at hs
    omega
  have hH_deg : H.deg ≤ 2 * d + 1 := by
    simpa [H, List.length_finRange] using hH.2.2.2.1
  have hm := composeSLPs_measure_le ys H
  have h_s : (composeSLPs ys H).size ≤ 28 * X ^ 2 := by
    have hms := hm.2.2.1
    have hH_s : H.size ≤ 13 * X := by omega
    have h13_sq : 3 + 13 * X + 2 ≤ 11 * X ^ 2 := by nlinarith
    dsimp only [ys, H, d] at hys_g hys_cb hms hH_s ⊢
    omega
  have h_d : (composeSLPs ys H).deg ≤ 12 * X ^ 2 := by
    have hmd := hm.2.2.2
    have hmul_d : H.deg * (((List.range d).map fun s => (ys.getD s ⟨[]⟩).deg).foldr max 1 + 1) ≤
        (3 * X) * (3 * X + 1) := Nat.mul_le_mul (hH_deg.trans (by omega)) (by omega)
    have h9 : (3 * X) * (3 * X + 1) ≤ 12 * X ^ 2 := by nlinarith
    have h3X : 3 * X ≤ 12 * X ^ 2 := by nlinarith
    dsimp only [ys, H, d] at hys_deg hmd hmul_d ⊢
    exact hmd.trans (max_le (hys_deg.trans h3X) (hmul_d.trans h9))
  omega

end GaloisGroups.E2E.Primitive
