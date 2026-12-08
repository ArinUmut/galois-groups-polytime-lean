import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotients
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPAux
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPLift

/-!
# Finding Index-`m` Subgroups with Alternating Socle (`SubgroupInvSLPCands`)

Enumerates up to `r` conjugacy representatives `AltIndexMCand r m` of all index-`m`
subgroups `K₁ ≤ H = ⟨hGens⟩ ≤ Perm (Fin r)` (`5 ≤ m`) satisfying
`H / Core_H(K₁) ∈ {A_m, S_m}` (unconditional, CFSG-free), in time
`2 ^ (O(r)) * poly(r, m, |hGens|)`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.SimpleQuotients
open scoped commutatorElement

/-! ## 1. `AltIndexMCand` and Computable Enumeration -/

section Defs

/-- Candidate index-`m` subgroup `⟨subGens⟩ ≤ H` with `H / ⟨quot.kerGens⟩ ∈ {A_m, S_m}`. -/
structure AltIndexMCand (r m : ℕ) where
  quot : SymQuotCand r m
  subGens : List (Perm (Fin r))

/-- Validity predicate for `AltIndexMCand r m` on `H = genGroup hGens`. -/
def AltIndexMCand.Valid {r m : ℕ} (hGens : List (Perm (Fin r))) (cand : AltIndexMCand r m) :
    Prop :=
  cand.quot.Valid hGens ∧
  cand.subGens.length ≤ r * r ∧
  genGroup cand.quot.kerGens ≤ genGroup cand.subGens ∧
  genGroup cand.subGens ≤ genGroup hGens ∧
  (genGroup cand.subGens).relIndex (genGroup hGens) = m

/-- Build the point-stabilizer index-`m` candidate `φ⁻¹(φ.range ⊓ Stab(0))` from `sym`. -/
def ptStabCandFromSymP (r m : ℕ) (sym : SymQuotCand r m) : GProg (AltIndexMCand r m) := do
  if hm : 5 ≤ m then
    let ptStab ← pointStabChainP (r + m) sym.diagGens [Fin.natAdd r ⟨0, by omega⟩]
    let ptGens ← simsReduceP (ptStab.map (fstPerm r m))
    pure ⟨sym, ptGens⟩
  else
    pure ⟨sym, []⟩

#assert_computable GaloisGroups.E2E.Primitive.ptStabCandFromSymP

/-- Build the `PGL_2(5)`-type index-`6` candidate `φ⁻¹(φ.range ⊓ pgl25Perm)` for `m = 6`. -/
def pgl25CandFromSym6P (r : ℕ) (sym : SymQuotCand r 6) : GProg (AltIndexMCand r 6) := do
  let swapped := sym.diagGens.map (@pairSwapPerm r 6)
  let isAltOnly := (sym.diagGens.map (sndPerm r 6)).all fun g => Equiv.Perm.sign g == 1
  let tgtGens := if isAltOnly then [g5_6, r0_6, w0_6] else [g5_6, r0_6, w0_6, tPGL_6]
  let lifts ← siftLeftListP 6 r swapped tgtGens
  let pglGens ← simsReduceP (lifts ++ sym.kerGens)
  pure ⟨sym, pglGens⟩

#assert_computable GaloisGroups.E2E.Primitive.pgl25CandFromSym6P

private def castSymCand {r a b : ℕ} (h : a = b) (s : SymQuotCand r a) : SymQuotCand r b := h ▸ s

private def castAltCand {r a b : ℕ} (h : a = b) (c : AltIndexMCand r a) : AltIndexMCand r b := h ▸ c

/-- Enumerate conjugacy-class candidates (`≤ 2`) attached to one `SymQuotCand r m`. -/
def candsFromSymQuotP (r m : ℕ) (sym : SymQuotCand r m) : GProg (List (AltIndexMCand r m)) := do
  let c1 ← ptStabCandFromSymP r m sym
  if h6 : m = 6 then
    let c2 ← pgl25CandFromSym6P r (castSymCand h6 sym)
    pure [c1, castAltCand h6.symm c2]
  else
    pure [c1]

#assert_computable GaloisGroups.E2E.Primitive.candsFromSymQuotP

/-- Enumerate at most `r` representatives of all index-`m` subgroups `K₁ ≤ H = ⟨hGens⟩`
with `H / Core_H(K₁) ∈ {A_m, S_m}` (`5 ≤ m`). -/
def findAltIndexMSubgroupsP (r m : ℕ) (hGens : List (Perm (Fin r))) :
    GProg (List (AltIndexMCand r m)) := do
  if _hm : 5 ≤ m then
    let reds ← simsReduceP hGens
    let gGens ← perfCorePtsP r reds
    let subCands ← findSimpleQuotientsP r gGens (.alt m)
    let symOpts ← subCands.mapM (liftAltQuotToSymP r m reds gGens)
    let syms := symOpts.filterMap id
    let nested ← syms.mapM (candsFromSymQuotP r m)
    pure nested.flatten
  else
    pure []

#assert_computable GaloisGroups.E2E.Primitive.findAltIndexMSubgroupsP

end Defs

/-! ## 2. Homomorphism Extraction & RelIndex Helpers -/

section Helpers

private lemma fstPerm_mem_genGroup'' {a b : ℕ} {dg : List (Perm (Fin (a + b)))}
    (hStab : ∀ p ∈ dg, PairStableElt a b p) {p : Perm (Fin (a + b))} (hp : p ∈ genGroup dg) :
    fstPerm a b p ∈ genGroup (dg.map (fstPerm a b)) := by
  unfold genGroup at hp
  induction hp using Subgroup.closure_induction with
  | mem x hx => exact mem_genGroup_of_mem (List.mem_map_of_mem hx)
  | one => rw [fstPerm_one]; exact (genGroup _).one_mem
  | mul x y hx hy ihx ihy =>
    rw [fstPerm_mul (pairStableElt_genGroup hStab x hx) (pairStableElt_genGroup hStab y hy)]
    exact (genGroup _).mul_mem ihx ihy
  | inv x hx ihx =>
    rw [fstPerm_inv (pairStableElt_genGroup hStab x hx)]
    exact (genGroup _).inv_mem ihx

private lemma sndPerm_mem_genGroup'' {a b : ℕ} {dg : List (Perm (Fin (a + b)))}
    (hStab : ∀ p ∈ dg, PairStableElt a b p) {p : Perm (Fin (a + b))} (hp : p ∈ genGroup dg) :
    sndPerm a b p ∈ genGroup (dg.map (sndPerm a b)) := by
  unfold genGroup at hp
  induction hp using Subgroup.closure_induction with
  | mem x hx => exact mem_genGroup_of_mem (List.mem_map_of_mem hx)
  | one => rw [sndPerm_one]; exact (genGroup _).one_mem
  | mul x y hx hy ihx ihy =>
    rw [sndPerm_mul (pairStableElt_genGroup hStab x hx) (pairStableElt_genGroup hStab y hy)]
    exact (genGroup _).mul_mem ihx ihy
  | inv x hx ihx =>
    rw [sndPerm_inv (pairStableElt_genGroup hStab x hx)]
    exact (genGroup _).inv_mem ihx

private lemma symQuotCand_valid_congr {r m : ℕ} {g₁ g₂ : List (Perm (Fin r))}
    (heq : genGroup g₁ = genGroup g₂) {sym : SymQuotCand r m}
    (hv : sym.Valid g₁) : sym.Valid g₂ := by
  rcases hv with ⟨h5, hlen, hkle, hnorm, hstab, hfst, hgraph, hker, hq, halt⟩
  refine ⟨h5, hlen, heq ▸ hkle, ?_, hstab, heq ▸ hfst, hgraph, hker, ?_, halt⟩
  · intro h hh k hk; rw [← heq] at hh; exact hnorm h hh k hk
  · intro h hh; rw [← heq] at hh; exact hq h hh

private noncomputable def symQuotHom {r m : ℕ} {hGens : List (Perm (Fin r))}
    {sym : SymQuotCand r m} (hv : sym.Valid hGens) :
    genGroup hGens →* Perm (Fin m) :=
  let ψFun : genGroup hGens → Perm (Fin m) := fun h =>
    Classical.choose (hv.2.2.2.2.2.2.2.2.1 h.1 h.2)
  have hψ : ∀ h : genGroup hGens, pairPerm h.1 (ψFun h) ∈ genGroup sym.diagGens ∧
      (ψFun h = 1 ↔ h.1 ∈ genGroup sym.kerGens) :=
    fun h => Classical.choose_spec (hv.2.2.2.2.2.2.2.2.1 h.1 h.2)
  { toFun := ψFun
    map_one' := by
      have h1 := (hψ 1).1
      have hsnd := hv.2.2.2.2.2.2.1 (pairPerm (1 : Perm (Fin r)) (ψFun 1)) h1
        (fstPerm_pairPerm 1 (ψFun 1))
      rwa [sndPerm_pairPerm] at hsnd
    map_mul' := fun h₁ h₂ => by
      have hmul : pairPerm (h₁ * h₂).1 (ψFun h₁ * ψFun h₂) ∈ genGroup sym.diagGens := by
        change pairPerm (h₁.1 * h₂.1) (ψFun h₁ * ψFun h₂) ∈ genGroup sym.diagGens
        rw [pairPerm_mul]
        exact (genGroup sym.diagGens).mul_mem (hψ h₁).1 (hψ h₂).1
      have hdiff : (pairPerm (h₁ * h₂).1 (ψFun (h₁ * h₂)))⁻¹ *
          pairPerm (h₁ * h₂).1 (ψFun h₁ * ψFun h₂) ∈ genGroup sym.diagGens :=
        (genGroup sym.diagGens).mul_mem ((genGroup sym.diagGens).inv_mem (hψ (h₁ * h₂)).1) hmul
      have hfst : fstPerm r m ((pairPerm (h₁ * h₂).1 (ψFun (h₁ * h₂)))⁻¹ *
          pairPerm (h₁ * h₂).1 (ψFun h₁ * ψFun h₂)) = 1 := by
        rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
          fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, fstPerm_pairPerm, inv_mul_cancel]
      have hsnd := hv.2.2.2.2.2.2.1 _ hdiff hfst
      rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
        sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm, sndPerm_pairPerm] at hsnd
      exact inv_mul_eq_one.1 hsnd }

private lemma symQuotHom_spec {r m : ℕ} {hGens : List (Perm (Fin r))}
    {sym : SymQuotCand r m} (hv : sym.Valid hGens) (h : genGroup hGens) :
    pairPerm h.1 (symQuotHom hv h) ∈ genGroup sym.diagGens ∧
      (symQuotHom hv h = 1 ↔ h.1 ∈ genGroup sym.kerGens) :=
  Classical.choose_spec (hv.2.2.2.2.2.2.2.2.1 h.1 h.2)

private lemma symQuotHom_eq_of_pairPerm {r m : ℕ} {hGens : List (Perm (Fin r))}
    {sym : SymQuotCand r m} (hv : sym.Valid hGens) {h : Perm (Fin r)} (hh : h ∈ genGroup hGens)
    {q : Perm (Fin m)} (hq : pairPerm h q ∈ genGroup sym.diagGens) :
    symQuotHom hv ⟨h, hh⟩ = q := by
  have h1 := (symQuotHom_spec hv ⟨h, hh⟩).1
  have hdiff : (pairPerm h (symQuotHom hv ⟨h, hh⟩))⁻¹ * pairPerm h q ∈ genGroup sym.diagGens :=
    (genGroup sym.diagGens).mul_mem ((genGroup sym.diagGens).inv_mem h1) hq
  have hfst : fstPerm r m ((pairPerm h (symQuotHom hv ⟨h, hh⟩))⁻¹ * pairPerm h q) = 1 := by
    rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
      fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, fstPerm_pairPerm, inv_mul_cancel]
  have hsnd := hv.2.2.2.2.2.2.1 _ hdiff hfst
  rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
    sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm, sndPerm_pairPerm] at hsnd
  exact inv_mul_eq_one.1 hsnd

private lemma symQuotHom_range {r m : ℕ} {hGens : List (Perm (Fin r))}
    {sym : SymQuotCand r m} (hv : sym.Valid hGens) :
    (symQuotHom hv).range = genGroup (sym.diagGens.map (sndPerm r m)) := by
  apply le_antisymm
  · rintro y ⟨h, rfl⟩
    have hp := (symQuotHom_spec hv h).1
    simpa [sndPerm_pairPerm] using sndPerm_mem_genGroup'' hv.2.2.2.2.1 hp
  · rw [genGroup_le_iff]
    intro y hy
    rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩
    have hp_s := hv.2.2.2.2.1 p hp
    have hfst : fstPerm r m p ∈ genGroup hGens := by
      rw [← hv.2.2.2.2.2.1]
      exact mem_genGroup_of_mem (List.mem_map_of_mem hp)
    have hpair : pairPerm (fstPerm r m p) (sndPerm r m p) ∈ genGroup sym.diagGens := by
      rw [pairPerm_fst_snd_eq hp_s]
      exact mem_genGroup_of_mem hp
    exact ⟨⟨fstPerm r m p, hfst⟩, symQuotHom_eq_of_pairPerm hv hfst hpair⟩

private lemma symQuotHom_ker_map {r m : ℕ} {hGens : List (Perm (Fin r))}
    {sym : SymQuotCand r m} (hv : sym.Valid hGens) :
    (symQuotHom hv).ker.map (genGroup hGens).subtype = genGroup sym.kerGens := by
  ext h
  rw [Subgroup.mem_map]
  simp only [Subgroup.coe_subtype, MonoidHom.mem_ker]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (symQuotHom_spec hv x).2.1 hx
  · intro hk
    refine ⟨⟨h, hv.2.2.1 hk⟩, (symQuotHom_spec hv ⟨h, hv.2.2.1 hk⟩).2.2 hk, rfl⟩

private lemma relIndex_comap_subgroup {r m : ℕ} {H : Subgroup (Perm (Fin r))}
    (ψ : H →* Perm (Fin m)) {U : Subgroup (Perm (Fin m))} :
    ((U.comap ψ).map H.subtype).relIndex H = (U ⊓ ψ.range).relIndex ψ.range := by
  have hsub_eq : ((U.comap ψ).map H.subtype).subgroupOf H = U.comap ψ := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_comap]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← Subtype.ext hyx], fun hx => ⟨x, hx, rfl⟩⟩
  let f : H ⧸ U.comap ψ → ψ.range ⧸ (U ⊓ ψ.range).subgroupOf ψ.range :=
    Quotient.lift (fun h : H => QuotientGroup.mk ⟨ψ h, h, rfl⟩) fun h₁ h₂ hr => by
      replace hr : h₁⁻¹ * h₂ ∈ U.comap ψ := QuotientGroup.leftRel_apply.1 hr
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      refine ⟨?_, ?_⟩
      · change ((⟨ψ h₁, h₁, rfl⟩ : ψ.range)⁻¹ * ⟨ψ h₂, h₂, rfl⟩).1 ∈ U
        simpa [map_mul, map_inv] using hr
      · exact ((⟨ψ h₁, h₁, rfl⟩ : ψ.range)⁻¹ * ⟨ψ h₂, h₂, rfl⟩).2
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
    · induction q₁ using Quotient.inductionOn' with | _ h₁ =>
      induction q₂ using Quotient.inductionOn' with | _ h₂ =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      dsimp only [f] at h
      have hq : ((⟨ψ h₁, h₁, rfl⟩ : ψ.range)⁻¹ * ⟨ψ h₂, h₂, rfl⟩).1 ∈ U ⊓ ψ.range :=
        (@QuotientGroup.eq ↥ψ.range _ ((U ⊓ ψ.range).subgroupOf ψ.range)
          ⟨ψ h₁, h₁, rfl⟩ ⟨ψ h₂, h₂, rfl⟩).1 h
      simpa [Subgroup.mem_comap, map_mul, map_inv] using hq.1
    · induction q using Quotient.inductionOn' with | _ y =>
      rcases y.2 with ⟨h, hh⟩
      refine ⟨QuotientGroup.mk h, ?_⟩
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      have heq : (⟨ψ h, h, rfl⟩ : ψ.range)⁻¹ * y = 1 := Subtype.ext (by simp [hh])
      rw [heq]
      exact ((U ⊓ ψ.range).subgroupOf ψ.range).one_mem
  have hcard := Nat.card_congr (Equiv.ofBijective f hf_bij)
  change ((U.comap ψ).map H.subtype).relIndex H = (U ⊓ ψ.range).relIndex ψ.range
  rw [Subgroup.relIndex, hsub_eq]
  exact hcard

private lemma pointStab_relIndex_giant {m : ℕ} (hm : 3 ≤ m) {G : Subgroup (Perm (Fin m))}
    (hAG : alternatingGroup (Fin m) ≤ G) (x₀ : Fin m) :
    (permPointStab m x₀ ⊓ G).relIndex G = m := by
  let S := (permPointStab m x₀ ⊓ G).subgroupOf G
  let f : G ⧸ S → Fin m :=
    Quotient.lift (fun g : G => g.1 x₀) fun g₁ g₂ hr => by
      replace hr : g₁⁻¹ * g₂ ∈ S := QuotientGroup.leftRel_apply.1 hr
      have hfix : (g₁.1⁻¹ * g₂.1) x₀ = x₀ := hr.1
      rw [Perm.mul_apply] at hfix
      have h1 := congrArg g₁.1 hfix
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h1
      exact h1.symm
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h => ?_, fun y => ?_⟩
    · induction q₁ using Quotient.inductionOn' with | _ g₁ =>
      induction q₂ using Quotient.inductionOn' with | _ g₂ =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      refine ⟨?_, (g₁⁻¹ * g₂).2⟩
      change (g₁.1⁻¹ * g₂.1) x₀ = x₀
      rw [Perm.mul_apply]
      exact g₁.1.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]; exact h.symm)
    · obtain ⟨g, hgA, hgx⟩ := alt_trans_pair hm x₀ y
      exact ⟨QuotientGroup.mk ⟨g, hAG hgA⟩, hgx⟩
  have heq := Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [Nat.card_fin] at heq
  exact heq

private lemma pgl25_relIndex_giant {G : Subgroup (Perm (Fin 6))}
    (hAG : alternatingGroup (Fin 6) ≤ G) :
    (pgl25Perm ⊓ G).relIndex G = 6 := by
  rcases alt_le_subgroup_cases (by decide : 2 ≤ 6) hAG with rfl | rfl
  · rw [pgl25Perm_inter_alt]
    let e : alternatingGroup (Fin 6) ⧸ psl25Alt →
        alternatingGroup (Fin 6) ⧸ (psl25Perm.subgroupOf (alternatingGroup (Fin 6))) :=
      Quotient.lift (fun g => QuotientGroup.mk g) fun g₁ g₂ hr => by
        replace hr : g₁⁻¹ * g₂ ∈ psl25Alt := QuotientGroup.leftRel_apply.1 hr
        exact Quotient.sound' (QuotientGroup.leftRel_apply.2 hr)
    have he_bij : Function.Bijective e := by
      refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
      · induction q₁ using Quotient.inductionOn' with | _ g₁ =>
        induction q₂ using Quotient.inductionOn' with | _ g₂ =>
        exact Quotient.sound' (QuotientGroup.leftRel_apply.2 (QuotientGroup.eq.1 h))
      · induction q using Quotient.inductionOn' with | _ g =>
        exact ⟨QuotientGroup.mk g, rfl⟩
    have hidx := Nat.card_congr (Equiv.ofBijective e he_bij)
    change psl25Alt.index = psl25Perm.relIndex (alternatingGroup (Fin 6)) at hidx
    rw [index_psl25Alt] at hidx
    exact hidx.symm
  · rw [inf_top_eq]
    have hrel_top : pgl25Perm.relIndex (⊤ : Subgroup (Perm (Fin 6))) = pgl25Perm.index := by
      let e : (⊤ : Subgroup (Perm (Fin 6))) ⧸ (pgl25Perm.subgroupOf ⊤) → Perm (Fin 6) ⧸ pgl25Perm :=
        Quotient.lift (fun x => QuotientGroup.mk x.1) fun x₁ x₂ hr => by
          replace hr : x₁⁻¹ * x₂ ∈ pgl25Perm.subgroupOf ⊤ := QuotientGroup.leftRel_apply.1 hr
          exact Quotient.sound' (QuotientGroup.leftRel_apply.2 hr)
      have he_bij : Function.Bijective e := by
        refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
        · induction q₁ using Quotient.inductionOn' with | _ x₁ =>
          induction q₂ using Quotient.inductionOn' with | _ x₂ =>
          dsimp only [e] at h
          exact Quotient.sound' (QuotientGroup.leftRel_apply.2
            ((@QuotientGroup.eq (Perm (Fin 6)) _ pgl25Perm x₁.1 x₂.1).1 h))
        · induction q using Quotient.inductionOn' with | _ x =>
          exact ⟨QuotientGroup.mk ⟨x, Subgroup.mem_top _⟩, rfl⟩
      exact Nat.card_congr (Equiv.ofBijective e he_bij)
    rw [hrel_top]
    have hm := Subgroup.index_mul_card pgl25Perm
    have hP : Nat.card (Perm (Fin 6)) = 720 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    rw [hP, card_pgl25Perm] at hm
    omega

end Helpers

/-! ## 3. Candidate Builder Specs & Soundness (`findAltIndexMSubgroupsP_sound`) -/

section Soundness

private lemma ptStabCandFromSymP_spec (O : GOracle) {r m : ℕ}
    {hGens : List (Perm (Fin r))} {sym : SymQuotCand r m} (hv : sym.Valid hGens) :
    let cand := (ptStabCandFromSymP r m sym).run O
    cand.Valid hGens ∧
    genGroup cand.subGens =
      ((permPointStab m ⟨0, by have := hv.1; omega⟩).comap (symQuotHom hv)).map
        (genGroup hGens).subtype := by
  intro cand
  have hm : 5 ≤ m := hv.1
  set ψ := symQuotHom hv
  set ptStab := (pointStabChainP (r + m) sym.diagGens [Fin.natAdd r ⟨0, by omega⟩]).run O
  set ptGens := (simsReduceP (ptStab.map (fstPerm r m))).run O
  have hcand_eq : cand = ⟨sym, ptGens⟩ := by
    dsimp only [cand, ptStabCandFromSymP]
    rw [dite_eq_left hm, Prog.run_bind, Prog.run_bind, Prog.run_pure']
  have hpt_spec := pointStabChainP_spec O (r + m) sym.diagGens [Fin.natAdd r ⟨0, by omega⟩]
  have hsims := simsReduceP_spec O (ptStab.map (fstPerm r m))
  have hpt_eq : genGroup ptGens = genGroup (ptStab.map (fstPerm r m)) := by
    simpa [ptGens, run_simsReduceP] using hsims.1
  have hpt_stab : ∀ p ∈ ptStab, PairStableElt r m p := fun p hp => by
    have hpk : p ∈ genGroup ptStab := mem_genGroup_of_mem hp
    change p ∈ genGroup ((pointStabChainP (r + m) sym.diagGens
      [Fin.natAdd r ⟨0, by omega⟩]).run O) at hpk
    rw [hpt_spec.1] at hpk
    exact pairStableElt_genGroup hv.2.2.2.2.1 p hpk.1
  have hsub_eq : genGroup ptGens =
      ((permPointStab m ⟨0, by omega⟩).comap ψ).map (genGroup hGens).subtype := by
    ext h
    rw [hpt_eq, Subgroup.mem_map]
    simp only [Subgroup.coe_subtype, Subgroup.mem_comap]
    constructor
    · intro hh
      have hex : ∀ w ∈ genGroup (ptStab.map (fstPerm r m)),
          ∃ p ∈ genGroup ptStab, fstPerm r m p = w := by
        intro w hw
        unfold genGroup at hw
        induction hw using Subgroup.closure_induction with
        | mem x hx =>
          rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
          exact ⟨p, mem_genGroup_of_mem hp, rfl⟩
        | one => exact ⟨1, (genGroup _).one_mem, fstPerm_one r m⟩
        | mul a b _ _ iha ihb =>
          obtain ⟨pa, hpa, rfl⟩ := iha
          obtain ⟨pb, hpb, rfl⟩ := ihb
          exact ⟨pa * pb, (genGroup _).mul_mem hpa hpb,
            fstPerm_mul (pairStableElt_genGroup hpt_stab pa hpa)
              (pairStableElt_genGroup hpt_stab pb hpb)⟩
        | inv a _ iha =>
          obtain ⟨pa, hpa, rfl⟩ := iha
          exact ⟨pa⁻¹, (genGroup _).inv_mem hpa,
            fstPerm_inv (pairStableElt_genGroup hpt_stab pa hpa)⟩
      obtain ⟨p, hp_st, hp_fst⟩ := hex h hh
      change p ∈ genGroup ((pointStabChainP (r + m) sym.diagGens
        [Fin.natAdd r ⟨0, by omega⟩]).run O) at hp_st
      rw [hpt_spec.1] at hp_st
      have hp_s := pairStableElt_genGroup hv.2.2.2.2.1 p hp_st.1
      have hhH : h ∈ genGroup hGens := by
        rw [← hp_fst, ← hv.2.2.2.2.2.1]
        exact fstPerm_mem_genGroup'' hv.2.2.2.2.1 hp_st.1
      have hpair : pairPerm h (sndPerm r m p) ∈ genGroup sym.diagGens := by
        rw [← hp_fst, pairPerm_fst_snd_eq hp_s]
        exact hp_st.1
      refine ⟨⟨h, hhH⟩, ?_, rfl⟩
      rw [symQuotHom_eq_of_pairPerm hv hhH hpair]
      have hfix : p (Fin.natAdd r ⟨0, by omega⟩) = Fin.natAdd r ⟨0, by omega⟩ := by
        have := Subgroup.mem_iInf.1 hp_st.2 (Fin.natAdd r ⟨0, by omega⟩)
        exact Subgroup.mem_iInf.1 this List.mem_cons_self
      have h0 := congrFun (congrArg DFunLike.coe (pairPerm_fst_snd_eq hp_s))
        (Fin.natAdd r (⟨0, by omega⟩ : Fin m))
      rw [pairPerm_natAdd, hfix] at h0
      exact Fin.ext (by
        have h0v := congrArg Fin.val h0
        simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at h0v
        exact h0v)
    · rintro ⟨⟨h', hhH⟩, hfix, rfl⟩
      have hp_diag := (symQuotHom_spec hv ⟨h', hhH⟩).1
      have hp_inf : pairPerm h' (ψ ⟨h', hhH⟩) ∈
          ⨅ b ∈ [Fin.natAdd r (⟨0, by omega⟩ : Fin m)], MulAction.stabilizer (Perm (Fin (r + m))) b := by
        rw [Subgroup.mem_iInf]
        intro b
        rw [Subgroup.mem_iInf]
        intro hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        change pairPerm h' (ψ ⟨h', hhH⟩) (Fin.natAdd r ⟨0, by omega⟩) = Fin.natAdd r ⟨0, by omega⟩
        rw [pairPerm_natAdd]
        exact congrArg (Fin.natAdd r) hfix
      have hp_st : pairPerm h' (ψ ⟨h', hhH⟩) ∈ genGroup ptStab := by
        change pairPerm h' (ψ ⟨h', hhH⟩) ∈
          genGroup ((pointStabChainP (r + m) sym.diagGens [Fin.natAdd r ⟨0, by omega⟩]).run O)
        rw [hpt_spec.1]
        exact ⟨hp_diag, hp_inf⟩
      change h' ∈ genGroup (ptStab.map (fstPerm r m))
      rw [← fstPerm_pairPerm h' (ψ ⟨h', hhH⟩)]
      exact fstPerm_mem_genGroup'' hpt_stab hp_st
  rw [hcand_eq]
  refine ⟨⟨hv, hsims.2, ?_, ?_, ?_⟩, hsub_eq⟩
  · rw [hsub_eq, ← symQuotHom_ker_map hv]
    rintro h ⟨x, hx1, rfl⟩
    refine ⟨x, ?_, rfl⟩
    change ψ x ∈ permPointStab m ⟨0, by omega⟩
    have hx1' : ψ x = 1 := hx1
    rw [hx1']
    exact (permPointStab m ⟨0, by omega⟩).one_mem
  · rw [hsub_eq]
    rintro h ⟨x, _, rfl⟩
    exact x.2
  · rw [hsub_eq, relIndex_comap_subgroup]
    have hψ_alt : alternatingGroup (Fin m) ≤ ψ.range := by
      rw [symQuotHom_range hv]
      exact hv.2.2.2.2.2.2.2.2.2
    exact pointStab_relIndex_giant (by omega : 3 ≤ m) hψ_alt ⟨0, by omega⟩

private lemma pairSwapPerm_mem_genGroup_iff {r : ℕ} {dg : List (Perm (Fin (r + 6)))}
    (p : Perm (Fin (r + 6))) :
    pairSwapPerm p ∈ genGroup (dg.map (@pairSwapPerm r 6)) ↔ p ∈ genGroup dg := by
  let e : Perm (Fin (r + 6)) ≃* Perm (Fin (6 + r)) :=
    { toFun := @pairSwapPerm r 6
      invFun := Equiv.permCongr
        ((finSumFinEquiv.symm.trans (Equiv.sumComm (Fin r) (Fin 6))).trans finSumFinEquiv).symm
      left_inv := fun q => by
        simp [pairSwapPerm]
        ext x; simp
      right_inv := fun q => by
        simp [pairSwapPerm]
        ext x; simp
      map_mul' := fun q₁ q₂ => by
        simp [pairSwapPerm, Equiv.permCongr_mul] }
  change e p ∈ Subgroup.closure {g | g ∈ dg.map e} ↔ p ∈ Subgroup.closure {g | g ∈ dg}
  have hmap : Subgroup.closure {g | g ∈ dg.map e} = (Subgroup.closure {g | g ∈ dg}).map e.toMonoidHom := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro y hy
      rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
      exact ⟨x, Subgroup.subset_closure hx, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      induction hx using Subgroup.closure_induction with
      | mem z hz => exact Subgroup.subset_closure (List.mem_map_of_mem hz)
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul a b _ _ iha ihb => rw [map_mul]; exact Subgroup.mul_mem _ iha ihb
      | inv a _ iha => rw [map_inv]; exact Subgroup.inv_mem _ iha
  rw [hmap]
  constructor
  · rintro ⟨x, hx, hxe⟩
    rwa [← e.injective hxe]
  · intro hp
    exact ⟨p, hp, rfl⟩

private lemma pgl25CandFromSym6P_spec (O : GOracle) {r : ℕ}
    {hGens : List (Perm (Fin r))} {sym : SymQuotCand r 6} (hv : sym.Valid hGens) :
    let cand := (pgl25CandFromSym6P r sym).run O
    cand.Valid hGens ∧
    genGroup cand.subGens = (pgl25Perm.comap (symQuotHom hv)).map (genGroup hGens).subtype := by
  intro cand
  set ψ := symQuotHom hv
  let swapped := sym.diagGens.map (@pairSwapPerm r 6)
  let isAltOnly := (sym.diagGens.map (sndPerm r 6)).all fun g => Equiv.Perm.sign g == 1
  let tgtGens := if isAltOnly then [g5_6, r0_6, w0_6] else [g5_6, r0_6, w0_6, tPGL_6]
  set lifts := (siftLeftListP 6 r swapped tgtGens).run O
  set pglGens := (simsReduceP (lifts ++ sym.kerGens)).run O
  have hcand_eq : cand = ⟨sym, pglGens⟩ := by
    dsimp only [cand, pgl25CandFromSym6P]
    rw [Prog.run_bind, Prog.run_bind, Prog.run_pure']
  have hψ_alt : alternatingGroup (Fin 6) ≤ ψ.range := by
    rw [symQuotHom_range hv]
    exact hv.2.2.2.2.2.2.2.2.2
  have hψ_range_eq : ψ.range = alternatingGroup (Fin 6) ∨ ψ.range = ⊤ :=
    alt_le_subgroup_cases (by decide : 2 ≤ 6) hψ_alt
  have htgt_mem : ∀ u ∈ tgtGens, u ∈ ψ.range := by
    by_cases halt : isAltOnly = true
    · have hle_alt : ψ.range ≤ alternatingGroup (Fin 6) := by
        rw [symQuotHom_range hv, genGroup_le_iff]
        intro s hs
        have hchk := List.all_eq_true.1 halt s hs
        rw [beq_iff_eq] at hchk
        exact Equiv.Perm.mem_alternatingGroup.2 hchk
      have htgt_eq : tgtGens = [g5_6, r0_6, w0_6] := ite_eq_left halt
      intro u hu
      rw [htgt_eq] at hu
      apply hψ_alt
      exact psl25Perm_le_alt (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact g5_6_mem_psl25Perm
        · exact r0_6_mem_psl25Perm
        · exact w0_6_mem_psl25Perm)
    · have htop : ψ.range = ⊤ := by
        rcases hψ_range_eq with hA | hT
        · exfalso
          apply halt
          rw [List.all_eq_true]
          intro s hs
          have hs_mem : s ∈ ψ.range := by
            rw [symQuotHom_range hv]
            exact mem_genGroup_of_mem hs
          rw [hA] at hs_mem
          rw [beq_iff_eq]
          exact Equiv.Perm.mem_alternatingGroup.1 hs_mem
        · exact hT
      intro u _
      rw [htop]
      exact Subgroup.mem_top _
  have htgt_gen : genGroup tgtGens = pgl25Perm ⊓ ψ.range := by
    by_cases halt : isAltOnly = true
    · have hle_alt : ψ.range ≤ alternatingGroup (Fin 6) := by
        rw [symQuotHom_range hv, genGroup_le_iff]
        intro s hs
        have hchk := List.all_eq_true.1 halt s hs
        rw [beq_iff_eq] at hchk
        exact Equiv.Perm.mem_alternatingGroup.2 hchk
      have hψ_A : ψ.range = alternatingGroup (Fin 6) := le_antisymm hle_alt hψ_alt
      have htgt_eq : tgtGens = [g5_6, r0_6, w0_6] := ite_eq_left halt
      rw [htgt_eq, hψ_A, pgl25Perm_inter_alt]
      apply le_antisymm
      · rw [genGroup_le_iff]
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact g5_6_mem_psl25Perm
        · exact r0_6_mem_psl25Perm
        · exact w0_6_mem_psl25Perm
      · rw [psl25Perm, Subgroup.closure_le]
        intro u hu
        apply mem_genGroup_of_mem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact hu
    · have htop : ψ.range = ⊤ := by
        rcases hψ_range_eq with hA | hT
        · exfalso; apply halt; rw [List.all_eq_true]; intro s hs
          have hs_mem : s ∈ ψ.range := by rw [symQuotHom_range hv]; exact mem_genGroup_of_mem hs
          rw [hA] at hs_mem; rw [beq_iff_eq]; exact Equiv.Perm.mem_alternatingGroup.1 hs_mem
        · exact hT
      have htgt_eq : tgtGens = [g5_6, r0_6, w0_6, tPGL_6] := ite_eq_right halt
      rw [htgt_eq, htop, inf_top_eq]
      apply le_antisymm
      · rw [genGroup_le_iff]
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact psl25Perm_le_pgl25Perm g5_6_mem_psl25Perm
        · exact psl25Perm_le_pgl25Perm r0_6_mem_psl25Perm
        · exact psl25Perm_le_pgl25Perm w0_6_mem_psl25Perm
        · exact tPGL_6_mem_pgl25Perm
      · rw [pgl25Perm, Subgroup.closure_le]
        intro u hu
        apply mem_genGroup_of_mem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact hu
  have hswap_stab : ∀ q ∈ swapped, PairStableElt 6 r q := by
    intro q hq
    rcases List.mem_map.1 hq with ⟨p, hp, rfl⟩
    have hp_s := hv.2.2.2.2.1 p hp
    rw [← pairPerm_fst_snd_eq hp_s, pairSwapPerm_pairPerm]
    exact pairStableElt_pairPerm _ _
  have hu_pre : ∀ u ∈ tgtGens, ∃ h : Perm (Fin r), pairPerm u h ∈ genGroup swapped := by
    intro u hu
    rcases htgt_mem u hu with ⟨h, rfl⟩
    refine ⟨h.1, ?_⟩
    rw [← pairSwapPerm_pairPerm, pairSwapPerm_mem_genGroup_iff]
    exact (symQuotHom_spec hv h).1
  have hsift := siftLeftListP_preimage O swapped hswap_stab hu_pre
  have hlifts_eq : ∀ i : Fin tgtGens.length,
      ∃ hh : lifts[i]'(hsift.1.symm ▸ i.isLt) ∈ genGroup hGens,
        ψ ⟨lifts[i]'(hsift.1.symm ▸ i.isLt), hh⟩ = tgtGens[i] := by
    intro i
    have hsw : pairPerm tgtGens[i] (lifts[i]'(hsift.1.symm ▸ i.isLt)) ∈ genGroup swapped :=
      hsift.2 i
    have hdiag : pairPerm (lifts[i]'(hsift.1.symm ▸ i.isLt)) tgtGens[i] ∈ genGroup sym.diagGens := by
      rw [← pairSwapPerm_mem_genGroup_iff, pairSwapPerm_pairPerm]
      exact hsw
    have hhH : lifts[i]'(hsift.1.symm ▸ i.isLt) ∈ genGroup hGens := by
      rw [← hv.2.2.2.2.2.1]
      simpa [fstPerm_pairPerm] using fstPerm_mem_genGroup'' hv.2.2.2.2.1 hdiag
    exact ⟨hhH, symQuotHom_eq_of_pairPerm hv hhH hdiag⟩
  have hsims := simsReduceP_spec O (lifts ++ sym.kerGens)
  have hpgl_eq : genGroup pglGens = genGroup (lifts ++ sym.kerGens) := by
    simpa [pglGens, run_simsReduceP] using hsims.1
  have hsub_eq : genGroup pglGens =
      (pgl25Perm.comap ψ).map (genGroup hGens).subtype := by
    ext h
    rw [hpgl_eq, Subgroup.mem_map]
    simp only [Subgroup.coe_subtype, Subgroup.mem_comap]
    constructor
    · intro hh
      have hgen_in : ∀ z ∈ lifts ++ sym.kerGens,
          ∃ hz : z ∈ genGroup hGens, ψ ⟨z, hz⟩ ∈ pgl25Perm := by
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
          have hi_t : i < tgtGens.length := hsift.1 ▸ hi
          obtain ⟨hhH, hψi⟩ := hlifts_eq ⟨i, hi_t⟩
          refine ⟨hhH, ?_⟩
          have hψi' : ψ ⟨lifts[i], hhH⟩ = tgtGens[i] := hψi
          rw [hψi']
          have ht_in : tgtGens[i] ∈ genGroup tgtGens := mem_genGroup_of_mem (List.getElem_mem _)
          rw [htgt_gen] at ht_in
          exact ht_in.1
        · have hk : z ∈ genGroup sym.kerGens := mem_genGroup_of_mem hz
          have hzH : z ∈ genGroup hGens := hv.2.2.1 hk
          refine ⟨hzH, ?_⟩
          rw [(symQuotHom_spec hv ⟨z, hzH⟩).2.2 hk]
          exact pgl25Perm.one_mem
      unfold genGroup at hh
      induction hh using Subgroup.closure_induction with
      | mem z hz =>
        obtain ⟨hzH, hzp⟩ := hgen_in z hz
        exact ⟨⟨z, hzH⟩, hzp, rfl⟩
      | one => exact ⟨1, by rw [map_one]; exact pgl25Perm.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨⟨a', ha⟩, hpa, rfl⟩ := iha
        obtain ⟨⟨b', hb⟩, hpb, rfl⟩ := ihb
        exact ⟨⟨a', ha⟩ * ⟨b', hb⟩, by rw [map_mul]; exact pgl25Perm.mul_mem hpa hpb, rfl⟩
      | inv a _ iha =>
        obtain ⟨⟨a', ha⟩, hpa, rfl⟩ := iha
        exact ⟨⟨a', ha⟩⁻¹, by rw [map_inv]; exact pgl25Perm.inv_mem hpa, rfl⟩
    · rintro ⟨⟨h', hhH⟩, hmem, rfl⟩
      have hψ_mem : ψ ⟨h', hhH⟩ ∈ genGroup tgtGens := by
        rw [htgt_gen]
        exact ⟨hmem, ⟨h', hhH⟩, rfl⟩
      have hlift_word : ∀ u ∈ genGroup tgtGens,
          ∃ w ∈ genGroup lifts, ∃ hwH : w ∈ genGroup hGens, ψ ⟨w, hwH⟩ = u := by
        intro u hu
        unfold genGroup at hu
        induction hu using Subgroup.closure_induction with
        | mem z hz =>
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
          obtain ⟨hh_i, hψ_i⟩ := hlifts_eq ⟨i, hi⟩
          exact ⟨lifts[i]'(hsift.1.symm ▸ hi), mem_genGroup_of_mem (List.getElem_mem _),
            hh_i, hψ_i⟩
        | one => exact ⟨1, (genGroup lifts).one_mem, (genGroup hGens).one_mem, map_one ψ⟩
        | mul a b _ _ iha ihb =>
          obtain ⟨wa, hwa, hwaH, rfl⟩ := iha
          obtain ⟨wb, hwb, hwbH, rfl⟩ := ihb
          exact ⟨wa * wb, (genGroup lifts).mul_mem hwa hwb, (genGroup hGens).mul_mem hwaH hwbH, by
            change ψ (⟨wa, hwaH⟩ * ⟨wb, hwbH⟩) = _; rw [map_mul]⟩
        | inv a _ iha =>
          obtain ⟨wa, hwa, hwaH, rfl⟩ := iha
          exact ⟨wa⁻¹, (genGroup lifts).inv_mem hwa, (genGroup hGens).inv_mem hwaH, by
            change ψ (⟨wa, hwaH⟩⁻¹) = _; rw [map_inv]⟩
      obtain ⟨w, hw_lifts, hwH, hwψ⟩ := hlift_word (ψ ⟨h', hhH⟩) hψ_mem
      have hker_diff : w⁻¹ * h' ∈ genGroup sym.kerGens := by
        refine (symQuotHom_spec hv ⟨w⁻¹ * h', (genGroup hGens).mul_mem ((genGroup hGens).inv_mem hwH) hhH⟩).2.1 ?_
        have heq : (⟨w⁻¹ * h', (genGroup hGens).mul_mem ((genGroup hGens).inv_mem hwH) hhH⟩ : genGroup hGens) =
            ⟨w, hwH⟩⁻¹ * ⟨h', hhH⟩ := rfl
        rw [heq, map_mul, map_inv, hwψ, inv_mul_cancel]
      have h_lifts_le : genGroup lifts ≤ genGroup (lifts ++ sym.kerGens) := by
        rw [genGroup_le_iff]; intro z hz; exact mem_genGroup_of_mem (List.mem_append_left _ hz)
      have h_ker_le : genGroup sym.kerGens ≤ genGroup (lifts ++ sym.kerGens) := by
        rw [genGroup_le_iff]; intro z hz; exact mem_genGroup_of_mem (List.mem_append_right _ hz)
      have hmul : w * (w⁻¹ * h') = h' := by group
      change h' ∈ genGroup (lifts ++ sym.kerGens)
      rw [← hmul]
      exact (genGroup (lifts ++ sym.kerGens)).mul_mem (h_lifts_le hw_lifts) (h_ker_le hker_diff)
  rw [hcand_eq]
  refine ⟨⟨hv, hsims.2, ?_, ?_, ?_⟩, hsub_eq⟩
  · rw [hpgl_eq, genGroup_le_iff]
    intro k hk
    exact mem_genGroup_of_mem (List.mem_append_right _ hk)
  · rw [hsub_eq]
    rintro h ⟨x, _, rfl⟩
    exact x.2
  · rw [hsub_eq, relIndex_comap_subgroup]
    exact pgl25_relIndex_giant hψ_alt

private lemma comap_conj_eq_of_range_conj {r m : ℕ}
    {hGens : List (Perm (Fin r))} {sym : SymQuotCand r m} (hv : sym.Valid hGens)
    {U T : Subgroup (Perm (Fin m))}
    (hconj : ∃ σ ∈ (symQuotHom hv).range,
      (U ⊓ (symQuotHom hv).range).map (MulAut.conj σ).toMonoidHom = T ⊓ (symQuotHom hv).range) :
    ∃ h ∈ genGroup hGens,
      (((T.comap (symQuotHom hv)).map (genGroup hGens).subtype)).map
        (MulAut.conj h).toMonoidHom =
      (U.comap (symQuotHom hv)).map (genGroup hGens).subtype := by
  set ψ := symQuotHom hv
  rcases hconj with ⟨σ, ⟨h₀, rfl⟩, hmap_eq⟩
  refine ⟨h₀.1⁻¹, (genGroup hGens).inv_mem h₀.2, Subgroup.ext fun z => ?_⟩
  simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_comap]
  constructor
  · rintro ⟨a, ⟨⟨x, hx_T, rfl⟩, rfl⟩⟩
    have hx_mem : ψ x ∈ T ⊓ ψ.range := ⟨hx_T, x, rfl⟩
    rw [← hmap_eq] at hx_mem
    rcases hx_mem with ⟨v, ⟨hvU, _⟩, hv_eq⟩
    refine ⟨h₀⁻¹ * x * h₀, ?_, ?_⟩
    · have hψ_eq : ψ (h₀⁻¹ * x * h₀) = v := by
        rw [map_mul, map_mul, map_inv]
        have hv' : ψ h₀ * v * (ψ h₀)⁻¹ = ψ x := hv_eq
        calc (ψ h₀)⁻¹ * ψ x * ψ h₀
            = (ψ h₀)⁻¹ * (ψ h₀ * v * (ψ h₀)⁻¹) * ψ h₀ := by rw [hv']
          _ = v := by group
      simpa [hψ_eq] using hvU
    · change h₀.1⁻¹ * x.1 * (h₀.1⁻¹)⁻¹ = h₀.1⁻¹ * x.1 * h₀.1; rw [inv_inv]
  · rintro ⟨u, hu_U, rfl⟩
    have hu_mem : ψ u ∈ U ⊓ ψ.range := ⟨hu_U, u, rfl⟩
    have hTu : (MulAut.conj (ψ h₀)).toMonoidHom (ψ u) ∈ T ⊓ ψ.range := by
      rw [← hmap_eq]
      exact ⟨ψ u, hu_mem, rfl⟩
    refine ⟨(h₀ * u * h₀⁻¹).1, ⟨h₀ * u * h₀⁻¹, ?_, rfl⟩, ?_⟩
    · simpa [map_mul, map_inv] using hTu.1
    · change (h₀.1⁻¹) * (h₀.1 * u.1 * h₀.1⁻¹) * (h₀.1⁻¹)⁻¹ = u.1; group

private lemma candsFromSymQuotP_spec (O : GOracle) {r m : ℕ}
    {hGens : List (Perm (Fin r))} {sym : SymQuotCand r m} (hv : sym.Valid hGens) :
    let res := (candsFromSymQuotP r m sym).run O
    (∀ cand ∈ res, cand.Valid hGens) ∧
    res.length ≤ (if m = 6 then 2 else 1) ∧
    (∀ (K₁ : Subgroup (Perm (Fin r))), K₁ ≤ genGroup hGens →
      K₁.relIndex (genGroup hGens) = m → genGroup sym.kerGens ≤ K₁ →
      ∃ cand ∈ res, ∃ h ∈ genGroup hGens,
        (genGroup cand.subGens).map (MulAut.conj h).toMonoidHom = K₁) := by
  intro res
  have hm : 5 ≤ m := hv.1
  set H := genGroup hGens
  set ψ := symQuotHom hv
  have hψ_alt : alternatingGroup (Fin m) ≤ ψ.range := by
    rw [symQuotHom_range hv]
    exact hv.2.2.2.2.2.2.2.2.2
  have hpt := ptStabCandFromSymP_spec O hv
  have hcompl_helper : ∀ (K₁ : Subgroup (Perm (Fin r))) (hK₁_le : K₁ ≤ H)
      (hK₁_idx : K₁.relIndex H = m) (hKer_le : genGroup sym.kerGens ≤ K₁),
      let U : Subgroup (Perm (Fin m)) := (K₁.subgroupOf H).map ψ
      U ≤ ψ.range ∧ U.relIndex ψ.range = m ∧
        (U.comap ψ).map H.subtype = K₁ := by
    intro K₁ hK₁_le hK₁_idx hKer_le U
    have hψker_le : ψ.ker ≤ K₁.subgroupOf H := by
      intro x hx
      have hx_mem : x.1 ∈ ψ.ker.map H.subtype := ⟨x, hx, rfl⟩
      rw [symQuotHom_ker_map hv] at hx_mem
      exact hKer_le hx_mem
    have hcomap_eq : U.comap ψ = K₁.subgroupOf H := by
      ext x
      simp only [Subgroup.mem_comap, Subgroup.mem_map, Subgroup.mem_subgroupOf, U]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hker : y⁻¹ * x ∈ ψ.ker := by
          change ψ (y⁻¹ * x) = 1
          rw [map_mul, map_inv, hyx, inv_mul_cancel]
        have hx' : x = y * (y⁻¹ * x) := by group
        rw [hx']
        exact (K₁.subgroupOf H).mul_mem hy (hψker_le hker)
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hK₁_back : (U.comap ψ).map H.subtype = K₁ := by
      rw [hcomap_eq]
      ext z
      simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_subgroupOf]
      exact ⟨fun ⟨x, hx, hxz⟩ => hxz ▸ hx, fun hz => ⟨⟨z, hK₁_le hz⟩, hz, rfl⟩⟩
    have hU_le : U ≤ ψ.range := by
      rintro y ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    have hU_idx : U.relIndex ψ.range = m := by
      have hrel := @relIndex_comap_subgroup r m H ψ U
      rw [hK₁_back, hK₁_idx, inf_of_le_left hU_le] at hrel
      exact hrel.symm
    exact ⟨hU_le, hU_idx, hK₁_back⟩
  by_cases h6 : m = 6
  · subst h6
    have hres_eq : res = [(ptStabCandFromSymP r 6 sym).run O, (pgl25CandFromSym6P r sym).run O] := by
      dsimp only [res, candsFromSymQuotP]
      rw [Prog.run_bind, dite_eq_left rfl, Prog.run_bind, Prog.run_pure']
      rfl
    have hpgl := pgl25CandFromSym6P_spec O hv
    rw [hres_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro cand hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hpt.1
      · exact hpgl.1
    · simp
    · intro K₁ hK₁_le hK₁_idx hKer_le
      obtain ⟨hU_le, hU_idx, hK₁_back⟩ := hcompl_helper K₁ hK₁_le hK₁_idx hKer_le
      set U : Subgroup (Perm (Fin 6)) := (K₁.subgroupOf H).map ψ
      rcases giant_index_six_sub_classified hψ_alt hU_le hU_idx with
          ⟨σ, hσ_rng, hconj⟩ | ⟨σ, hσ_rng, hconj⟩
      · have hconj' : (U ⊓ ψ.range).map (MulAut.conj σ).toMonoidHom =
            permPointStab 6 ⟨0, by omega⟩ ⊓ ψ.range := by
          rw [inf_of_le_left hU_le, hconj, inf_comm]
          rfl
        obtain ⟨h, hhH, hmap⟩ := comap_conj_eq_of_range_conj hv ⟨σ, hσ_rng, hconj'⟩
        refine ⟨(ptStabCandFromSymP r 6 sym).run O, List.mem_cons_self, h, hhH, ?_⟩
        rw [hpt.2, hmap, hK₁_back]
      · have hconj' : (U ⊓ ψ.range).map (MulAut.conj σ).toMonoidHom =
            pgl25Perm ⊓ ψ.range := by
          rw [inf_of_le_left hU_le, hconj, inf_comm]
        obtain ⟨h, hhH, hmap⟩ := comap_conj_eq_of_range_conj hv ⟨σ, hσ_rng, hconj'⟩
        refine ⟨(pgl25CandFromSym6P r sym).run O,
          List.mem_cons_of_mem _ List.mem_cons_self, h, hhH, ?_⟩
        rw [hpgl.2, hmap, hK₁_back]
  · have hres_eq : res = [(ptStabCandFromSymP r m sym).run O] := by
      dsimp only [res, candsFromSymQuotP]
      rw [Prog.run_bind, dite_eq_right h6, Prog.run_pure']
    rw [hres_eq, ite_eq_right h6]
    refine ⟨?_, ?_, ?_⟩
    · intro cand hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rw [hc]
      exact hpt.1
    · simp
    · intro K₁ hK₁_le hK₁_idx hKer_le
      obtain ⟨hU_le, hU_idx, hK₁_back⟩ := hcompl_helper K₁ hK₁_le hK₁_idx hKer_le
      set U : Subgroup (Perm (Fin m)) := (K₁.subgroupOf H).map ψ
      obtain ⟨x₀, hx₀⟩ := giant_index_m_sub_classified hm h6 hψ_alt hU_le hU_idx
      obtain ⟨σ, hσ_rng, hσ_conj⟩ := giant_pointStab_conj (by omega : 3 ≤ m) hψ_alt x₀
      have hconj' : (U ⊓ ψ.range).map (MulAut.conj σ).toMonoidHom =
          permPointStab m ⟨0, by omega⟩ ⊓ ψ.range := by
        rw [inf_of_le_left hU_le, hx₀, hσ_conj, inf_comm]
      obtain ⟨h, hhH, hmap⟩ := comap_conj_eq_of_range_conj hv ⟨σ, hσ_rng, hconj'⟩
      refine ⟨(ptStabCandFromSymP r m sym).run O, List.mem_cons_self, h, hhH, ?_⟩
      rw [hpt.2, hmap, hK₁_back]

private lemma altIndexMCand_valid_congr {r m : ℕ} {g₁ g₂ : List (Perm (Fin r))}
    (heq : genGroup g₁ = genGroup g₂) {cand : AltIndexMCand r m}
    (hv : cand.Valid g₁) : cand.Valid g₂ := by
  rcases hv with ⟨hq, hlen, hks, hsh, hidx⟩
  exact ⟨symQuotCand_valid_congr heq hq, hlen, hks, heq ▸ hsh, heq ▸ hidx⟩

/-- Soundness and count bound (`≤ r`) for `findAltIndexMSubgroupsP`. -/
theorem findAltIndexMSubgroupsP_sound (O : GOracle) {r m : ℕ}
    (hGens : List (Perm (Fin r))) :
    let res := (findAltIndexMSubgroupsP r m hGens).run O
    (∀ cand ∈ res, cand.Valid hGens) ∧ res.length ≤ r := by
  intro res
  by_cases hm : 5 ≤ m
  · set reds := (simsReduceP hGens).run O
    set gGens := (perfCorePtsP r reds).run O
    set subCands := (findSimpleQuotientsP r gGens (.alt m)).run O
    set symOpts := (subCands.mapM (liftAltQuotToSymP r m reds gGens)).run O
    set syms := symOpts.filterMap id
    set nested := (syms.mapM (candsFromSymQuotP r m)).run O
    have hres_eq : res = nested.flatten := by
      dsimp only [res, findAltIndexMSubgroupsP]
      rw [dite_eq_left hm, Prog.run_bind, Prog.run_bind, Prog.run_bind, Prog.run_bind,
        Prog.run_bind, Prog.run_pure']
    have hreds := simsReduceP_spec O hGens
    have hg := perfCorePtsP_spec O r reds
    have hsc := findSimpleQuotientsP_sound_and_count O r gGens (.alt m)
    have hsyms_valid : ∀ sym ∈ syms, sym.Valid hGens := by
      intro sym hsym
      obtain ⟨opt, hopt_mem, hopt_id⟩ := List.mem_filterMap.1 hsym
      cases opt with
      | none => cases hopt_id
      | some sym' =>
        simp only [id_eq, Option.some.injEq] at hopt_id
        cases hopt_id
        have hmem_map : some sym ∈ subCands.map (fun sc => (liftAltQuotToSymP r m reds gGens sc).run O) := by
          simpa [symOpts, Prog.run_mapM] using hopt_mem
        obtain ⟨sc, hsc_mem, hsc_run⟩ := List.mem_map.1 hmem_map
        have hsc_v := (hsc.1 sc hsc_mem).1
        have hsym_reds := (liftAltQuotToSymP_sound O hg.2.1 hsc_v hsc_run).1
        exact symQuotCand_valid_congr hreds.1 hsym_reds
    have hnested_prop : ∀ cs ∈ nested, (∀ cand ∈ cs, cand.Valid hGens) ∧ cs.length ≤ 2 := by
      intro cs hcs
      have hmem_map : cs ∈ syms.map (fun sym => (candsFromSymQuotP r m sym).run O) := by
        simpa [nested, Prog.run_mapM] using hcs
      obtain ⟨sym, hsym_mem, rfl⟩ := List.mem_map.1 hmem_map
      have hc := candsFromSymQuotP_spec O (hsyms_valid sym hsym_mem)
      refine ⟨hc.1, hc.2.1.trans ?_⟩
      split_ifs <;> omega
    have hsyms_len : syms.length ≤ subCands.length := by
      calc syms.length = (symOpts.filterMap id).length := rfl
        _ ≤ symOpts.length := List.length_filterMap_le id symOpts
        _ = subCands.length := by simp [symOpts, Prog.run_mapM]
    have hflat_len : nested.flatten.length ≤ 2 * nested.length := by
      have haux : ∀ L : List (List (AltIndexMCand r m)),
          (∀ cs ∈ L, cs.length ≤ 2) → L.flatten.length ≤ 2 * L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons cs L ih =>
          simp only [List.flatten_cons, List.length_append, List.length_cons]
          have h1 : cs.length ≤ 2 := hL cs List.mem_cons_self
          have h2 : L.flatten.length ≤ 2 * L.length := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
          omega
      exact haux nested fun cs hcs => (hnested_prop cs hcs).2
    have hnested_len : nested.length = syms.length := by
      simp [nested, Prog.run_mapM]
    refine ⟨?_, ?_⟩
    · intro cand hcand
      rw [hres_eq, List.mem_flatten] at hcand
      obtain ⟨cs, hcs_mem, hcand_mem⟩ := hcand
      exact (hnested_prop cs hcs_mem).1 cand hcand_mem
    · rw [hres_eq]
      calc nested.flatten.length ≤ 2 * nested.length := hflat_len
        _ = 2 * syms.length := by rw [hnested_len]
        _ ≤ 2 * subCands.length := Nat.mul_le_mul_left 2 hsyms_len
        _ ≤ 2 * (r / 2) := Nat.mul_le_mul_left 2 hsc.2
        _ ≤ r := by omega
  · have hres_nil : res = [] := by
      dsimp only [res, findAltIndexMSubgroupsP]
      rw [dite_eq_right hm, Prog.run_pure']
    rw [hres_nil]
    simp

end Soundness

/-! ## 4. Completeness (`findAltIndexMSubgroupsP_complete`) & Complexity (`cost_findAltIndexMSubgroupsP`) -/

section CompletenessAndCost

private lemma alt_commutator_in_subgroup {m : ℕ} (hm : 5 ≤ m) {G : Subgroup (Perm (Fin m))}
    (hAG : alternatingGroup (Fin m) ≤ G) :
    let A : Subgroup G := (alternatingGroup (Fin m)).subgroupOf G
    ⁅A, A⁆ = A := by
  intro A
  let ι : alternatingGroup (Fin m) →* G := Subgroup.inclusion hAG
  have htop_map : (⊤ : Subgroup (alternatingGroup (Fin m))).map ι = A := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, ι]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩⟩
  have hcomm_top : ⁅(⊤ : Subgroup (alternatingGroup (Fin m))),
      (⊤ : Subgroup (alternatingGroup (Fin m)))⁆ = ⊤ :=
    commutator_alternatingGroup_eq_top (by simpa using hm : 5 ≤ Nat.card (Fin m))
  rw [← htop_map, ← Subgroup.map_commutator, hcomm_top]

private lemma alt_le_derivedSeries_of_le {m : ℕ} (hm : 5 ≤ m) {G : Subgroup (Perm (Fin m))}
    (hAG : alternatingGroup (Fin m) ≤ G) (k : ℕ) :
    (alternatingGroup (Fin m)).subgroupOf G ≤ Subgroup.derivedSeries G k := by
  induction k with
  | zero => rw [Subgroup.derivedSeries_zero]; exact le_top
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ, ← alt_commutator_in_subgroup hm hAG]
    exact Subgroup.commutator_mono ih ih

private lemma derivedSeries_map_of_surjective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Surjective f) (k : ℕ) :
    (Subgroup.derivedSeries G₁ k).map f = Subgroup.derivedSeries G₂ k := by
  induction k with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero]
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact hf y
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]

private lemma perfect_range_le_alternating {r m : ℕ} {G : Subgroup (Perm (Fin r))}
    (hperf : ⁅G, G⁆ = G) (φ : G →* Perm (Fin m)) :
    φ.range ≤ alternatingGroup (Fin m) := by
  let S : Subgroup G := (alternatingGroup (Fin m)).comap φ
  have hcomm_top : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ := by
    have hmap : (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).map G.subtype = G := by
      rw [Subgroup.map_commutator]
      have h1 : (⊤ : Subgroup G).map G.subtype = G := by
        ext x; simp [Subgroup.mem_map]
      rw [h1, hperf]
    apply le_antisymm le_top
    intro x _
    have hxG : x.1 ∈ (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).map G.subtype := by
      rw [hmap]; exact x.2
    rcases hxG with ⟨y, hy, hyx⟩
    rwa [← Subtype.ext hyx]
  have hle : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ S := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    change Equiv.Perm.sign (φ ⁅a, b⁆) = 1
    have hcomm_eq : φ ⁅a, b⁆ = φ a * φ b * (φ a)⁻¹ * (φ b)⁻¹ := by
      rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [hcomm_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_inv, Equiv.Perm.sign_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (φ a)) with ha1 | ha1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign (φ b)) with hb1 | hb1 <;>
      simp [ha1, hb1]
  rw [hcomm_top] at hle
  rintro y ⟨g, rfl⟩
  exact hle (Subgroup.mem_top g)

/-- Completeness of `findAltIndexMSubgroupsP`: every index-`m` subgroup `K₁ ≤ H = ⟨hGens⟩`
whose quotient modulo `ker φ` contains `A_m` appears up to `H`-conjugacy. -/
theorem findAltIndexMSubgroupsP_complete (O : GOracle) (hlit : PrimitiveLiterature)
    {r m : ℕ} (hm : 5 ≤ m) {hGens : List (Perm (Fin r))}
    {K₁ : Subgroup (Perm (Fin r))} (hK₁_le : K₁ ≤ genGroup hGens)
    (hK₁_idx : K₁.relIndex (genGroup hGens) = m)
    (φ : genGroup hGens →* Perm (Fin m))
    (hAlt_le : alternatingGroup (Fin m) ≤ φ.range)
    (hKer_le : φ.ker.map (genGroup hGens).subtype ≤ K₁) :
    ∃ cand ∈ (findAltIndexMSubgroupsP r m hGens).run O, ∃ h ∈ genGroup hGens,
      (genGroup cand.subGens).map (MulAut.conj h).toMonoidHom = K₁ := by
  dsimp only [findAltIndexMSubgroupsP]
  rw [dite_eq_left hm, Prog.run_bind, Prog.run_bind, Prog.run_bind, Prog.run_bind,
    Prog.run_bind, Prog.run_pure']
  set reds := (simsReduceP hGens).run O
  set gGens := (perfCorePtsP r reds).run O
  set subCands := (findSimpleQuotientsP r gGens (.alt m)).run O
  set symOpts := (subCands.mapM (liftAltQuotToSymP r m reds gGens)).run O
  set syms := symOpts.filterMap id
  set nested := (syms.mapM (candsFromSymQuotP r m)).run O
  have hreds := simsReduceP_spec O hGens
  have hg := perfCorePtsP_spec O r reds
  set H' := genGroup reds
  set G := genGroup gGens
  let eH : H' ≃* genGroup hGens := MulEquiv.subgroupCongr hreds.1
  let φ' : H' →* Perm (Fin m) := φ.comp eH.toMonoidHom
  have hφ'_rng : φ'.range = φ.range := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨eH x, hx⟩, fun ⟨z, hz⟩ => ⟨eH.symm z, by simp [φ', hz]⟩⟩
  have hAlt_le' : alternatingGroup (Fin m) ≤ φ'.range := by rwa [hφ'_rng]
  have hφ'_ker : φ'.ker.map H'.subtype = φ.ker.map (genGroup hGens).subtype := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.coe_subtype, MonoidHom.mem_ker]
    exact ⟨fun ⟨y, hy, hyx⟩ => ⟨eH y, hy, hyx⟩,
      fun ⟨z, hz, hzx⟩ => ⟨eH.symm z, by simp [φ', eH, hz], hzx⟩⟩
  have hG_le : G ≤ H' := hg.2.1
  have hG_norm : ∀ h ∈ H', ∀ g ∈ G, h * g * h⁻¹ ∈ G := hg.2.2.1
  have hG_perf : ⁅G, G⁆ = G := hg.2.2.2.1
  obtain ⟨k, hk_ds⟩ := hg.2.2.2.2.1
  let ι : G →* H' := Subgroup.inclusion hG_le
  let φG : G →* Perm (Fin m) := φ'.comp ι
  have hAlt_le_G : alternatingGroup (Fin m) ≤ φG.range := by
    have h1 := alt_le_derivedSeries_of_le hm hAlt_le' k
    have hsurj : Function.Surjective φ'.rangeRestrict := fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩
    have h2 := derivedSeries_map_of_surjective φ'.rangeRestrict hsurj k
    have h3 : (Subgroup.derivedSeries H' k).map φ'.rangeRestrict ≤ (G.subgroupOf H').map φ'.rangeRestrict :=
      Subgroup.map_mono hk_ds
    rw [h2] at h3
    intro a ha
    have ha_sub : (⟨a, hAlt_le' ha⟩ : φ'.range) ∈ (G.subgroupOf H').map φ'.rangeRestrict :=
      h3 (h1 ha)
    rcases ha_sub with ⟨x, hxG, hxa⟩
    refine ⟨⟨x.1, hxG⟩, ?_⟩
    exact congrArg Subtype.val hxa
  have hG_le_Alt : φG.range ≤ alternatingGroup (Fin m) :=
    perfect_range_le_alternating hG_perf φG
  have hφG_rng : φG.range = alternatingGroup (Fin m) :=
    le_antisymm hG_le_Alt hAlt_le_G
  let M : Subgroup (Perm (Fin r)) := φG.ker.map G.subtype
  have hMG : M ≤ G := by rintro x ⟨y, _, rfl⟩; exact y.2
  have hM_sub : M.subgroupOf G = φG.ker := by
    ext g
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype, M]
    exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hg => ⟨g, hg, rfl⟩⟩
  have : (M.subgroupOf G).Normal := hM_sub ▸ (inferInstance : φG.ker.Normal)
  have hTarg : IsSimpleNonabelianTarget (.alt m) (G ⧸ M.subgroupOf G) := by
    refine ⟨hm, ⟨?_⟩⟩
    have eKer : (G ⧸ M.subgroupOf G) ≃* (G ⧸ φG.ker) :=
      QuotientGroup.quotientMulEquivOfEq hM_sub
    exact (eKer.trans (QuotientGroup.quotientKerEquivRange φG)).trans
      (MulEquiv.subgroupCongr hφG_rng)
  obtain ⟨sc, hsc_mem, hsc_ker⟩ := findSimpleQuotientsP_complete O hlit gGens (.alt m) M hMG hTarg
  have hsc_valid : sc.Valid gGens :=
    ((findSimpleQuotientsP_sound_and_count O r gGens (.alt m)).1 sc hsc_mem).1
  have hKer_match : φ'.ker.map H'.subtype ⊓ G = genGroup sc.kerGens := by
    rw [hsc_ker]
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.coe_subtype, MonoidHom.mem_ker, M]
    constructor
    · rintro ⟨⟨⟨y, hyH⟩, hy1, rfl⟩, hxG⟩
      exact ⟨⟨y, hxG⟩, hy1, rfl⟩
    · rintro ⟨⟨y, hyG⟩, hy1, rfl⟩
      exact ⟨⟨⟨y, hG_le hyG⟩, hy1, rfl⟩, hyG⟩
  obtain ⟨sym, hsym_run, hsym_valid_reds, hsym_ker⟩ :=
    liftAltQuotToSymP_complete O hm hG_le hG_norm hsc_valid φ' hAlt_le' hKer_match
  have hsym_mem : sym ∈ syms := by
    rw [List.mem_filterMap]
    refine ⟨some sym, ?_, rfl⟩
    have hmap : some sym ∈ subCands.map (fun s => (liftAltQuotToSymP r m reds gGens s).run O) :=
      List.mem_map.2 ⟨sc, hsc_mem, hsym_run⟩
    simpa [symOpts, Prog.run_mapM] using hmap
  have hsym_valid : sym.Valid hGens := symQuotCand_valid_congr hreds.1 hsym_valid_reds
  have hKer_le_sym : genGroup sym.kerGens ≤ K₁ := by
    rw [hsym_ker, hφ'_ker]
    exact hKer_le
  obtain ⟨cand, hcand_cs, h, hhH, hcand_eq⟩ :=
    (candsFromSymQuotP_spec O hsym_valid).2.2 K₁ hK₁_le hK₁_idx hKer_le_sym
  have hcand_flat : cand ∈ nested.flatten := by
    rw [List.mem_flatten]
    refine ⟨(candsFromSymQuotP r m sym).run O, ?_, hcand_cs⟩
    have hmap : (candsFromSymQuotP r m sym).run O ∈
        syms.map (fun s => (candsFromSymQuotP r m s).run O) :=
      List.mem_map.2 ⟨sym, hsym_mem, rfl⟩
    simpa [nested, Prog.run_mapM] using hmap
  exact ⟨cand, hcand_flat, h, hhH, hcand_eq⟩

private theorem cost_candsFromSymQuotP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (r m : ℕ) (sym : SymQuotCand r m),
      (candsFromSymQuotP r m sym).cost O ≤
        K * (r + m + sym.diagGens.length + sym.kerGens.length + 2) ^ K := by
  obtain ⟨Kp, hKp⟩ := cost_pointStabChainP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Ks, hKs⟩ := cost_siftLeftListP hO
  let F : ℕ → ℕ := fun X =>
    Kp * (X + 3) ^ Kp + Kr * (X * X + X + 2) ^ Kr +
      (Ks * (X + 12) ^ Ks + Kr * (X + 6) ^ Kr)
  have hF : PolyB F :=
    polyB_add
      (polyB_add
        (polyB_mul (polyB_const Kp) (polyB_pow (polyB_add polyB_id (polyB_const 3)) Kp))
        (polyB_mul (polyB_const Kr)
          (polyB_pow (polyB_add (polyB_add (polyB_mul polyB_id polyB_id) polyB_id) (polyB_const 2)) Kr)))
      (polyB_add
        (polyB_mul (polyB_const Ks) (polyB_pow (polyB_add polyB_id (polyB_const 12)) Ks))
        (polyB_mul (polyB_const Kr) (polyB_pow (polyB_add polyB_id (polyB_const 6)) Kr)))
  obtain ⟨K, hK⟩ := hF
  refine ⟨K, fun r m sym => ?_⟩
  set X : ℕ := r + m + sym.diagGens.length + sym.kerGens.length
  have hpt_cost : (ptStabCandFromSymP r m sym).cost O ≤
      Kp * (X + 3) ^ Kp + Kr * (X * X + X + 2) ^ Kr := by
    dsimp only [ptStabCandFromSymP]
    by_cases hm : 5 ≤ m
    · rw [dite_eq_left hm, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
      set ptStab := (pointStabChainP (r + m) sym.diagGens [Fin.natAdd r (⟨0, by omega⟩ : Fin m)]).run O
      have hpt_spec := pointStabChainP_spec O (r + m) sym.diagGens [Fin.natAdd r (⟨0, by omega⟩ : Fin m)]
      have h1 : (pointStabChainP (r + m) sym.diagGens [Fin.natAdd r (⟨0, by omega⟩ : Fin m)]).cost O ≤
          Kp * (X + 3) ^ Kp := by
        have harg : (r + m) + sym.diagGens.length + [Fin.natAdd r (⟨0, by omega⟩ : Fin m)].length + 2 ≤ X + 3 := by
          simp only [List.length_cons, List.length_nil, zero_add]; dsimp only [X]; omega
        exact (hKp _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
      have h2 : (simsReduceP (ptStab.map (fstPerm r m))).cost O ≤
          Kr * (X * X + X + 2) ^ Kr := by
        have hpt_len : ptStab.length ≤ (r + m) * (r + m) := hpt_spec.2
        have hrm_le : r + m ≤ X := by dsimp only [X]; omega
        have hpt_X2 : ptStab.length ≤ X * X := hpt_len.trans (Nat.mul_le_mul hrm_le hrm_le)
        have harg : r + (ptStab.map (fstPerm r m)).length + 2 ≤ X * X + X + 2 := by
          rw [List.length_map]
          dsimp only [X] at *; omega
        exact (hKr _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
      exact Nat.add_le_add h1 h2
    · rw [dite_eq_right hm, Prog.cost_pure']; exact Nat.zero_le _
  have hpgl_cost : ∀ (h6 : m = 6), (pgl25CandFromSym6P r (castSymCand h6 sym)).cost O ≤
      Ks * (X + 12) ^ Ks + Kr * (X + 6) ^ Kr := by
    intro h6
    subst h6
    dsimp only [castSymCand, pgl25CandFromSym6P]
    rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
    set swapped := sym.diagGens.map (@pairSwapPerm r 6)
    set isAltOnly := (sym.diagGens.map (sndPerm r 6)).all fun g => Equiv.Perm.sign g == 1
    set tgtGens := if isAltOnly then [g5_6, r0_6, w0_6] else [g5_6, r0_6, w0_6, tPGL_6]
    have htgt_len : tgtGens.length ≤ 4 := by
      dsimp only [tgtGens]; split_ifs <;> decide
    set lifts := (siftLeftListP 6 r swapped tgtGens).run O
    have hlifts_len : lifts.length ≤ 4 := by
      have hlen : lifts.length = tgtGens.length := by
        simp [lifts, siftLeftListP, Prog.run_bind, run_stabChainP, Prog.run_mapM]
      exact hlen ▸ htgt_len
    have h1 : (siftLeftListP 6 r swapped tgtGens).cost O ≤ Ks * (X + 12) ^ Ks := by
      have harg : 6 + r + swapped.length + tgtGens.length + 2 ≤ X + 12 := by
        have hsw : swapped.length = sym.diagGens.length := List.length_map _
        dsimp only [X]; omega
      exact (hKs _ _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
    have h2 : (simsReduceP (lifts ++ sym.kerGens)).cost O ≤ Kr * (X + 6) ^ Kr := by
      have harg : r + (lifts ++ sym.kerGens).length + 2 ≤ X + 6 := by
        rw [List.length_append]
        dsimp only [X]; omega
      exact (hKr _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
    exact Nat.add_le_add h1 h2
  have htot : (candsFromSymQuotP r m sym).cost O ≤ F X := by
    dsimp only [candsFromSymQuotP]
    rw [Prog.cost_bind]
    by_cases h6 : m = 6
    · rw [dite_eq_left h6, Prog.cost_bind, Prog.cost_pure', add_zero]
      have h2 := hpgl_cost h6
      dsimp only [F]
      omega
    · rw [dite_eq_right h6, Prog.cost_pure', add_zero]
      dsimp only [F]
      omega
  exact htot.trans (by simpa [X, add_assoc] using hK X)

/-- Running time `2^(O(r)) * poly(r, m, |hGens|)` for `findAltIndexMSubgroupsP`. -/
theorem cost_findAltIndexMSubgroupsP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (r m : ℕ) (hGens : List (Perm (Fin r))),
      (findAltIndexMSubgroupsP r m hGens).cost O ≤
        K * 2 ^ (K * r) * (r + m + hGens.length + 2) ^ K := by
  obtain ⟨Ksr, hKsr⟩ := cost_simsReduceP hO
  obtain ⟨Kpc, hKpc⟩ := cost_perfCorePtsP hO
  obtain ⟨Ksq, hKsq⟩ := cost_findSimpleQuotientsP hO
  obtain ⟨Kla, hKla⟩ := cost_liftAltQuotToSymP hO
  obtain ⟨Kc, hKc⟩ := cost_candsFromSymQuotP hO
  let P : ℕ → ℕ := fun X =>
    ((Ksr * X ^ Ksr + Kpc * (X + X * X + 2) ^ Kpc) +
      X * (Kla * (3 * X + 4 * (X * X) + 2) ^ Kla)) +
      X * (Kc * (X + 3 * (X * X) + 2) ^ Kc)
  have hP : PolyB P :=
    polyB_add
      (polyB_add
        (polyB_add
          (polyB_mul (polyB_const Ksr) (polyB_pow polyB_id Ksr))
          (polyB_mul (polyB_const Kpc)
            (polyB_pow (polyB_add (polyB_add polyB_id (polyB_mul polyB_id polyB_id)) (polyB_const 2)) Kpc)))
        (polyB_mul polyB_id
          (polyB_mul (polyB_const Kla)
            (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_const 3) polyB_id)
              (polyB_mul (polyB_const 4) (polyB_mul polyB_id polyB_id))) (polyB_const 2)) Kla))))
      (polyB_mul polyB_id
        (polyB_mul (polyB_const Kc)
          (polyB_pow (polyB_add (polyB_add polyB_id
            (polyB_mul (polyB_const 3) (polyB_mul polyB_id polyB_id))) (polyB_const 2)) Kc)))
  obtain ⟨Kp, hKp⟩ := hP
  let Mp : ℕ := Kp * 2 ^ Kp
  let Msq : ℕ := Ksq * 2 ^ Ksq
  let K : ℕ := max (Mp + Msq) (max Ksq (max Kp (2 * Ksq)))
  refine ⟨K, fun r m hGens => ?_⟩
  dsimp only [findAltIndexMSubgroupsP]
  by_cases hm : 5 ≤ m
  · rw [dite_eq_left hm, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind,
      Prog.cost_bind, Prog.cost_pure', add_zero]
    set X : ℕ := r + m + hGens.length + 2
    have hX2 : 2 ≤ X := by dsimp only [X]; omega
    have hX1 : 1 ≤ X := by omega
    set reds := (simsReduceP hGens).run O
    set gGens := (perfCorePtsP r reds).run O
    set subCands := (findSimpleQuotientsP r gGens (.alt m)).run O
    set symOpts := (subCands.mapM (liftAltQuotToSymP r m reds gGens)).run O
    set syms := symOpts.filterMap id
    have hreds := simsReduceP_spec O hGens
    have hg := perfCorePtsP_spec O r reds
    have hsc := findSimpleQuotientsP_sound_and_count O r gGens (.alt m)
    have hrX : r ≤ X := by dsimp only [X]; omega
    have hrr_X2 : r * r ≤ X * X := Nat.mul_le_mul hrX hrX
    have hreds_len : reds.length ≤ X * X := hreds.2.trans hrr_X2
    have hg_len : gGens.length ≤ X * X := hg.1.trans hrr_X2
    have hsc_len : subCands.length ≤ X := by
      have : subCands.length ≤ r := hsc.2.trans (Nat.div_le_self r 2)
      exact this.trans hrX
    have hc1 : (simsReduceP hGens).cost O ≤ Ksr * X ^ Ksr :=
      (hKsr r hGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [X]; omega) _))
    have hc2 : (perfCorePtsP r reds).cost O ≤ Kpc * (X + X * X + 2) ^ Kpc := by
      have harg : r + reds.length + 2 ≤ X + X * X + 2 := by omega
      exact (hKpc r reds).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
    have hc3 : (findSimpleQuotientsP r gGens (.alt m)).cost O ≤
        Msq * 2 ^ (Ksq * r) * (X ^ 2) ^ Ksq := by
      have harg : (SimpleTarget.alt m).qDeg + gGens.length + 2 ≤ 2 * X ^ 2 := by
        change m + gGens.length + 2 ≤ 2 * X ^ 2
        have hmx : m + 2 ≤ X := by dsimp only [X]; omega
        have hX_X2 : X ≤ X ^ 2 := by nlinarith only [hX2, sq X]
        have hg_sq : gGens.length ≤ X ^ 2 := by simpa [sq] using hg_len
        omega
      calc (findSimpleQuotientsP r gGens (.alt m)).cost O
          ≤ Ksq * 2 ^ (Ksq * r) * (2 * X ^ 2) ^ Ksq :=
            (hKsq r gGens (.alt m)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
        _ = Msq * 2 ^ (Ksq * r) * (X ^ 2) ^ Ksq := by
            rw [mul_pow]; dsimp only [Msq]; ring
    have hc4 : (subCands.mapM (liftAltQuotToSymP r m reds gGens)).cost O ≤
        X * (Kla * (3 * X + 4 * (X * X) + 2) ^ Kla) := by
      have hper : ∀ sc ∈ subCands, (liftAltQuotToSymP r m reds gGens sc).cost O ≤
          Kla * (3 * X + 4 * (X * X) + 2) ^ Kla := fun sc hsc_mem => by
        have hsc_dl : sc.diagGens.length ≤ 2 * (X * X) + 2 := by
          have h22 := (hsc.1 sc hsc_mem).2
          have hrr2 : 2 * r * r ≤ 2 * (X * X) := by nlinarith only [hrr_X2]
          omega
        have harg : r + m + reds.length + gGens.length + sc.diagGens.length + 2 ≤
            3 * X + 4 * (X * X) + 2 := by
          dsimp only [X] at *; omega
        exact (hKla r m reds gGens sc).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
      have hm1 := Prog.cost_mapM_le O (liftAltQuotToSymP r m reds gGens) subCands hper
      exact hm1.trans (Nat.mul_le_mul_right _ hsc_len)
    have hsyms_valid_len : ∀ sym ∈ syms,
        sym.diagGens.length ≤ 2 * (X * X) ∧ sym.kerGens.length ≤ X * X := by
      intro sym hsym
      obtain ⟨opt, hopt_mem, hopt_id⟩ := List.mem_filterMap.1 hsym
      cases opt with
      | none => cases hopt_id
      | some sym' =>
        simp only [id_eq, Option.some.injEq] at hopt_id
        cases hopt_id
        have hmem_map : some sym ∈ subCands.map (fun sc => (liftAltQuotToSymP r m reds gGens sc).run O) := by
          simpa [symOpts, Prog.run_mapM] using hopt_mem
        obtain ⟨sc, hsc_mem, hsc_run⟩ := List.mem_map.1 hmem_map
        have hsc_v := (hsc.1 sc hsc_mem).1
        have hsnd := liftAltQuotToSymP_sound O hg.2.1 hsc_v hsc_run
        refine ⟨?_, hsnd.1.2.1.trans hrr_X2⟩
        have hd_le := hsnd.2.2
        omega
    have hsyms_len : syms.length ≤ X := by
      have h1 : syms.length ≤ symOpts.length := List.length_filterMap_le id symOpts
      have h2 : symOpts.length = subCands.length := by simp [symOpts, Prog.run_mapM]
      omega
    have hc5 : (syms.mapM (candsFromSymQuotP r m)).cost O ≤
        X * (Kc * (X + 3 * (X * X) + 2) ^ Kc) := by
      have hper : ∀ sym ∈ syms, (candsFromSymQuotP r m sym).cost O ≤
          Kc * (X + 3 * (X * X) + 2) ^ Kc := fun sym hsym => by
        obtain ⟨hd, hk⟩ := hsyms_valid_len sym hsym
        have harg : r + m + sym.diagGens.length + sym.kerGens.length + 2 ≤
            X + 3 * (X * X) + 2 := by
          dsimp only [X] at *; omega
        exact (hKc r m sym).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
      have hm1 := Prog.cost_mapM_le O (candsFromSymQuotP r m) syms hper
      exact hm1.trans (Nat.mul_le_mul_right _ hsyms_len)
    have hc_poly : (simsReduceP hGens).cost O + (perfCorePtsP r reds).cost O +
        (subCands.mapM (liftAltQuotToSymP r m reds gGens)).cost O +
        (syms.mapM (candsFromSymQuotP r m)).cost O ≤ Mp * X ^ Kp := by
      calc _ ≤ P X := by dsimp only [P]; omega
        _ ≤ Kp * (X + 2) ^ Kp := hKp X
        _ ≤ Kp * (2 * X) ^ Kp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = Mp * X ^ Kp := by rw [mul_pow]; dsimp only [Mp]; ring
    have hpow2 : 1 ≤ 2 ^ (K * r) := Nat.one_le_pow _ _ (by omega)
    have hK_Kp : Kp ≤ K := by dsimp only [K]; omega
    have hK_Ksq : Ksq ≤ K := by dsimp only [K]; omega
    have hK_2Ksq : 2 * Ksq ≤ K := by dsimp only [K]; omega
    have hKp_bound : Mp * X ^ Kp ≤ Mp * 2 ^ (K * r) * X ^ K := by
      calc Mp * X ^ Kp ≤ Mp * X ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hK_Kp)
        _ = Mp * X ^ K * 1 := (mul_one _).symm
        _ ≤ Mp * X ^ K * 2 ^ (K * r) := Nat.mul_le_mul_left _ hpow2
        _ = Mp * 2 ^ (K * r) * X ^ K := by ring
    have hKsq_bound : Msq * 2 ^ (Ksq * r) * (X ^ 2) ^ Ksq ≤ Msq * 2 ^ (K * r) * X ^ K := by
      calc Msq * 2 ^ (Ksq * r) * (X ^ 2) ^ Ksq
          = Msq * 2 ^ (Ksq * r) * X ^ (2 * Ksq) := by rw [← pow_mul]
        _ ≤ Msq * 2 ^ (K * r) * X ^ K :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r hK_Ksq)))
            (Nat.pow_le_pow_right hX1 hK_2Ksq)
    calc _ ≤ Mp * 2 ^ (K * r) * X ^ K + Msq * 2 ^ (K * r) * X ^ K := by omega
      _ = (Mp + Msq) * 2 ^ (K * r) * X ^ K := by ring
      _ ≤ K * 2 ^ (K * r) * X ^ K :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [K]; omega))
  · rw [dite_eq_right hm, Prog.cost_pure']
    exact Nat.zero_le _

end CompletenessAndCost

end GaloisGroups.E2E.Primitive
