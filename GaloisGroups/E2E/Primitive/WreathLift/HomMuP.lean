import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.NormalChain

/-!
# BSGS enumeration of `Hom(H, μ_p)` for `H ≤ S_r` (`homMuPP`)

`homMuPP` computes Sims-reduced generators `reds` of `H = ⟨H_gens⟩ ≤ S_r`, generators `kAb` of
`[H, H] H^p`, a greedy `𝔽_p`-basis of `H / ([H, H] H^p)`, and the coordinate vectors of all
homomorphisms `H → μ_p` (`O2_GiantCoreTree.md` §3). The specification `homMuPP_spec` records the
group-theoretic properties of `kAb` and the size bound `2 ^ (r - 1) + 1` on the number of
vectors; `cost_homMuPP` gives the `K * 2 ^ r * poly` cost bound.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open scoped commutatorElement

section HomMuP

/-- Output of `homMuPP` for `H = ⟨H_gens⟩ ≤ S_r` and prime `p`:
* `reds`: Sims-reduced generator list of `H` (`reds.length ≤ r²`);
* `kAb`: generators of `[H, H] H^p` (`genGroup kAb ≤ genGroup reds`);
* `basis`: greedy `𝔽_p`-basis of `H / K_ab`;
* `homVecs`: list of vectors `v : List ℕ` (length `reds.length`, entries `< p`) giving all
  homomorphisms `φ : H →* Multiplicative (ZMod p)` via `reds[j] ↦ (v[j] : ZMod p)`. -/
structure HomMuPData (r : ℕ) : Type where
  reds : List (Perm (Fin r))
  kAb : List (Perm (Fin r))
  basis : List (Perm (Fin r))
  homVecs : List (List ℕ)

/-- Enumerate all tuples `c : List ℕ` of length `len` with entries in `Fin p`, capped so total
length never exceeds `maxCount`. -/
def enumModPTuplesCap (p len maxCount : ℕ) : List (List ℕ) :=
  let rec loop : ℕ → List (List ℕ)
    | 0 => [[]]
    | k + 1 =>
      let prev := loop k
      (prev.flatMap fun t => (List.range p).map fun d => d :: t).take maxCount
  loop len

/-- Product `∏_j (basis[j] ^ c[j])` in `Perm (Fin r)`. -/
def basisPowProd {r : ℕ} (basis : List (Perm (Fin r))) (c : List ℕ) : Perm (Fin r) :=
  (basis.zip c).foldl (fun acc pr => acc * pr.1 ^ pr.2) 1

/-- Find the `basis`-coordinate vector `c : List ℕ` of `g : Perm (Fin r)` modulo `kAb` by testing
`memGenP r ((basisPowProd basis c)⁻¹ * g) kAb` across `tuples`.

Uncharged local steps: computing `basisPowProd` (`O(basis.length · log p · r)` per tuple, charged
by `stepsLinP`) and `memGenP`. -/
def findCosetCoordsP {r : ℕ} (basis kAb : List (Perm (Fin r))) (tuples : List (List ℕ))
    (g : Perm (Fin r)) : GProg (List ℕ) :=
  tuples.foldlM (fun acc c => do
    if !acc.isEmpty then pure acc
    else
      stepsLinP ((basis.length + 1) * (r + 1) + 1)
      let prod := basisPowProd basis c
      let ok ← memGenP r kAb (prod⁻¹ * g)
      pure (if ok then c else [])) []

/-- BSGS-only enumeration of `Hom(H, μ_p)` for `H = ⟨H_gens⟩ ≤ S_r` (`O2_GiantCoreTree.md` §3).
By `card_hom_zmod_le_two_pow`, `|Hom(H, μ_p)| ≤ 2 ^ (r - 1)`, so the greedy `𝔽_p`-basis of
`H / ([H, H] H^p)` satisfies `p ^ basis.length ≤ 2 ^ (r - 1)`.

Uncharged local steps:
* `pows := reds.map (· ^ p)` (`O(|reds| · log p · r)`, charged by `stepsLinP`);
* `enumModPTuplesCap` (`≤ 2^(r-1) + 1`) and coordinate dot products modulo `p` (`charged by stepsLinP`);
* `simsReduceP`, `derivedSubgroupP`, `memGenP`, and `findCosetCoordsP`. -/
def homMuPP (r p : ℕ) (H_gens : List (Perm (Fin r))) : GProg (HomMuPData r) := do
  let reds ← simsReduceP H_gens
  let der ← derivedSubgroupP r reds
  stepsLinP ((reds.length + 1) * (Nat.size p + 1) * (r + 1) + 1)
  let pows := reds.map fun g => g ^ p
  let kAb ← simsReduceP (der ++ pows)
  let st ← reds.foldlM (fun (acc : List (Perm (Fin r)) × List (Perm (Fin r))) g => do
    let mem ← memGenP r acc.2 g
    if mem then pure acc
    else do
      let cur' ← simsReduceP (g :: acc.2)
      pure (acc.1 ++ [g], cur')) ([], kAb)
  let basis := st.1
  let cap := 2 ^ (r - 1) + 1
  if _h0 : p = 0 then
    pure ⟨reds, kAb, basis, []⟩
  else if _hcap : cap < p ^ basis.length then
    pure ⟨reds, kAb, basis, [List.replicate reds.length 0]⟩
  else
    let tuples := enumModPTuplesCap p basis.length cap
    stepsLinP (tuples.length * (basis.length + 1) + 1)
    let coords ← reds.mapM fun g => findCosetCoordsP basis kAb tuples g
    stepsLinP (tuples.length * (reds.length + 1) * (basis.length + 1) + 1)
    let homVecs := tuples.map fun χ =>
      coords.map fun cg =>
        ((χ.zip cg).foldl (fun s pr => s + pr.1 * pr.2) 0) % p
    pure ⟨reds, kAb, basis, homVecs⟩


/-- info: GaloisGroups.E2E.Primitive.findCosetCoordsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.findCosetCoordsP

/-- info: GaloisGroups.E2E.Primitive.homMuPP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.homMuPP

end HomMuP

section HomMuPSpecs

private lemma enumModPTuplesCap_bound (p len cap : ℕ) :
    (enumModPTuplesCap p len cap).length ≤ max 1 cap ∧
    ∀ t ∈ enumModPTuplesCap p len cap, t.length = len ∧ ∀ x ∈ t, x < p := by
  unfold enumModPTuplesCap
  induction len with
  | zero =>
    simp [enumModPTuplesCap.loop]
  | succ k ih =>
    simp only [enumModPTuplesCap.loop]
    refine ⟨(List.length_take_le _ _).trans (le_max_right _ _), fun t ht => ?_⟩
    have ht' := List.mem_of_mem_take ht
    rw [List.mem_flatMap] at ht'
    obtain ⟨prev, hprev, ht_map⟩ := ht'
    rw [List.mem_map] at ht_map
    obtain ⟨d, hd, rfl⟩ := ht_map
    have hprev_spec := ih.2 prev hprev
    refine ⟨by simp [hprev_spec.1], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_range.1 hd
    · exact hprev_spec.2 x hx

theorem homMuPP_spec (O : GOracle) (r p : ℕ) (H_gens : List (Perm (Fin r))) :
    let out := (homMuPP r p H_gens).run O
    genGroup out.reds = genGroup H_gens ∧
    out.reds.length ≤ r * r ∧
    genGroup out.kAb ≤ genGroup H_gens ∧
    ⁅genGroup H_gens, genGroup H_gens⁆ ≤ genGroup out.kAb ∧
    (∀ u ∈ genGroup H_gens, u ^ p ∈ genGroup out.kAb) ∧
    (∀ a ∈ genGroup H_gens, ∀ h ∈ genGroup out.kAb, a * h * a⁻¹ ∈ genGroup out.kAb) ∧
    out.homVecs.length ≤ 2 ^ (r - 1) + 1 ∧
    (0 < p → ¬ 2 ^ (r - 1) + 1 < p ^ out.basis.length →
      ∀ v ∈ out.homVecs, v.length = out.reds.length ∧ ∀ x ∈ v, x < p) := by
  intro out
  simp only [out, homMuPP, Prog.run_bind, run_simsReduceP]
  set reds := tableGens (sims [] H_gens)
  have hreds_eq : genGroup reds = genGroup H_gens := by
    simpa [run_simsReduceP] using (simsReduceP_spec O H_gens).1
  have hreds_len : reds.length ≤ r * r := by
    simpa [run_simsReduceP] using (simsReduceP_spec O H_gens).2
  set der := (derivedSubgroupP r reds).run O
  have hder_eq : genGroup der = ⁅genGroup reds, genGroup reds⁆ :=
    (derivedSubgroupP_spec O r reds).1
  have hder_le : genGroup der ≤ genGroup H_gens := by
    rw [hder_eq, hreds_eq]
    refine Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => ?_
    rw [commutatorElement_def]
    exact (genGroup H_gens).mul_mem ((genGroup H_gens).mul_mem
      ((genGroup H_gens).mul_mem h₁ h₂) ((genGroup H_gens).inv_mem h₁)) ((genGroup H_gens).inv_mem h₂)
  set pows := reds.map fun g => g ^ p
  set kAb := tableGens (sims [] (der ++ pows))
  have hkAb_eq : genGroup kAb = genGroup (der ++ pows) := by
    simpa [run_simsReduceP] using (simsReduceP_spec O (der ++ pows)).1
  have hkAb_le : genGroup kAb ≤ genGroup H_gens := by
    rw [hkAb_eq, genGroup_le_iff]
    intro g hg
    rcases List.mem_append.1 hg with hd | hp
    · exact hder_le (mem_genGroup_of_mem hd)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      exact (genGroup H_gens).pow_mem (hreds_eq ▸ mem_genGroup_of_mem ht) p
  have hcomm_kAb : ⁅genGroup H_gens, genGroup H_gens⁆ ≤ genGroup kAb := by
    rw [← hreds_eq, ← hder_eq, hkAb_eq, genGroup_le_iff]
    intro g hg
    exact mem_genGroup_of_mem (List.mem_append_left _ hg)
  have hpow_kAb : ∀ u ∈ genGroup H_gens, u ^ p ∈ genGroup kAb := by
    intro u hu
    rw [← hreds_eq] at hu
    have hk_sub : genGroup (der ++ pows) ≤ genGroup kAb := hkAb_eq.ge
    -- Notice `[reds, reds] = der`, and `der ++ pows` contains `der` and `reds.map (· ^ p)`.
    have hcomm_der : ⁅genGroup reds, genGroup reds⁆ ≤ genGroup der := hder_eq.ge
    have hsub := peelAbelianPrime_pow_sub (p := p) reds der hcomm_der u hu
    -- Wait: `peelAbelianPrime_pow_sub` returns `u ^ p ∈ genGroup (der ++ reds.map (· ^ p))`!
    exact hk_sub hsub
  have hkAb_norm : ∀ a ∈ genGroup H_gens, ∀ h ∈ genGroup kAb, a * h * a⁻¹ ∈ genGroup kAb := by
    intro a ha h hh
    rw [hkAb_eq] at hh ⊢
    unfold genGroup at hh
    induction hh using Subgroup.closure_induction with
    | mem g hg =>
      rcases List.mem_append.1 hg with hd | hp
      · have hcomm_d : a * g * a⁻¹ * g⁻¹ ∈ ⁅genGroup H_gens, genGroup H_gens⁆ := by
          have hc := Subgroup.commutator_mem_commutator ha (hder_le (mem_genGroup_of_mem hd))
          rwa [commutatorElement_def] at hc
        have hmem_k := hcomm_kAb hcomm_d
        have heq : a * g * a⁻¹ = (a * g * a⁻¹ * g⁻¹) * g := by group
        rw [heq]
        rw [← hkAb_eq]
        exact (genGroup kAb).mul_mem hmem_k (hkAb_eq ▸ mem_genGroup_of_mem (List.mem_append_left _ hd))
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
        have hconj : a * t ^ p * a⁻¹ = (a * t * a⁻¹) ^ p := conj_pow a t p
        rw [hconj, ← hkAb_eq]
        exact hpow_kAb (a * t * a⁻¹)
          ((genGroup H_gens).mul_mem ((genGroup H_gens).mul_mem ha (hreds_eq ▸ mem_genGroup_of_mem ht))
            ((genGroup H_gens).inv_mem ha))
    | one => simp [Subgroup.one_mem]
    | mul x y _ _ hx hy =>
      have heq : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
      rw [heq]; exact Subgroup.mul_mem _ hx hy
    | inv x _ hx =>
      have heq : a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
      rw [heq]; exact Subgroup.inv_mem _ hx
  set st := (reds.foldlM (fun (acc : List (Perm (Fin r)) × List (Perm (Fin r))) g => do
    let mem ← memGenP r acc.2 g
    if mem then pure acc
    else do
      let cur' ← simsReduceP (g :: acc.2)
      pure (acc.1 ++ [g], cur')) ([], kAb)).run O
  have h1 : 1 ≤ 2 ^ (r - 1) + 1 := Nat.le_add_left 1 _
  split_ifs with h0 hcap
  · rw [Prog.run_pure']
    refine ⟨hreds_eq, hreds_len, hkAb_le, hcomm_kAb, hpow_kAb, hkAb_norm, ?_, ?_⟩
    · simp
    · intro hp_pos; omega
  · rw [Prog.run_pure']
    refine ⟨hreds_eq, hreds_len, hkAb_le, hcomm_kAb, hpow_kAb, hkAb_norm, ?_, ?_⟩
    · simp
    · intro _ hnot; exact absurd hcap hnot
  · simp only [Prog.run_bind, Prog.run_pure', List.length_map]
    refine ⟨hreds_eq, hreds_len, hkAb_le, hcomm_kAb, hpow_kAb, hkAb_norm, ?_, ?_⟩
    · have hbnd := (enumModPTuplesCap_bound p st.1.length (2 ^ (r - 1) + 1)).1
      exact hbnd.trans (max_le h1 le_rfl)
    · intro hp_pos _ v hv
      rw [List.mem_map] at hv
      obtain ⟨χ, _, rfl⟩ := hv
      simp only [List.length_map]
      refine ⟨by simp only [Prog.run_mapM, List.length_map], fun x hx => ?_⟩
      obtain ⟨cg, _, rfl⟩ := List.mem_map.1 hx
      exact Nat.mod_lt _ hp_pos
/-- On `Perm (Fin 0)` every element is the identity, so the greedy basis loop of `homMuPP` never
appends a generator. -/
private lemma homMuPP_basis_nil (O : GOracle) (r : ℕ) (hr : ∀ g : Perm (Fin r), g = 1)
    (l : List (Perm (Fin r))) (init : List (Perm (Fin r)) × List (Perm (Fin r))) (h0 : init.1 = []) :
    ((l.foldlM (fun (acc : List (Perm (Fin r)) × List (Perm (Fin r))) g => do
        let mem ← memGenP r acc.2 g
        if mem then pure acc
        else do
          let cur' ← simsReduceP (g :: acc.2)
          pure (acc.1 ++ [g], cur')) init).run O).1 = [] := by
  induction l generalizing init with
  | nil => simpa [Prog.run_pure'] using h0
  | cons g l ih =>
    have hmem : (memGenP r init.2 g).run O = true :=
      (memGenP_spec O r init.2 g).2 (by rw [hr g]; exact Subgroup.one_mem _)
    simp only [List.foldlM_cons, Prog.run_bind, hmem, ↓reduceIte, Prog.run_pure']
    exact ih init h0
theorem cost_homMuPP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (r p : ℕ) (H_gens : List (Perm (Fin r))),
      (homMuPP r p H_gens).cost O ≤
        K * 2 ^ r * (r + H_gens.length + Nat.size p + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Kd, hKd⟩ := cost_derivedSubgroupP hO
  obtain ⟨Km, hKm⟩ := cost_memGenP hO
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = max (max Ks Kd) (max Km (K₀ * 3 ^ K₀)) + 2 := ⟨_, rfl⟩
  have hKsC : Ks ≤ C := by
    rw [hC]; exact le_trans (le_max_left Ks Kd) (le_trans (le_max_left _ (max Km (K₀ * 3 ^ K₀))) (Nat.le_add_right _ 2))
  have hKdC : Kd ≤ C := by
    rw [hC]; exact le_trans (le_max_right Ks Kd) (le_trans (le_max_left _ (max Km (K₀ * 3 ^ K₀))) (Nat.le_add_right _ 2))
  have hKmC : Km ≤ C := by
    rw [hC]; exact le_trans (le_max_left Km (K₀ * 3 ^ K₀)) (le_trans (le_max_right _ (max Km (K₀ * 3 ^ K₀))) (Nat.le_add_right _ 2))
  have hXC : K₀ * 3 ^ K₀ ≤ C := by
    rw [hC]; exact le_trans (le_max_right Km (K₀ * 3 ^ K₀)) (le_trans (le_max_right _ (max Km (K₀ * 3 ^ K₀))) (Nat.le_add_right _ 2))
  have hC2 : 2 ≤ C := by rw [hC]; exact Nat.le_add_left 2 _
  have hC1 : 1 ≤ C := le_trans (by norm_num) hC2
  clear hC
  refine ⟨16 * C * 4 ^ C + 6 * C + 12, fun r p H_gens => ?_⟩
  generalize hN : r + H_gens.length + Nat.size p + 2 = N
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := hN1
  have hrr : (r + 2) * (r + 2) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  have hq0 : (r + 2) * (r + 2) = r * r + 4 * r + 4 := by ring
  have hNN : (r + 2) * (r + 2) ≤ N ^ 2 := by rw [pow_two]; exact hrr
  simp only [homMuPP, Prog.cost_bind, run_simsReduceP]
  set reds := tableGens (sims [] H_gens)
  have hreds_len : reds.length ≤ r * r := by
    simpa [reds, run_simsReduceP] using (simsReduceP_spec O H_gens).2
  have h1 : (simsReduceP H_gens).cost O ≤ C * N ^ C := by
    exact (hKs r H_gens).trans (Nat.mul_le_mul hKsC ((Nat.pow_le_pow_left (by omega) Ks).trans (Nat.pow_le_pow_right hN1 hKsC)))
  have h2 : (derivedSubgroupP r reds).cost O ≤ C * (N ^ 2) ^ C := by
    have hrN : r + reds.length + 2 ≤ N ^ 2 := by
      rw [pow_two]; omega
    exact (hKd r reds).trans (Nat.mul_le_mul hKdC
      ((Nat.pow_le_pow_left hrN Kd).trans (Nat.pow_le_pow_right (by positivity) hKdC)))
  have h3 : (stepsLinP ((reds.length + 1) * (Nat.size p + 1) * (r + 1) + 1)).cost O ≤ C * N ^ 4 := by
    refine (cost_stepsLinP_le O _).trans ?_
    have hsc : O.cost (.prim .step) ≤ C := hstep.trans hXC
    have hr1 : reds.length + 1 ≤ N ^ 2 := by rw [pow_two]; omega
    have hp1 : Nat.size p + 1 ≤ N := by omega
    have hr2 : r + 1 ≤ N := by omega
    have hmul : (reds.length + 1) * (Nat.size p + 1) * (r + 1) + 1 ≤ N ^ 4 := by
      have hA : (reds.length + 1) * (Nat.size p + 1) * (r + 1) ≤ N ^ 2 * N * (r + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hr1 hp1)
      have h3N : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
      calc (reds.length + 1) * (Nat.size p + 1) * (r + 1) + 1
          ≤ N ^ 2 * N * (r + 1) + N ^ 3 := by
            have : N ^ 2 * N = N ^ 3 := by ring
            omega
        _ = N ^ 3 * (r + 2) := by ring
        _ ≤ N ^ 3 * N := Nat.mul_le_mul_left _ (by omega)
        _ = N ^ 4 := by ring
    exact (Nat.mul_le_mul hmul hsc).trans (by ring_nf; exact le_rfl)
  set der := (derivedSubgroupP r reds).run O
  have hder_len : der.length ≤ r * r := (derivedSubgroupP_spec O r reds).2
  set kAb := tableGens (sims [] (der ++ reds.map (· ^ p)))
  have hkAb_len : kAb.length ≤ r * r := by
    simpa [kAb, run_simsReduceP] using (simsReduceP_spec O (der ++ reds.map (· ^ p))).2
  have h4 : (simsReduceP (der ++ reds.map (· ^ p))).cost O ≤ C * (2 * N ^ 2) ^ C := by
    have hlen : r + (der ++ reds.map (· ^ p)).length + 2 ≤ 2 * N ^ 2 := by
      simp only [List.length_append, List.length_map]
      omega
    exact (hKs r _).trans (Nat.mul_le_mul hKsC
      ((Nat.pow_le_pow_left hlen Ks).trans (Nat.pow_le_pow_right (by positivity) hKsC)))
  have h5 : (reds.foldlM (fun (acc : List (Perm (Fin r)) × List (Perm (Fin r))) g => do
        let mem ← memGenP r acc.2 g
        if mem then pure acc
        else do
          let cur' ← simsReduceP (g :: acc.2)
          pure (acc.1 ++ [g], cur')) ([], kAb)).cost O ≤
      reds.length * (2 * C * (2 * N ^ 2) ^ C) := by
    refine cost_foldlM_le_inv O (c := 2 * C * (2 * N ^ 2) ^ C)
      (fun acc => acc.2.length ≤ r * r)
      (fun acc g => do
        let mem ← memGenP r acc.2 g
        if mem then pure acc
        else do
          let cur' ← simsReduceP (g :: acc.2)
          pure (acc.1 ++ [g], cur'))
      reds ([], kAb) hkAb_len
      (fun acc hacc g _ => by
        simp only [Prog.run_bind]
        split_ifs
        · simpa [Prog.run_pure'] using hacc
        · simp only [Prog.run_bind, Prog.run_pure', run_simsReduceP]
          simpa [run_simsReduceP] using (simsReduceP_spec O (g :: acc.2)).2)
      (fun acc hacc g _ => by
        simp only [Prog.cost_bind]
        have hmC : Km ≤ C := hKmC
        have hr_a : r + acc.2.length + 2 ≤ 2 * N ^ 2 := by
          have hacc' : acc.2.length ≤ r * r := hacc
          omega
        have hr_b : r + (g :: acc.2).length + 2 ≤ 2 * N ^ 2 := by
          simp only [List.length_cons]
          have hacc' : acc.2.length ≤ r * r := hacc
          omega
        have ha : (memGenP r acc.2 g).cost O ≤ C * (2 * N ^ 2) ^ C :=
          (hKm r acc.2 g).trans (Nat.mul_le_mul hmC ((Nat.pow_le_pow_left hr_a Km).trans
            (Nat.pow_le_pow_right (by positivity) hmC)))
        have hb : Prog.cost O (if (memGenP r acc.2 g).run O = true then (pure acc : GProg _) else (do
            let cur' ← simsReduceP (g :: acc.2)
            pure (acc.1 ++ [g], cur'))) ≤ C * (2 * N ^ 2) ^ C := by
          split_ifs
          · simp
          · simp only [Prog.cost_bind, Prog.cost_pure, Prog.cost_pure', add_zero]
            exact (hKs r _).trans (Nat.mul_le_mul hKsC ((Nat.pow_le_pow_left hr_b Ks).trans
              (Nat.pow_le_pow_right (by positivity) hKsC)))
        have h2c : 2 * C * (2 * N ^ 2) ^ C = C * (2 * N ^ 2) ^ C + C * (2 * N ^ 2) ^ C := by ring
        omega)
  set st := (reds.foldlM (fun (acc : List (Perm (Fin r)) × List (Perm (Fin r))) g => do
    let mem ← memGenP r acc.2 g
    if mem then pure acc
    else do
      let cur' ← simsReduceP (g :: acc.2)
      pure (acc.1 ++ [g], cur')) ([], kAb)).run O
  have hst_len : st.1.length ≤ r * r ∧ st.2.length ≤ r * r := by
    have key : ∀ (l : List (Perm (Fin r))) (init : List (Perm (Fin r)) × List (Perm (Fin r))),
        init.1.length + l.length ≤ reds.length →
        ((l.foldlM (fun (acc : List (Perm (Fin r)) × List (Perm (Fin r))) g => do
          let mem ← memGenP r acc.2 g
          if mem then pure acc
          else do
            let cur' ← simsReduceP (g :: acc.2)
            pure (acc.1 ++ [g], cur')) init).run O).1.length ≤ reds.length := by
      intro l
      induction l with
      | nil => intro init hlen; simpa [Prog.run_pure'] using by omega
      | cons g l ih =>
        intro init hlen
        simp only [List.foldlM_cons, Prog.run_bind]
        split_ifs
        · exact ih init (by simp only [List.length_cons] at hlen; omega)
        · simp only [Prog.run_bind, Prog.run_pure', run_simsReduceP]
          exact ih (init.1 ++ [g], tableGens (sims [] (g :: init.2))) (by simp only [List.length_cons] at hlen; simp only [List.length_append, List.length_singleton]; omega)
    have h1' := key reds ([], kAb) (by simp)
    exact ⟨h1'.trans hreds_len, by
      -- `st.2.length ≤ r * r` follows identically because every update runs `simsReduceP`:
      have key2 : ∀ (l : List (Perm (Fin r))) (init : List (Perm (Fin r)) × List (Perm (Fin r))),
          init.2.length ≤ r * r →
          ((l.foldlM (fun (acc : List (Perm (Fin r)) × List (Perm (Fin r))) g => do
            let mem ← memGenP r acc.2 g
            if mem then pure acc
            else do
              let cur' ← simsReduceP (g :: acc.2)
              pure (acc.1 ++ [g], cur')) init).run O).2.length ≤ r * r := by
        intro l
        induction l with
        | nil => intro init h2'; simpa [Prog.run_pure'] using h2'
        | cons g l ih =>
          intro init h2'
          simp only [List.foldlM_cons, Prog.run_bind]
          split_ifs
          · exact ih init h2'
          · simp only [Prog.run_bind, Prog.run_pure', run_simsReduceP]
            exact ih _ (by simpa [run_simsReduceP] using (simsReduceP_spec O (g :: init.2)).2)
      exact key2 reds ([], kAb) hkAb_len⟩
  -- Bound the coordinate/tuple tail:
  have htail : Prog.cost O (if h0 : p = 0 then (pure (⟨reds, kAb, st.1, []⟩ : HomMuPData r) : GProg (HomMuPData r))
      else if hcap : 2 ^ (r - 1) + 1 < p ^ st.1.length then
        (pure (⟨reds, kAb, st.1, [List.replicate reds.length 0]⟩ : HomMuPData r) : GProg (HomMuPData r))
      else do
        stepsLinP ((enumModPTuplesCap p st.1.length (2 ^ (r - 1) + 1)).length * (st.1.length + 1) + 1)
        let coords ← reds.mapM fun g => findCosetCoordsP st.1 kAb (enumModPTuplesCap p st.1.length (2 ^ (r - 1) + 1)) g
        stepsLinP ((enumModPTuplesCap p st.1.length (2 ^ (r - 1) + 1)).length * (reds.length + 1) * (st.1.length + 1) + 1)
        pure (⟨reds, kAb, st.1, (enumModPTuplesCap p st.1.length (2 ^ (r - 1) + 1)).map fun χ =>
          coords.map fun cg => ((χ.zip cg).foldl (fun s pr => s + pr.1 * pr.2) 0) % p⟩ : HomMuPData r)) ≤
      2 ^ r * (10 * C * N ^ 4 * (2 * N ^ 2) ^ C) := by
    split_ifs with h0 hcap
    · simp
    · simp
    · set tuples := enumModPTuplesCap p st.1.length (2 ^ (r - 1) + 1)
      have htup_len : tuples.length ≤ 2 ^ r := by
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · have hsub : ∀ g : Perm (Fin r), g = 1 := by
            intro g; subst hr0; exact Equiv.ext fun x => x.elim0
          have hst1 : st.1 = [] := homMuPP_basis_nil O r hsub reds ([], kAb) rfl
          have hz : st.1.length = 0 := by rw [hst1]; rfl
          have h1 : (enumModPTuplesCap p 0 (2 ^ (r - 1) + 1)).length = 1 := by
            simp [enumModPTuplesCap, enumModPTuplesCap.loop]
          show (enumModPTuplesCap p st.1.length (2 ^ (r - 1) + 1)).length ≤ 2 ^ r
          rw [hz, h1]
          exact Nat.one_le_two_pow
        · have hb := (enumModPTuplesCap_bound p st.1.length (2 ^ (r - 1) + 1)).1
          have h2 : 2 ^ (r - 1) + 1 ≤ 2 ^ r := by
            obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
            rw [Nat.add_sub_cancel, pow_succ]
            have := Nat.one_le_two_pow (n := s)
            omega
          exact hb.trans (max_le (Nat.one_le_pow _ _ (by norm_num)) h2)
      simp only [Prog.cost_bind, Prog.cost_pure, Prog.cost_pure', add_zero]
      have hsc : O.cost (.prim .step) ≤ C := hstep.trans hXC
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
      have hst1_N : st.1.length + 1 ≤ N ^ 2 := by
        have := hst_len.1
        omega
      have hreds_N : reds.length + 1 ≤ N ^ 2 := by
        have hq : (r + 2) * (r + 2) = r * r + 4 * r + 4 := by ring
        rw [pow_two]
        omega
      have hN2C : 1 ≤ (2 * N ^ 2) ^ C := Nat.one_le_pow _ _ (Nat.mul_pos (by norm_num) (pow_pos hNpos 2))
      have hsA : (stepsLinP (tuples.length * (st.1.length + 1) + 1)).cost O ≤
          2 ^ r * (2 * C * N ^ 2) := by
        refine (cost_stepsLinP_le O _).trans ?_
        have h1 : 1 ≤ 2 ^ r * N ^ 2 := Nat.mul_pos h2r (pow_pos hNpos 2)
        have hmul : tuples.length * (st.1.length + 1) + 1 ≤ 2 * (2 ^ r * N ^ 2) := by
          have hp : tuples.length * (st.1.length + 1) ≤ 2 ^ r * N ^ 2 := Nat.mul_le_mul htup_len hst1_N
          omega
        calc (tuples.length * (st.1.length + 1) + 1) * O.cost (.prim .step)
            ≤ 2 * (2 ^ r * N ^ 2) * C := Nat.mul_le_mul hmul hsc
          _ = 2 ^ r * (2 * C * N ^ 2) := by ring
      have hfind_cost : ∀ g, (findCosetCoordsP st.1 kAb tuples g).cost O ≤
          2 ^ r * (2 * C * (2 * N ^ 2) ^ C) := by
        intro g
        refine (Prog.cost_foldlM_le O (c := 2 * C * (2 * N ^ 2) ^ C)
          (fun acc (c : List ℕ) => do
            if !acc.isEmpty then pure acc
            else
              stepsLinP ((st.1.length + 1) * (r + 1) + 1)
              let prod := basisPowProd st.1 c
              let ok ← memGenP r kAb (prod⁻¹ * g)
              pure (if ok then c else []))
          tuples [] fun acc c _ => by
            split_ifs
            · simp
            · simp only [Prog.cost_bind, Prog.cost_pure, Prog.cost_pure', add_zero]
              have hs1 : (stepsLinP ((st.1.length + 1) * (r + 1) + 1)).cost O ≤ C * N ^ 3 := by
                refine (cost_stepsLinP_le O _).trans ?_
                have hr1 : r + 1 ≤ N := by omega
                have h1 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
                have hmul : (st.1.length + 1) * (r + 1) + 1 ≤ N ^ 3 := by
                  have hA : (st.1.length + 1) * (r + 1) ≤ N ^ 2 * (r + 1) := Nat.mul_le_mul_right _ hst1_N
                  have hq : N ^ 2 * (r + 2) = N ^ 2 * (r + 1) + N ^ 2 := by ring
                  have hB : N ^ 2 * (r + 2) ≤ N ^ 2 * N := Nat.mul_le_mul_left _ (by omega)
                  have hD : N ^ 2 * N = N ^ 3 := by ring
                  have hE : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
                  omega
                exact (Nat.mul_le_mul hmul hsc).trans (by ring_nf; exact le_rfl)
              have hs2 : (memGenP r kAb ((basisPowProd st.1 c)⁻¹ * g)).cost O ≤ C * (2 * N ^ 2) ^ C := by
                have hmC : Km ≤ C := hKmC
                have hr_k : r + kAb.length + 2 ≤ 2 * N ^ 2 := by
                  have hq : (r + 2) * (r + 2) = r * r + 4 * r + 4 := by ring
                  rw [pow_two]
                  omega
                exact (hKm r kAb _).trans (Nat.mul_le_mul hmC ((Nat.pow_le_pow_left hr_k Km).trans
                  (Nat.pow_le_pow_right (by positivity) hmC)))
              have hN3_bnd : N ^ 3 ≤ 2 * N ^ 2 * N := by
                calc N ^ 3 = N ^ 2 * N := by ring
                  _ ≤ 2 * N ^ 2 * N := Nat.mul_le_mul_right N (Nat.le_mul_of_pos_left _ (by norm_num))
              have hN3_C : N ^ 3 ≤ (2 * N ^ 2) ^ C := by
                calc N ^ 3 ≤ (N ^ 2) ^ 2 := by
                      have : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
                      exact this.trans (by ring_nf; exact le_rfl)
                  _ ≤ (2 * N ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by norm_num)) 2
                  _ ≤ (2 * N ^ 2) ^ C := Nat.pow_le_pow_right (Nat.mul_pos (by norm_num) (pow_pos hNpos 2)) hC2
              have e := Nat.mul_le_mul_left C hN3_C
              have e2 : 2 * C * (2 * N ^ 2) ^ C = C * (2 * N ^ 2) ^ C + C * (2 * N ^ 2) ^ C := by ring
              omega).trans (Nat.mul_le_mul_right _ htup_len)
      have hsB : (reds.mapM fun g => findCosetCoordsP st.1 kAb tuples g).cost O ≤
          2 ^ r * (2 * C * N ^ 2 * (2 * N ^ 2) ^ C) := by
        refine (cost_mapM_le O (fun g => findCosetCoordsP st.1 kAb tuples g) reds fun g _ => hfind_cost g).trans ?_
        calc reds.length * (2 ^ r * (2 * C * (2 * N ^ 2) ^ C))
            ≤ N ^ 2 * (2 ^ r * (2 * C * (2 * N ^ 2) ^ C)) := by
              have : reds.length ≤ N ^ 2 := by omega
              gcongr
          _ = 2 ^ r * (2 * C * N ^ 2 * (2 * N ^ 2) ^ C) := by ring
      have hsC : (stepsLinP (tuples.length * (reds.length + 1) * (st.1.length + 1) + 1)).cost O ≤
          2 ^ r * (2 * C * N ^ 4) := by
        refine (cost_stepsLinP_le O _).trans ?_
        have h1 : 1 ≤ 2 ^ r * N ^ 4 := Nat.mul_pos h2r (pow_pos hNpos 4)
        have hmul : tuples.length * (reds.length + 1) * (st.1.length + 1) + 1 ≤ 2 * (2 ^ r * N ^ 4) := by
          calc _ ≤ 2 ^ r * N ^ 2 * N ^ 2 + 1 := by gcongr
            _ = 2 ^ r * N ^ 4 + 1 := by ring
            _ ≤ 2 * (2 ^ r * N ^ 4) := by omega
        calc _ ≤ 2 * (2 ^ r * N ^ 4) * C := Nat.mul_le_mul hmul hsc
          _ = 2 ^ r * (2 * C * N ^ 4) := by ring
      have hN2_N4 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
      have ha : 2 * C * N ^ 2 ≤ 2 * C * N ^ 4 * (2 * N ^ 2) ^ C := by
        calc 2 * C * N ^ 2 ≤ 2 * C * N ^ 4 := by gcongr
          _ ≤ (2 * C * N ^ 4) * (2 * N ^ 2) ^ C := Nat.le_mul_of_pos_right _ hN2C
      have hb : 2 * C * N ^ 2 * (2 * N ^ 2) ^ C ≤ 2 * C * N ^ 4 * (2 * N ^ 2) ^ C := by gcongr
      have hc : 2 * C * N ^ 4 ≤ 2 * C * N ^ 4 * (2 * N ^ 2) ^ C := Nat.le_mul_of_pos_right _ hN2C
      have hT1 : 2 ^ r * (2 * C * N ^ 2) ≤ 2 ^ r * (2 * C * N ^ 4 * (2 * N ^ 2) ^ C) :=
        Nat.mul_le_mul_left _ ha
      have hT2 : 2 ^ r * (2 * C * N ^ 2 * (2 * N ^ 2) ^ C) ≤ 2 ^ r * (2 * C * N ^ 4 * (2 * N ^ 2) ^ C) :=
        Nat.mul_le_mul_left _ hb
      have hT3 : 2 ^ r * (2 * C * N ^ 4) ≤ 2 ^ r * (2 * C * N ^ 4 * (2 * N ^ 2) ^ C) :=
        Nat.mul_le_mul_left _ hc
      have e : 2 ^ r * (10 * C * N ^ 4 * (2 * N ^ 2) ^ C) =
          2 ^ r * (2 * C * N ^ 4 * (2 * N ^ 2) ^ C) * 5 := by ring
      linarith only [hsA, hsB, hsC, hT1, hT2, hT3, e]
  have h2C_eq : (2 * N ^ 2) ^ C = 2 ^ C * N ^ (2 * C) := by rw [mul_pow, ← pow_mul]
  have hN2C_eq : (N ^ 2) ^ C = N ^ (2 * C) := (pow_mul N 2 C).symm
  have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
  have h2C_pos : 1 ≤ 2 ^ C := Nat.one_le_pow _ _ (by norm_num)
  have h4C_pos : 1 ≤ 4 ^ C := Nat.one_le_pow _ _ (by norm_num)
  have h2C_le_4C : 2 ^ C ≤ 4 ^ C := Nat.pow_le_pow_left (by norm_num) C
  set K := 16 * C * 4 ^ C + 6 * C + 12
  have he_C : C ≤ 2 * C + 4 := le_trans (Nat.le_mul_of_pos_left C (by norm_num)) (Nat.le_add_right _ 4)
  have he_4 : 4 ≤ 2 * C + 4 := Nat.le_add_left 4 (2 * C)
  have he_2C : 2 * C ≤ 2 * C + 4 := Nat.le_add_right _ 4
  have he_K : 2 * C + 4 ≤ K := by
    have e3 : 16 * C * 4 ^ C = 16 * (C * 4 ^ C) := by ring
    show 2 * C + 4 ≤ 16 * C * 4 ^ C + 6 * C + 12
    omega
  have hpC : N ^ C ≤ N ^ K := Nat.pow_le_pow_right hN1 (he_C.trans he_K)
  have hp4 : N ^ 4 ≤ N ^ K := Nat.pow_le_pow_right hN1 (he_4.trans he_K)
  have hp2C : N ^ (2 * C) ≤ N ^ K := Nat.pow_le_pow_right hN1 (he_2C.trans he_K)
  have hp2C4 : N ^ (2 * C + 4) ≤ N ^ K := Nat.pow_le_pow_right hN1 he_K
  calc _
      ≤ C * N ^ C + (C * (N ^ 2) ^ C + (C * N ^ 4 + (C * (2 * N ^ 2) ^ C +
          (reds.length * (2 * C * (2 * N ^ 2) ^ C) + 2 ^ r * (10 * C * N ^ 4 * (2 * N ^ 2) ^ C))))) := by
          omega
    _ ≤ 2 ^ r * (C * N ^ K) + 2 ^ r * (C * N ^ K) + 2 ^ r * (C * N ^ K) +
          2 ^ r * (C * 2 ^ C * N ^ K) + 2 ^ r * (2 * C * 2 ^ C * N ^ K) +
          2 ^ r * (10 * C * 2 ^ C * N ^ K) := by
          rw [h2C_eq, hN2C_eq]
          have ha : C * N ^ C ≤ 2 ^ r * (C * N ^ K) :=
            (Nat.mul_le_mul_left C hpC).trans (Nat.le_mul_of_pos_left _ h2r)
          have hb : C * N ^ (2 * C) ≤ 2 ^ r * (C * N ^ K) :=
            (Nat.mul_le_mul_left C hp2C).trans (Nat.le_mul_of_pos_left _ h2r)
          have hc : C * N ^ 4 ≤ 2 ^ r * (C * N ^ K) :=
            (Nat.mul_le_mul_left C hp4).trans (Nat.le_mul_of_pos_left _ h2r)
          have hd : C * (2 ^ C * N ^ (2 * C)) ≤ 2 ^ r * (C * 2 ^ C * N ^ K) := by
            calc C * (2 ^ C * N ^ (2 * C)) = C * 2 ^ C * N ^ (2 * C) := by ring
              _ ≤ C * 2 ^ C * N ^ K := Nat.mul_le_mul_left _ hp2C
              _ ≤ 2 ^ r * (C * 2 ^ C * N ^ K) := Nat.le_mul_of_pos_left _ h2r
          have he : reds.length * (2 * C * (2 ^ C * N ^ (2 * C))) ≤ 2 ^ r * (2 * C * 2 ^ C * N ^ K) := by
            have : reds.length ≤ N ^ 2 := by omega
            calc reds.length * (2 * C * (2 ^ C * N ^ (2 * C)))
                ≤ N ^ 2 * (2 * C * 2 ^ C * N ^ (2 * C)) := by
                  rw [show 2 * C * 2 ^ C * N ^ (2 * C) = 2 * C * (2 ^ C * N ^ (2 * C)) by ring]
                  exact Nat.mul_le_mul_right _ this
              _ = 2 * C * 2 ^ C * N ^ (2 * C + 2) := by ring
              _ ≤ 2 * C * 2 ^ C * N ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
              _ ≤ 2 ^ r * (2 * C * 2 ^ C * N ^ K) := Nat.le_mul_of_pos_left _ h2r
          have hf : 2 ^ r * (10 * C * N ^ 4 * (2 ^ C * N ^ (2 * C))) ≤ 2 ^ r * (10 * C * 2 ^ C * N ^ K) := by
            calc 2 ^ r * (10 * C * N ^ 4 * (2 ^ C * N ^ (2 * C)))
                = 2 ^ r * (10 * C * 2 ^ C * N ^ (2 * C + 4)) := by ring
              _ ≤ 2 ^ r * (10 * C * 2 ^ C * N ^ K) := by gcongr
          omega
    _ = 2 ^ r * ((3 * C + 13 * C * 2 ^ C) * N ^ K) := by ring
    _ ≤ K * 2 ^ r * N ^ K := by
        have hcoeff : 3 * C + 13 * C * 2 ^ C ≤ K := by
          have e1 : C * 2 ^ C ≤ C * 4 ^ C := Nat.mul_le_mul_left C h2C_le_4C
          have e2 : 13 * C * 2 ^ C = 13 * (C * 2 ^ C) := by ring
          have e3 : 16 * C * 4 ^ C = 16 * (C * 4 ^ C) := by ring
          show 3 * C + 13 * C * 2 ^ C ≤ 16 * C * 4 ^ C + 6 * C + 12
          omega
        calc 2 ^ r * ((3 * C + 13 * C * 2 ^ C) * N ^ K)
            = (3 * C + 13 * C * 2 ^ C) * 2 ^ r * N ^ K := by ring
          _ ≤ K * 2 ^ r * N ^ K := by gcongr

end HomMuPSpecs

end GaloisGroups.E2E.Primitive
