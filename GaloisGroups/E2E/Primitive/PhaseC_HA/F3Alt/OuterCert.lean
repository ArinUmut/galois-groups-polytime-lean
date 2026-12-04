import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterEquiv
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcVBlocks
import GaloisGroups.E2E.Primitive.RelNF

set_option autoImplicit false

/-!
# `F3.alt` Outer Quotient Certification (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterCert`)

Computable outer-quotient recovery `buildPOutGeneralP` for ALL primes `p ≥ 2` and ALL `b ≥ 1`,
recovering `G₀ / (A_c × 1) ≤ C_2 × GL_b(p)` over `K₀ = ℚ(α₀)` via `SymPolyNF.symPolyNFP` and
`RelNF.landauLabRelP`, and lifting generators back to `GalLab f ℓ` via `liftOuterPerm` and
`simsReduceP`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable `buildPOutGeneralP` program -/

/-- Recover exact generators of `GalLab f ℓ` from a certified `F3.alt` model `(φ, φ_inv)`
satisfying `V ≤ G`, `A_c × 1 ≤ G₀`, and `G ≤ V ⋊ (S_c × GL_b(p))`.

Uncharged local steps:
* `findD0P`, `findD1P`, `findLambdaP`, `symPolyNFP`, `approxSLPRootsP`, `landauLabRelP`, and
  `simsReduceP` are charged by their oracle queries;
* building `conjPairs` and lifting generators: charged by `stepsP (f.natDegree + M + conjMeasure conjPairs + 1)`. -/
def buildPOutGeneralP (f : ℤ[X]) (a : List (ℚ × ℚ)) (K₀ : NFData) (p c b : ℕ)
    (hp : 2 ≤ p) (hc : 10 ≤ c) (_hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b))
    (φ : Fin f.natDegree → Fin (p ^ (altDim p c * b)))
    (φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  if !acvParamsOk p c b then
    pure none
  else
    let hpos : 0 < f.natDegree := by rw [hn]; exact Nat.pow_pos (by omega)
    let m := altDim p c * b
    let e := zvecEquivFin p m hp
    if !(φ ⟨0, hpos⟩ == e 0) then
      pure none
    else
      match ← findD0P f a p c b hp φ_inv with
      | none => pure none
      | some d₀ =>
        match ← findD1P f a p c b hp φ_inv with
        | none => pure none
        | some d₁ =>
          match ← findLambdaP f a p c b hp φ_inv d₀ d₁ with
          | none => pure none
          | some lam =>
            let ops := outerPairs p b hp
            let M := ops.length
            let E0 : List (SLP f.natDegree) :=
              ops.map fun pr => (outerSLPE p c b hp φ_inv d₀ d₁ lam pr.1 pr.2.1).toSLP
            let conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)) :=
              (List.finRange (p ^ m)).map fun idx =>
                let x := finToZvec p m hp idx
                let τx := conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl x)
                (SLP.mk [.var (φ_inv idx)], if idx.1 = 0 then E0 else E0.map (·.relabel τx))
            stepsP (f.natDegree + M + conjMeasure conjPairs + 1)
            let H_out ← symPolyNFP f a K₀ conjPairs
            let P_out := symSepPrec f conjPairs
            let a_out ← approxSLPRootsP f a P_out E0
            if hlen : a_out.length = M then
              if hM : 0 < M then
                match ← landauLabRelP K₀ H_out a_out M with
                | none => pure none
                | some gens_out =>
                  let lifted : List (Perm (Fin f.natDegree)) :=
                    gens_out.filterMap fun ρ =>
                      let img := (ρ ⟨0, by omega⟩).1
                      match ops[img]? with
                      | none => none
                      | some pr => some (liftOuterPerm p c b f.natDegree hp hc φ φ_inv pr)
                  let rawGens :=
                    modelTransGens p c b f.natDegree hp φ φ_inv ++
                    modelAcGens p c b f.natDegree hp φ φ_inv ++
                    lifted
                  let red ← simsReduceP rawGens
                  pure (some red)
              else pure none
            else pure none

section OuterCertComputable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.buildPOutGeneralP
end OuterCertComputable

/-! ### Section 2: Soundness and completeness of `buildPOutGeneralP` -/

noncomputable section OuterCertProofs

private lemma isCoprime_list_prod_right {R : Type*} [CommSemiring R] (a : R) :
    ∀ (l : List R), (∀ b ∈ l, IsCoprime a b) → IsCoprime a l.prod
  | [], _ => isCoprime_one_right
  | b :: bs, h =>
    IsCoprime.mul_right (h b List.mem_cons_self)
      (isCoprime_list_prod_right a bs fun c hc => h c (List.mem_cons_of_mem b hc))

private lemma separable_prod_X_sub_C_of_nodup : ∀ (l : List ℂ), l.Nodup →
    (l.map fun z : ℂ => X - C z).prod.Separable
  | [], _ => by simp [Polynomial.separable_one]
  | r :: rs, hnd => by
    obtain ⟨hr, hrs⟩ := List.nodup_cons.1 hnd
    simp only [List.map_cons, List.prod_cons]
    refine Polynomial.Separable.mul Polynomial.separable_X_sub_C
      (separable_prod_X_sub_C_of_nodup rs hrs) ?_
    refine isCoprime_list_prod_right _ _ fun q hq => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun h => hr (h ▸ hz)))

private lemma firstSomeM_cost_le {α β : Type} (O : GOracle) (g : α → GProg (Option β))
    (l : List α) (B : ℕ) (hB : ∀ x ∈ l, (g x).cost O ≤ B) :
    (firstSomeM g l).cost O ≤ l.length * B := by
  induction l with
  | nil => simp [firstSomeM]
  | cons a t ih =>
    simp only [firstSomeM, Prog.cost_bind, List.length_cons]
    have ha := hB a List.mem_cons_self
    cases (g a).run O with
    | some _ => simp only [Prog.cost_pure', add_zero]; nlinarith
    | none =>
      have ht := ih fun x hx => hB x (List.mem_cons_of_mem a hx)
      nlinarith

private lemma bitLen_natCast_le (k : ℕ) : bitLen (k : ℤ) ≤ k + 2 := by
  unfold bitLen; rw [Int.natAbs_natCast]
  have hsz : Nat.size k ≤ k := Nat.size_le.2 Nat.lt_two_pow_self
  omega

private lemma range_cast_mem {n : ℕ} {k : ℤ}
    (hk : k ∈ (do let a ← List.range n; pure (a : ℤ) : List ℤ)) :
    ∃ m : ℕ, m < n ∧ k = (m : ℤ) := by
  simp only [Bind.bind, Pure.pure, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at hk
  obtain ⟨m, hm, rfl⟩ := hk
  exact ⟨m, hm, rfl⟩

private lemma range_cast_length (n : ℕ) :
    ((do let a ← List.range n; pure (a : ℤ) : List ℤ)).length = n := by
  simp [Bind.bind, Pure.pure]

private lemma landauLabRelP_length_le {O : GOracle} {K : NFData} {g : NFPoly}
    {a : List (ℚ × ℚ)} {b : ℕ} {gens : List (Perm (Fin a.length))}
    (h : (landauLabRelP K g a b).run O = some gens) : gens.length ≤ b := by
  unfold landauLabRelP at h
  simp only [Prog.run_bind] at h
  cases hr : (landauQ K g b).run O with
  | none => rw [hr] at h; cases h
  | some out =>
    rw [hr] at h
    simp only [Prog.run_bind, Prog.run_pure'] at h
    unfold assembleRel at h
    split_ifs at h with h1 h2
    obtain rfl := Option.some.inj h
    simp

/-- Shared resolvent & Galois-group setup after `(d₀, d₁, lam)` are found. -/
private lemma outerResolvent_setup {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K₀ : NFData}
    (hg : GoodInput f a ℓ) (hK₀_valid : K₀.Valid) (hK₀_μ : K₀.μ = f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b)) (hpos : 0 < f.natDegree)
    (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ))
    (hK₀_field : K₀.field = IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)})
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (hV : ∀ v : Fin (altDim p c * b) → ZMod p,
      conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ)
    {d₀ d₁ lam : ℤ}
    (hlam : (findLambdaP f a p c b hp φ_inv d₀ d₁).run O = some lam) :
    let m := altDim p c * b
    let ops := outerPairs p b hp
    let M := ops.length
    let E0 : List (SLP f.natDegree) :=
      ops.map fun pr => (outerSLPE p c b hp φ_inv d₀ d₁ lam pr.1 pr.2.1).toSLP
    let conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)) :=
      (List.finRange (p ^ m)).map fun idx =>
        let x := finToZvec p m hp idx
        let τx := conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl x)
        (SLP.mk [.var (φ_inv idx)], if idx.1 = 0 then E0 else E0.map (·.relabel τx))
    let H_out := (symPolyNFP f a K₀ conjPairs).run O
    let a_out := (approxSLPRootsP f a (symSepPrec f conjPairs) E0).run O
    let G₀ : Subgroup (GalLab f ℓ) :=
      (MulAction.stabilizer (Perm (Fin f.natDegree)) (⟨0, hpos⟩ : Fin f.natDegree)).comap (GalLab f ℓ).subtype
    ∃ (hM : 0 < M) (hlen : a_out.length = M) (τ : GalLab f ℓ →* Perm (Fin M))
      (gens_out : List (Perm (Fin a_out.length))),
      (landauLabRelP K₀ H_out a_out M).run O = some gens_out ∧
      genGroup gens_out = (G₀.map τ).map (Equiv.permCongrHom (finCongr hlen.symm)).toMonoidHom ∧
      (∀ (g : GalLab f ℓ) (v₀ : Fin m → ZMod p) (σ : Perm (Fin c))
        (T Tinv : Fin b → Fin b → ZMod p),
        isIdMatZMod p b (matMulZMod p b T Tinv) = true →
        isIdMatZMod p b (matMulZMod p b Tinv T) = true →
        g.1 = conjPermVia φ φ_inv
          (modelTransPerm p m (p ^ m) hp rfl v₀ * modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) →
        ∀ idx : Fin M,
          (ops[(τ g idx).1]'(τ g idx).2).1 = xor (ops[idx.1]'idx.2).1 (decide (Perm.sign σ = -1)) ∧
          (ops[(τ g idx).1]'(τ g idx).2).2.1 = matMulZMod p b T (ops[idx.1]'idx.2).2.1) ∧
      (∀ g : GalLab f ℓ, g.1 ⟨0, hpos⟩ = ⟨0, hpos⟩ → τ g = 1 →
        ∃ σ ∈ alternatingGroup (Fin c),
          g.1 = conjPermVia φ φ_inv
            (modelLinPerm p c b (p ^ m) hp rfl σ (idMatZMod p b) (idMatZMod p b))) := by
  classical
  intro m ops M E0 conjPairs H_out a_out G₀
  obtain ⟨hM, τ, hτ_spec, hτ_slp, hτ_ker, hcard_τ⟩ :=
    outerQuotientHom_spec hp hc hb hn hpos hbij1 hbij2 hφ0 hG_lin d₀ d₁ lam
  have hE0_inj : Function.Injective fun i : Fin E0.length => slpVal ℓ (E0[i.1]'i.2) := by
    obtain ⟨l', _, hl'_run⟩ := firstSomeM_eq_some hlam
    simp only [Prog.run_bind, Prog.run_pure'] at hl'_run
    split_ifs at hl'_run with hchk
    obtain rfl := Option.some.inj hl'_run
    exact checkSLPsDistinctP_sound hO hg _ _ hchk
  have hElen : E0.length = M := List.length_map _
  have hE0_get : ∀ idx : Fin M,
      E0[idx.1]'(by rw [hElen]; exact idx.2) =
      (outerSLPE p c b hp φ_inv d₀ d₁ lam (ops[idx.1]'idx.2).1 (ops[idx.1]'idx.2).2.1).toSLP := fun idx =>
    List.getElem_map _
  have hE0_G0 : ∀ π ∈ GalLab f ℓ, π ⟨0, hpos⟩ = ⟨0, hpos⟩ →
      (E0.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ) = (E0.map (slpVal ℓ) : Multiset ℂ) := by
    intro π hπ hπ0
    have hmap1 : E0.map (fun Q => slpVal ℓ (Q.relabel π)) =
        (List.finRange M).map fun idx => slpVal ℓ (E0[(τ ⟨π, hπ⟩ idx).1]'(by rw [hElen]; exact (τ ⟨π, hπ⟩ idx).2)) := by
      apply List.ext_getElem (by simp [hElen]) fun i h1 h2 => ?_
      have hiM : i < M := by rw [List.length_map, hElen] at h1; exact h1
      have hfr : (List.finRange M)[i]'(by simpa using h2) = ⟨i, hiM⟩ := by simp
      rw [List.getElem_map]
      conv_rhs => rw [List.getElem_map, hfr]
      rw [hE0_get ⟨i, hiM⟩, hE0_get (τ ⟨π, hπ⟩ ⟨i, hiM⟩)]
      exact hτ_slp ⟨π, hπ⟩ hπ0 ⟨i, hiM⟩
    have hmap2 : E0.map (slpVal ℓ) = (List.finRange M).map fun idx => slpVal ℓ (E0[idx.1]'(by rw [hElen]; exact idx.2)) := by
      apply List.ext_getElem (by simp [hElen]) fun i h1 h2 => ?_
      have hiM : i < M := by rw [List.length_map, hElen] at h1; exact h1
      have hfr : (List.finRange M)[i]'(by simpa using h2) = ⟨i, hiM⟩ := by simp
      rw [List.getElem_map]
      conv_rhs => rw [List.getElem_map, hfr]
    rw [hmap1, hmap2,
      show (fun idx : Fin M => slpVal ℓ (E0[(τ ⟨π, hπ⟩ idx).1]'(by rw [hElen]; exact (τ ⟨π, hπ⟩ idx).2))) =
        (fun idx : Fin M => slpVal ℓ (E0[idx.1]'(by rw [hElen]; exact idx.2))) ∘ (τ ⟨π, hπ⟩) from rfl, ← List.map_map]
    exact Quotient.sound (((List.perm_ext_iff_of_nodup ((List.nodup_finRange M).map (τ ⟨π, hπ⟩).injective)
      (List.nodup_finRange M)).2 fun x => by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact (τ ⟨π, hπ⟩).surjective x).map _)
  have hspec := v_trans_symPolyNFSpec hg hK₀_valid hK₀_μ hp hn hbij1 hbij2 hpos hK₀_gen hφ0 hV E0 hE0_G0
  obtain ⟨_, hHC⟩ := symPolyNF_spec hO hspec
  have hE0_head : (conjPairs.head?.map Prod.snd).getD [] = E0 := by
    have hfr : (List.finRange (p ^ m)).head? = some ⟨0, Nat.pow_pos (by omega)⟩ := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; exact Nat.pow_pos (by omega))]; simp
    simp [conjPairs, List.head?_map, hfr]
  rw [hE0_head] at hHC
  have hH_sep : (H_out.toK K₀).Separable := by
    have hsep_map : ∀ (L : List (SLP f.natDegree)), (L.map (slpVal ℓ)).Nodup →
        (L.map fun Q => X - C (slpVal ℓ Q)).prod.Separable := fun L hnd => by
      have hmap : (L.map fun Q => X - C (slpVal ℓ Q)) = (L.map (slpVal ℓ)).map fun z : ℂ => X - C z := by
        rw [List.map_map]; rfl
      rw [hmap]; exact separable_prod_X_sub_C_of_nodup _ hnd
    have hC_sep : ((H_out.toK K₀).map (algebraMap K₀.field ℂ)).Separable := by
      rw [NFPoly.map_toK, hHC]
      have hnd : (E0.map (slpVal ℓ)).Nodup :=
        List.nodup_iff_injective_getElem.2 fun i j hij =>
          Fin.ext (Fin.mk.inj (hE0_inj (a₁ := ⟨i.1, by simpa using i.2⟩) (a₂ := ⟨j.1, by simpa using j.2⟩)
            (by simpa using hij)))
      exact hsep_map E0 hnd
    exact (Polynomial.separable_map (algebraMap K₀.field ℂ)).1 hC_sep
  obtain ⟨ha_len0, e_out0, he_out_val0, _, hlab_out0⟩ := evalApprox_symPolyNF_roots_label hO hspec hH_sep
  have hlab_E0 : ∃ (ha_len' : a_out.length = E0.length) (e_out' : Fin E0.length ≃ (H_out.toK K₀).rootSet ℂ),
      (∀ i : Fin E0.length, (e_out' i : ℂ) = slpVal ℓ (E0[i.1]'i.2)) ∧
      LabelledBy (H_out.toK K₀) a_out ((finCongr ha_len').trans e_out') := by
    have h : ∀ (L : List (SLP f.natDegree)), L = E0 →
        ∀ (hl : ((approxSLPRootsP f a (symSepPrec f conjPairs) L).run O).length = L.length)
          (e' : Fin L.length ≃ (H_out.toK K₀).rootSet ℂ),
          (∀ i : Fin L.length, (e' i : ℂ) = slpVal ℓ (L[i.1]'i.2)) →
          LabelledBy (H_out.toK K₀) ((approxSLPRootsP f a (symSepPrec f conjPairs) L).run O) ((finCongr hl).trans e') →
          ∃ (ha_len' : a_out.length = E0.length) (e_out' : Fin E0.length ≃ (H_out.toK K₀).rootSet ℂ),
            (∀ i : Fin E0.length, (e_out' i : ℂ) = slpVal ℓ (E0[i.1]'i.2)) ∧
            LabelledBy (H_out.toK K₀) a_out ((finCongr ha_len').trans e_out') := by
      rintro L rfl hl e' hv hlb
      exact ⟨hl, e', hv, hlb⟩
    exact h _ hE0_head ha_len0 e_out0 he_out_val0 hlab_out0
  obtain ⟨ha_len, e_out, he_out_val, hlab_out⟩ := hlab_E0
  have hlen : a_out.length = M := ha_len.trans hElen
  let e_M : Fin M ≃ (H_out.toK K₀).rootSet ℂ := (finCongr hElen.symm).trans e_out
  have he_M_val : ∀ idx : Fin M, (e_M idx : ℂ) =
      slpVal ℓ (outerSLPE p c b hp φ_inv d₀ d₁ lam (ops[idx.1]'idx.2).1 (ops[idx.1]'idx.2).2.1).toSLP := fun idx => by
    change (e_out (finCongr hElen.symm idx) : ℂ) = _
    rw [he_out_val (finCongr hElen.symm idx), ← hE0_get idx]; rfl
  have : Fact (((H_out.toK K₀).map (algebraMap K₀.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hgal_eq : galPermGroup (H_out.toK K₀) ℂ e_M = G₀.map τ :=
    galPermGroup_toK_eq_stab_image hg.1.ne_zero hpos hK₀_gen hK₀_field H_out
      (fun idx => (outerSLPE p c b hp φ_inv d₀ d₁ lam (ops[idx.1]'idx.2).1 (ops[idx.1]'idx.2).2.1).toSLP)
      e_M he_M_val τ hτ_slp
  have hcard_gal : Nat.card (H_out.toK K₀).Gal ≤ M := by
    rw [Nat.card_congr (galPermGroupEquiv (H_out.toK K₀) ℂ e_M).toEquiv, hgal_eq]
    have hle : G₀.map τ ≤ τ.range := fun x ⟨g, _, h⟩ => ⟨g, h⟩
    exact (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)).trans hcard_τ
  obtain ⟨gens_out, hlan, hgen_eq⟩ := (landauLabRel_spec hO hK₀_valid hH_sep hlab_out hM).1 hcard_gal
  have he_match : (finCongr ha_len).trans e_out = (finCongr hlen).trans e_M := by
    apply Equiv.ext; intro i; change e_out (finCongr ha_len i) = e_out (finCongr hElen.symm (finCongr hlen i))
    exact congrArg e_out (Fin.ext (by simp))
  have hgal_a : galPermGroup (H_out.toK K₀) ℂ ((finCongr ha_len).trans e_out) =
      (G₀.map τ).map (Equiv.permCongrHom (finCongr hlen.symm)).toMonoidHom := by
    rw [he_match, ← hgal_eq]
    ext ρ
    rw [Subgroup.mem_map]
    constructor
    · intro hρ
      refine ⟨(Equiv.permCongr (finCongr hlen)) ρ, ?_, ?_⟩
      · exact (mem_galPermGroup_trans_field (finCongr hlen) e_M ρ).1 hρ
      · apply Equiv.ext; intro u; change ((finCongr hlen.symm).permCongr ((finCongr hlen).permCongr ρ)) u = ρ u
        simp [Equiv.permCongr_apply]
    · rintro ⟨σ, hσ, rfl⟩
      have h1 : (Equiv.permCongrHom (finCongr hlen.symm)).toMonoidHom σ = (finCongr hlen.symm).permCongr σ := rfl
      rw [h1]
      have hcancel : (finCongr hlen).permCongr ((finCongr hlen.symm).permCongr σ) = σ :=
        Equiv.ext fun u => by simp [Equiv.permCongr_apply]
      exact (mem_galPermGroup_trans_field (finCongr hlen) e_M _).2 (hcancel.symm ▸ hσ)
  rw [hgal_a] at hgen_eq
  exact ⟨hM, hlen, τ, gens_out, hlan, hgen_eq, hτ_spec, hτ_ker⟩

/-- **Soundness of `buildPOutGeneralP`**: whenever `buildPOutGeneralP` returns `some gens` on a
certified `F3.alt` model `(φ, φ_inv)`, `genGroup gens = GalLab f ℓ`. -/
theorem buildPOutGeneralP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K₀ : NFData}
    (hg : GoodInput f a ℓ) (hK₀_valid : K₀.Valid) (hK₀_μ : K₀.μ = f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b)) (hpos : 0 < f.natDegree)
    (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ))
    (hK₀_field : K₀.field = IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)})
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (hV : ∀ v : Fin (altDim p c * b) → ZMod p,
      conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ)
    (hAc : ∀ σ ∈ alternatingGroup (Fin c),
      conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ (idMatZMod p b) (idMatZMod p b)) ∈ GalLab f ℓ)
    {gens : List (Perm (Fin f.natDegree))}
    (hres : (buildPOutGeneralP f a K₀ p c b hp hc hb hn φ φ_inv).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  unfold buildPOutGeneralP at hres
  by_cases hok : acvParamsOk p c b = true
  swap; · simp [hok] at hres
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  by_cases hφ0 : φ ⟨0, hpos⟩ = e 0
  swap; · simp [e, m, hφ0] at hres
  simp only [hφ0, e, m, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hres
  cases hd0 : (findD0P f a p c b hp φ_inv).run O with
  | none => rw [hd0] at hres; cases hres
  | some d₀ =>
    rw [hd0] at hres; dsimp only at hres; rw [Prog.run_bind] at hres
    cases hd1 : (findD1P f a p c b hp φ_inv).run O with
    | none => rw [hd1] at hres; cases hres
    | some d₁ =>
      rw [hd1] at hres; dsimp only at hres; rw [Prog.run_bind] at hres
      cases hlam : (findLambdaP f a p c b hp φ_inv d₀ d₁).run O with
      | none => rw [hlam] at hres; cases hres
      | some lam =>
        rw [hlam] at hres; dsimp only at hres
        set ops := outerPairs p b hp
        set M := ops.length
        set E0 : List (SLP f.natDegree) := ops.map fun pr => (outerSLPE p c b hp φ_inv d₀ d₁ lam pr.1 pr.2.1).toSLP
        set conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)) :=
          (List.finRange (p ^ m)).map fun idx =>
            let x := finToZvec p m hp idx
            let τx := conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl x)
            (SLP.mk [.var (φ_inv idx)], if idx.1 = 0 then E0 else E0.map (·.relabel τx))
        set H_out := (symPolyNFP f a K₀ conjPairs).run O
        set a_out := (approxSLPRootsP f a (symSepPrec f conjPairs) E0).run O
        obtain ⟨hM, hlen, τ, gens_out, hlan, hgen_eq, hτ_spec, hτ_ker⟩ :=
          outerResolvent_setup hO hg hK₀_valid hK₀_μ hp hc hb hn hpos hK₀_gen hK₀_field hbij1 hbij2 hφ0 hG_lin hV hlam
        have hlen' : a_out.length = M := hlen
        have hM' : 0 < M := hM
        have hlan' : (landauLabRelP K₀ H_out a_out M).run O = some gens_out := hlan
        simp only [Prog.run_bind] at hres
        change (if h : a_out.length = M then
          if hM0 : 0 < M then do
            match ← landauLabRelP K₀ H_out a_out M with
            | none => (pure none : GProg (Option (List (Perm (Fin f.natDegree)))))
            | some gens_out => do
              let lifted : List (Perm (Fin f.natDegree)) :=
                gens_out.filterMap fun (ρ : Perm (Fin a_out.length)) =>
                  let img := (ρ ⟨0, by omega⟩).1
                  match ops[img]? with
                  | none => none
                  | some pr => some (liftOuterPerm p c b f.natDegree hp hc φ φ_inv pr)
              let rawGens := modelTransGens p c b f.natDegree hp φ φ_inv ++
                modelAcGens p c b f.natDegree hp φ φ_inv ++ lifted
              let red ← simsReduceP rawGens
              pure (some red)
          else pure none
        else pure none).run O = some gens at hres
        simp only [hlen', hM', ↓reduceDIte, Prog.run_bind, hlan', Prog.run_pure', Option.some.injEq] at hres
        rw [← hres, (simsReduceP_spec O _).1]
        let lifted : List (Perm (Fin f.natDegree)) :=
          gens_out.filterMap fun ρ =>
            let img := (ρ ⟨0, by omega⟩).1
            match ops[img]? with
            | none => none
            | some pr => some (liftOuterPerm p c b f.natDegree hp hc φ φ_inv pr)
        set rawGens := modelTransGens p c b f.natDegree hp φ φ_inv ++
          modelAcGens p c b f.natDegree hp φ φ_inv ++ lifted
        have hconj_apply : ∀ (π : Perm (Fin (p ^ m))) (u : Fin f.natDegree),
            conjPermVia φ φ_inv π u = φ_inv (π (φ u)) := fun π u => by
          unfold conjPermVia
          exact permOfTables_apply (fun w => by simp [hbij1, hbij2]) (fun w => by simp [hbij1, hbij2]) u
        have hconj_mul : ∀ π₁ π₂ : Perm (Fin (p ^ m)),
            conjPermVia φ φ_inv (π₁ * π₂) = conjPermVia φ φ_inv π₁ * conjPermVia φ φ_inv π₂ := fun π₁ π₂ =>
          Equiv.ext fun u => by simp [hconj_apply, hbij2, Equiv.Perm.mul_apply]
        have hconj_one : conjPermVia φ φ_inv 1 = 1 :=
          Equiv.ext fun u => by simp [hconj_apply, hbij1]
        have ht0_all : ∀ (σ : Perm (Fin c)) (T : Fin b → Fin b → ZMod p),
            tensorActVec p c b σ T 0 = 0 := fun σ T => by
          have h := tensorActVec_add (p := p) (c := c) (b := b) (by omega) σ T 0 0
          rw [add_zero] at h
          exact add_left_cancel (show tensorActVec p c b σ T 0 + tensorActVec p c b σ T 0 =
            tensorActVec p c b σ T 0 + 0 by rw [add_zero]; exact h.symm)
        have hV_sub : ∀ v : Fin m → ZMod p,
            conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v) ∈ genGroup rawGens := by
          intro v
          have hv_sum : v = ∑ k : Fin m, (v k).val • Pi.single k (1 : ZMod p) := by
            have : NeZero p := ⟨by omega⟩
            funext t
            rw [Finset.sum_apply, Finset.sum_eq_single t]
            · simp [ZMod.natCast_zmod_val]
            · intro k _ hkt; simp [Pi.single_apply, Ne.symm hkt]
            · intro ht; exact absurd (Finset.mem_univ t) ht
          have hsingle : ∀ k : Fin m, conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl (Pi.single k 1)) ∈ genGroup rawGens :=
            fun k => Subgroup.subset_closure (List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩)))
          have hnsmul : ∀ (k : Fin m) (r : ℕ),
              conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl (r • Pi.single k (1 : ZMod p))) ∈ genGroup rawGens := by
            intro k r; induction r with
            | zero => simp [modelTransPerm_zero, hconj_one, Subgroup.one_mem]
            | succ r ih => rw [succ_nsmul, modelTransPerm_add, hconj_mul]; exact (genGroup rawGens).mul_mem ih (hsingle k)
          rw [hv_sum]
          refine Finset.induction_on (Finset.univ : Finset (Fin m)) ?_ ?_
          · simp [modelTransPerm_zero, hconj_one, Subgroup.one_mem]
          · intro k s hk ih
            rw [Finset.sum_insert hk, modelTransPerm_add, hconj_mul]
            exact (genGroup rawGens).mul_mem (hnsmul k (v k).val) ih
        have hAc_sub : ∀ σ ∈ alternatingGroup (Fin c),
            conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ (idMatZMod p b) (idMatZMod p b)) ∈ genGroup rawGens := by
          let fAc : Perm (Fin c) →* Perm (Fin f.natDegree) :=
            { toFun := fun σ => conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ (idMatZMod p b) (idMatZMod p b))
              map_one' := Equiv.ext fun u => by
                obtain ⟨x, rfl⟩ : ∃ x, u = φ_inv (e x) := ⟨e.symm (φ u), by simp [hbij1]⟩
                rw [hconj_apply, hbij2]
                have hl := modelLinPerm_apply_vec (by omega) hb hp rfl 1 (idMatZMod p b) (idMatZMod p b)
                  (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
                  (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b) x
                have h1 : tensorActVec p c b 1 (idMatZMod p b) x = x := tensorActVec_one (by omega) hb x
                simp only [finCongr_refl, Equiv.refl_apply, h1] at hl; rw [hl]; rfl
              map_mul' := fun σ₁ σ₂ => Equiv.ext fun u => by
                obtain ⟨x, rfl⟩ : ∃ x, u = φ_inv (e x) := ⟨e.symm (φ u), by simp [hbij1]⟩
                have hev : ∀ σ y, conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ (idMatZMod p b) (idMatZMod p b)) (φ_inv (e y)) =
                    φ_inv (e (tensorActVec p c b σ (idMatZMod p b) y)) := fun σ y => by
                  rw [hconj_apply, hbij2]
                  have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ (idMatZMod p b) (idMatZMod p b)
                    (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
                    (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b) y
                  simp only [finCongr_refl, Equiv.refl_apply] at hl; rw [hl]
                rw [Equiv.Perm.mul_apply, hev σ₂ x, hev σ₁, hev (σ₁ * σ₂) x,
                  ← tensorActVec_mul (by omega) hb, matMulZMod_id_left] }
          intro σ hσ; rw [← closure_dswapGens] at hσ
          have hle : Subgroup.closure {g | g ∈ dswapGens c} ≤ (genGroup rawGens).comap fAc := by
            rw [Subgroup.closure_le]
            exact fun s hs => Subgroup.subset_closure (List.mem_append_left _
              (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩)))
          exact hle hσ
        obtain ⟨_, _, hops_head, _, hops_inv, _⟩ := outerPairs_spec (p := p) (b := b) hp hb
        have hops0 : ops[0]'hM = (false, (idMatZMod p b, idMatZMod p b)) := by
          have hhd := List.head?_eq_getElem? (l := ops)
          rw [hops_head, List.getElem?_eq_getElem hM] at hhd; exact Option.some.inj hhd.symm
        -- For every `ρ ∈ gens_out`, lifting `ops[(ρ 0).1]` lands in `G₀` and maps under `τ` to `permCongr (finCongr hlen) ρ`!
        have ha_pos : 0 < a_out.length := by rw [hlen']; exact hM'
        have hlifted_elem : ∀ ρ ∈ gens_out,
            ∃ (himg : (ρ ⟨0, ha_pos⟩).1 < M),
              let l := liftOuterPerm p c b f.natDegree hp hc φ φ_inv (ops[(ρ ⟨0, ha_pos⟩).1]'himg)
              l ∈ lifted ∧ l ∈ GalLab f ℓ ∧ l ⟨0, hpos⟩ = ⟨0, hpos⟩ ∧
              ∃ hl : l ∈ GalLab f ℓ, τ ⟨l, hl⟩ = Equiv.permCongr (finCongr hlen) ρ := by
          intro ρ hρ
          have hρlt : (ρ ⟨0, ha_pos⟩).1 < a_out.length := (ρ ⟨0, ha_pos⟩).isLt
          have himg : (ρ ⟨0, ha_pos⟩).1 < M := hρlt.trans_eq hlen'
          set pr := ops[(ρ ⟨0, ha_pos⟩).1]'himg
          set l := liftOuterPerm p c b f.natDegree hp hc φ φ_inv pr
          have hl_in_lifted : l ∈ lifted :=
            List.mem_filterMap.2 ⟨ρ, hρ, by dsimp only; rw [List.getElem?_eq_getElem himg]⟩
          have hmem : ρ ∈ genGroup gens_out := Subgroup.subset_closure hρ
          rw [hgen_eq, Subgroup.mem_map] at hmem
          obtain ⟨ρM, ⟨g, hg0, hτg⟩, hρ_eq⟩ := hmem
          have hρ_conj : Equiv.permCongr (finCongr hlen) ρ = τ g := by
            rw [← hρ_eq, ← hτg]; apply Equiv.ext; intro u
            simp [Equiv.permCongr_apply, Equiv.permCongrHom]
          obtain ⟨v₀, σ, T, Tinv, hT1, hT2, hgeq⟩ := hG_lin g.1 g.2
          have hv0 : v₀ = 0 := by
            have h1 : g.1 ⟨0, hpos⟩ = φ_inv (e v₀) := by
              rw [hgeq, hconj_apply, hφ0, Equiv.Perm.mul_apply]
              have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv hT1 hT2 0
              have ht0 : tensorActVec p c b σ T 0 = 0 := ht0_all σ T
              simp only [finCongr_refl, Equiv.refl_apply, ht0] at hl; rw [hl]
              have htr := modelTransPerm_apply p m (p ^ m) hp rfl v₀ 0
              simp only [finCongr_refl, Equiv.refl_apply, add_zero] at htr; rw [htr]
            have hg0' : g.1 ⟨0, hpos⟩ = ⟨0, hpos⟩ := hg0
            rw [h1] at hg0'; have := congrArg φ hg0'; rw [hbij2, hφ0] at this; exact e.injective this
          have hidx_eq : τ g ⟨0, hM⟩ = ⟨(ρ ⟨0, ha_pos⟩).1, himg⟩ := by
            rw [← hρ_conj]; apply Fin.ext; simp
          have h0 := hτ_spec g v₀ σ T Tinv hT1 hT2 hgeq ⟨0, hM⟩
          rw [hidx_eq, hops0, Bool.false_xor, matMulZMod_id_right] at h0
          have hpr1 : pr.1 = decide (Perm.sign σ = -1) := h0.1
          have hpr2 : pr.2.1 = T := h0.2
          obtain ⟨hpr_inv1, hpr_inv2⟩ := hops_inv pr (List.getElem_mem himg)
          have hpr3 : pr.2.2 = Tinv := by
            have h1 := isIdMatZMod_eq_idMat hT2
            have h2 := isIdMatZMod_eq_idMat hpr_inv1
            rw [hpr2] at h2
            calc pr.2.2 = matMulZMod p b (idMatZMod p b) pr.2.2 := (matMulZMod_id_left _).symm
              _ = matMulZMod p b (matMulZMod p b Tinv T) pr.2.2 := by rw [← h1]
              _ = matMulZMod p b Tinv (matMulZMod p b T pr.2.2) := matMulZMod_assoc _ _ _
              _ = matMulZMod p b Tinv (idMatZMod p b) := by rw [h2]
              _ = Tinv := matMulZMod_id_right _
          -- Show `l = g.1 * a` for an element `a ∈ A_c × 1 ≤ GalLab f ℓ`!
          let σ_l : Perm (Fin c) := if pr.1 then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1
          have hsign_l : Perm.sign σ_l = Perm.sign σ := by
            dsimp only [σ_l]; rw [hpr1]
            rcases Int.units_eq_one_or (Perm.sign σ) with h | h
            · simp [h]
            · simp [h, Perm.sign_swap (show (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff])]
          have ha_mem : σ⁻¹ * σ_l ∈ alternatingGroup (Fin c) := by
            rw [Perm.mem_alternatingGroup, map_mul, map_inv, hsign_l, inv_mul_cancel]
          have hl_eq_ga : l = g.1 * conjPermVia φ φ_inv
              (modelLinPerm p c b (p ^ m) hp rfl (σ⁻¹ * σ_l) (idMatZMod p b) (idMatZMod p b)) := by
            apply Equiv.ext; intro u; obtain ⟨x, rfl⟩ : ∃ x, u = φ_inv (e x) := ⟨e.symm (φ u), by simp [hbij1]⟩
            have hga_ev : ∀ (s : Perm (Fin c)) (M₁ M₂ : Fin b → Fin b → ZMod p)
                (hM1 : isIdMatZMod p b (matMulZMod p b M₁ M₂) = true)
                (hM2 : isIdMatZMod p b (matMulZMod p b M₂ M₁) = true) (y : Fin m → ZMod p),
                conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl s M₁ M₂) (φ_inv (e y)) =
                φ_inv (e (tensorActVec p c b s M₁ y)) := fun s M₁ M₂ hM1 hM2 y => by
              rw [hconj_apply, hbij2]
              have hl := modelLinPerm_apply_vec (by omega) hb hp rfl s M₁ M₂ hM1 hM2 y
              simp only [finCongr_refl, Equiv.refl_apply] at hl; rw [hl]
            have hg_lin : g.1 = conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) := by
              rw [hgeq, hv0, modelTransPerm_zero, one_mul]
            rw [Equiv.Perm.mul_apply, hg_lin, hga_ev (σ⁻¹ * σ_l) (idMatZMod p b) (idMatZMod p b)
              (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
              (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b) x,
              hga_ev σ T Tinv hT1 hT2, ← tensorActVec_mul (by omega) hb, mul_inv_cancel_left,
              matMulZMod_id_right]
            change conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ_l pr.2.1 pr.2.2) (φ_inv (e x)) = _
            rw [hpr2, hpr3, hga_ev σ_l T Tinv hT1 hT2 x]
          have hl_mem : l ∈ GalLab f ℓ := by rw [hl_eq_ga]; exact (GalLab f ℓ).mul_mem g.2 (hAc _ ha_mem)
          have hl_fix : l ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
            have hlin_l : l = conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl 0 *
                modelLinPerm p c b (p ^ m) hp rfl σ_l pr.2.1 pr.2.2) := by
              rw [modelTransPerm_zero, one_mul]; rfl
            rw [hlin_l, hconj_apply, hφ0, Equiv.Perm.mul_apply]
            have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ_l pr.2.1 pr.2.2 hpr_inv1 hpr_inv2 0
            have ht0 : tensorActVec p c b σ_l pr.2.1 0 = 0 := ht0_all σ_l pr.2.1
            simp only [finCongr_refl, Equiv.refl_apply, ht0] at hl
            rw [hl, modelTransPerm_zero, Equiv.Perm.one_apply, ← hφ0]
            exact hbij1 ⟨0, hpos⟩
          have hl_τ : τ ⟨l, hl_mem⟩ = Equiv.permCongr (finCongr hlen) ρ := by
            rw [hρ_conj]; apply Equiv.ext; intro idx
            have hlin_l : (⟨l, hl_mem⟩ : GalLab f ℓ).1 = conjPermVia φ φ_inv
                (modelTransPerm p m (p ^ m) hp rfl 0 * modelLinPerm p c b (p ^ m) hp rfl σ_l T Tinv) := by
              rw [modelTransPerm_zero, one_mul, ← hpr2, ← hpr3]; rfl
            have hL := hτ_spec ⟨l, hl_mem⟩ 0 σ_l T Tinv hT1 hT2 hlin_l idx
            have hR := hτ_spec g v₀ σ T Tinv hT1 hT2 hgeq idx
            obtain ⟨_, _, _, hops_nd, _, _⟩ := outerPairs_spec (p := p) (b := b) hp hb
            apply Fin.ext
            have ha1 : (τ ⟨l, hl_mem⟩ idx).1 < (ops.map fun pr => (pr.1, pr.2.1)).length := by
              simp only [List.length_map]; exact (τ ⟨l, hl_mem⟩ idx).2
            have ha2 : (τ g idx).1 < (ops.map fun pr => (pr.1, pr.2.1)).length := by
              simp only [List.length_map]; exact (τ g idx).2
            exact Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hops_nd)
              (a₁ := ⟨(τ ⟨l, hl_mem⟩ idx).1, ha1⟩) (a₂ := ⟨(τ g idx).1, ha2⟩)
              (by simp only [List.getElem_map]; exact Prod.ext (hL.1.trans (by rw [hsign_l]; exact hR.1.symm)) (hL.2.trans hR.2.symm)))
          exact ⟨himg, hl_in_lifted, hl_mem, hl_fix, hl_mem, hl_τ⟩
        -- Both inclusions: `genGroup rawGens ≤ GalLab f ℓ` and `GalLab f ℓ ≤ genGroup rawGens`!
        apply le_antisymm
        · rw [genGroup, Subgroup.closure_le]
          intro x hx
          simp only [Set.mem_setOf_eq, rawGens, List.mem_append] at hx
          rcases hx with (h1 | h2) | h3
          · obtain ⟨k, _, rfl⟩ := List.mem_map.1 h1; exact hV (Pi.single k 1)
          · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h2
            exact hAc σ (closure_dswapGens ▸ Subgroup.subset_closure hσ)
          · obtain ⟨ρ, hρ, hfilt⟩ := List.mem_filterMap.1 h3
            obtain ⟨himg, _, hl_mem, _, _, _⟩ := hlifted_elem ρ hρ
            dsimp only at hfilt
            rw [List.getElem?_eq_getElem himg] at hfilt
            exact (Option.some.inj hfilt) ▸ hl_mem
        · intro x hx
          obtain ⟨v₀, σ, T, Tinv, hT1, hT2, hxeq⟩ := hG_lin x hx
          let t := conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v₀)
          let g₀ := t⁻¹ * x
          have ht_G : t ∈ GalLab f ℓ := hV v₀
          have hg₀_G : g₀ ∈ GalLab f ℓ := (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem ht_G) hx
          have hg₀_fix : g₀ ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
            have hlin : g₀ = conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) := by
              dsimp only [g₀, t]; rw [hxeq, hconj_mul, inv_mul_cancel_left]
            rw [hlin, hconj_apply, hφ0]
            have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv hT1 hT2 0
            have ht0 : tensorActVec p c b σ T 0 = 0 := ht0_all σ T
            simp only [finCongr_refl, Equiv.refl_apply, ht0] at hl; rw [hl, ← hφ0, hbij1]
          let G₀ : Subgroup (GalLab f ℓ) :=
            (MulAction.stabilizer (Perm (Fin f.natDegree)) (⟨0, hpos⟩ : Fin f.natDegree)).comap (GalLab f ℓ).subtype
          let H₀ : Subgroup (GalLab f ℓ) := (genGroup rawGens).comap (GalLab f ℓ).subtype ⊓ G₀
          have hmap_le : G₀.map τ ≤ H₀.map τ := by
            have hG0_eq : G₀.map τ = (genGroup gens_out).map (Equiv.permCongrHom (finCongr hlen)).toMonoidHom := by
              rw [hgen_eq, Subgroup.map_map]
              have hcomp : (Equiv.permCongrHom (finCongr hlen)).toMonoidHom.comp
                  (Equiv.permCongrHom (finCongr hlen.symm)).toMonoidHom = MonoidHom.id _ := by
                ext π i; change (((finCongr hlen).permCongr ((finCongr hlen.symm).permCongr π)) i).1 = (π i).1
                simp [Equiv.permCongr_apply]
              rw [hcomp, Subgroup.map_id]
            rw [hG0_eq, genGroup, MonoidHom.map_closure, Subgroup.closure_le]
            rintro _ ⟨ρ, hρ, rfl⟩
            obtain ⟨himg, hl_lifted, _, hl_fix, hl_mem, hl_τ⟩ := hlifted_elem ρ hρ
            refine ⟨⟨liftOuterPerm p c b f.natDegree hp hc φ φ_inv (ops[(ρ ⟨0, by omega⟩).1]'himg), hl_mem⟩,
              ⟨Subgroup.subset_closure (List.mem_append_right _ hl_lifted), hl_fix⟩, hl_τ⟩
          have hτg₀ : τ ⟨g₀, hg₀_G⟩ ∈ H₀.map τ := hmap_le ⟨⟨g₀, hg₀_G⟩, hg₀_fix, rfl⟩
          obtain ⟨h₀, ⟨hh₀_raw, hh₀_fix⟩, hτ_eq⟩ := hτg₀
          have hker_fix : (h₀⁻¹ * ⟨g₀, hg₀_G⟩).1 ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
            change (h₀.1⁻¹ * g₀) ⟨0, hpos⟩ = ⟨0, hpos⟩
            rw [Equiv.Perm.mul_apply, hg₀_fix]
            have h1 : h₀.1 (h₀.1⁻¹ ⟨0, hpos⟩) = h₀.1 ⟨0, hpos⟩ := by
              rw [show h₀.1 ⟨0, hpos⟩ = ⟨0, hpos⟩ from hh₀_fix]
              change (h₀.1 * h₀.1⁻¹) ⟨0, hpos⟩ = ⟨0, hpos⟩; rw [mul_inv_cancel]; rfl
            exact h₀.1.injective h1
          have hker_τ : τ (h₀⁻¹ * ⟨g₀, hg₀_G⟩) = 1 := by rw [map_mul, map_inv, hτ_eq, inv_mul_cancel]
          obtain ⟨σk, hσk, hk_eq⟩ := hτ_ker (h₀⁻¹ * ⟨g₀, hg₀_G⟩) hker_fix hker_τ
          have hg₀_raw : g₀ ∈ genGroup rawGens := by
            have hk_raw : h₀.1⁻¹ * g₀ ∈ genGroup rawGens := by
              change (h₀⁻¹ * ⟨g₀, hg₀_G⟩).1 ∈ genGroup rawGens; rw [hk_eq]; exact hAc_sub σk hσk
            have := (genGroup rawGens).mul_mem hh₀_raw hk_raw
            simpa [mul_assoc] using this
          have hx_eq : x = t * g₀ := by simp [g₀]
          rw [hx_eq]; exact (genGroup rawGens).mul_mem (hV_sub v₀) hg₀_raw

/-- **Completeness of `buildPOutGeneralP`**: whenever `acvParamsOk`, `φ 0 = e 0`, `V ≤ G`,
and `G ≤ V ⋊ (S_c × GL_b(p))`, `buildPOutGeneralP` returns `some gens`. -/
theorem buildPOutGeneralP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K₀ : NFData}
    (hg : GoodInput f a ℓ) (hK₀_valid : K₀.Valid) (hK₀_μ : K₀.μ = f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b)) (hok : acvParamsOk p c b = true)
    (hpos : 0 < f.natDegree) (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ))
    (hK₀_field : K₀.field = IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)})
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (hV : ∀ v : Fin (altDim p c * b) → ZMod p,
      conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ) :
    ∃ gens, (buildPOutGeneralP f a K₀ p c b hp hc hb hn φ φ_inv).run O = some gens := by
  obtain ⟨d₀, d₁, lam, hd₀, hd₁, hlam⟩ :=
    findParams_complete hO hg hK₀_valid hK₀_μ hp hc hb hn hok hbij1 hbij2 hpos hK₀_gen hφ0 hG_lin hV
  obtain ⟨hM, hlen, _, gens_out, hlan, _, _, _⟩ :=
    outerResolvent_setup hO hg hK₀_valid hK₀_μ hp hc hb hn hpos hK₀_gen hK₀_field hbij1 hbij2 hφ0 hG_lin hV hlam
  unfold buildPOutGeneralP
  simp only [hok, hφ0, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Prog.run_bind, hd₀, hd₁, hlam, hlen, hM, ↓reduceDIte, hlan, Prog.run_pure']
  exact ⟨_, rfl⟩

/-! ### Section 3: Polynomial cost bound for `buildPOutGeneralP` -/

private lemma slpΔ_le_measure_cube {n : ℕ} (Q : SLP n) :
    slpΔ Q ≤ (slpMeasure Q + 1) ^ 3 + 1 := by
  unfold slpΔ slpMeasure
  have h1 : Q.size + 1 ≤ Q.size + Q.deg + 1 := by omega
  have h2 : Q.deg + 1 ≤ Q.size + Q.deg + 1 := by omega
  have h3 : (Q.size + 1) ^ 2 * (Q.deg + 1) ≤ (Q.size + Q.deg + 1) ^ 2 * (Q.size + Q.deg + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) h2
  have h4 : (Q.size + Q.deg + 1) ^ 2 * (Q.size + Q.deg + 1) = (Q.size + Q.deg + 1) ^ 3 := by ring
  omega

theorem buildPOutGeneralP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K₀ : NFData) (p c b : ℕ) [Fact p.Prime]
      (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
      (hn : f.natDegree = p ^ (altDim p c * b))
      (φ : Fin f.natDegree → Fin (p ^ (altDim p c * b)))
      (φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree),
      (buildPOutGeneralP f a K₀ p c b hp hc hb hn φ φ_inv).cost O ≤
        C * (f.natDegree + inSize f a + K₀.size + 2) ^ C := by
  obtain ⟨K₀c, hK₀c⟩ := hO.cost
  obtain ⟨KD, hKD⟩ := checkSLPsDistinctP_cost hO hA
  obtain ⟨KS, hKS⟩ := symPolyNF_cost hO hA
  obtain ⟨KA, hKA⟩ := approxSLPRootsP_cost hO hA
  obtain ⟨KL, hKL⟩ := landauLabRel_cost hO hA
  obtain ⟨KSim, hKSim⟩ := cost_simsReduceP hO
  -- Polynomial envelopes in `X := f.natDegree + inSize f a + K₀.size`
  let M_eta : ℕ → ℕ := fun X => 8 * (X ^ 2 * (X ^ 4 + 10) + 4) + 12
  let D_eta : ℕ → ℕ := fun X => (M_eta X + 1) ^ 3 + 1
  let K0B : ℕ → ℕ := fun X => ((X * D_eta X + 1) * (X + 2) + 1) * (X * X) ^ 2 + 2
  let C_d0 : ℕ → ℕ := fun X => (X ^ 4 + 1) * (KD * (X + X + X + X * M_eta X + K0B X + 2) ^ KD)
  let M_sig : ℕ → ℕ := fun X => 8 * (X ^ 3 * (X ^ 5 + 10) + 4) + 12
  let D_sig : ℕ → ℕ := fun X => (M_sig X + 1) ^ 3 + 1
  let K1B : ℕ → ℕ := fun X => ((X * D_sig X + 1) * (X + 2) + 1) * (X * X) ^ 2 + 2
  let C_d1 : ℕ → ℕ := fun X => (X ^ 5 + 1) * (KD * (X + X + X + X * M_sig X + K1B X + 2) ^ KD)
  let M_out : ℕ → ℕ := fun X =>
    8 * ((X ^ 2 * (2 * (X ^ 2 * (X ^ 4 + 10) + 4) + 4) + 12) +
         X * ((X + 1) * (X ^ 3 + 5) + (X ^ 3 * (X ^ 5 + 10) + 4) + 8) + 12) + 12
  let D_out : ℕ → ℕ := fun X => (M_out X + 1) ^ 3 + 1
  let KLamB : ℕ → ℕ := fun X => ((X * D_out X + 1) * (X + 2) + 1) * (X * X) ^ 2 + 2
  let C_lam : ℕ → ℕ := fun X => (X ^ 3 + 1) * (KD * (X + X + X + X * M_out X + KLamB X + 2) ^ KD)
  let CM : ℕ → ℕ := fun X => X + X * (4 + X + X * M_out X)
  let Hsz : ℕ → ℕ := fun X => KS * (X + X + X + CM X + 2) ^ KS
  let PoutB : ℕ → ℕ := fun X => ((10 + X * D_out X) * (X + 2) + 1) * (X * X) ^ 2 + 2
  let Asz : ℕ → ℕ := fun X => KA * (X + X + X + X * M_out X + PoutB X + 2) ^ KA
  let B : ℕ → ℕ := fun X =>
    C_d0 X + C_d1 X + C_lam X +
    (X + X + CM X + 1) * (K₀c * 3 ^ K₀c) +
    Hsz X + Asz X +
    KL * (X + X + Hsz X + Asz X + 2) ^ KL +
    KSim * (X + (X * X + X ^ 4 + X) + 2) ^ KSim
  have hMeta : PolyB M_eta := polyB_add (polyB_mul (polyB_const 8) (polyB_add (polyB_mul (polyB_pow polyB_id 2) (polyB_add (polyB_pow polyB_id 4) (polyB_const 10))) (polyB_const 4))) (polyB_const 12)
  have hDeta : PolyB D_eta := polyB_add (polyB_pow (polyB_add hMeta (polyB_const 1)) 3) (polyB_const 1)
  have hK0B : PolyB K0B := polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_add (polyB_mul polyB_id hDeta) (polyB_const 1)) (polyB_add polyB_id (polyB_const 2))) (polyB_const 1)) (polyB_pow (polyB_mul polyB_id polyB_id) 2)) (polyB_const 2)
  have hCd0 : PolyB C_d0 := polyB_mul (polyB_add (polyB_pow polyB_id 4) (polyB_const 1)) (polyB_mul (polyB_const KD) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) (polyB_mul polyB_id hMeta)) hK0B) (polyB_const 2)) KD))
  have hMsig : PolyB M_sig := polyB_add (polyB_mul (polyB_const 8) (polyB_add (polyB_mul (polyB_pow polyB_id 3) (polyB_add (polyB_pow polyB_id 5) (polyB_const 10))) (polyB_const 4))) (polyB_const 12)
  have hDsig : PolyB D_sig := polyB_add (polyB_pow (polyB_add hMsig (polyB_const 1)) 3) (polyB_const 1)
  have hK1B : PolyB K1B := polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_add (polyB_mul polyB_id hDsig) (polyB_const 1)) (polyB_add polyB_id (polyB_const 2))) (polyB_const 1)) (polyB_pow (polyB_mul polyB_id polyB_id) 2)) (polyB_const 2)
  have hCd1 : PolyB C_d1 := polyB_mul (polyB_add (polyB_pow polyB_id 5) (polyB_const 1)) (polyB_mul (polyB_const KD) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) (polyB_mul polyB_id hMsig)) hK1B) (polyB_const 2)) KD))
  have hMout : PolyB M_out := polyB_add (polyB_mul (polyB_const 8) (polyB_add (polyB_add (polyB_add (polyB_mul (polyB_pow polyB_id 2) (polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_mul (polyB_pow polyB_id 2) (polyB_add (polyB_pow polyB_id 4) (polyB_const 10))) (polyB_const 4))) (polyB_const 4))) (polyB_const 12)) (polyB_mul polyB_id (polyB_add (polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_add (polyB_pow polyB_id 3) (polyB_const 5))) (polyB_add (polyB_mul (polyB_pow polyB_id 3) (polyB_add (polyB_pow polyB_id 5) (polyB_const 10))) (polyB_const 4))) (polyB_const 8)))) (polyB_const 12))) (polyB_const 12)
  have hDout : PolyB D_out := polyB_add (polyB_pow (polyB_add hMout (polyB_const 1)) 3) (polyB_const 1)
  have hKLamB : PolyB KLamB := polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_add (polyB_mul polyB_id hDout) (polyB_const 1)) (polyB_add polyB_id (polyB_const 2))) (polyB_const 1)) (polyB_pow (polyB_mul polyB_id polyB_id) 2)) (polyB_const 2)
  have hClam : PolyB C_lam := polyB_mul (polyB_add (polyB_pow polyB_id 3) (polyB_const 1)) (polyB_mul (polyB_const KD) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) (polyB_mul polyB_id hMout)) hKLamB) (polyB_const 2)) KD))
  have hCM : PolyB CM := polyB_add polyB_id (polyB_mul polyB_id (polyB_add (polyB_add (polyB_const 4) polyB_id) (polyB_mul polyB_id hMout)))
  have hHsz : PolyB Hsz := polyB_mul (polyB_const KS) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) hCM) (polyB_const 2)) KS)
  have hPoutB : PolyB PoutB := polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_add (polyB_const 10) (polyB_mul polyB_id hDout)) (polyB_add polyB_id (polyB_const 2))) (polyB_const 1)) (polyB_pow (polyB_mul polyB_id polyB_id) 2)) (polyB_const 2)
  have hAsz : PolyB Asz := polyB_mul (polyB_const KA) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) (polyB_mul polyB_id hMout)) hPoutB) (polyB_const 2)) KA)
  have hB : PolyB B := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add hCd0 hCd1) hClam)
    (polyB_mul (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hCM) (polyB_const 1)) (polyB_const (K₀c * 3 ^ K₀c))))
    hHsz) hAsz)
    (polyB_mul (polyB_const KL) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hHsz) hAsz) (polyB_const 2)) KL)))
    (polyB_mul (polyB_const KSim) (polyB_pow (polyB_add (polyB_add polyB_id (polyB_add (polyB_add (polyB_mul polyB_id polyB_id) (polyB_pow polyB_id 4)) polyB_id)) (polyB_const 2)) KSim))
  obtain ⟨C, hC⟩ := hB
  refine ⟨C, fun f a K₀ p c b _ hp hc hb hn φ φ_inv =>
    le_trans ?_ (hC (f.natDegree + inSize f a + K₀.size))⟩
  set X := f.natDegree + inSize f a + K₀.size
  unfold buildPOutGeneralP
  by_cases hok : acvParamsOk p c b = true
  swap; · simp [hok]
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hpos : 0 < f.natDegree := by rw [hn]; exact Nat.pow_pos (by omega)
  by_cases hφ0 : (φ ⟨0, hpos⟩ == zvecEquivFin p (altDim p c * b) hp 0) = true
  swap; · simp [hφ0]
  simp only [hφ0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
  obtain ⟨_, hpb_lt, _, h2pb2_n, _, hcn⟩ := acvParamsOk_bounds hp hc hb hn hok
  have hcX : c ≤ X := hcn.trans (by omega)
  have hpbX : p ^ b ≤ X := hpb_lt.le.trans hcX
  have hbX : b ≤ X := (Nat.lt_pow_self (by omega : 1 < p)).le.trans hpbX
  have hpfX : polySize f ≤ X := by
    have : polySize f ≤ inSize f a := by unfold inSize; omega
    omega
  have hM_le_X : (outerPairs p b hp).length ≤ X :=
    ((outerPairs_spec (p := p) (b := b) hp hb).2.1).trans (h2pb2_n.le.trans (by omega))
  -- 1. Cost of `findD0P`:
  have hc_d0 : (findD0P f a p c b hp φ_inv).cost O ≤ C_d0 X := by
    unfold findD0P
    refine (firstSomeM_cost_le O _ _ (KD * (X + X + X + X * M_eta X + K0B X + 2) ^ KD) fun d₀ hd₀ => ?_).trans ?_
    · obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hd₀
      obtain ⟨k, hk, rfl⟩ := range_cast_mem hk0
      have hk_le : k ≤ X ^ 4 := (Nat.lt_succ_iff.1 hk).trans (Nat.pow_le_pow_left hcX 4)
      have hbl : bitLen (k : ℤ) ≤ X ^ 4 + 2 := (bitLen_natCast_le k).trans (by omega)
      let E := (List.finRange c).map fun i => (etaSExpr p c b hp φ_inv (k : ℤ) i).toSLP
      have hElen : E.length = c := by simp [E]
      have hEm : ∀ Q ∈ E, slpMeasure Q ≤ M_eta X := fun Q hQ => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hQ
        have h1 := (outerSLPE_meas_le hp hc hb hpb_lt φ_inv (k : ℤ) 0 1 false (idMatZMod p b)).2.1 i
        have h2 := SExpr.slpMeasure_toSLP_le (etaSExpr p c b hp φ_inv (k : ℤ) i)
        have hmul : c ^ 2 * (bitLen (k : ℤ) + 8) ≤ X ^ 2 * (X ^ 4 + 10) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hcX 2) (by omega)
        dsimp only [M_eta]; omega
      have hEsum : (E.map slpMeasure).sum ≤ X * M_eta X := by
        have h1 := List.sum_le_length_nsmul (E.map slpMeasure) (M_eta X) fun v hv => by
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hv; exact hEm Q hQ
        simp only [List.length_map, smul_eq_mul] at h1
        exact h1.trans (Nat.mul_le_mul_right _ (hElen ▸ hcX))
      have hΔsum : (E.map slpΔ).sum ≤ X * D_eta X := by
        have h1 := List.sum_le_length_nsmul (E.map slpΔ) (D_eta X) fun v hv => by
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hv
          exact (slpΔ_le_measure_cube Q).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right (hEm Q hQ) 1) 3) 1)
        simp only [List.length_map, smul_eq_mul] at h1
        exact h1.trans (Nat.mul_le_mul_right _ (hElen ▸ hcX))
      have hK_le : slpSepK f E (f.natDegree * c) ≤ K0B X := by
        unfold slpSepK; dsimp only [K0B]
        have h1 := Nat.mul_le_mul (Nat.add_le_add_right hΔsum 1) (show polySize f + 2 ≤ X + 2 by omega)
        have h2 := Nat.pow_le_pow_left (Nat.mul_le_mul (show f.natDegree ≤ X by omega) hcX) 2
        have h3 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) h2
        omega
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      exact (hKD f a (slpSepK f E (f.natDegree * c)) E).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    · rw [List.length_map, range_cast_length]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.pow_le_pow_left hcX 4) 1)
  -- 2. Cost of `findD1P`:
  have hc_d1 : (findD1P f a p c b hp φ_inv).cost O ≤ C_d1 X := by
    unfold findD1P
    refine (firstSomeM_cost_le O _ _ (KD * (X + X + X + X * M_sig X + K1B X + 2) ^ KD) fun d₁ hd₁ => ?_).trans ?_
    · obtain ⟨k1, hk1, rfl⟩ := List.mem_map.1 hd₁
      obtain ⟨k, hk, rfl⟩ := range_cast_mem hk1
      have hk_le : k ≤ X ^ 5 := (Nat.lt_succ_iff.1 hk).trans (Nat.pow_le_pow_left hcX 5)
      have hbl : bitLen (k : ℤ) ≤ X ^ 5 + 2 := (bitLen_natCast_le k).trans (by omega)
      let E := (nzBVecs p b hp).map fun w => (sigSExpr p c b hp φ_inv (k : ℤ) w).toSLP
      have hElen : E.length ≤ X := by
        simp only [E, nzBVecs, List.length_map]
        exact ((List.length_filter_le _ _).trans (by simp)).trans hpbX
      have hEm : ∀ Q ∈ E, slpMeasure Q ≤ M_sig X := fun Q hQ => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.1 hQ
        have h1 := (outerSLPE_meas_le hp hc hb hpb_lt φ_inv 0 (k : ℤ) 1 false (idMatZMod p b)).2.2.2.1 w
        have h2 := SExpr.slpMeasure_toSLP_le (sigSExpr p c b hp φ_inv (k : ℤ) w)
        have hmul : c ^ 3 * (bitLen (k : ℤ) + 8) ≤ X ^ 3 * (X ^ 5 + 10) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hcX 3) (by omega)
        dsimp only [M_sig]; omega
      have hEsum : (E.map slpMeasure).sum ≤ X * M_sig X := by
        have h1 := List.sum_le_length_nsmul (E.map slpMeasure) (M_sig X) fun v hv => by
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hv; exact hEm Q hQ
        simp only [List.length_map, smul_eq_mul] at h1
        exact h1.trans (Nat.mul_le_mul_right _ hElen)
      have hΔsum : (E.map slpΔ).sum ≤ X * D_sig X := by
        have h1 := List.sum_le_length_nsmul (E.map slpΔ) (D_sig X) fun v hv => by
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hv
          exact (slpΔ_le_measure_cube Q).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right (hEm Q hQ) 1) 3) 1)
        simp only [List.length_map, smul_eq_mul] at h1
        exact h1.trans (Nat.mul_le_mul_right _ hElen)
      have hK_le : slpSepK f E (f.natDegree * p ^ b) ≤ K1B X := by
        unfold slpSepK; dsimp only [K1B]
        have h1 := Nat.mul_le_mul (Nat.add_le_add_right hΔsum 1) (show polySize f + 2 ≤ X + 2 by omega)
        have h2 := Nat.pow_le_pow_left (Nat.mul_le_mul (show f.natDegree ≤ X by omega) hpbX) 2
        have h3 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) h2
        omega
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      exact (hKD f a (slpSepK f E (f.natDegree * p ^ b)) E).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    · rw [List.length_map, range_cast_length]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.pow_le_pow_left hcX 5) 1)
  -- Helper: bound `bitLen d₀`, `bitLen d₁`, `bitLen lam` whenever returned by `findD0P`/`findD1P`/`findLambdaP`!
  cases hd0 : (findD0P f a p c b hp φ_inv).run O with
  | none => simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
  | some d₀ =>
    have hd0_bl : bitLen d₀ ≤ X ^ 4 + 2 := by
      unfold findD0P at hd0
      obtain ⟨d', hd'_mem, hd'_run⟩ := firstSomeM_eq_some hd0
      simp only [Prog.run_bind, Prog.run_pure'] at hd'_run
      split_ifs at hd'_run; obtain rfl := Option.some.inj hd'_run
      obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hd'_mem
      obtain ⟨k, hk, rfl⟩ := range_cast_mem hk0
      exact (bitLen_natCast_le k).trans (by have := Nat.pow_le_pow_left hcX 4; omega)
    dsimp only; rw [Prog.cost_bind]
    cases hd1 : (findD1P f a p c b hp φ_inv).run O with
    | none => simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
    | some d₁ =>
      have hd1_bl : bitLen d₁ ≤ X ^ 5 + 2 := by
        unfold findD1P at hd1
        obtain ⟨d', hd'_mem, hd'_run⟩ := firstSomeM_eq_some hd1
        simp only [Prog.run_bind, Prog.run_pure'] at hd'_run
        split_ifs at hd'_run; obtain rfl := Option.some.inj hd'_run
        obtain ⟨k1, hk1, rfl⟩ := List.mem_map.1 hd'_mem
        obtain ⟨k, hk, rfl⟩ := range_cast_mem hk1
        exact (bitLen_natCast_le k).trans (by have := Nat.pow_le_pow_left hcX 5; omega)
      -- 3. Cost of `findLambdaP`:
      have hOut_meas : ∀ (lam : ℤ), bitLen lam ≤ X ^ 3 + 3 →
          ∀ pr ∈ outerPairs p b hp, slpMeasure (outerSLPE p c b hp φ_inv d₀ d₁ lam pr.1 pr.2.1).toSLP ≤ M_out X := fun lam hbl pr _ => by
        have h1 := (outerSLPE_meas_le hp hc hb hpb_lt φ_inv d₀ d₁ lam pr.1 pr.2.1).2.2.2.2
        have h2 := SExpr.slpMeasure_toSLP_le (outerSLPE p c b hp φ_inv d₀ d₁ lam pr.1 pr.2.1)
        have ha1 : c ^ 2 * (bitLen d₀ + 8) ≤ X ^ 2 * (X ^ 4 + 10) := Nat.mul_le_mul (Nat.pow_le_pow_left hcX 2) (by omega)
        have ha2 : c ^ 2 * (2 * (c ^ 2 * (bitLen d₀ + 8) + 4) + 4) ≤ X ^ 2 * (2 * (X ^ 2 * (X ^ 4 + 10) + 4) + 4) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hcX 2) (by omega)
        have hb1 : (b + 1) * (bitLen lam + 2) ≤ (X + 1) * (X ^ 3 + 5) := Nat.mul_le_mul (by omega) (by omega)
        have hb2 : c ^ 3 * (bitLen d₁ + 8) ≤ X ^ 3 * (X ^ 5 + 10) := Nat.mul_le_mul (Nat.pow_le_pow_left hcX 3) (by omega)
        have hb3 : b * ((b + 1) * (bitLen lam + 2) + (c ^ 3 * (bitLen d₁ + 8) + 4) + 8) ≤
            X * ((X + 1) * (X ^ 3 + 5) + (X ^ 3 * (X ^ 5 + 10) + 4) + 8) := Nat.mul_le_mul hbX (by omega)
        dsimp only [M_out]; omega
      have hc_lam : (findLambdaP f a p c b hp φ_inv d₀ d₁).cost O ≤ C_lam X := by
        unfold findLambdaP
        refine (firstSomeM_cost_le O _ _ (KD * (X + X + X + X * M_out X + KLamB X + 2) ^ KD) fun lam hlam => ?_).trans ?_
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hlam
          have hM2b : (outerPairs p b hp).length ^ 2 * b ≤ X ^ 3 :=
            (Nat.mul_le_mul (Nat.pow_le_pow_left hM_le_X 2) hbX).trans_eq (by ring)
          have hk_le : k ≤ X ^ 3 := (Nat.lt_succ_iff.1 (List.mem_range.1 hk)).trans hM2b
          have hbl : bitLen (((k + 1 : ℕ) : ℤ)) ≤ X ^ 3 + 3 := (bitLen_natCast_le (k + 1)).trans (by omega)
          let E := (outerPairs p b hp).map fun pr => (outerSLPE p c b hp φ_inv d₀ d₁ ((k + 1 : ℕ) : ℤ) pr.1 pr.2.1).toSLP
          have hEsum : (E.map slpMeasure).sum ≤ X * M_out X := by
            have h1 := List.sum_le_length_nsmul (E.map slpMeasure) (M_out X) fun v hv => by
              obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hv
              obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hQ
              exact hOut_meas _ hbl pr hpr
            simp only [List.length_map, smul_eq_mul] at h1
            exact h1.trans (Nat.mul_le_mul_right _ (by simp [E]; exact hM_le_X))
          have hΔsum : (E.map slpΔ).sum ≤ X * D_out X := by
            have h1 := List.sum_le_length_nsmul (E.map slpΔ) (D_out X) fun v hv => by
              obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hv
              obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hQ
              exact (slpΔ_le_measure_cube _).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right (hOut_meas _ hbl pr hpr) 1) 3) 1)
            simp only [List.length_map, smul_eq_mul] at h1
            exact h1.trans (Nat.mul_le_mul_right _ (by simp [E]; exact hM_le_X))
          have hK_le : slpSepK f E (f.natDegree * (outerPairs p b hp).length) ≤ KLamB X := by
            unfold slpSepK; dsimp only [KLamB]
            have h1 := Nat.mul_le_mul (Nat.add_le_add_right hΔsum 1) (show polySize f + 2 ≤ X + 2 by omega)
            have h2 := Nat.pow_le_pow_left (Nat.mul_le_mul (show f.natDegree ≤ X by omega) hM_le_X) 2
            have h3 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) h2
            omega
          simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
          have hElen : E.length = (outerPairs p b hp).length := List.length_map _
          exact (hKD f a (slpSepK f E (f.natDegree * (outerPairs p b hp).length)) E).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        · rw [List.length_map, List.length_range]
          have h1 : (outerPairs p b hp).length ^ 2 * b ≤ X ^ 3 :=
            (Nat.mul_le_mul (Nat.pow_le_pow_left hM_le_X 2) hbX).trans_eq (by ring)
          exact Nat.mul_le_mul_right _ (by omega)
      dsimp only; rw [Prog.cost_bind]
      cases hlam : (findLambdaP f a p c b hp φ_inv d₀ d₁).run O with
      | none => simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
      | some lam =>
        have hlam_bl : bitLen lam ≤ X ^ 3 + 3 := by
          unfold findLambdaP at hlam
          obtain ⟨l', hl'_mem, hl'_run⟩ := firstSomeM_eq_some hlam
          simp only [Prog.run_bind, Prog.run_pure'] at hl'_run
          split_ifs at hl'_run; obtain rfl := Option.some.inj hl'_run
          simp only [List.mem_map, List.mem_range] at hl'_mem
          obtain ⟨k, hk, rfl⟩ := hl'_mem
          have hM2b : (outerPairs p b hp).length ^ 2 * b ≤ X ^ 3 :=
            (Nat.mul_le_mul (Nat.pow_le_pow_left hM_le_X 2) hbX).trans_eq (by ring)
          have hk_le : k ≤ X ^ 3 := (Nat.lt_succ_iff.1 hk).trans hM2b
          exact (bitLen_natCast_le (k + 1)).trans (by omega)
        dsimp only
        set ops := outerPairs p b hp
        set M := ops.length
        set E0 : List (SLP f.natDegree) := ops.map fun pr => (outerSLPE p c b hp φ_inv d₀ d₁ lam pr.1 pr.2.1).toSLP
        set conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)) :=
          (List.finRange (p ^ (altDim p c * b))).map fun idx =>
            let x := finToZvec p (altDim p c * b) hp idx
            let τx := conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl x)
            (SLP.mk [.var (φ_inv idx)], if idx.1 = 0 then E0 else E0.map (·.relabel τx))
        have hE0_sum : (E0.map slpMeasure).sum ≤ X * M_out X := by
          have h1 := List.sum_le_length_nsmul (E0.map slpMeasure) (M_out X) fun v hv => by
            obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hv
            obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hQ
            exact hOut_meas lam hlam_bl pr hpr
          simp only [List.length_map, smul_eq_mul] at h1
          exact h1.trans (Nat.mul_le_mul_right _ (by simp [E0]; exact hM_le_X))
        have hE0_Δsum : (E0.map slpΔ).sum ≤ X * D_out X := by
          have h1 := List.sum_le_length_nsmul (E0.map slpΔ) (D_out X) fun v hv => by
            obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hv
            obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hQ
            exact (slpΔ_le_measure_cube _).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right (hOut_meas lam hlam_bl pr hpr) 1) 3) 1)
          simp only [List.length_map, smul_eq_mul] at h1
          exact h1.trans (Nat.mul_le_mul_right _ (by simp [E0]; exact hM_le_X))
        have hCM_le : conjMeasure conjPairs ≤ CM X := by
          unfold conjMeasure; dsimp only [CM]
          have hlen_cp : conjPairs.length = f.natDegree := by
            simp only [conjPairs, List.length_map, List.length_finRange]; exact hn.symm
          have h1 := List.sum_le_length_nsmul
            (conjPairs.map fun pr => slpMeasure pr.1 + pr.2.length + (pr.2.map slpMeasure).sum)
            (4 + X + X * M_out X) fun v hv => by
              obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hv
              obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hpr
              dsimp only
              have hvar : slpMeasure (SLP.mk [.var (φ_inv idx)]) ≤ 4 := by
                simp [slpMeasure, SLP.size, SLP.deg, SLP.degs, slpScan, SLPGate.deg, SLPGate.constBits]
              have hE0_len : E0.length = M := List.length_map _
              split_ifs
              · omega
              · simp only [List.length_map, List.map_map, Function.comp_def, slpMeasure_relabel]
                rw [show (E0.map fun x => slpMeasure x) = E0.map slpMeasure from rfl]
                omega
          simp only [List.length_map, smul_eq_mul, hlen_cp] at h1
          have hmul := Nat.mul_le_mul_right (4 + X + X * M_out X) (show f.natDegree ≤ X by omega)
          omega
        have hPout_le : symSepPrec f conjPairs ≤ PoutB X := by
          unfold symSepPrec; dsimp only [PoutB]
          have hΔ : conjDelta conjPairs ≤ 10 + X * D_out X := by
            unfold conjDelta
            suffices ∀ (acc : ℕ) (l : List (SLP f.natDegree × List (SLP f.natDegree))),
                acc ≤ 10 + X * D_out X → (∀ pr ∈ l, pr ∈ conjPairs) →
                l.foldl (fun a pr => max a (slpΔ pr.1 + (pr.2.map slpΔ).sum)) acc ≤ 10 + X * D_out X from
              this 0 conjPairs (Nat.zero_le _) fun _ h => h
            intro acc l hacc hl; induction l generalizing acc with
            | nil => exact hacc
            | cons pr rest ih =>
              simp only [List.foldl_cons]
              refine ih _ (max_le hacc ?_) fun q hq => hl q (List.mem_cons_of_mem _ hq)
              obtain ⟨idx, _, rfl⟩ := List.mem_map.1 (hl pr List.mem_cons_self)
              dsimp only
              have hvar : slpΔ (SLP.mk [.var (φ_inv idx)]) ≤ 10 := by
                simp [slpΔ, SLP.size, SLP.deg, SLP.degs, slpScan, SLPGate.deg, SLPGate.constBits]
              split_ifs
              · omega
              · simp only [List.map_map, Function.comp_def, slpΔ_relabel]
                rw [show (E0.map fun x => slpΔ x) = E0.map slpΔ from rfl]
                omega
          have hMsum : (conjPairs.map fun pr => pr.2.length).sum ≤ X * X := by
            have h1 := List.sum_le_length_nsmul (conjPairs.map fun pr => pr.2.length) X fun v hv => by
              obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hv
              obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hpr
              dsimp only
              split_ifs <;> (simp only [E0, List.length_map]; exact hM_le_X)
            simp only [List.length_map, smul_eq_mul] at h1
            have hcp_le : conjPairs.length ≤ X := by
              simp only [conjPairs, List.length_map, List.length_finRange]; omega
            exact h1.trans (Nat.mul_le_mul_right _ hcp_le)
          have h1 := Nat.mul_le_mul hΔ (show polySize f + 2 ≤ X + 2 by omega)
          have h2 := Nat.pow_le_pow_left hMsum 2
          have h3 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) h2
          omega
        simp only [Prog.cost_bind]
        have hc_st : (stepsP (f.natDegree + M + conjMeasure conjPairs + 1)).cost O ≤
            (X + X + CM X + 1) * (K₀c * 3 ^ K₀c) :=
          (cost_stepsP hK₀c _).trans (Nat.mul_le_mul_right _ (by omega))
        obtain ⟨hH_sz, hH_cost⟩ := hKS f a K₀ conjPairs
        have hH_sz' : ((symPolyNFP f a K₀ conjPairs).run O).size ≤ Hsz X :=
          hH_sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        have hH_cost' : (symPolyNFP f a K₀ conjPairs).cost O ≤ Hsz X :=
          hH_cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        obtain ⟨hA_sz, hA_cost⟩ := hKA f a (symSepPrec f conjPairs) E0
        have hE0_len : E0.length = M := List.length_map _
        have hA_sz' : approxListSize ((approxSLPRootsP f a (symSepPrec f conjPairs) E0).run O) ≤ Asz X :=
          hA_sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        have hA_cost' : (approxSLPRootsP f a (symSepPrec f conjPairs) E0).cost O ≤ Asz X :=
          hA_cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        set H_out := (symPolyNFP f a K₀ conjPairs).run O
        set a_out := (approxSLPRootsP f a (symSepPrec f conjPairs) E0).run O
        have htail : (if hlen : a_out.length = M then
            if hM : 0 < M then do
              match ← landauLabRelP K₀ H_out a_out M with
              | none => (pure none : GProg (Option (List (Perm (Fin f.natDegree)))))
              | some gens_out => do
                let lifted : List (Perm (Fin f.natDegree)) :=
                  gens_out.filterMap fun (ρ : Perm (Fin a_out.length)) =>
                    let img := (ρ ⟨0, by omega⟩).1
                    match ops[img]? with
                    | none => none
                    | some pr => some (liftOuterPerm p c b f.natDegree hp hc φ φ_inv pr)
                let rawGens :=
                  modelTransGens p c b f.natDegree hp φ φ_inv ++
                  modelAcGens p c b f.natDegree hp φ φ_inv ++
                  lifted
                let red ← simsReduceP rawGens
                pure (some red)
            else pure none
          else pure none).cost O ≤
            KL * (X + X + Hsz X + Asz X + 2) ^ KL +
            KSim * (X + (X * X + X ^ 4 + X) + 2) ^ KSim := by
          split_ifs with hlen hM
          · rw [Prog.cost_bind]
            have hcL : (landauLabRelP K₀ H_out a_out M).cost O ≤ KL * (X + X + Hsz X + Asz X + 2) ^ KL :=
              (hKL K₀ H_out a_out M).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
            cases hlan : (landauLabRelP K₀ H_out a_out M).run O with
            | none => simp only [Prog.cost_pure', add_zero]; omega
            | some gens_out =>
              dsimp only; rw [Prog.cost_bind, Prog.cost_pure', add_zero]
              have hgl : gens_out.length ≤ X := (landauLabRelP_length_le hlan).trans hM_le_X
              let filtFn : Perm (Fin a_out.length) → Option (Perm (Fin f.natDegree)) :=
                fun ρ => match ops[(ρ ⟨0, by omega⟩).1]? with
                  | none => none
                  | some pr => some (liftOuterPerm p c b f.natDegree hp hc φ φ_inv pr)
              set rawGens : List (Perm (Fin f.natDegree)) :=
                modelTransGens p c b f.natDegree hp φ φ_inv ++
                modelAcGens p c b f.natDegree hp φ φ_inv ++
                gens_out.filterMap filtFn
              have hraw_len : rawGens.length ≤ X * X + X ^ 4 + X := by
                dsimp only [rawGens]
                simp only [List.length_append, modelTransGens, modelAcGens, List.length_map, List.length_finRange]
                have h1 : altDim p c * b ≤ X * X := Nat.mul_le_mul ((by unfold altDim; split_ifs <;> omega : altDim p c ≤ c).trans hcX) hbX
                have hsw : (swapGens c).length ≤ c ^ 2 := by
                  unfold swapGens; rw [List.length_flatMap]
                  have h := List.sum_le_length_nsmul ((List.finRange c).map fun i =>
                    (((List.finRange c).filter fun j => decide (i < j)).map fun j => Equiv.swap i j).length) c fun v hv => by
                      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
                      rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
                  simp only [List.length_map, List.length_finRange, smul_eq_mul, pow_two] at h ⊢; exact h
                have hdsw : (dswapGens c).length ≤ X ^ 4 := by
                  unfold dswapGens; rw [List.length_flatMap]
                  have h := List.sum_le_length_nsmul ((swapGens c).map fun s => ((swapGens c).map (s * ·)).length) (c ^ 2) fun v hv => by
                    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hv; rw [List.length_map]; exact hsw
                  simp only [List.length_map, smul_eq_mul] at h ⊢
                  have hmul := Nat.mul_le_mul hsw (le_refl (c ^ 2))
                  have h4 : c ^ 2 * c ^ 2 ≤ X ^ 4 :=
                    (Nat.mul_le_mul (Nat.pow_le_pow_left hcX 2) (Nat.pow_le_pow_left hcX 2)).trans_eq (by ring)
                  omega
                have h3 : (gens_out.filterMap filtFn).length ≤ X :=
                  (List.length_filterMap_le filtFn gens_out).trans hgl
                omega
              have hcSim : (simsReduceP rawGens).cost O ≤ KSim * (X + (X * X + X ^ 4 + X) + 2) ^ KSim :=
                (hKSim f.natDegree rawGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
              omega
          · simp
          · simp
        dsimp only [M, ops] at hc_st htail
        dsimp only [B]
        omega

end OuterCertProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA
