import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.GraphGeometry
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.RelNF

set_option autoImplicit false

/-!
# `F3.alt` 3-Tuple Blocks & Relative Galois Bridge (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcVBlocks`)

Computable 3-tuple block construction (`buildAcTupleBlocks`), its `IsTupleBlockSystem` / block-action
specification (`buildAcTupleBlocks_spec`), and the generalized Galois bridge
(`galPermGroup_toK_eq_stab_image` and `galPermGroup_fQ_eq_range`) shared by both `CertAcV.lean`
and `OuterCert.lean`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable 3-tuple block builder -/

/-- All nonzero vectors in `Fin b → ZMod p`, listed without duplicates. -/
def nonzeroBVecs (p b : ℕ) (hp : 2 ≤ p) : List (Fin b → ZMod p) :=
  ((List.finRange (p ^ b)).filter fun idx => idx.1 != 0).map (finToZvec p b hp)

private lemma triple_injective {n : ℕ} {u0 u1 u2 : Fin n}
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h12 : u1 ≠ u2) :
    Function.Injective ![u0, u1, u2] := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab h01
  · exact absurd hab h02
  · exact absurd hab.symm h01
  · rfl
  · exact absurd hab h12
  · exact absurd hab.symm h02
  · exact absurd hab.symm h12
  · rfl

/-- Build a `Fin 3 ↪ Fin n` from three vertices when they are pairwise distinct. -/
def mkTripleEmb {n : ℕ} (u0 u1 u2 : Fin n) : Option (Fin 3 ↪ Fin n) :=
  if h : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 then
    some ⟨![u0, u1, u2], triple_injective h.1 h.2.1 h.2.2⟩
  else none

/-- The `c` `V ⋊ (S_c × GL_b(p))`-invariant blocks of `3`-tuples
`(x, x + r_{i j} ⊗ w, x + r_{i k} ⊗ w)` (`i : Fin c`) transported via `φ_inv`. -/
def buildAcTupleBlocks (p c b n : ℕ) (hp : 2 ≤ p) (_hc : 10 ≤ c) (_hb : 1 ≤ b)
    (φ_inv : Fin (p ^ (altDim p c * b)) → Fin n) :
    List (Fin 3 ↪ Fin n) × List (List (Fin 3 ↪ Fin n)) :=
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let xs := (List.finRange (p ^ m)).map (finToZvec p m hp)
  let ws := nonzeroBVecs p b hp
  let blockOf (i : Fin c) : List (Fin 3 ↪ Fin n) :=
    xs.flatMap fun x =>
      ((List.finRange c).filter fun j => j != i).flatMap fun j =>
        ((List.finRange c).filter fun k => k != i && k != j).flatMap fun k =>
          ws.filterMap fun w =>
            let u0 := φ_inv (e x)
            let u1 := φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i j) w))
            let u2 := φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i k) w))
            mkTripleEmb u0 u1 u2
  let parts := (List.finRange c).map blockOf
  (parts.flatten, parts)

section CertAcVBlocksComputable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.nonzeroBVecs
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.mkTripleEmb
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.buildAcTupleBlocks
end CertAcVBlocksComputable

/-! ### Section 2: `buildAcTupleBlocks_spec` -/

noncomputable section CertAcVBlocksProofs

lemma nonzeroBVecs_spec {p b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) :
    (nonzeroBVecs p b hp).Nodup ∧
      ∀ w : Fin b → ZMod p, w ∈ nonzeroBVecs p b hp ↔ w ≠ 0 := by
  have hnd : (nonzeroBVecs p b hp).Nodup :=
    List.Nodup.map (zvecEquivFin p b hp).symm.injective ((List.nodup_finRange _).filter _)
  refine ⟨hnd, fun w => ?_⟩
  simp only [nonzeroBVecs, List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]
  constructor
  · rintro ⟨idx, hne, rfl⟩ h0
    apply hne
    have h0' : (zvecEquivFin p b hp).symm idx = 0 := h0
    have hidx : idx = zvecEquivFin p b hp 0 := by
      rw [← h0']; exact ((zvecEquivFin p b hp).apply_symm_apply idx).symm
    rw [hidx]; simp [zvecEquivFin, zvecToFin, digitsToNat_zero]
  · intro hw
    refine ⟨zvecEquivFin p b hp w, fun h0 => hw ?_, (zvecEquivFin p b hp).symm_apply_apply w⟩
    exact (zvecEquivFin p b hp).injective (Fin.ext (by rw [h0]; simp [zvecEquivFin, zvecToFin, digitsToNat_zero]))

/-- `buildAcTupleBlocks` forms a valid `IsTupleBlockSystem` of length `c` under any subgroup
`G ≤ V ⋊ (S_c × GL_b(p))` (conjugated via `φ, φ_inv`), and `permOnTupleBlocks` recovers `σ`. -/
lemma buildAcTupleBlocks_spec {p c b n : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : n = p ^ (altDim p c * b))
    {φ : Fin n → Fin (p ^ (altDim p c * b))} {φ_inv : Fin (p ^ (altDim p c * b)) → Fin n}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    {G : Subgroup (Perm (Fin n))}
    (hG_lin : ∀ g ∈ G, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
          modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv)) :
    let bp := buildAcTupleBlocks p c b n hp hc hb φ_inv
    bp.2.length = c ∧
    IsTupleBlockSystem bp.1 bp.2 G ∧
    ∀ (hsys : IsTupleBlockSystem bp.1 bp.2 G) (g : Perm (Fin n)) (hg : g ∈ G)
      (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true →
      isIdMatZMod p b (matMulZMod p b Tinv T) = true →
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
          modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) →
      (finCongr (show bp.2.length = c by simp [bp, buildAcTupleBlocks])).permCongr
        (permOnTupleBlocks hsys.1 hsys.2.2.2.1 g (hsys.2.2.2.2 g hg)
          (hsys.2.2.2.2 g⁻¹ (G.inv_mem hg))) = σ := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let φE : Fin n ≃ Fin (p ^ m) := ⟨φ, φ_inv, hbij1, hbij2⟩
  have hφinv_inj : Function.Injective φ_inv := φE.symm.injective
  have hconj_apply : ∀ (π : Perm (Fin (p ^ m))) (u : Fin n),
      conjPermVia φ φ_inv π u = φ_inv (π (φ u)) := fun π u =>
    permOfTables_apply (fun x => by simp [hbij1, hbij2]) (fun x => by simp [hbij1, hbij2]) u
  let xs := (List.finRange (p ^ m)).map (finToZvec p m hp)
  have hxs_nd : xs.Nodup := List.Nodup.map (zvecEquivFin p m hp).symm.injective (List.nodup_finRange _)
  have hxs_mem : ∀ x : Fin m → ZMod p, x ∈ xs := fun x =>
    List.mem_map.2 ⟨zvecEquivFin p m hp x, List.mem_finRange _, (zvecEquivFin p m hp).symm_apply_apply x⟩
  obtain ⟨hws_nd, hws_mem⟩ := nonzeroBVecs_spec (p := p) (b := b) hp
  let mkEmb (x : Fin m → ZMod p) (i j k : Fin c) (w : Fin b → ZMod p)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hw : w ≠ 0) : Fin 3 ↪ Fin n :=
    have h01 : φ_inv (e x) ≠ φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i j) w)) := fun h =>
      tensorVec_rootVecA_ne_zero (by omega) hb hij hw (by
        have h' := e.injective (hφinv_inj h)
        exact add_left_cancel (a := x) (by rw [add_zero]; exact h'.symm))
    have h02 : φ_inv (e x) ≠ φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i k) w)) := fun h =>
      tensorVec_rootVecA_ne_zero (by omega) hb hik hw (by
        have h' := e.injective (hφinv_inj h)
        exact add_left_cancel (a := x) (by rw [add_zero]; exact h'.symm))
    have h12 : φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i j) w)) ≠
        φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i k) w)) := fun h => by
      have h1 := add_left_cancel (e.injective (hφinv_inj h))
      have hdiff : tensorVec p (altDim p c) b (rootVecA p c j k) w = 0 := by
        have hch : rootVecA p c i j + rootVecA p c j k = rootVecA p c i k := rootVecA_add_chain i j k
        have hadd : tensorVec p (altDim p c) b (rootVecA p c i j) w +
            tensorVec p (altDim p c) b (rootVecA p c j k) w =
            tensorVec p (altDim p c) b (rootVecA p c i k) w := by
          rw [← tensorVec_add_left, hch]
        rw [h1] at hadd
        exact add_left_cancel (a := tensorVec p (altDim p c) b (rootVecA p c i k) w) (by rw [add_zero]; exact hadd)
      exact tensorVec_rootVecA_ne_zero (by omega) hb hjk hw hdiff
    ⟨![φ_inv (e x), φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i j) w)),
       φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i k) w))],
     triple_injective h01 h02 h12⟩
  have hmk_some : ∀ (x : Fin m → ZMod p) (i j k : Fin c) (w : Fin b → ZMod p)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hw : w ≠ 0),
      mkTripleEmb (φ_inv (e x)) (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i j) w)))
        (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i k) w))) =
        some (mkEmb x i j k w hij hik hjk hw) := by
    intro x i j k w hij hik hjk hw
    unfold mkTripleEmb
    have h01 := (mkEmb x i j k w hij hik hjk hw).injective.ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 := (mkEmb x i j k w hij hik hjk hw).injective.ne (by decide : (0 : Fin 3) ≠ 2)
    have h12 := (mkEmb x i j k w hij hik hjk hw).injective.ne (by decide : (1 : Fin 3) ≠ 2)
    rw [dif_pos ⟨h01, h02, h12⟩]
  let bp := buildAcTupleBlocks p c b n hp hc hb φ_inv
  let parts := bp.2
  let O_orb := bp.1
  have hplen : parts.length = c := by simp [parts, bp, buildAcTupleBlocks]
  have hpart_mem : ∀ (i : Fin c) (ω : Fin 3 ↪ Fin n),
      ω ∈ parts.get (finCongr hplen.symm i) ↔
        ∃ (x : Fin m → ZMod p) (j k : Fin c) (w : Fin b → ZMod p)
          (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hw : w ≠ 0),
          ω = mkEmb x i j k w hij hik hjk hw := by
    intro i ω
    have hget : parts.get (finCongr hplen.symm i) =
        xs.flatMap fun x =>
          ((List.finRange c).filter fun j => j != i).flatMap fun j =>
            ((List.finRange c).filter fun k => k != i && k != j).flatMap fun k =>
              (nonzeroBVecs p b hp).filterMap fun w =>
                mkTripleEmb (φ_inv (e x))
                  (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i j) w)))
                  (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i k) w))) := by
      rw [List.get_eq_getElem]
      change (List.map (fun i' : Fin c =>
        xs.flatMap fun x =>
          ((List.finRange c).filter fun j => j != i').flatMap fun j =>
            ((List.finRange c).filter fun k => k != i' && k != j).flatMap fun k =>
              (nonzeroBVecs p b hp).filterMap fun w =>
                mkTripleEmb (φ_inv (e x))
                  (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i' j) w)))
                  (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i' k) w))))
        (List.finRange c))[i.1]'(by simp) = _
      rw [List.getElem_map, List.getElem_finRange]
      rfl
    rw [hget]
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, bne_iff_ne, hws_mem]
    constructor
    · rintro ⟨x, -, j, hji, k, ⟨hki, hkj⟩, w, hw, hmk⟩
      rw [hmk_some x i j k w hji.symm hki.symm hkj.symm hw] at hmk
      exact ⟨x, j, k, w, hji.symm, hki.symm, hkj.symm, hw, (Option.some.inj hmk).symm⟩
    · rintro ⟨x, j, k, w, hij, hik, hjk, hw, rfl⟩
      exact ⟨x, hxs_mem x, j, hij.symm, k, ⟨hik.symm, hjk.symm⟩, w, hw, hmk_some x i j k w hij hik hjk hw⟩
  have hmk_inj_all : ∀ {x₁ x₂ : Fin m → ZMod p} {i₁ i₂ j₁ j₂ k₁ k₂ : Fin c} {w₁ w₂ : Fin b → ZMod p}
      (h1 : i₁ ≠ j₁) (h2 : i₁ ≠ k₁) (h3 : j₁ ≠ k₁) (hw1 : w₁ ≠ 0)
      (h1' : i₂ ≠ j₂) (h2' : i₂ ≠ k₂) (h3' : j₂ ≠ k₂) (hw2 : w₂ ≠ 0),
      mkEmb x₁ i₁ j₁ k₁ w₁ h1 h2 h3 hw1 = mkEmb x₂ i₂ j₂ k₂ w₂ h1' h2' h3' hw2 →
      x₁ = x₂ ∧ i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ ∧ w₁ = w₂ := by
    intro x₁ x₂ i₁ i₂ j₁ j₂ k₁ k₂ w₁ w₂ h1 h2 h3 hw1 h1' h2' h3' hw2 heq
    have hx : x₁ = x₂ := e.injective (hφinv_inj (congrArg (fun f : Fin 3 ↪ Fin n => f 0) heq))
    subst hx
    have hu1 : tensorVec p (altDim p c) b (rootVecA p c i₁ j₁) w₁ =
        tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w₂ :=
      add_left_cancel (e.injective (hφinv_inj (congrArg (fun f : Fin 3 ↪ Fin n => f 1) heq)))
    have hu2 : tensorVec p (altDim p c) b (rootVecA p c i₁ k₁) w₁ =
        tensorVec p (altDim p c) b (rootVecA p c i₂ k₂) w₂ :=
      add_left_cancel (e.injective (hφinv_inj (congrArg (fun f : Fin 3 ↪ Fin n => f 2) heq)))
    have hc1 := (tensorVec_rootVecA_eq_iff (by omega) hb h1 h1' hw1 hw2).1 hu1
    have hc2 := (tensorVec_rootVecA_eq_iff (by omega) hb h2 h2' hw1 hw2).1 hu2
    rcases hc1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, _⟩
    · rcases hc2 with ⟨_, rfl, _⟩ | ⟨habs, _, _⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact absurd habs h2'
    · rcases hc2 with ⟨habs, _, _⟩ | ⟨hjk', _, _⟩
      · exact absurd habs h1'.symm
      · exact absurd hjk' h3'
  have hne : ∀ B ∈ parts, B ≠ [] := by
    intro B hB
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hB
    let i : Fin c := finCongr hplen idx
    have hi_eq : idx = finCongr hplen.symm i := by simp [i]
    rw [hi_eq]
    let j : Fin c := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let k : Fin c := if i.1 = 0 then ⟨2, by omega⟩ else if i.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hij : i ≠ j := by intro h; dsimp only [j] at h; split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
    have hik : i ≠ k := by intro h; dsimp only [k] at h; split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
    have hjk : j ≠ k := by by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [j, k, h0, h1, Fin.ext_iff]
    let w0 : Fin b → ZMod p := Pi.single ⟨0, hb⟩ 1
    have hw0 : w0 ≠ 0 := fun h => by have := congrFun h ⟨0, hb⟩; simp [w0] at this
    exact List.ne_nil_of_mem ((hpart_mem i _).2 ⟨0, j, k, w0, hij, hik, hjk, hw0, rfl⟩)
  have hnd : ∀ B ∈ parts, B.Nodup := by
    intro B hB
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hB
    let i : Fin c := finCongr hplen idx
    have hi_eq : idx = finCongr hplen.symm i := by simp [i]
    rw [hi_eq]
    have hget : parts.get (finCongr hplen.symm i) =
        xs.flatMap fun x =>
          ((List.finRange c).filter fun j => j != i).flatMap fun j =>
            ((List.finRange c).filter fun k => k != i && k != j).flatMap fun k =>
              (nonzeroBVecs p b hp).filterMap fun w =>
                mkTripleEmb (φ_inv (e x))
                  (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i j) w)))
                  (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i k) w))) := by
      rw [List.get_eq_getElem]
      change (List.map (fun i' : Fin c =>
        xs.flatMap fun x =>
          ((List.finRange c).filter fun j => j != i').flatMap fun j =>
            ((List.finRange c).filter fun k => k != i' && k != j).flatMap fun k =>
              (nonzeroBVecs p b hp).filterMap fun w =>
                mkTripleEmb (φ_inv (e x))
                  (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i' j) w)))
                  (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i' k) w))))
        (List.finRange c))[i.1]'(by simp) = _
      rw [List.getElem_map, List.getElem_finRange]
      rfl
    rw [hget]
    refine List.nodup_flatMap.2 ⟨fun x _ => ?_, ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun j hj => ?_, ?_⟩
      · have hji : i ≠ j := (bne_iff_ne.1 (List.mem_filter.1 hj).2).symm
        refine List.nodup_flatMap.2 ⟨fun k hk => ?_, ?_⟩
        · have hk' := List.mem_filter.1 hk
          simp only [Bool.and_eq_true, bne_iff_ne] at hk'
          have hki : i ≠ k := hk'.2.1.symm; have hkj : j ≠ k := hk'.2.2.symm
          refine List.Nodup.filterMap (fun w₁ w₂ ω h1 h2 => ?_) hws_nd
          have hw1 : w₁ ≠ 0 := by
            by_contra h0; subst h0; simp only [mkTripleEmb] at h1
            have h01 : φ_inv (e x) = φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i j) 0)) := by
              have : tensorVec p (altDim p c) b (rootVecA p c i j) 0 = 0 := by funext t; simp [tensorVec, matToVec]
              rw [this, add_zero]
            split_ifs at h1 with hc'
            · exact hc'.1 h01
            · cases h1
          have hw2 : w₂ ≠ 0 := by
            by_contra h0; subst h0; simp only [mkTripleEmb] at h2
            have h01 : φ_inv (e x) = φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i j) 0)) := by
              have : tensorVec p (altDim p c) b (rootVecA p c i j) 0 = 0 := by funext t; simp [tensorVec, matToVec]
              rw [this, add_zero]
            split_ifs at h2 with hc'
            · exact hc'.1 h01
            · cases h2
          rw [hmk_some x i j k w₁ hji hki hkj hw1] at h1
          rw [hmk_some x i j k w₂ hji hki hkj hw2] at h2
          exact (hmk_inj_all hji hki hkj hw1 hji hki hkj hw2 ((Option.some.inj h1).trans (Option.some.inj h2).symm)).2.2.2.2
        · refine ((List.nodup_finRange c).filter _).imp_of_mem fun {k₁ k₂} hk1 hk2 hne ω hm1 hm2 => ?_
          simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne] at hk1 hk2
          simp only [List.mem_filterMap, hws_mem] at hm1 hm2
          obtain ⟨w₁, hw1, he1⟩ := hm1; obtain ⟨w₂, hw2, he2⟩ := hm2
          rw [hmk_some x i j k₁ w₁ hji hk1.1.symm hk1.2.symm hw1] at he1
          rw [hmk_some x i j k₂ w₂ hji hk2.1.symm hk2.2.symm hw2] at he2
          exact hne (hmk_inj_all hji hk1.1.symm hk1.2.symm hw1 hji hk2.1.symm hk2.2.symm hw2
            ((Option.some.inj he1).trans (Option.some.inj he2).symm)).2.2.2.1
      · refine ((List.nodup_finRange c).filter _).imp_of_mem fun {j₁ j₂} hj1 hj2 hne ω hm1 hm2 => ?_
        simp only [List.mem_filter, List.mem_finRange, true_and, bne_iff_ne] at hj1 hj2
        simp only [List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, bne_iff_ne, hws_mem] at hm1 hm2
        obtain ⟨k₁, ⟨hk1a, hk1b⟩, w₁, hw1, he1⟩ := hm1
        obtain ⟨k₂, ⟨hk2a, hk2b⟩, w₂, hw2, he2⟩ := hm2
        rw [hmk_some x i j₁ k₁ w₁ hj1.symm hk1a.symm hk1b.symm hw1] at he1
        rw [hmk_some x i j₂ k₂ w₂ hj2.symm hk2a.symm hk2b.symm hw2] at he2
        exact hne (hmk_inj_all hj1.symm hk1a.symm hk1b.symm hw1 hj2.symm hk2a.symm hk2b.symm hw2
          ((Option.some.inj he1).trans (Option.some.inj he2).symm)).2.2.1
    · refine hxs_nd.imp_of_mem fun {x₁ x₂} _ _ hne ω hm1 hm2 => ?_
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, bne_iff_ne, hws_mem] at hm1 hm2
      obtain ⟨j₁, hj1, k₁, ⟨hk1a, hk1b⟩, w₁, hw1, he1⟩ := hm1
      obtain ⟨j₂, hj2, k₂, ⟨hk2a, hk2b⟩, w₂, hw2, he2⟩ := hm2
      rw [hmk_some x₁ i j₁ k₁ w₁ hj1.symm hk1a.symm hk1b.symm hw1] at he1
      rw [hmk_some x₂ i j₂ k₂ w₂ hj2.symm hk2a.symm hk2b.symm hw2] at he2
      exact hne (hmk_inj_all hj1.symm hk1a.symm hk1b.symm hw1 hj2.symm hk2a.symm hk2b.symm hw2
        ((Option.some.inj he1).trans (Option.some.inj he2).symm)).1
  have hsub : ∀ B ∈ parts, ∀ ω ∈ B, ω ∈ O_orb := fun B hB ω hω =>
    List.mem_flatten.2 ⟨B, hB, hω⟩
  have hdisj : ∀ i₁ i₂ : Fin parts.length, i₁ ≠ i₂ → ∀ ω, ω ∈ parts.get i₁ → ω ∈ parts.get i₂ → False := by
    intro i₁ i₂ hne ω h1 h2
    let a₁ := finCongr hplen i₁; let a₂ := finCongr hplen i₂
    have ha1 : i₁ = finCongr hplen.symm a₁ := by simp [a₁]
    have ha2 : i₂ = finCongr hplen.symm a₂ := by simp [a₂]
    rw [ha1] at h1; rw [ha2] at h2
    obtain ⟨x₁, j₁, k₁, w₁, h11, h12, h13, hw1, rfl⟩ := (hpart_mem a₁ ω).1 h1
    obtain ⟨x₂, j₂, k₂, w₂, h21, h22, h23, hw2, heq⟩ := (hpart_mem a₂ _).1 h2
    have ha_eq := (hmk_inj_all h11 h12 h13 hw1 h21 h22 h23 hw2 heq).2.1
    exact hne ((finCongr hplen).injective ha_eq)
  have hact_g : ∀ (g : Perm (Fin n)) (v₀ : Fin m → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true →
      isIdMatZMod p b (matMulZMod p b Tinv T) = true →
      g = conjPermVia φ φ_inv
        (modelTransPerm p m (p ^ m) hp rfl v₀ * modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) →
      ∀ (i : Fin c) (ω : Fin 3 ↪ Fin n),
        ω ∈ parts.get (finCongr hplen.symm (σ i)) ↔
          ∃ ω₀ ∈ parts.get (finCongr hplen.symm i), ω = ω₀.trans g.toEmbedding := by
    intro g v₀ σ T Tinv h1 h2 hg i ω
    have hT_vec_ne : ∀ w : Fin b → ZMod p, w ≠ 0 → (fun r => ∑ l : Fin b, T r l * w l) ≠ 0 := by
      intro w hw h0; apply hw; funext l
      have hm2 : matMulZMod p b Tinv T = fun a d => if a = d then 1 else 0 := funext fun a => funext fun d => by
        simpa using List.all_eq_true.1 (List.all_eq_true.1 h2 a (List.mem_finRange a)) d (List.mem_finRange d)
      have hsum : ∑ r : Fin b, Tinv l r * (∑ s : Fin b, T r s * w s) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          have hr : ∑ s : Fin b, T r s * w s = 0 := congrFun h0 r
          rw [hr, mul_zero]
      simp only [Finset.mul_sum] at hsum; rw [Finset.sum_comm] at hsum
      have hrew : ∀ s : Fin b, ∑ r : Fin b, Tinv l r * (T r s * w s) = matMulZMod p b Tinv T l s * w s := fun s => by
        simp only [matMulZMod, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      simp only [hrew, hm2] at hsum
      rw [Finset.sum_eq_single l] at hsum
      · simpa using hsum
      · intro s _ hsl; simp [Ne.symm hsl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hT_vec_surj : ∀ w' : Fin b → ZMod p, w' ≠ 0 →
        ∃ w : Fin b → ZMod p, w ≠ 0 ∧ (fun r => ∑ l : Fin b, T r l * w l) = w' := by
      intro w' hw'
      let w : Fin b → ZMod p := fun r => ∑ l : Fin b, Tinv r l * w' l
      have hTw : (fun r => ∑ l : Fin b, T r l * w l) = w' := funext fun r => by
        have hm1 : matMulZMod p b T Tinv = fun a d => if a = d then 1 else 0 := funext fun a => funext fun d => by
          simpa using List.all_eq_true.1 (List.all_eq_true.1 h1 a (List.mem_finRange a)) d (List.mem_finRange d)
        simp only [w, Finset.mul_sum]; rw [Finset.sum_comm]
        have hrew : ∀ s : Fin b, ∑ l : Fin b, T r l * (Tinv l s * w' s) = matMulZMod p b T Tinv r s * w' s := fun s => by
          simp only [matMulZMod, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
        simp only [hrew, hm1]
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr; simp [Ne.symm hsr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      refine ⟨w, fun h0 => hw' (by rw [← hTw]; funext r; simp [h0]), hTw⟩
    have hg_apply : ∀ v : Fin m → ZMod p, g (φ_inv (e v)) = φ_inv (e (v₀ + tensorActVec p c b σ T v)) := fun v => by
      rw [hg, hconj_apply, hbij2, Equiv.Perm.mul_apply]
      have ha := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv h1 h2 v
      have ht := modelTransPerm_apply p m (p ^ m) hp rfl v₀ (tensorActVec p c b σ T v)
      simp only [finCongr_refl, Equiv.refl_apply] at ha ht
      rw [ha, ht]
    have hmk_trans : ∀ (x : Fin m → ZMod p) (j k : Fin c) (w : Fin b → ZMod p)
        (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hw : w ≠ 0),
        (mkEmb x i j k w hij hik hjk hw).trans g.toEmbedding =
          mkEmb (v₀ + tensorActVec p c b σ T x) (σ i) (σ j) (σ k) (fun r => ∑ l, T r l * w l)
            (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk) (hT_vec_ne w hw) := by
      intro x j k w hij hik hjk hw
      apply Function.Embedding.ext; intro t
      fin_cases t
      · exact hg_apply x
      · change g (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i j) w))) = _
        rw [hg_apply, tensorActVec_add (by omega), tensorActVec_tensorVec (by omega) hb,
          permActA_rootVecA (by omega), ← add_assoc]; rfl
      · change g (φ_inv (e (x + tensorVec p (altDim p c) b (rootVecA p c i k) w))) = _
        rw [hg_apply, tensorActVec_add (by omega), tensorActVec_tensorVec (by omega) hb,
          permActA_rootVecA (by omega), ← add_assoc]; rfl
    rw [hpart_mem (σ i) ω]
    constructor
    · rintro ⟨x', j', k', w', h1', h2', h3', hw', rfl⟩
      obtain ⟨w, hw, hTw⟩ := hT_vec_surj w' hw'
      let x : Fin m → ZMod p := tensorActVec p c b σ⁻¹ Tinv (x' - v₀)
      have hx : v₀ + tensorActVec p c b σ T x = x' := by
        have hm1 : matMulZMod p b T Tinv = fun a d => if a = d then 1 else 0 := funext fun a => funext fun d => by
          simpa using List.all_eq_true.1 (List.all_eq_true.1 h1 a (List.mem_finRange a)) d (List.mem_finRange d)
        dsimp only [x]
        rw [← tensorActVec_mul (by omega) hb, mul_inv_cancel, hm1, tensorActVec_one (by omega) hb, add_sub_cancel]
      have h1i : i ≠ σ⁻¹ j' := fun h => h1' (by rw [h]; simp)
      have h2i : i ≠ σ⁻¹ k' := fun h => h2' (by rw [h]; simp)
      have h3i : σ⁻¹ j' ≠ σ⁻¹ k' := σ⁻¹.injective.ne h3'
      refine ⟨mkEmb x i (σ⁻¹ j') (σ⁻¹ k') w h1i h2i h3i hw,
        (hpart_mem i _).2 ⟨x, σ⁻¹ j', σ⁻¹ k', w, h1i, h2i, h3i, hw, rfl⟩, ?_⟩
      rw [hmk_trans x (σ⁻¹ j') (σ⁻¹ k') w h1i h2i h3i hw]
      apply Function.Embedding.ext; intro t
      fin_cases t <;> simp [mkEmb, hx, hTw]
    · rintro ⟨ω₀, hω₀, rfl⟩
      obtain ⟨x, j, k, w, hij, hik, hjk, hw, rfl⟩ := (hpart_mem i ω₀).1 hω₀
      exact ⟨v₀ + tensorActVec p c b σ T x, σ j, σ k, fun r => ∑ l, T r l * w l,
        σ.injective.ne hij, σ.injective.ne hik, σ.injective.ne hjk, hT_vec_ne w hw, hmk_trans x j k w hij hik hjk hw⟩
  have hsys : IsTupleBlockSystem O_orb parts G := by
    refine ⟨hne, hnd, hsub, hdisj, fun g hg idx => ?_⟩
    obtain ⟨v₀, σ, T, Tinv, h1, h2, hgeq⟩ := hG_lin g hg
    let i := finCongr hplen idx
    have hidx : idx = finCongr hplen.symm i := by simp [i]
    rw [hidx]
    exact ⟨finCongr hplen.symm (σ i), hact_g g v₀ σ T Tinv h1 h2 hgeq i⟩
  refine ⟨hplen, hsys, fun hsys' g hg v₀ σ T Tinv h1 h2 hgeq => ?_⟩
  apply Equiv.ext; intro i
  simp only [Equiv.permCongr_apply, Equiv.symm_symm]
  have hspec := permOnTupleBlocks_spec hsys'.1 hsys'.2.2.2.1 g (hsys'.2.2.2.2 g hg)
    (hsys'.2.2.2.2 g⁻¹ (G.inv_mem hg)) (finCongr hplen.symm i)
  have hact := hact_g g v₀ σ T Tinv h1 h2 hgeq i
  obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil _ (hsys'.1 _ (List.get_mem _ _))
  have hm1 : ω₀.trans g.toEmbedding ∈ parts.get (permOnTupleBlocks hsys'.1 hsys'.2.2.2.1 g
      (hsys'.2.2.2.2 g hg) (hsys'.2.2.2.2 g⁻¹ (G.inv_mem hg)) (finCongr hplen.symm i)) :=
    (hspec _).2 ⟨ω₀, hω₀, rfl⟩
  have hm2 : ω₀.trans g.toEmbedding ∈ parts.get (finCongr hplen.symm (σ i)) :=
    (hact _).2 ⟨ω₀, hω₀, rfl⟩
  by_contra hne_σ
  have hne_idx : permOnTupleBlocks hsys'.1 hsys'.2.2.2.1 g (hsys'.2.2.2.2 g hg)
      (hsys'.2.2.2.2 g⁻¹ (G.inv_mem hg)) (finCongr hplen.symm i) ≠ finCongr hplen.symm (σ i) := by
    intro heq
    apply hne_σ
    have hfi : (finCongr (show bp.2.length = c by simp [bp, buildAcTupleBlocks])).symm i =
        finCongr hplen.symm i := Fin.ext rfl
    rw [hfi, heq]; simp
  exact hsys'.2.2.2.1 _ _ hne_idx _ hm1 hm2

/-! ### Section 3: Generalized Galois bridges over `K₀` and `ℚ` -/

private lemma slpVal_mem_rootField {f : ℤ[X]} (ℓ : Labelling f) (Q : SLP f.natDegree) :
    slpVal ℓ Q ∈ rootField (fQ f) ℂ := by
  have h1 : slpVal ℓ Q = MvPolynomial.aeval (fun k : Fin f.natDegree => (ℓ k : ℂ)) Q.toMvPolynomial := by
    rw [SLP.aeval_toMvPolynomial]; rfl
  rw [h1]
  induction Q.toMvPolynomial using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, eq_intCast]
    exact intCast_mem (rootField (fQ f) ℂ) a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p k hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (mem_rootField (fQ f) ℂ (ℓ k).2)

private lemma algEquiv_slpVal {f : ℤ[X]} (ℓ : Labelling f)
    (φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ) (π : Perm (Fin f.natDegree))
    (hφ : ∀ k, (φ ⟨ℓ k, mem_rootField (fQ f) ℂ (ℓ k).2⟩ : ℂ) = ℓ (π k))
    (Q : SLP f.natDegree) :
    (φ ⟨slpVal ℓ Q, slpVal_mem_rootField ℓ Q⟩ : ℂ) = slpVal ℓ (Q.relabel π) := by
  let Lf := rootField (fQ f) ℂ
  have hmem : ∀ P : MvPolynomial (Fin f.natDegree) ℤ,
      MvPolynomial.aeval (fun k : Fin f.natDegree => (ℓ k : ℂ)) P ∈ Lf := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, eq_intCast]; exact intCast_mem Lf a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p k hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (mem_rootField (fQ f) ℂ (ℓ k).2)
  have hval : ∀ P : MvPolynomial (Fin f.natDegree) ℤ,
      (φ ⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) P, hmem P⟩ : ℂ) =
        MvPolynomial.aeval (fun k => (ℓ (π k) : ℂ)) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      have heq : (⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) (MvPolynomial.C a), hmem _⟩ : Lf) =
          (a : Lf) := Subtype.ext (by simp)
      rw [heq, map_intCast]; simp
    | add p q hp hq =>
      have heq : (⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) (p + q), hmem _⟩ : Lf) =
          ⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) p, hmem p⟩ +
          ⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) q, hmem q⟩ := Subtype.ext (map_add _ p q)
      rw [heq, map_add, IntermediateField.coe_add, hp, hq, map_add]
    | mul_X p k hp =>
      have heq : (⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) (p * MvPolynomial.X k), hmem _⟩ : Lf) =
          ⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) p, hmem p⟩ *
          ⟨ℓ k, mem_rootField (fQ f) ℂ (ℓ k).2⟩ := Subtype.ext (by simp)
      rw [heq, map_mul, IntermediateField.coe_mul, hp, hφ k, map_mul, MvPolynomial.aeval_X]
  have h1 := hval Q.toMvPolynomial
  have h2 : MvPolynomial.aeval (fun k => (ℓ k : ℂ)) Q.toMvPolynomial = slpVal ℓ Q := by
    rw [SLP.aeval_toMvPolynomial]; rfl
  have h3 : MvPolynomial.aeval (fun k => (ℓ (π k) : ℂ)) Q.toMvPolynomial = slpVal ℓ (Q.relabel π) := by
    rw [slpVal_relabel, SLP.aeval_toMvPolynomial]
  have hsub : (⟨slpVal ℓ Q, slpVal_mem_rootField ℓ Q⟩ : Lf) =
      ⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) Q.toMvPolynomial, hmem Q.toMvPolynomial⟩ :=
    Subtype.ext h2.symm
  rw [hsub, h1, h3]

private lemma aeval_root_mem_sub {F : Type*} [Field F] [Algebra F ℂ] {L : IntermediateField F ℂ}
    (φ : L ≃ₐ[F] L) (P : F[X]) (z : ℂ) (hz : z ∈ L) (hroot : Polynomial.aeval z P = 0) :
    Polynomial.aeval (φ ⟨z, hz⟩ : ℂ) P = 0 := by
  have h1 : Polynomial.aeval (⟨z, hz⟩ : L) P = 0 := by
    apply L.val.injective
    change L.val (Polynomial.aeval ⟨z, hz⟩ P) = L.val 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply L.val ⟨z, hz⟩ P]
    exact hroot
  have h2 : Polynomial.aeval (φ ⟨z, hz⟩) P = 0 := by
    change Polynomial.aeval (φ.toAlgHom ⟨z, hz⟩) P = 0
    rw [Polynomial.aeval_algHom_apply, h1, map_zero]
  change Polynomial.aeval (L.val (φ ⟨z, hz⟩)) P = 0
  rw [Polynomial.aeval_algHom_apply, h2, map_zero]

private lemma coe_liftNormal_commutes {F : Type*} [Field F] [Algebra F ℂ]
    {LW Lf : IntermediateField F ℂ} [Algebra LW Lf] [IsScalarTower F LW Lf] [Normal F Lf]
    (hinc : ∀ x : LW, (algebraMap LW Lf x : ℂ) = x.1) (φW : LW ≃ₐ[F] LW) (x : LW) :
    (φW.liftNormal Lf (algebraMap LW Lf x) : ℂ) = (φW x : ℂ) := by
  rw [φW.liftNormal_commutes Lf x, hinc]

private lemma algEquiv_rootField_to_perm {f : ℤ[X]} (hf : f ≠ 0) (ℓ : Labelling f)
    (φQ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ) :
    ∃ π : Perm (Fin f.natDegree), π ∈ GalLab f ℓ ∧
      ∀ k, (φQ ⟨ℓ k, mem_rootField (fQ f) ℂ (ℓ k).2⟩ : ℂ) = ℓ (π k) := by
  classical
  have hφ_root : ∀ k : Fin f.natDegree,
      (φQ ⟨ℓ k, mem_rootField (fQ f) ℂ (ℓ k).2⟩ : ℂ) ∈ (fQ f).rootSet ℂ := fun k =>
    (mem_rootSet_of_ne (fQ_ne_zero hf)).2
      (aeval_root_mem_sub φQ (fQ f) (ℓ k : ℂ) (mem_rootField (fQ f) ℂ (ℓ k).2)
        ((mem_rootSet_of_ne (fQ_ne_zero hf)).1 (ℓ k).2))
  let toP : Fin f.natDegree → Fin f.natDegree := fun k =>
    ℓ.symm ⟨(φQ ⟨ℓ k, mem_rootField (fQ f) ℂ (ℓ k).2⟩ : ℂ), hφ_root k⟩
  have htoP_inj : Function.Injective toP := fun k₁ k₂ h12 => by
    have h1 : (φQ ⟨ℓ k₁, mem_rootField (fQ f) ℂ (ℓ k₁).2⟩ : ℂ) =
        (φQ ⟨ℓ k₂, mem_rootField (fQ f) ℂ (ℓ k₂).2⟩ : ℂ) := by
      have := congrArg (fun x => (ℓ x : ℂ)) h12
      simpa [toP] using this
    have h2 := φQ.injective (Subtype.ext h1)
    have h3 : (ℓ k₁ : ℂ) = (ℓ k₂ : ℂ) := congrArg (fun z : rootField (fQ f) ℂ => (z : ℂ)) h2
    exact ℓ.injective (Subtype.ext h3)
  let π : Perm (Fin f.natDegree) := Equiv.ofBijective toP (Finite.injective_iff_bijective.1 htoP_inj)
  have hφ_π : ∀ k, (φQ ⟨ℓ k, mem_rootField (fQ f) ℂ (ℓ k).2⟩ : ℂ) = ℓ (π k) := fun k => by
    change _ = (ℓ (toP k) : ℂ); simp [toP]
  have : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  exact ⟨π, (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).2 ⟨φQ, hφ_π⟩, hφ_π⟩

private def restrictAlgEquivQToK {K₀ : NFData} {Lf : IntermediateField ℚ ℂ}
    {LW : IntermediateField K₀.field ℂ}
    (hle : LW.restrictScalars ℚ ≤ Lf)
    (φQ : Lf ≃ₐ[ℚ] Lf)
    (hfix : ∀ c : K₀.field, (φQ ⟨c.1, hle (IntermediateField.algebraMap_mem LW c)⟩ : ℂ) = c.1)
    (hfw : ∀ z (hz : z ∈ LW), (φQ ⟨z, hle hz⟩ : ℂ) ∈ LW)
    (hbw : ∀ z (hz : z ∈ LW), (φQ.symm ⟨z, hle hz⟩ : ℂ) ∈ LW) :
    LW ≃ₐ[K₀.field] LW where
  toFun x := ⟨(φQ ⟨x.1, hle x.2⟩ : ℂ), hfw x.1 x.2⟩
  invFun x := ⟨(φQ.symm ⟨x.1, hle x.2⟩ : ℂ), hbw x.1 x.2⟩
  left_inv x := Subtype.ext (congrArg (fun u : Lf => (u : ℂ)) (φQ.symm_apply_apply ⟨x.1, hle x.2⟩))
  right_inv x := Subtype.ext (congrArg (fun u : Lf => (u : ℂ)) (φQ.apply_symm_apply ⟨x.1, hle x.2⟩))
  map_mul' x y := Subtype.ext (congrArg (fun u : Lf => (u : ℂ)) (φQ.map_mul ⟨x.1, hle x.2⟩ ⟨y.1, hle y.2⟩))
  map_add' x y := Subtype.ext (congrArg (fun u : Lf => (u : ℂ)) (φQ.map_add ⟨x.1, hle x.2⟩ ⟨y.1, hle y.2⟩))
  commutes' c := Subtype.ext (hfix c)

private lemma restrictAlgEquivQToK_apply {K₀ : NFData} {Lf : IntermediateField ℚ ℂ}
    {LW : IntermediateField K₀.field ℂ}
    (hle : LW.restrictScalars ℚ ≤ Lf)
    (φQ : Lf ≃ₐ[ℚ] Lf)
    (hfix : ∀ c : K₀.field, (φQ ⟨c.1, hle (IntermediateField.algebraMap_mem LW c)⟩ : ℂ) = c.1)
    (hfw : ∀ z (hz : z ∈ LW), (φQ ⟨z, hle hz⟩ : ℂ) ∈ LW)
    (hbw : ∀ z (hz : z ∈ LW), (φQ.symm ⟨z, hle hz⟩ : ℂ) ∈ LW) (x : LW) :
    (restrictAlgEquivQToK hle φQ hfix hfw hbw x : ℂ) = (φQ ⟨x.1, hle x.2⟩ : ℂ) := rfl

private def restrictAlgEquivQ {Lf LW : IntermediateField ℚ ℂ}
    (hle : LW ≤ Lf) (φQ : Lf ≃ₐ[ℚ] Lf)
    (hfw : ∀ z (hz : z ∈ LW), (φQ ⟨z, hle hz⟩ : ℂ) ∈ LW)
    (hbw : ∀ z (hz : z ∈ LW), (φQ.symm ⟨z, hle hz⟩ : ℂ) ∈ LW) :
    LW ≃ₐ[ℚ] LW where
  toFun x := ⟨(φQ ⟨x.1, hle x.2⟩ : ℂ), hfw x.1 x.2⟩
  invFun x := ⟨(φQ.symm ⟨x.1, hle x.2⟩ : ℂ), hbw x.1 x.2⟩
  left_inv x := Subtype.ext (congrArg (fun u : Lf => (u : ℂ)) (φQ.symm_apply_apply ⟨x.1, hle x.2⟩))
  right_inv x := Subtype.ext (congrArg (fun u : Lf => (u : ℂ)) (φQ.apply_symm_apply ⟨x.1, hle x.2⟩))
  map_mul' x y := Subtype.ext (congrArg (fun u : Lf => (u : ℂ)) (φQ.map_mul ⟨x.1, hle x.2⟩ ⟨y.1, hle y.2⟩))
  map_add' x y := Subtype.ext (congrArg (fun u : Lf => (u : ℂ)) (φQ.map_add ⟨x.1, hle x.2⟩ ⟨y.1, hle y.2⟩))
  commutes' q := Subtype.ext (congrArg (fun u : Lf => (u : ℂ)) (φQ.commutes q))

private lemma restrictAlgEquivQ_apply {Lf LW : IntermediateField ℚ ℂ}
    (hle : LW ≤ Lf) (φQ : Lf ≃ₐ[ℚ] Lf)
    (hfw : ∀ z (hz : z ∈ LW), (φQ ⟨z, hle hz⟩ : ℂ) ∈ LW)
    (hbw : ∀ z (hz : z ∈ LW), (φQ.symm ⟨z, hle hz⟩ : ℂ) ∈ LW) (x : LW) :
    (restrictAlgEquivQ hle φQ hfw hbw x : ℂ) = (φQ ⟨x.1, hle x.2⟩ : ℂ) := rfl

private lemma algEquiv_maps_adjoin_to_subfield {Lf : IntermediateField ℚ ℂ}
    (φQ : Lf ≃ₐ[ℚ] Lf) {S : Set ℂ} {T : Subfield ℂ}
    (hQ : ∀ q : ℚ, algebraMap ℚ ℂ q ∈ T)
    (hS : ∀ x ∈ S, ∃ hx : x ∈ Lf, (φQ ⟨x, hx⟩ : ℂ) ∈ T)
    {z : ℂ} (hz : z ∈ IntermediateField.adjoin ℚ S) (hzf : z ∈ Lf) :
    (φQ ⟨z, hzf⟩ : ℂ) ∈ T := by
  let Tsub : IntermediateField ℚ ℂ :=
    { carrier := { x : ℂ | ∃ hx : x ∈ Lf, (φQ ⟨x, hx⟩ : ℂ) ∈ T }
      mul_mem' := fun ⟨hx, hpx⟩ ⟨hy, hpy⟩ => ⟨mul_mem hx hy, by
        have : (⟨_ * _, mul_mem hx hy⟩ : Lf) = ⟨_, hx⟩ * ⟨_, hy⟩ := rfl
        rw [this, map_mul, IntermediateField.coe_mul]; exact mul_mem hpx hpy⟩
      add_mem' := fun ⟨hx, hpx⟩ ⟨hy, hpy⟩ => ⟨add_mem hx hy, by
        have : (⟨_ + _, add_mem hx hy⟩ : Lf) = ⟨_, hx⟩ + ⟨_, hy⟩ := rfl
        rw [this, map_add, IntermediateField.coe_add]; exact add_mem hpx hpy⟩
      algebraMap_mem' := fun q => ⟨IntermediateField.algebraMap_mem Lf q, by
        have : (⟨algebraMap ℚ ℂ q, IntermediateField.algebraMap_mem Lf q⟩ : Lf) = algebraMap ℚ Lf q := rfl
        rw [this, AlgEquiv.commutes]; exact hQ q⟩
      inv_mem' := fun _ ⟨hx, hpx⟩ => ⟨inv_mem hx, by
        have : (⟨_⁻¹, inv_mem hx⟩ : Lf) = (⟨_, hx⟩ : Lf)⁻¹ := rfl
        rw [this, map_inv₀, IntermediateField.coe_inv]; exact inv_mem hpx⟩ }
  have hle : IntermediateField.adjoin ℚ S ≤ Tsub :=
    IntermediateField.adjoin_le_iff.2 fun x hx => hS x hx
  exact (hle hz).2

private lemma liftNormal_exists_coe {F : Type*} [Field F] [Algebra F ℂ]
    {LW Lf : IntermediateField F ℂ} (hle : LW ≤ Lf) [Normal F Lf] (φW : LW ≃ₐ[F] LW) :
    ∃ φL : Lf ≃ₐ[F] Lf, ∀ x : LW, (φL ⟨x.1, hle x.2⟩ : ℂ) = (φW x : ℂ) := by
  letI : Algebra LW Lf := (IntermediateField.inclusion hle).toAlgebra
  haveI : IsScalarTower F LW Lf := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨φW.liftNormal Lf, fun x => ?_⟩
  exact congrArg (fun u : Lf => (u : ℂ)) (φW.liftNormal_commutes Lf x)

private lemma liftNormal_K_to_Q {K Lf : IntermediateField ℚ ℂ} {LW : IntermediateField K ℂ}
    (hK : K ≤ Lf) (hle : LW.restrictScalars ℚ ≤ Lf) [Normal ℚ Lf] (φW : LW ≃ₐ[K] LW) :
    ∃ φQ : Lf ≃ₐ[ℚ] Lf,
      (∀ c : K, (φQ ⟨c.1, hK c.2⟩ : ℂ) = c.1) ∧
      (∀ x : LW, (φQ ⟨x.1, hle x.2⟩ : ℂ) = (φW x : ℂ)) := by
  let LfK : IntermediateField K ℂ := { Lf.toSubfield with algebraMap_mem' := fun x => hK x.2 }
  let eQ : Lf ≃ₐ[ℚ] LfK :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  haveI : Normal ℚ LfK := Normal.of_algEquiv eQ
  haveI : Normal K LfK := Normal.tower_top_of_normal ℚ K LfK
  obtain ⟨φK, hφK⟩ := liftNormal_exists_coe (F := K) (LW := LW) (Lf := LfK) (fun z hz => hle hz) φW
  let φQ : Lf ≃ₐ[ℚ] Lf :=
    { toFun := fun x => ⟨(φK ⟨x.1, x.2⟩ : ℂ), (φK ⟨x.1, x.2⟩).2⟩
      invFun := fun x => ⟨(φK.symm ⟨x.1, x.2⟩ : ℂ), (φK.symm ⟨x.1, x.2⟩).2⟩
      left_inv := fun x => Subtype.ext (congrArg (fun u : LfK => (u : ℂ)) (φK.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun x => Subtype.ext (congrArg (fun u : LfK => (u : ℂ)) (φK.apply_symm_apply ⟨x.1, x.2⟩))
      map_mul' := fun x y => Subtype.ext (congrArg (fun u : LfK => (u : ℂ)) (φK.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      map_add' := fun x y => Subtype.ext (congrArg (fun u : LfK => (u : ℂ)) (φK.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      commutes' := fun q => Subtype.ext (congrArg (fun u : LfK => (u : ℂ)) (φK.commutes (algebraMap ℚ K q))) }
  exact ⟨φQ, fun c => congrArg (fun u : LfK => (u : ℂ)) (φK.commutes c), fun x => hφK x⟩

/-- Generalized Galois bridge over `K₀`: for ANY `g : NFPoly` over `K₀` whose complex roots are
`slpVal ℓ (E i)` with `slpVal ℓ ((E i).relabel π) = slpVal ℓ (E (τ π i))` for all `π ∈ G₀`,
the relative Galois group `galPermGroup (g.toK K₀) ℂ e_K` equals the image of `Stab_{GalLab f ℓ}(0)`
under `τ`. -/
lemma galPermGroup_toK_eq_stab_image {f : ℤ[X]} (hf : f ≠ 0) {ℓ : Labelling f} {K₀ : NFData}
    (hpos : 0 < f.natDegree)
    (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ))
    (hK₀_field : K₀.field = IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)})
    {M : ℕ} (g : NFPoly)
    (E : Fin M → SLP f.natDegree)
    (e_K : Fin M ≃ (g.toK K₀).rootSet ℂ)
    (he_val : ∀ i : Fin M, (e_K i : ℂ) = slpVal ℓ (E i))
    (τ : GalLab f ℓ →* Perm (Fin M))
    (hτ : ∀ (π : GalLab f ℓ), π.1 ⟨0, hpos⟩ = ⟨0, hpos⟩ →
      ∀ i : Fin M, slpVal ℓ ((E i).relabel π.1) = slpVal ℓ (E (τ π i))) :
    haveI : Fact (((g.toK K₀).map (algebraMap K₀.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    let G₀ : Subgroup (GalLab f ℓ) :=
      (MulAction.stabilizer (Perm (Fin f.natDegree)) (⟨0, hpos⟩ : Fin f.natDegree)).comap (GalLab f ℓ).subtype
    galPermGroup (g.toK K₀) ℂ e_K = G₀.map τ := by
  classical
  haveI : Fact (((g.toK K₀).map (algebraMap K₀.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let G₀ : Subgroup (GalLab f ℓ) :=
    (MulAction.stabilizer (Perm (Fin f.natDegree)) (⟨0, hpos⟩ : Fin f.natDegree)).comap (GalLab f ℓ).subtype
  set Lf : IntermediateField ℚ ℂ := rootField (fQ f) ℂ
  set LW : IntermediateField K₀.field ℂ := rootField (g.toK K₀) ℂ
  have hK₀_le_Lf : K₀.field ≤ Lf := by
    rw [hK₀_field]
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (mem_rootField (fQ f) ℂ (ℓ ⟨0, hpos⟩).2))
  have hLW_le_Lf : LW.restrictScalars ℚ ≤ Lf := by
    rw [restrictScalars_rootField_eq K₀ g, IntermediateField.adjoin_le_iff]
    rintro z (rfl | hz)
    · rw [hK₀_gen]; exact mem_rootField (fQ f) ℂ (ℓ ⟨0, hpos⟩).2
    · obtain ⟨i, hi⟩ := e_K.surjective ⟨z, hz⟩
      have hz' : z = slpVal ℓ (E i) := (congrArg Subtype.val hi).symm.trans (he_val i)
      rw [hz']; exact slpVal_mem_rootField ℓ (E i)
  ext σ
  rw [mem_galPermGroup_iff_adjoin, Subgroup.mem_map]
  constructor
  · rintro ⟨φW, hφW⟩
    haveI : Normal ℚ Lf := normal_rootField (fQ f) ℂ
    obtain ⟨φQ, hφQ_K, hφQ_W⟩ := liftNormal_K_to_Q hK₀_le_Lf hLW_le_Lf φW
    obtain ⟨π, hπ_mem, hφ_π⟩ := algEquiv_rootField_to_perm hf ℓ φQ
    have hπ0 : π ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
      apply ℓ.injective; apply Subtype.ext
      rw [← hφ_π ⟨0, hpos⟩]
      have hkg : K₀.gen ∈ K₀.field := hK₀_field ▸ IntermediateField.subset_adjoin ℚ _ (by simp [hK₀_gen])
      have hgen_eq : (⟨(ℓ ⟨0, hpos⟩ : ℂ), mem_rootField (fQ f) ℂ (ℓ ⟨0, hpos⟩).2⟩ : Lf) =
          ⟨K₀.gen, hK₀_le_Lf hkg⟩ := Subtype.ext hK₀_gen.symm
      rw [hgen_eq, hφQ_K ⟨K₀.gen, hkg⟩]; exact hK₀_gen
    refine ⟨⟨π, hπ_mem⟩, hπ0, ?_⟩
    apply Equiv.ext; intro i
    apply e_K.injective; apply Subtype.ext
    rw [he_val (τ ⟨π, hπ_mem⟩ i), ← hτ ⟨π, hπ_mem⟩ hπ0 i, ← algEquiv_slpVal ℓ φQ π hφ_π (E i)]
    have hval_eq : (⟨slpVal ℓ (E i), slpVal_mem_rootField ℓ (E i)⟩ : Lf) =
        ⟨(e_K i : ℂ), hLW_le_Lf (mem_rootField (g.toK K₀) ℂ (e_K i).2)⟩ := Subtype.ext (he_val i).symm
    rw [hval_eq, hφQ_W ⟨e_K i, mem_rootField (g.toK K₀) ℂ (e_K i).2⟩]; exact hφW i
  · rintro ⟨⟨π, hπ⟩, hπ0, rfl⟩
    have hπ0' : π ⟨0, hpos⟩ = ⟨0, hpos⟩ := hπ0
    have : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    obtain ⟨φQ, hφ_π⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
    have hfix_K0 : ∀ c : K₀.field, (φQ ⟨c.1, hK₀_le_Lf c.2⟩ : ℂ) = c.1 := by
      let eK := IntermediateField.equivOfEq hK₀_field
      let g₁ : (IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)}) →ₐ[ℚ] ℂ :=
        Lf.val.comp (φQ.toAlgHom.comp ((IntermediateField.inclusion hK₀_le_Lf).comp eK.symm.toAlgHom))
      let g₂ : (IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)}) →ₐ[ℚ] ℂ :=
        IntermediateField.val _
      have heq : g₁ = g₂ := by
        apply IntermediateField.adjoin_algHom_ext ℚ
        rintro x rfl
        change (φQ ⟨ℓ ⟨0, hpos⟩, mem_rootField (fQ f) ℂ (ℓ ⟨0, hpos⟩).2⟩ : ℂ) = ℓ ⟨0, hpos⟩
        rw [hφ_π ⟨0, hpos⟩, hπ0']
      intro c
      have hpt := AlgHom.congr_fun heq (eK c)
      exact hpt
    have hφ_LW : ∀ z (hz : z ∈ LW), (φQ ⟨z, hLW_le_Lf hz⟩ : ℂ) ∈ LW := fun z hz => by
      have hmem_ad : z ∈ IntermediateField.adjoin ℚ (insert K₀.gen ((g.toK K₀).rootSet ℂ)) := by
        rw [← restrictScalars_rootField_eq]; exact hz
      exact algEquiv_maps_adjoin_to_subfield φQ (T := LW.toSubfield)
        (fun q => IntermediateField.algebraMap_mem LW (algebraMap ℚ K₀.field q))
        (fun x hx => by
          rcases hx with rfl | hx
          · have hkg : K₀.gen ∈ K₀.field := hK₀_field ▸ IntermediateField.subset_adjoin ℚ _ (by simp [hK₀_gen])
            refine ⟨hK₀_le_Lf hkg, ?_⟩
            rw [hfix_K0 ⟨K₀.gen, hkg⟩]; exact IntermediateField.algebraMap_mem LW ⟨K₀.gen, hkg⟩
          · obtain ⟨i, hi⟩ := e_K.surjective ⟨x, hx⟩
            have hxe : x = slpVal ℓ (E i) := (congrArg Subtype.val hi).symm.trans (he_val i)
            refine ⟨hLW_le_Lf (mem_rootField (g.toK K₀) ℂ hx), ?_⟩
            have hsub : (⟨x, hLW_le_Lf (mem_rootField (g.toK K₀) ℂ hx)⟩ : Lf) =
                ⟨slpVal ℓ (E i), slpVal_mem_rootField ℓ (E i)⟩ := Subtype.ext hxe
            rw [hsub, algEquiv_slpVal ℓ φQ π hφ_π (E i), hτ ⟨π, hπ⟩ hπ0' i, ← he_val (τ ⟨π, hπ⟩ i)]
            exact mem_rootField (g.toK K₀) ℂ (e_K (τ ⟨π, hπ⟩ i)).2)
        hmem_ad (hLW_le_Lf hz)
    have hφ_inv_LW : ∀ z (hz : z ∈ LW), (φQ.symm ⟨z, hLW_le_Lf hz⟩ : ℂ) ∈ LW := by
      have hπinv := (GalLab f ℓ).inv_mem hπ
      have hinv_x : ∀ x, π (π⁻¹ x) = x := fun x => by
        change (π * π⁻¹) x = x; rw [mul_inv_cancel]; rfl
      have hπinv0 : π⁻¹ ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
        have h1 : π (π⁻¹ ⟨0, hpos⟩) = π ⟨0, hpos⟩ := by rw [hπ0', hinv_x]
        exact π.injective h1
      have hφinv_π : ∀ k, (φQ.symm ⟨ℓ k, mem_rootField (fQ f) ℂ (ℓ k).2⟩ : ℂ) = ℓ (π⁻¹ k) := fun k => by
        have h1 := hφ_π (π⁻¹ k); rw [hinv_x] at h1
        have h2 : φQ ⟨ℓ (π⁻¹ k), mem_rootField (fQ f) ℂ (ℓ (π⁻¹ k)).2⟩ = ⟨ℓ k, mem_rootField (fQ f) ℂ (ℓ k).2⟩ :=
          Subtype.ext h1
        rw [← h2, AlgEquiv.symm_apply_apply]
      intro z hz
      have hmem_ad : z ∈ IntermediateField.adjoin ℚ (insert K₀.gen ((g.toK K₀).rootSet ℂ)) := by
        rw [← restrictScalars_rootField_eq]; exact hz
      exact algEquiv_maps_adjoin_to_subfield φQ.symm (T := LW.toSubfield)
        (fun q => IntermediateField.algebraMap_mem LW (algebraMap ℚ K₀.field q))
        (fun x hx => by
          rcases hx with rfl | hx
          · have hkg : K₀.gen ∈ K₀.field := hK₀_field ▸ IntermediateField.subset_adjoin ℚ _ (by simp [hK₀_gen])
            refine ⟨hK₀_le_Lf hkg, ?_⟩
            have hfix : φQ ⟨K₀.gen, hK₀_le_Lf hkg⟩ = ⟨K₀.gen, hK₀_le_Lf hkg⟩ := Subtype.ext (hfix_K0 ⟨K₀.gen, hkg⟩)
            have : φQ.symm ⟨K₀.gen, hK₀_le_Lf hkg⟩ = ⟨K₀.gen, hK₀_le_Lf hkg⟩ := by
              conv_lhs => rw [← hfix]
              exact AlgEquiv.symm_apply_apply φQ _
            rw [this]; exact IntermediateField.algebraMap_mem LW ⟨K₀.gen, hkg⟩
          · obtain ⟨i, hi⟩ := e_K.surjective ⟨x, hx⟩
            have hxe : x = slpVal ℓ (E i) := (congrArg Subtype.val hi).symm.trans (he_val i)
            refine ⟨hLW_le_Lf (mem_rootField (g.toK K₀) ℂ hx), ?_⟩
            have hsub : (⟨x, hLW_le_Lf (mem_rootField (g.toK K₀) ℂ hx)⟩ : Lf) =
                ⟨slpVal ℓ (E i), slpVal_mem_rootField ℓ (E i)⟩ := Subtype.ext hxe
            rw [hsub, algEquiv_slpVal ℓ φQ.symm π⁻¹ hφinv_π (E i), hτ ⟨π⁻¹, hπinv⟩ hπinv0 i,
              ← he_val (τ ⟨π⁻¹, hπinv⟩ i)]
            exact mem_rootField (g.toK K₀) ℂ (e_K (τ ⟨π⁻¹, hπinv⟩ i)).2)
        hmem_ad (hLW_le_Lf hz)
    refine ⟨restrictAlgEquivQToK hLW_le_Lf φQ hfix_K0 hφ_LW hφ_inv_LW, fun i => ?_⟩
    rw [restrictAlgEquivQToK_apply]
    have hsub : (⟨(e_K i : ℂ), hLW_le_Lf (mem_rootField (g.toK K₀) ℂ (e_K i).2)⟩ : Lf) =
        ⟨slpVal ℓ (E i), slpVal_mem_rootField ℓ (E i)⟩ := Subtype.ext (he_val i)
    rw [hsub, algEquiv_slpVal ℓ φQ π hφ_π (E i), hτ ⟨π, hπ⟩ hπ0' i, ← he_val]

/-- Absolute Galois bridge over `ℚ`: if `W_A ∈ ℤ[X]` has complex roots `slpVal ℓ (E i)` equivariant
under `τ : GalLab f ℓ →* Perm (Fin M)`, then `galPermGroup (fQ W_A) ℂ e_Q = τ.range`. -/
lemma galPermGroup_fQ_eq_range {f : ℤ[X]} (hf : f ≠ 0) {ℓ : Labelling f}
    {M : ℕ} (W_A : ℤ[X]) (E : Fin M → SLP f.natDegree)
    (e_Q : Fin M ≃ (fQ W_A).rootSet ℂ)
    (he_val : ∀ i : Fin M, (e_Q i : ℂ) = slpVal ℓ (E i))
    (τ : GalLab f ℓ →* Perm (Fin M))
    (hτ : ∀ (π : GalLab f ℓ) (i : Fin M), slpVal ℓ ((E i).relabel π.1) = slpVal ℓ (E (τ π i))) :
    haveI : Fact (((fQ W_A).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    galPermGroup (fQ W_A) ℂ e_Q = τ.range := by
  classical
  haveI : Fact (((fQ W_A).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  set Lf := rootField (fQ f) ℂ
  set LW := rootField (fQ W_A) ℂ
  have hLW_le : LW ≤ Lf := IntermediateField.adjoin_le_iff.2 fun z hz => by
    obtain ⟨i, hi⟩ := e_Q.surjective ⟨z, hz⟩
    have hz' : z = slpVal ℓ (E i) := (congrArg Subtype.val hi).symm.trans (he_val i)
    rw [hz']; exact slpVal_mem_rootField ℓ (E i)
  ext σ
  rw [mem_galPermGroup_iff_adjoin, MonoidHom.mem_range]
  constructor
  · rintro ⟨φW, hφW⟩
    haveI : Normal ℚ Lf := normal_rootField (fQ f) ℂ
    obtain ⟨φQ, hφQ_W⟩ := liftNormal_exists_coe (F := ℚ) hLW_le φW
    obtain ⟨π, hπ_mem, hφ_π⟩ := algEquiv_rootField_to_perm hf ℓ φQ
    refine ⟨⟨π, hπ_mem⟩, ?_⟩
    apply Equiv.ext; intro i; apply e_Q.injective; apply Subtype.ext
    rw [he_val (τ ⟨π, hπ_mem⟩ i), ← hτ ⟨π, hπ_mem⟩ i, ← algEquiv_slpVal ℓ φQ π hφ_π (E i)]
    have hveq : (⟨slpVal ℓ (E i), slpVal_mem_rootField ℓ (E i)⟩ : Lf) =
        ⟨(e_Q i : ℂ), hLW_le (mem_rootField (fQ W_A) ℂ (e_Q i).2)⟩ := Subtype.ext (he_val i).symm
    rw [hveq, hφQ_W ⟨e_Q i, mem_rootField (fQ W_A) ℂ (e_Q i).2⟩]; exact hφW i
  · rintro ⟨⟨π, hπ⟩, rfl⟩
    have : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    obtain ⟨φQ, hφ_π⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
    have hφ_LW : ∀ z (hz : z ∈ LW), (φQ ⟨z, hLW_le hz⟩ : ℂ) ∈ LW := fun z hz =>
      algEquiv_maps_adjoin_to_subfield φQ (T := LW.toSubfield)
        (fun q => IntermediateField.algebraMap_mem LW q)
        (fun x hx => by
          obtain ⟨i, hi⟩ := e_Q.surjective ⟨x, hx⟩
          have hxe : x = slpVal ℓ (E i) := (congrArg Subtype.val hi).symm.trans (he_val i)
          refine ⟨hLW_le (mem_rootField (fQ W_A) ℂ hx), ?_⟩
          have hsub : (⟨x, hLW_le (mem_rootField (fQ W_A) ℂ hx)⟩ : Lf) =
              ⟨slpVal ℓ (E i), slpVal_mem_rootField ℓ (E i)⟩ := Subtype.ext hxe
          rw [hsub, algEquiv_slpVal ℓ φQ π hφ_π (E i), hτ ⟨π, hπ⟩ i, ← he_val (τ ⟨π, hπ⟩ i)]
          exact mem_rootField (fQ W_A) ℂ (e_Q (τ ⟨π, hπ⟩ i)).2)
        hz (hLW_le hz)
    have hφ_inv_LW : ∀ z (hz : z ∈ LW), (φQ.symm ⟨z, hLW_le hz⟩ : ℂ) ∈ LW := by
      have hπinv := (GalLab f ℓ).inv_mem hπ
      have hinv_x : ∀ x, π (π⁻¹ x) = x := fun x => by
        change (π * π⁻¹) x = x; rw [mul_inv_cancel]; rfl
      have hφinv_π : ∀ k, (φQ.symm ⟨ℓ k, mem_rootField (fQ f) ℂ (ℓ k).2⟩ : ℂ) = ℓ (π⁻¹ k) := fun k => by
        have h1 := hφ_π (π⁻¹ k); rw [hinv_x] at h1
        have h2 : φQ ⟨ℓ (π⁻¹ k), mem_rootField (fQ f) ℂ (ℓ (π⁻¹ k)).2⟩ = ⟨ℓ k, mem_rootField (fQ f) ℂ (ℓ k).2⟩ :=
          Subtype.ext h1
        rw [← h2, AlgEquiv.symm_apply_apply]
      intro z hz
      exact algEquiv_maps_adjoin_to_subfield φQ.symm (T := LW.toSubfield)
        (fun q => IntermediateField.algebraMap_mem LW q)
        (fun x hx => by
          obtain ⟨i, hi⟩ := e_Q.surjective ⟨x, hx⟩
          have hxe : x = slpVal ℓ (E i) := (congrArg Subtype.val hi).symm.trans (he_val i)
          refine ⟨hLW_le (mem_rootField (fQ W_A) ℂ hx), ?_⟩
          have hsub : (⟨x, hLW_le (mem_rootField (fQ W_A) ℂ hx)⟩ : Lf) =
              ⟨slpVal ℓ (E i), slpVal_mem_rootField ℓ (E i)⟩ := Subtype.ext hxe
          rw [hsub, algEquiv_slpVal ℓ φQ.symm π⁻¹ hφinv_π (E i), hτ ⟨π⁻¹, hπinv⟩ i, ← he_val (τ ⟨π⁻¹, hπinv⟩ i)]
          exact mem_rootField (fQ W_A) ℂ (e_Q (τ ⟨π⁻¹, hπinv⟩ i)).2)
        hz (hLW_le hz)
    refine ⟨restrictAlgEquivQ hLW_le φQ hφ_LW hφ_inv_LW, fun i => ?_⟩
    rw [restrictAlgEquivQ_apply]
    have hsub : (⟨(e_Q i : ℂ), hLW_le (mem_rootField (fQ W_A) ℂ (e_Q i).2)⟩ : Lf) =
        ⟨slpVal ℓ (E i), slpVal_mem_rootField ℓ (E i)⟩ := Subtype.ext (he_val i)
    rw [hsub, algEquiv_slpVal ℓ φQ π hφ_π (E i), hτ ⟨π, hπ⟩ i, ← he_val]

end CertAcVBlocksProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA
