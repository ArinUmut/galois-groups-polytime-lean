import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.CosetsOrthBase

/-!
# `F3.cl b ≥ 2` Affine Outer Orthogonal & Unified Cosets (`PhaseC_HA/F3ClBGe2Outer/Cosets.lean`)

Proves:
- `c2CosetsA0?_orth_odd`, `c2CosetsA0?_orth_even`, `c2CosetsA0?_orth`: full `.orth` (`M.p ≠ 2`) spec;
- `c2CosetsA0?_spec`: unified specification for `c2CosetsA0?` across `.sl`, `.sp`, `.su`, and odd-`p` `.orth`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section

section CosetsOrthMain

private structure C2OrthCosetSetup {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (ζ : Fin (M.p ^ M.dQ)) where
  hp2 : M.p ≠ 2
  hxt : M.polar.xType = .orth
  hζ0 : C.ρ ζ ≠ 0
  hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x
  ha5 : 5 ≤ M.a₀
  Qmat : Fin M.a₀ → Fin M.a₀ → Fin M.dQ → ZMod M.p
  hQ_some : M.polar.omegaQ = some Qmat
  Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)
  hQnd : (QuadraticMap.polarBilin Q).Nondegenerate
  hQeq : ∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0
  hOm : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom =
      OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q
  hQ_ff : ∀ u, C.ρ (evalQuadMat C.ops M.a₀ (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)) u) =
    Q (vecOf C.ρ u)
  hB_ff : ∀ u v, C.ρ (ffPolarBilin C.ops (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)) u v) =
    QuadraticMap.polarBilin Q (vecOf C.ρ u) (vecOf C.ρ v)
  δ₀ : Fin (M.p ^ M.dQ)
  hδ_some : ffNonSq? (M.p ^ M.dQ) C.ops = some δ₀
  hδ0 : C.ρ δ₀ ≠ 0
  hδ_nsq : ¬ IsSquare (C.ρ δ₀)
  es0 : List (Fin M.a₀ → Fin (M.p ^ M.dQ))
  d0 : Fin (M.p ^ M.dQ)
  hes0_some : c2OrthOddBasis? C.ops M.a₀ ζ δ₀ (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)) = some (es0, d0)
  he_len : es0.length = M.a₀
  hd_or : d0 = C.ops.one ∨ d0 = δ₀
  hd_ne : C.ρ d0 ≠ 0
  horth : ∀ i j : Fin es0.length, QuadraticMap.polarBilin Q (vecOf C.ρ es0[i.1]) (vecOf C.ρ es0[j.1]) =
    if i = j then 2 * Q (vecOf C.ρ es0[i.1]) else 0
  hQ_last : ∀ i : Fin es0.length, Q (vecOf C.ρ es0[i.1]) = if i.1 + 1 = M.a₀ then C.ρ d0 else 1
  htwoNe : (2 : GaloisField M.p M.dQ) ≠ 0
  denoms : List (Fin (M.p ^ M.dQ))
  hdenoms_def : denoms = (List.range M.a₀).map fun i =>
    if i + 1 == M.a₀ then C.ops.mul (C.ops.add C.ops.one C.ops.one) d0 else C.ops.add C.ops.one C.ops.one
  hd_len : denoms.length = M.a₀
  hdne : ∀ i : Fin M.a₀, C.ρ (denoms[i.1]'(by rw [hd_len]; exact i.2)) ≠ 0
  horth_d : ∀ i j : Fin M.a₀, QuadraticMap.polarBilin Q
    (vecOf C.ρ (es0[i.1]'(by omega))) (vecOf C.ρ (es0[j.1]'(by omega))) =
    if i = j then C.ρ (denoms[i.1]'(by rw [hd_len]; exact i.2)) else 0
  hli : LinearIndependent (GaloisField M.p M.dQ)
    (fun i : Fin (es0.map (vecOf C.ρ)).length => (es0.map (vecOf C.ρ))[i.1])
  htop : ⊤ ≤ Submodule.span (GaloisField M.p M.dQ)
    (Set.range fun i : Fin (es0.map (vecOf C.ρ)).length => (es0.map (vecOf C.ρ))[i.1])
  hrecon : ∀ v : Fin M.a₀ → GaloisField M.p M.dQ,
    v = ∑ i : Fin (es0.map (vecOf C.ρ)).length,
      (QuadraticMap.polarBilin Q (es0.map (vecOf C.ρ))[i.1] v / (denoms.map C.ρ)[i.1]!) •
        (es0.map (vecOf C.ρ))[i.1]
  he0_Q : Q (vecOf C.ρ (es0[0]'(by omega))) = 1
  he0_ne : Q (vecOf C.ρ (es0[0]'(by omega))) ≠ 0
  wQ : Fin M.a₀ → Fin (M.p ^ M.dQ)
  hwQ_some : (allVecsListQ (List.finRange (M.p ^ M.dQ)) M.a₀).find?
    (fun x => evalQuadMat C.ops M.a₀ (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)) x == δ₀) = some wQ
  hwQ_eval : Q (vecOf C.ρ wQ) = C.ρ δ₀
  hw0_ne : Q (vecOf C.ρ wQ) ≠ 0
  he0Q_hd : es0.headD (vZero C.ops M.a₀) = es0[0]'(by omega)
  gSO : Perm (Fin f.natDegree)
  hgSO_some : let qMat := fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)
    let Bff := ffPolarBilin C.ops qMat; let Qfn := evalQuadMat C.ops M.a₀ qMat
    let refl := fun (v x : Fin M.a₀ → Fin (M.p ^ M.dQ)) =>
      vSub C.ops x (vScale C.ops (ffDiv C.ops (Bff v x) (Qfn v)) v)
    c2TensorPerm? C.eT M C.ops (fun x => refl (es0[0]'(by omega)) (refl wQ x)) (idMatQ C.ops M.b) = some gSO
  hgSO_A0 : gSO ∈ C.A₀
  hgSO_nS0 : gSO ∉ C.S₀
  hgSO_SO : ((reflV Q (vecOf C.ρ wQ) hw0_ne).trans (reflV Q (vecOf C.ρ (es0[0]'(by omega))) he0_ne)).toEquiv ∈
    SOV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q
  hgSO_nOm : ((reflV Q (vecOf C.ρ wQ) hw0_ne).trans (reflV Q (vecOf C.ρ (es0[0]'(by omega))) he0_ne)).toEquiv ∉
    OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q
  hgSO_tmul : letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
      C.ι (M.vecIdx (gSO x)) = C.eA.symm (reflV Q (vecOf C.ρ (es0[0]'(by omega))) he0_ne
        (reflV Q (vecOf C.ρ wQ) hw0_ne u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w
  aFrob : ℕ → Perm (Fin M.a₀ → GaloisField M.p M.dQ)
  hFrob_add : ∀ r u v, aFrob r (u + v) = aFrob r u + aFrob r v
  hFrob_smul : ∀ r (c : GaloisField M.p M.dQ) u, aFrob r (c • u) = (sigmaP ^ r) c • aFrob r u
  hFrob_Q : ∀ r v, Q (aFrob r v) = (Q v) ^ (M.p ^ r)
  hFrob_gam : ∀ r < M.dQ, C.inGammaX (aFrob r)
  hFrob_zero : aFrob 0 = 1
  hFrob_eq : ∀ r < M.dQ, ∀ u i, C.ρ (basisFrobPow C.ops
    (ffPolarBilin C.ops (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j))) denoms es0
    (C.ops.pow d0 ((M.p ^ r - 1) / 2)) (M.p ^ r) u i) = aFrob r (vecOf C.ρ u) i
  hnegI_spec : ∀ Qmat' Q', M.polar.omegaQ = some Qmat' → (QuadraticMap.polarBilin Q').Nondegenerate →
    (∀ u, Q' u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat' i j) * u i * u j else 0) →
    (letI := C.hpF
     ((scalarHom (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) (-1) :
       GammaL (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)) :
       Perm (Fin M.a₀ → GaloisField M.p M.dQ)) ∈
       OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q' ↔
     M.a₀ % 2 = 0 ∧ d0 = C.ops.one)

private structure C2OrthEs0Data {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (ζ : Fin (M.p ^ M.dQ)) where
  hp2 : M.p ≠ 2
  hxt : M.polar.xType = .orth
  ha5 : 5 ≤ M.a₀
  Qmat : Fin M.a₀ → Fin M.a₀ → Fin M.dQ → ZMod M.p
  hQ_some : M.polar.omegaQ = some Qmat
  Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)
  hQnd : (QuadraticMap.polarBilin Q).Nondegenerate
  hQeq : ∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0
  hOm : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom =
      OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q
  hQ_ff : ∀ u, C.ρ (evalQuadMat C.ops M.a₀ (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)) u) =
    Q (vecOf C.ρ u)
  hB_ff : ∀ u v, C.ρ (ffPolarBilin C.ops (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)) u v) =
    QuadraticMap.polarBilin Q (vecOf C.ρ u) (vecOf C.ρ v)
  δ₀ : Fin (M.p ^ M.dQ)
  hδ_some : ffNonSq? (M.p ^ M.dQ) C.ops = some δ₀
  hδ0 : C.ρ δ₀ ≠ 0
  hδ_nsq : ¬ IsSquare (C.ρ δ₀)
  es0 : List (Fin M.a₀ → Fin (M.p ^ M.dQ))
  d0 : Fin (M.p ^ M.dQ)
  hes0_some : c2OrthOddBasis? C.ops M.a₀ ζ δ₀ (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)) = some (es0, d0)
  he_len : es0.length = M.a₀
  hd_or : d0 = C.ops.one ∨ d0 = δ₀
  hd_ne : C.ρ d0 ≠ 0
  horth : ∀ i j : Fin es0.length, QuadraticMap.polarBilin Q (vecOf C.ρ es0[i.1]) (vecOf C.ρ es0[j.1]) =
    if i = j then 2 * Q (vecOf C.ρ es0[i.1]) else 0
  hQ_last : ∀ i : Fin es0.length, Q (vecOf C.ρ es0[i.1]) = if i.1 + 1 = M.a₀ then C.ρ d0 else 1
  htwoNe : (2 : GaloisField M.p M.dQ) ≠ 0
  denoms : List (Fin (M.p ^ M.dQ))
  hdenoms_def : denoms = (List.range M.a₀).map fun i =>
    if i + 1 == M.a₀ then C.ops.mul (C.ops.add C.ops.one C.ops.one) d0 else C.ops.add C.ops.one C.ops.one
  hd_len : denoms.length = M.a₀
  hden_val : ∀ i : Fin M.a₀, C.ρ (denoms[i.1]'(by rw [hd_len]; exact i.2)) =
    2 * Q (vecOf C.ρ (es0[i.1]'(by rw [he_len]; exact i.2)))
  hdne : ∀ i : Fin M.a₀, C.ρ (denoms[i.1]'(by rw [hd_len]; exact i.2)) ≠ 0
  horth_d : ∀ i j : Fin M.a₀, QuadraticMap.polarBilin Q
    (vecOf C.ρ (es0[i.1]'(by omega))) (vecOf C.ρ (es0[j.1]'(by omega))) =
    if i = j then C.ρ (denoms[i.1]'(by rw [hd_len]; exact i.2)) else 0
  hli : LinearIndependent (GaloisField M.p M.dQ)
    (fun i : Fin (es0.map (vecOf C.ρ)).length => (es0.map (vecOf C.ρ))[i.1])
  htop : ⊤ ≤ Submodule.span (GaloisField M.p M.dQ)
    (Set.range fun i : Fin (es0.map (vecOf C.ρ)).length => (es0.map (vecOf C.ρ))[i.1])
  hrecon : ∀ v : Fin M.a₀ → GaloisField M.p M.dQ,
    v = ∑ i : Fin (es0.map (vecOf C.ρ)).length,
      (QuadraticMap.polarBilin Q (es0.map (vecOf C.ρ))[i.1] v / (denoms.map C.ρ)[i.1]!) •
        (es0.map (vecOf C.ρ))[i.1]
  he0_Q : Q (vecOf C.ρ (es0[0]'(by omega))) = 1
  he0_ne : Q (vecOf C.ρ (es0[0]'(by omega))) ≠ 0

private lemma c2Orth_buildEs0Data {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hp2 : M.p ≠ 2) (hxt : M.polar.xType = .orth)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x) :
    Nonempty (C2OrthEs0Data C ζ) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
  let q := M.p ^ M.dQ
  have ha5 : 5 ≤ M.a₀ := by have := C.hV.2.2.2.2.1; omega
  have hpol := C.hXpol; rw [hxt] at hpol; dsimp only at hpol
  rcases hpol with ⟨Qmat, hQ_some, Q, hQnd, hQeq, hOm, _⟩
  let B := QuadraticMap.polarBilin Q
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin q := fun i j => eZ (Qmat i j)
  have hQ_qm : Q = quadFormOfMat C.ρ qMatQ := QuadraticMap.ext fun v => by
    rw [hQeq, quadFormOfMat]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp only [qMatQ, C2Ctx.ρ, eZ, Equiv.trans_apply, Equiv.symm_apply_apply]; ring
    · rfl
  have hQ_ff : ∀ u, C.ρ (evalQuadMat C.ops M.a₀ qMatQ u) = Q (vecOf C.ρ u) := fun u => by
    rw [hQ_qm]; exact evalQuadMat_eq_Q C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMatQ u
  have hB_ff : ∀ u v, C.ρ (ffPolarBilin C.ops qMatQ u v) = B (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
    change _ = QuadraticMap.polarBilin Q _ _; rw [hQ_qm]
    exact ffPolarBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMatQ u v
  obtain ⟨δ₀, hδ_some, hδ0, hδ_nsq⟩ := ffNonSq?_exists C.hdQ1 rfl hp2 C.ρ C.hT.1 C.hT.2.2.2.2.1
  obtain ⟨⟨⟨es0, d0⟩, hes0_some⟩, hes_spec⟩ := c2OrthOddBasis?_spec C hp2 Q hQnd hQeq (ζ := ζ) ⟨hδ0, hδ_nsq⟩
  obtain ⟨he_len, hd_or, horth, hQ_last⟩ := hes_spec es0 d0 hes0_some
  have hd_ne : C.ρ d0 ≠ 0 := by rcases hd_or with rfl | rfl; rw [C.hT.2.1]; exact one_ne_zero; exact hδ0
  let two := C.ops.add C.ops.one C.ops.one
  let denoms := (List.range M.a₀).map fun i => if i + 1 == M.a₀ then C.ops.mul two d0 else two
  have hd_len : denoms.length = M.a₀ := by simp [denoms]
  have htwoNe : (2 : K_Q) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2)
    (Fact.out : M.p.Prime).ne_one).1 ((CharP.cast_eq_zero_iff K_Q M.p 2).1 h)).symm
  have htwoK : C.ρ two = 2 := by change C.ρ (C.ops.add C.ops.one C.ops.one) = 2; rw [C.hT.2.2.1, C.hT.2.1]; ring
  have hden_val : ∀ i : Fin M.a₀, C.ρ (denoms[i.1]'(by rw [hd_len]; exact i.2)) =
      2 * Q (vecOf C.ρ (es0[i.1]'(by rw [he_len]; exact i.2))) := fun i => by
    simp only [denoms, List.getElem_map, List.getElem_range, hQ_last ⟨i.1, by rw [he_len]; exact i.2⟩]
    by_cases hi : i.1 + 1 = M.a₀ <;> simp [hi, C.hT.2.2.2.2.1, htwoK]
  have hdne : ∀ i : Fin M.a₀, C.ρ (denoms[i.1]'(by rw [hd_len]; exact i.2)) ≠ 0 := fun i => by
    rw [hden_val i]; refine mul_ne_zero htwoNe ?_
    rw [hQ_last ⟨i.1, by rw [he_len]; exact i.2⟩]; split_ifs; exact hd_ne; exact one_ne_zero
  have horth_d : ∀ i j : Fin M.a₀, B (vecOf C.ρ (es0[i.1]'(by omega))) (vecOf C.ρ (es0[j.1]'(by omega))) =
      if i = j then C.ρ (denoms[i.1]'(by rw [hd_len]; exact i.2)) else 0 := fun i j => by
    have h := horth ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    rw [h, hden_val i]; simp [Fin.ext_iff]
  let esV := es0.map (vecOf C.ρ); let denomsK := denoms.map C.ρ
  have hesV_len : esV.length = M.a₀ := by simp [esV, he_len]
  have hdenK_len : denomsK.length = M.a₀ := by simp [denomsK, hd_len]
  have ⟨hli, htop⟩ := ortho_coords_lin_basis (fun u v => B u v)
    (fun u v w => map_add (B u) v w) (fun u c v => by simp [map_smul])
    denomsK esV hesV_len hdenK_len
    (fun i j => by
      have hi : i.1 < M.a₀ := by omega
      have hj : j.1 < M.a₀ := by omega
      simpa [esV, denomsK, List.getElem_map, Fin.ext_iff] using horth_d ⟨i.1, hi⟩ ⟨j.1, hj⟩)
    (fun i => by
      have hi : i.1 < M.a₀ := by omega
      simpa [denomsK, List.getElem_map] using hdne ⟨i.1, hi⟩)
  have hB_nd_fn : ∀ w : V, (∀ u, B u w = 0) → w = 0 := fun w hw => hQnd.2 w hw
  have hrecon_vec : ∀ v : Fin M.a₀ → Fin q,
      vecOf C.ρ v = ∑ i : Fin es0.length, (B (vecOf C.ρ es0[i.1]) (vecOf C.ρ v) /
        C.ρ (denoms[i.1]'(by have := hd_len; have := he_len; have := i.2; omega))) • vecOf C.ρ es0[i.1] := fun v => by
    exact orthoCoords_sum_eq C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.1 C.hT.2.2.2.2.1
      (ffPolarBilin C.ops qMatQ) (fun u v => B u v)
      (fun u v w => map_add (B u) v w) (fun u c v => by simp [map_smul])
      (fun u v w => by simp [map_add]) (fun c u w h => by simp [map_smul, h])
      hB_ff hB_nd_fn denoms es0 he_len hd_len
      (fun i j => by simpa [Fin.ext_iff] using horth_d ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) hdne v
  have hrecon : ∀ v : V, v = ∑ i : Fin esV.length, (B esV[i.1] v / denomsK[i.1]!) • esV[i.1] := fun v => by
    have hv := hrecon_vec (fun j => C.ρ.symm (v j))
    have hvv : vecOf C.ρ (fun j => C.ρ.symm (v j)) = v := funext fun j => C.ρ.apply_symm_apply _
    rw [hvv] at hv; conv_lhs => rw [hv]
    exact Fintype.sum_equiv (finCongr (by simp [esV] : es0.length = esV.length)) _ _ fun i => by
      have hi : i.1 < denoms.length := by have := hd_len; have := he_len; have := i.2; omega
      have hdn : denomsK[(finCongr (by simp [esV] : es0.length = esV.length) i).1]! = C.ρ denoms[i.1] := by
        simp only [denomsK, finCongr_apply, Fin.val_cast, List.getElem!_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      have hes : esV[(finCongr (by simp [esV] : es0.length = esV.length) i).1] = vecOf C.ρ es0[i.1] := by
        simp only [esV, finCongr_apply, Fin.val_cast, List.getElem_map]
      rw [hdn, hes]
  have he0_Q : Q (vecOf C.ρ (es0[0]'(by omega))) = 1 := by
    simpa [show 0 + 1 ≠ M.a₀ by omega] using hQ_last ⟨0, by omega⟩
  have he0_ne : Q (vecOf C.ρ (es0[0]'(by omega))) ≠ 0 := by rw [he0_Q]; exact one_ne_zero
  exact ⟨⟨hp2, hxt, ha5, Qmat, hQ_some, Q, hQnd, hQeq, hOm, hQ_ff, hB_ff, δ₀, hδ_some, hδ0, hδ_nsq,
    es0, d0, hes0_some, he_len, hd_or, hd_ne, horth, hQ_last, htwoNe, denoms, rfl, hd_len, hden_val, hdne, horth_d,
    hli, htop.ge, hrecon, he0_Q, he0_ne⟩⟩

private structure C2OrthBasisData {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (ζ : Fin (M.p ^ M.dQ)) where
  esD : C2OrthEs0Data C ζ
  wQ : Fin M.a₀ → Fin (M.p ^ M.dQ)
  hwQ_some : (allVecsListQ (List.finRange (M.p ^ M.dQ)) M.a₀).find?
    (fun x => evalQuadMat C.ops M.a₀ (fun i j => zvecEquivFin M.p M.dQ M.hp (esD.Qmat i j)) x == esD.δ₀) = some wQ
  hwQ_eval : esD.Q (vecOf C.ρ wQ) = C.ρ esD.δ₀
  hw0_ne : esD.Q (vecOf C.ρ wQ) ≠ 0
  he0Q_hd : esD.es0.headD (vZero C.ops M.a₀) = esD.es0[0]'(by have := esD.he_len; have := esD.ha5; omega)
  gSO : Perm (Fin f.natDegree)
  hgSO_some : let qMat := fun i j => zvecEquivFin M.p M.dQ M.hp (esD.Qmat i j)
    let Bff := ffPolarBilin C.ops qMat; let Qfn := evalQuadMat C.ops M.a₀ qMat
    let refl := fun (v x : Fin M.a₀ → Fin (M.p ^ M.dQ)) =>
      vSub C.ops x (vScale C.ops (ffDiv C.ops (Bff v x) (Qfn v)) v)
    c2TensorPerm? C.eT M C.ops (fun x => refl (esD.es0[0]'(by have := esD.he_len; have := esD.ha5; omega)) (refl wQ x))
      (idMatQ C.ops M.b) = some gSO
  hgSO_A0 : gSO ∈ C.A₀
  hgSO_nS0 : gSO ∉ C.S₀
  hgSO_SO : ((reflV esD.Q (vecOf C.ρ wQ) hw0_ne).trans
    (reflV esD.Q (vecOf C.ρ (esD.es0[0]'(by have := esD.he_len; have := esD.ha5; omega))) esD.he0_ne)).toEquiv ∈
    SOV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) esD.Q
  hgSO_nOm : ((reflV esD.Q (vecOf C.ρ wQ) hw0_ne).trans
    (reflV esD.Q (vecOf C.ρ (esD.es0[0]'(by have := esD.he_len; have := esD.ha5; omega))) esD.he0_ne)).toEquiv ∉
    OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) esD.Q
  hgSO_tmul : letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
      C.ι (M.vecIdx (gSO x)) = C.eA.symm (reflV esD.Q
        (vecOf C.ρ (esD.es0[0]'(by have := esD.he_len; have := esD.ha5; omega))) esD.he0_ne
        (reflV esD.Q (vecOf C.ρ wQ) hw0_ne u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w

private lemma c2Orth_buildBasisData {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hLit : PrimitiveLiterature) (hp2 : M.p ≠ 2) (hxt : M.polar.xType = .orth)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x) :
    Nonempty (C2OrthBasisData C ζ) := by
  classical
  obtain ⟨E⟩ := c2Orth_buildEs0Data C hp2 hxt hζ0 hζ
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q; let q := M.p ^ M.dQ
  let B := QuadraticMap.polarBilin E.Q
  let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin q := fun i j => zvecEquivFin M.p M.dQ M.hp (E.Qmat i j)
  have he1_Q : E.Q (vecOf C.ρ (E.es0[1]'(by have := E.he_len; have := E.ha5; omega))) = 1 := by
    simpa [show 1 + 1 ≠ M.a₀ by have := E.ha5; omega] using E.hQ_last ⟨1, by have := E.he_len; have := E.ha5; omega⟩
  have hB01 : B (vecOf C.ρ (E.es0[0]'(by have := E.he_len; have := E.ha5; omega)))
      (vecOf C.ρ (E.es0[1]'(by have := E.he_len; have := E.ha5; omega))) = 0 := by
    dsimp [B]; have := E.horth ⟨0, by have := E.he_len; have := E.ha5; omega⟩ ⟨1, by have := E.he_len; have := E.ha5; omega⟩
    simpa using this
  have hw_ex : ∃ w : Fin M.a₀ → Fin q, evalQuadMat C.ops M.a₀ qMatQ w == E.δ₀ := by
    obtain ⟨c1, c2, _, hsum⟩ := ffSumSqRep?_exists (a := C.ops.one) (b := C.ops.one) C.hdQ1 rfl E.hp2 C.ρ
      C.hT.2.2.1 C.hT.2.2.2.2.1 (by rw [C.hT.2.1]; exact one_ne_zero) (by rw [C.hT.2.1]; exact one_ne_zero) E.δ₀
    let e0K := vecOf C.ρ (E.es0[0]'(by have := E.he_len; have := E.ha5; omega))
    let e1K := vecOf C.ρ (E.es0[1]'(by have := E.he_len; have := E.ha5; omega))
    let wV : V := C.ρ c1 • e0K + C.ρ c2 • e1K
    have hQw : E.Q wV = C.ρ E.δ₀ := by
      dsimp only [wV]; rw [QuadraticMap.map_add E.Q]
      change E.Q (C.ρ c1 • e0K) + E.Q (C.ρ c2 • e1K) + B (C.ρ c1 • e0K) (C.ρ c2 • e1K) = C.ρ E.δ₀
      rw [QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, E.he0_Q, he1_Q,
        map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul, hB01, mul_zero, mul_zero, add_zero]
      simpa [C.hT.2.1, sq] using hsum
    refine ⟨fun i => C.ρ.symm (wV i), beq_iff_eq.2 (C.ρ.injective ?_)⟩
    rw [E.hQ_ff]; convert hQw using 2; ext i; exact C.ρ.apply_symm_apply _
  have hw_some : ((allVecsListQ (List.finRange q) M.a₀).find? fun x =>
      evalQuadMat C.ops M.a₀ qMatQ x == E.δ₀).isSome := by
    cases hf : (allVecsListQ (List.finRange q) M.a₀).find? _ with
    | some _ => rfl
    | none =>
      obtain ⟨w, hw⟩ := hw_ex
      exact absurd (List.find?_eq_none.1 hf w ((mem_allVecsListQ w).2 fun _ => List.mem_finRange _)) (by simp [hw])
  obtain ⟨wQ, hwQ_some⟩ := Option.isSome_iff_exists.1 hw_some
  have hwQ_eval : E.Q (vecOf C.ρ wQ) = C.ρ E.δ₀ := by
    have := beq_iff_eq.1 (List.find?_some (p := fun x => evalQuadMat C.ops M.a₀ qMatQ x == E.δ₀) hwQ_some)
    rw [← E.hQ_ff wQ]; exact congrArg C.ρ this
  let e0Q := E.es0[0]'(by have := E.he_len; have := E.ha5; omega)
  let e₀ := vecOf C.ρ e0Q; let w₀ := vecOf C.ρ wQ
  have he0Q_hd : E.es0.headD (vZero C.ops M.a₀) = e0Q := by
    have hne : E.es0 ≠ [] := fun h => by
      have hlen := E.he_len; have h5 := E.ha5; rw [h] at hlen; simp at hlen; omega
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    simp [e0Q, hx]
  have hw0_ne : E.Q w₀ ≠ 0 := by rw [hwQ_eval]; exact E.hδ0
  let re0 : V ≃ₗ[K_Q] V := reflV E.Q e₀ E.he0_ne; let rw0 : V ≃ₗ[K_Q] V := reflV E.Q w₀ hw0_ne
  let gSO_L : V ≃ₗ[K_Q] V := rw0.trans re0
  let refl := fun (v x : Fin M.a₀ → Fin q) =>
    vSub C.ops x (vScale C.ops (ffDiv C.ops (ffPolarBilin C.ops qMatQ v x) (evalQuadMat C.ops M.a₀ qMatQ v)) v)
  let gSO_A (x : Fin M.a₀ → Fin q) := refl e0Q (refl wQ x)
  have hgSO_A_eq : ∀ u i, C.ρ (gSO_A u i) = gSO_L.toEquiv (vecOf C.ρ u) i := fun u i => by
    have hrefl_vec : ∀ (a : Fin M.a₀ → Fin q) (ha : E.Q (vecOf C.ρ a) ≠ 0) (x : Fin M.a₀ → Fin q),
        vecOf C.ρ (refl a x) = reflV E.Q (vecOf C.ρ a) ha (vecOf C.ρ x) := fun a ha x => by
      dsimp only [refl]
      rw [vecOf_vSub C.ρ C.hT.1 C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1,
        ffDiv_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1 (by rw [E.hQ_ff]; exact ha), E.hQ_ff, E.hB_ff]; rfl
    change vecOf C.ρ (gSO_A u) i = re0 (rw0 (vecOf C.ρ u)) i
    rw [show gSO_A u = refl e0Q (refl wQ u) from rfl, hrefl_vec e0Q E.he0_ne, hrefl_vec wQ hw0_ne]
  have hgSO_G : gSO_L.toEquiv ∈ GOV K_Q V E.Q := ⟨gSO_L, rfl, fun v => by
    change E.Q (re0 (rw0 v)) = E.Q v; rw [reflV_Q, reflV_Q]⟩
  have hgSO_SO : gSO_L.toEquiv ∈ SOV K_Q V E.Q := ⟨hgSO_G, (mem_SLV_iff_det gSO_L).2 (by
    rw [LinearEquiv.coe_trans, LinearMap.det_comp, reflV_det E.Q E.htwoNe e₀ E.he0_ne, reflV_det E.Q E.htwoNe w₀ hw0_ne]; ring)⟩
  have hgSO_nOm : gSO_L.toEquiv ∉ OmegaV K_Q V E.Q := fun hmem => by
    obtain ⟨_, _, _, _, _, hodd⟩ := hLit.classicalPolarTrans.2 M.p M.dQ M.a₀ E.Q C.hdQ1 E.ha5 E.hQnd
    obtain ⟨_, _, hr_ex⟩ := hodd E.hp2
    obtain ⟨r_vw, _, hr_fn, hr_iff⟩ := hr_ex e₀ w₀ E.he0_ne hw0_ne
    have hsym : ∀ x y, QuadraticMap.polarBilin E.Q x y = QuadraticMap.polarBilin E.Q y x := fun x y => by
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
    have hreq : r_vw = gSO_L.toEquiv := Equiv.ext fun x => by
      rw [hr_fn x]; change _ = re0 (rw0 x)
      simp only [re0, rw0, reflV, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hsym x w₀, hsym _ e₀]
    rw [← hreq, hr_iff, E.he0_Q, hwQ_eval, one_div] at hmem
    rcases hmem with ⟨u, hu⟩; exact E.hδ_nsq ⟨u⁻¹, by simpa [mul_inv] using congrArg Inv.inv hu⟩
  obtain ⟨gSO, hgSO_some, hgSO_A0, hgSO_tmul⟩ := c2Orth_tensorPerm_mem_A0 C E.hQ_some E.Q E.hQnd E.hQeq E.hxt
    gSO_L.toEquiv gSO_L.map_add' gSO_L.map_smul' hgSO_A_eq (GOV_le_GammaOV E.Q hgSO_G)
  have hgSO_nS0 : gSO ∉ C.S₀ := c2Orth_not_mem_S0_of_tmul C gSO gSO_L.toEquiv
    (by rw [E.hOm]; exact hgSO_nOm) hgSO_tmul
  exact ⟨⟨E, wQ, hwQ_some, hwQ_eval, hw0_ne, he0Q_hd, gSO, hgSO_some,
    hgSO_A0, hgSO_nS0, hgSO_SO, hgSO_nOm, hgSO_tmul⟩⟩

private lemma c2Orth_buildSetup {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hLit : PrimitiveLiterature) (hp2 : M.p ≠ 2) (hxt : M.polar.xType = .orth)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x) :
    Nonempty (C2OrthCosetSetup C ζ) := by
  classical
  obtain ⟨B_data⟩ := c2Orth_buildBasisData C hLit hp2 hxt hζ0 hζ
  let D := B_data.esD
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
  let q := M.p ^ M.dQ
  let B := QuadraticMap.polarBilin D.Q
  let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin q := fun i j => zvecEquivFin M.p M.dQ M.hp (D.Qmat i j)
  let esV := D.es0.map (vecOf C.ρ); let denomsK := D.denoms.map C.ρ
  have hesV_len : esV.length = M.a₀ := by simp [esV, D.he_len]
  have hdenK_len : denomsK.length = M.a₀ := by simp [denomsK, D.hd_len]
  have hdenK_get : ∀ i : Fin M.a₀, denomsK[i.1]! = C.ρ (D.denoms[i.1]'(by rw [D.hd_len]; exact i.2)) := fun i => by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hdenK_len, i.2]), Option.getD_some]
    simp [denomsK]
  have horth_esV : ∀ i j : Fin esV.length, B esV[i.1] esV[j.1] = if i = j then denomsK[i.1]! else 0 := fun i j => by
    have hi : i.1 < M.a₀ := by have := hesV_len; omega
    have hj : j.1 < M.a₀ := by have := hesV_len; omega
    have h := D.horth_d ⟨i.1, hi⟩ ⟨j.1, hj⟩
    rw [hdenK_get ⟨i.1, hi⟩]
    simp only [esV, List.getElem_map]; exact h.trans (by simp [Fin.ext_iff])
  have hQ_esV : ∀ i : Fin esV.length, D.Q esV[i.1] = if i.1 + 1 = esV.length then C.ρ D.d0 else 1 := fun i => by
    have hi : i.1 < M.a₀ := by have := hesV_len; omega
    simp only [esV, List.getElem_map]
    exact (D.hQ_last ⟨i.1, by have := D.he_len; omega⟩).trans
      (congrArg (fun n => if i.1 + 1 = n then C.ρ D.d0 else 1) hesV_len.symm)
  have hden_esV : ∀ i : Fin esV.length, denomsK[i.1]! = 2 * D.Q esV[i.1] := fun i => by
    have hi : i.1 < M.a₀ := by have := hesV_len; omega
    rw [hdenK_get ⟨i.1, hi⟩]; simp only [esV, List.getElem_map]
    exact D.hden_val ⟨i.1, hi⟩
  have hdne_esV : ∀ i : Fin esV.length, denomsK[i.1]! ≠ 0 := fun i => by
    rw [hden_esV i]; refine mul_ne_zero D.htwoNe ?_; rw [hQ_esV i]; split_ifs; exact D.hd_ne; exact one_ne_zero
  let aFrob (r : ℕ) : Perm V := c2OrthFrobPerm D.hp2 esV D.Q denomsK (C.ρ D.d0) D.hd_ne horth_esV hdne_esV D.hrecon r
  have hFrob_add : ∀ r u v, aFrob r (u + v) = aFrob r u + aFrob r v := fun r u v =>
    c2OrthFrobFn_add esV D.Q denomsK (C.ρ D.d0) r u v
  have hFrob_smul : ∀ r (c : K_Q) u, aFrob r (c • u) = (sigmaP ^ r) c • aFrob r u := fun r c u =>
    c2OrthFrobFn_smul esV D.Q denomsK (C.ρ D.d0) r c u
  have hFrob_Q : ∀ r v, D.Q (aFrob r v) = (D.Q v) ^ (M.p ^ r) := fun r v =>
    c2OrthFrobFn_Q D.hp2 esV hesV_len D.Q D.hQnd denomsK hdenK_len (C.ρ D.d0) hden_esV horth_esV hQ_esV hdne_esV D.hrecon r v
  have hFrob_gam : ∀ r < M.dQ, C.inGammaX (aFrob r) := fun r _ => by
    simp only [C2Ctx.inGammaX, D.hxt]
    exact ⟨D.Qmat, D.hQ_some, D.Q, D.hQnd, D.hQeq, ⟨⟨sigmaP ^ r, hFrob_add r, hFrob_smul r⟩, sigmaP ^ r, 1, one_ne_zero,
      hFrob_smul r, fun v => by rw [one_mul, sigmaP_pow_apply]; exact hFrob_Q r v⟩⟩
  have hFrob_zero : aFrob 0 = 1 := Equiv.ext fun v => by
    conv_rhs => rw [Perm.one_apply, D.hrecon v]
    change (∑ i : Fin esV.length, _) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pow_zero, pow_one, Nat.sub_self, Nat.zero_div, ite_self, one_mul]; rfl
  have hFrob_eq : ∀ r < M.dQ, ∀ u i, C.ρ (basisFrobPow C.ops (ffPolarBilin C.ops qMatQ) D.denoms D.es0
      (C.ops.pow D.d0 ((M.p ^ r - 1) / 2)) (M.p ^ r) u i) = aFrob r (vecOf C.ρ u) i := fun r _ u i => by
    have hb := basisFrobPow_vecOf C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.1 C.hT.2.2.2.2.1
      (ffPolarBilin C.ops qMatQ) (fun u v => B u v) D.hB_ff D.denoms D.es0 D.he_len D.hd_len D.hdne
      (C.ops.pow D.d0 ((M.p ^ r - 1) / 2)) (M.p ^ r) u
    change vecOf C.ρ (basisFrobPow C.ops _ _ _ _ _ u) i = _; rw [congrFun hb i]
    have hpow : C.ρ (C.ops.pow D.d0 ((M.p ^ r - 1) / 2)) = C.ρ D.d0 ^ ((M.p ^ r - 1) / 2) :=
      ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1 ((M.p ^ r - 1) / 2) D.d0
    refine congrArg (fun f : V => f i) ?_
    refine Fintype.sum_equiv (finCongr (by simp [esV] : D.es0.length = esV.length)) _ _ fun j => ?_
    have hj : j.1 < M.a₀ := by have := D.he_len; omega
    have hdj : denomsK[j.1]! = C.ρ (D.denoms[j.1]'(by have := D.hd_len; omega)) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hdenK_len, hj]), Option.getD_some]
      simp [denomsK]
    simp only [esV, finCongr_apply, Fin.val_cast, List.getElem_map, List.length_map, hpow, hdj]
    rfl
  have hnegI_spec : ∀ Qmat' Q', M.polar.omegaQ = some Qmat' → (QuadraticMap.polarBilin Q').Nondegenerate →
      (∀ u, Q' u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat' i j) * u i * u j else 0) →
      (((scalarHom K_Q V (-1) : GammaL K_Q V) : Perm V) ∈ OmegaV K_Q V Q' ↔ M.a₀ % 2 = 0 ∧ D.d0 = C.ops.one) := by
    intro Qmat' Q' hQm' _ hQeq'
    have hQq : Q' = D.Q := by
      rw [D.hQ_some] at hQm'; cases hQm'; exact QuadraticMap.ext fun u => (hQeq' u).trans (D.hQeq u).symm
    subst hQq
    have hd_sq : IsSquare (C.ρ D.d0) ↔ D.d0 = C.ops.one := by
      rcases D.hd_or with h1 | h1
      · exact ⟨fun _ => h1, fun _ => by rw [h1, C.hT.2.1]; exact ⟨1, (one_mul 1).symm⟩⟩
      · exact ⟨fun h => absurd (h1 ▸ h) D.hδ_nsq, fun h => by
          exfalso; have := congrArg C.ρ (h1.symm.trans h); rw [C.hT.2.1] at this; exact D.hδ_nsq ⟨1, by rw [this, mul_one]⟩⟩
    exact c2Orth_negI_mem_Om_of_basis D.hp2 C.hdQ1 D.ha5 hLit D.Q D.hQnd esV hesV_len (C.ρ D.d0)
      (D.d0 = C.ops.one) hd_sq D.hd_ne (fun i j => by rw [horth_esV i j, hden_esV i])
      (fun i => (hQ_esV i).trans (congrArg (fun n => if i.1 + 1 = n then C.ρ D.d0 else 1) hesV_len)) D.htop
  exact ⟨⟨D.hp2, D.hxt, hζ0, hζ, D.ha5, D.Qmat, D.hQ_some, D.Q, D.hQnd, D.hQeq, D.hOm, D.hQ_ff, D.hB_ff,
    D.δ₀, D.hδ_some, D.hδ0, D.hδ_nsq, D.es0, D.d0, D.hes0_some, D.he_len, D.hd_or, D.hd_ne, D.horth, D.hQ_last,
    D.htwoNe, D.denoms, D.hdenoms_def, D.hd_len, D.hdne, D.horth_d, D.hli, D.htop, D.hrecon, D.he0_Q, D.he0_ne,
    B_data.wQ, B_data.hwQ_some, B_data.hwQ_eval, B_data.hw0_ne, B_data.he0Q_hd, B_data.gSO, B_data.hgSO_some,
    B_data.hgSO_A0, B_data.hgSO_nS0, B_data.hgSO_SO, B_data.hgSO_nOm, B_data.hgSO_tmul, aFrob, hFrob_add,
    hFrob_smul, hFrob_Q, hFrob_gam, hFrob_zero, hFrob_eq, hnegI_spec⟩⟩

private lemma c2Orth_cos_match {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {ζ : Fin (M.p ^ M.dQ)} (S : C2OrthCosetSetup C ζ) (gV : Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (r₀ r : ℕ) (c₀ c : (GaloisField M.p M.dQ)ˣ) (hr₀ : r₀ < M.dQ) (hr : r < M.dQ)
    (hgG : gV ∈ GammaOV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) S.Q)
    (hQ0 : ∀ v, S.Q (gV v) = (c₀ : GaloisField M.p M.dQ) * (S.Q v) ^ (M.p ^ r₀))
    (hQc : ∀ v, S.Q (gV v) = (c : GaloisField M.p M.dQ) * (S.Q v) ^ (M.p ^ r)) :
    r₀ = r ∧ c₀ = c := by
  let K_Q := GaloisField M.p M.dQ
  let e₀ := vecOf C.ρ (S.es0[0]'(by have := S.he_len; have := S.ha5; omega))
  have h2pow : ∀ k, (2 : K_Q) ^ (M.p ^ k) = 2 := fun k => by
    rw [← sigmaP_pow_apply k, ← Nat.cast_two, map_natCast, Nat.cast_two]
  have hc_eq : (c₀ : K_Q) = (c : K_Q) := by
    have h0 := hQ0 e₀; have h1 := hQc e₀; rw [S.he0_Q, one_pow, mul_one] at h0 h1; exact h0.symm.trans h1
  refine ⟨sigmaP_pow_inj C.hdQ1 rfl S.hζ0 S.hζ hr₀ hr fun a => ?_, Units.ext hc_eq⟩
  have hadd_gV : ∀ u v, gV (u + v) = gV u + gV v := by obtain ⟨⟨_, ha, _⟩, _⟩ := hgG; exact ha
  have hB0 : QuadraticMap.polarBilin S.Q (gV e₀) (gV (a • e₀)) =
      (c₀ : K_Q) * (QuadraticMap.polarBilin S.Q e₀ (a • e₀)) ^ (M.p ^ r₀) := by
    rw [polarBilin_eq_sub S.Q, polarBilin_eq_sub S.Q e₀, ← hadd_gV, hQ0, hQ0, hQ0,
      ← sigmaP_pow_apply r₀, ← sigmaP_pow_apply r₀, ← sigmaP_pow_apply r₀,
      ← mul_sub, ← mul_sub, ← RingEquiv.map_sub, ← RingEquiv.map_sub, sigmaP_pow_apply r₀]
  have hBc : QuadraticMap.polarBilin S.Q (gV e₀) (gV (a • e₀)) =
      (c : K_Q) * (QuadraticMap.polarBilin S.Q e₀ (a • e₀)) ^ (M.p ^ r) := by
    rw [polarBilin_eq_sub S.Q, polarBilin_eq_sub S.Q e₀, ← hadd_gV, hQc, hQc, hQc,
      ← sigmaP_pow_apply r, ← sigmaP_pow_apply r, ← sigmaP_pow_apply r,
      ← mul_sub, ← mul_sub, ← RingEquiv.map_sub, ← RingEquiv.map_sub, sigmaP_pow_apply r]
  have hBae : QuadraticMap.polarBilin S.Q e₀ (a • e₀) = 2 * a := by
    rw [map_smul, smul_eq_mul, polar_self_eq S.Q e₀, S.he0_Q, mul_one, mul_comm]
  have heqB := hB0.symm.trans hBc
  rw [hc_eq, hBae, mul_pow, mul_pow, h2pow r₀, h2pow r] at heqB
  have h2c : ((c : K_Q) * 2) * a ^ (M.p ^ r₀) = ((c : K_Q) * 2) * a ^ (M.p ^ r) := by linear_combination heqB
  simpa [sigmaP_pow_apply] using mul_left_cancel₀ (mul_ne_zero c.ne_zero S.htwoNe) h2c

private lemma c2Orth_frob_split_aux {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {ζ : Fin (M.p ^ M.dQ)} (S : C2OrthCosetSetup C ζ) {r : ℕ} (hr : r < M.dQ)
    {fA' : Perm (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hfA_add : ∀ u v, fA' (u + v) = fA' u + fA' v)
    (hfA_smul : ∀ (a : GaloisField M.p M.dQ) u, fA' (a • u) = (sigmaP ^ r) a • fA' u)
    (hfA_gam : C.inGammaX fA') :
    let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
    ∃ (L_fA : V ≃ₗ[K_Q] V) (cg' : K_Q), cg' ≠ 0 ∧
      L_fA.toEquiv = (S.aFrob r)⁻¹ * fA' ∧
      (∀ v, S.Q (L_fA v) = cg' * S.Q v) := by
  let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
  simp only [C2Ctx.inGammaX, S.hxt] at hfA_gam
  rcases hfA_gam with ⟨Qmat', hQ'_some, Q', _, hQ'eq, hfA_G⟩
  have hQq : Q' = S.Q := by
    rw [S.hQ_some] at hQ'_some; cases hQ'_some
    exact QuadraticMap.ext fun u => (hQ'eq u).trans (S.hQeq u).symm
  subst hQq
  obtain ⟨_, θ, cg, hcg0, hfA_smul', hQg⟩ := hfA_G
  obtain ⟨r', hr', rfl⟩ := ringAut_eq_sigmaP_pow C.hdQ1 θ
  have hrr' : r = r' := sigmaP_pow_inj C.hdQ1 rfl S.hζ0 S.hζ hr hr' fun a => by
    obtain ⟨v0, hv0⟩ := fA'.surjective (Pi.single ⟨0, by have := S.ha5; omega⟩ 1)
    have h0v := congrFun (hfA_smul' a v0) ⟨0, by have := S.ha5; omega⟩
    rw [hfA_smul a v0, hv0] at h0v
    simpa [sigmaP_pow_apply] using h0v
  subst hrr'
  let cg' := (sigmaP ^ r).symm cg
  have hcg'0 : cg' ≠ 0 := by simpa [cg'] using hcg0
  let L_fA : V ≃ₗ[K_Q] V :=
    { toEquiv := (S.aFrob r)⁻¹ * fA'
      map_add' := fun u v => (S.aFrob r).injective (by simp [Perm.mul_apply, hfA_add, S.hFrob_add])
      map_smul' := fun a u => (S.aFrob r).injective (by simp [Perm.mul_apply, hfA_smul, S.hFrob_smul]) }
  refine ⟨L_fA, cg', hcg'0, rfl, fun v => ?_⟩
  have h1 : (sigmaP ^ r) (S.Q (L_fA v)) = cg * (sigmaP ^ r) (S.Q v) := by
    rw [sigmaP_pow_apply r, ← S.hFrob_Q r]; change S.Q (S.aFrob r ((S.aFrob r)⁻¹ (fA' v))) = _
    rw [perm_apply_inv_self]; exact hQg v
  have h2 := congrArg (sigmaP ^ r).symm h1
  rw [RingEquiv.symm_apply_apply, map_mul, RingEquiv.symm_apply_apply] at h2; exact h2

private lemma c2CosetsA0?_orth_odd {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hLit : PrimitiveLiterature) {ζ : Fin (M.p ^ M.dQ)} (S : C2OrthCosetSetup C ζ) (ha_par : M.a₀ % 2 = 1) :
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
    (∃ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?)) ∧
    (∀ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?) →
      0 < cosetsA0.length ∧ cosetsA0.length ≤ f.natDegree ∧
      (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 ∧
      (∀ c ∈ cosetsA0, c ∈ C.A₀) ∧
      (∀ g ∈ C.A₀, ∃ c ∈ cosetsA0, ∃ s ∈ C.S₀, g = c * s) ∧
      (∀ (i j : Fin cosetsA0.length) s, s ∈ C.S₀ →
        cosetsA0[i.1]'i.2 = cosetsA0[j.1]'j.2 * s → i = j) ∧
      dOrth = S.d0 ∧ gSO? = some S.gSO) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q; let q := M.p ^ M.dQ
  let nzQ := (List.finRange q).filter fun c => c != C.ops.zero
  let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin q := fun i j => zvecEquivFin M.p M.dQ M.hp (S.Qmat i j)
  let e₀ := vecOf C.ρ (S.es0[0]'(by have := S.he_len; have := S.ha5; omega))
  let w₀ := vecOf C.ρ S.wQ
  let re0 : V ≃ₗ[K_Q] V := reflV S.Q e₀ S.he0_ne
  let rw0 : V ≃ₗ[K_Q] V := reflV S.Q w₀ S.hw0_ne
  let gSO_L : V ≃ₗ[K_Q] V := rw0.trans re0
  let refl := fun (v x : Fin M.a₀ → Fin q) =>
    vSub C.ops x (vScale C.ops (ffDiv C.ops (ffPolarBilin C.ops qMatQ v x) (evalQuadMat C.ops M.a₀ qMatQ v)) v)
  let gSO_A (x : Fin M.a₀ → Fin q) := refl (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)) (refl S.wQ x)
  let aFrobQ (r : ℕ) := basisFrobPow C.ops (ffPolarBilin C.ops qMatQ) S.denoms S.es0
    (C.ops.pow S.d0 ((M.p ^ r - 1) / 2)) (M.p ^ r)
  let stepSq (acc : List (Fin q)) (x : Fin q) : List (Fin q) :=
    if x == C.ops.one || ffNeg C.ops x ∈ acc then acc else acc ++ [x]
  let sqReps := nzQ.foldl stepSq [C.ops.one]
  have hnz_nd : nzQ.Nodup := (List.nodup_finRange q).filter _
  have hnz_ne : ∀ z ∈ nzQ, z ≠ C.ops.zero ∧ (z ≠ C.ops.one → z ∉ [C.ops.one]) := fun z hz =>
    ⟨bne_iff_ne.1 (List.mem_filter.1 hz).2, fun hne hm => hne (by simpa using hm)⟩
  have ⟨hsq_nd, hsq_1, hsq_nz, hsq_inj, _, hsq_cov⟩ := c2Orth_stepSq_inv C.ops C.ρ C.hT.1 C.hT.2.2.1 stepSq
    (fun _ _ => rfl) nzQ [C.ops.one] (List.nodup_singleton _) List.mem_cons_self
    (fun x hx => by simp at hx; subst hx; exact C.h01.symm)
    (fun x hx y hy _ => by simp at hx hy; rw [hx, hy]) hnz_nd hnz_ne
  have hsq_len : sqReps.length ≤ q := by
    have h1 : sqReps.toFinset.card ≤ Fintype.card (Fin q) := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hsq_nd, Fintype.card_fin] at h1; exact h1
  let ts := sqReps.flatMap fun lam => [(lam, false, false), (lam, true, false), (lam, false, true), (lam, true, true)]
  have hts_nd : ts.Nodup := List.nodup_flatMap.2 ⟨fun lam _ => by simp [List.nodup_cons],
    hsq_nd.imp fun {l₁ l₂} hne p hp1 hp2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl | rfl <;> rcases hp2 with h | h | h | h <;> cases h <;> exact hne rfl⟩
  have hts_len : ts.length ≤ 4 * q := by
    rw [List.length_flatMap]; simp only [List.length_cons, List.length_nil]
    calc (sqReps.map fun _ => 4).sum = sqReps.length * 4 := by simp [List.sum_replicate, smul_eq_mul]
      _ ≤ q * 4 := Nat.mul_le_mul_right 4 hsq_len
      _ = 4 * q := Nat.mul_comm _ _
  let negIL : V ≃ₗ[K_Q] V :=
    { toFun := fun v => -v, invFun := fun v => -v, map_add' := neg_add,
      map_smul' := fun c v => by simp [smul_neg], left_inv := neg_neg, right_inv := neg_neg }
  have hneg_det : LinearMap.det negIL.toLinearMap = -1 := by
    rw [show negIL.toLinearMap = (-1 : K_Q) • LinearMap.id from LinearMap.ext fun v => by simp [negIL],
      LinearMap.det_smul, Module.finrank_fin_fun, LinearMap.det_id, mul_one]
    exact Odd.neg_one_pow (Nat.odd_iff.2 ha_par)
  have hneg_Q : ∀ v, S.Q (negIL v) = S.Q v := fun v => S.Q.map_neg v
  let taFn (t : Fin q × Bool × Bool) (v : Fin M.a₀ → Fin q) : Fin M.a₀ → Fin q :=
    let s := vScale C.ops (if t.2.1 then ffNeg C.ops t.1 else t.1) v
    if t.2.2 then gSO_A s else s
  let fA_ta (t : Fin q × Bool × Bool) : Perm V :=
    if h0 : C.ρ t.1 = 0 then 1 else
      let sc : V ≃ₗ[K_Q] V := LinearEquiv.smulOfNeZero K_Q V (C.ρ t.1) h0
      (if t.2.2 then gSO_L.toEquiv else 1) * (if t.2.1 then negIL.toEquiv else 1) * sc.toEquiv
  have hTa_add : ∀ t u v, fA_ta t (u + v) = fA_ta t u + fA_ta t v := fun t u v => by
    dsimp only [fA_ta]; split_ifs with h0 hb hg <;> simp [Perm.mul_apply, map_add]
  have hTa_smul : ∀ t (c : K_Q) u, fA_ta t (c • u) = c • fA_ta t u := fun t c u => by
    dsimp only [fA_ta]; split_ifs with h0 hb hg <;> simp [Perm.mul_apply, map_smul]
  have hsq_ne : ∀ lam ∈ sqReps, C.ρ lam ≠ 0 := fun lam hlam h0 =>
    hsq_nz lam hlam (C.ρ.injective (h0.trans C.hT.1.symm))
  have hTa_gam : ∀ t ∈ ts, C.inGammaX (fA_ta t) := fun ⟨lam, bNeg, bSO⟩ hmem => by
    have hlam : lam ∈ sqReps := by
      rcases List.mem_flatMap.1 hmem with ⟨l', hl', hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> cases h <;> exact hl'
    have h0 : C.ρ lam ≠ 0 := hsq_ne lam hlam
    simp only [C2Ctx.inGammaX, S.hxt]; refine ⟨S.Qmat, S.hQ_some, S.Q, S.hQnd, S.hQeq, ?_⟩
    dsimp only [fA_ta]; rw [dif_neg h0]
    let sc : V ≃ₗ[K_Q] V := LinearEquiv.smulOfNeZero K_Q V (C.ρ lam) h0
    have hG_sc : sc.toEquiv ∈ GammaOV K_Q V S.Q := ⟨GLV_le_GammaL K_Q V ⟨sc, rfl⟩, RingEquiv.refl K_Q,
      C.ρ lam ^ 2, pow_ne_zero 2 h0, fun a x => sc.map_smul a x, fun v => by
      change S.Q (C.ρ lam • v) = _; rw [QuadraticMap.map_smul, smul_eq_mul, RingEquiv.refl_apply]; ring⟩
    have hG_neg : negIL.toEquiv ∈ GammaOV K_Q V S.Q := ⟨GLV_le_GammaL K_Q V ⟨negIL, rfl⟩, RingEquiv.refl K_Q,
      1, one_ne_zero, fun a x => negIL.map_smul a x, fun v => by rw [one_mul, RingEquiv.refl_apply]; exact hneg_Q v⟩
    exact (GammaOV K_Q V S.Q).mul_mem ((GammaOV K_Q V S.Q).mul_mem
      (by cases bSO; exact (GammaOV K_Q V S.Q).one_mem; exact GOV_le_GammaOV S.Q S.hgSO_SO.1)
      (by cases bNeg; exact (GammaOV K_Q V S.Q).one_mem; exact hG_neg)) hG_sc
  have hTa_eq : ∀ t ∈ ts, ∀ u i, C.ρ (taFn t u i) = fA_ta t (vecOf C.ρ u) i := fun ⟨lam, bNeg, bSO⟩ hmem u i => by
    have hlam : lam ∈ sqReps := by
      rcases List.mem_flatMap.1 hmem with ⟨l', hl', hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> cases h <;> exact hl'
    have h0 : C.ρ lam ≠ 0 := hsq_ne lam hlam
    dsimp only [taFn, fA_ta]; rw [dif_neg h0]
    have hsc_vec : ∀ b : Bool, vecOf C.ρ (vScale C.ops (if b then ffNeg C.ops lam else lam) u) =
        ((if b then negIL.toEquiv else 1) * (LinearEquiv.smulOfNeZero K_Q V (C.ρ lam) h0).toEquiv) (vecOf C.ρ u) := by
      intro b; rw [vecOf_vScale C.ρ C.hT.2.2.2.2.1]; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; rfl
      · ext j
        change (C.ρ (ffNeg C.ops lam) • vecOf C.ρ u) j = -(C.ρ lam • vecOf C.ρ u) j
        rw [ffNeg_eq C.ρ C.hT.1 C.hT.2.2.1]; simp [Pi.smul_apply, smul_eq_mul]
    have hgSO_vec : ∀ y j, C.ρ (gSO_A y j) = gSO_L.toEquiv (vecOf C.ρ y) j := fun y j => by
      have hrefl_vec : ∀ (a : Fin M.a₀ → Fin q) (ha : S.Q (vecOf C.ρ a) ≠ 0) (x : Fin M.a₀ → Fin q),
          vecOf C.ρ (refl a x) = reflV S.Q (vecOf C.ρ a) ha (vecOf C.ρ x) := fun a ha x => by
        dsimp only [refl]
        rw [vecOf_vSub C.ρ C.hT.1 C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1,
          ffDiv_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1 (by rw [S.hQ_ff]; exact ha), S.hQ_ff, S.hB_ff]; rfl
      change vecOf C.ρ (gSO_A y) j = re0 (rw0 (vecOf C.ρ y)) j
      rw [show gSO_A y = refl (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)) (refl S.wQ y) from rfl,
        hrefl_vec _ S.he0_ne, hrefl_vec _ S.hw0_ne]
    cases bSO
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; change vecOf C.ρ _ i = _; rw [hsc_vec bNeg]
    · simp only [↓reduceIte, Perm.mul_apply]; rw [hgSO_vec, hsc_vec bNeg]; rfl
  have hcomb := c2Combine_spec C ts taFn fA_ta hTa_add hTa_smul hTa_gam hTa_eq
    aFrobQ S.aFrob S.hFrob_add S.hFrob_smul S.hFrob_gam S.hFrob_eq
  have haActs_eq : ts.map taFn = sqReps.flatMap fun lam =>
      [vScale C.ops lam, vScale C.ops (ffNeg C.ops lam),
        fun v => gSO_A (vScale C.ops lam v), fun v => gSO_A (vScale C.ops (ffNeg C.ops lam) v)] := by
    simp only [ts, List.map_flatMap, List.map_cons, List.map_nil]; rfl
  have hcos_eq : ∀ pglB, c2CosetsA0? C.eT M C.ops pglB ζ =
      (((List.range M.dQ).flatMap fun r => (ts.map taFn).flatMap fun ta =>
          pglB.map fun lb => (r, ta, lb)).mapM
        fun x => c2TensorPerm? C.eT M C.ops (fun v => aFrobQ x.1 (x.2.1 v)) x.2.2).map
        fun cs => (cs, S.d0, some S.gSO) := fun pglB => by
    dsimp only [c2CosetsA0?]; rw [S.hxt, S.hQ_some, Option.bind_some, S.hδ_some, Option.bind_some, S.hes0_some, Option.bind_some]
    change (((allVecsListQ (List.finRange q) M.a₀).find? _).bind fun w => _) = _
    rw [S.hwQ_some, Option.bind_some]; dsimp only
    rw [S.he0Q_hd]
    change ((c2TensorPerm? C.eT M C.ops gSO_A (idMatQ C.ops M.b)).bind fun g => _) = _
    rw [show c2TensorPerm? C.eT M C.ops gSO_A (idMatQ C.ops M.b) = some S.gSO from S.hgSO_some,
      Option.bind_some, ite_eq_left (by simp [ha_par])]
    have hbody : (((List.range M.dQ).flatMap fun r =>
        (sqReps.flatMap fun lam => [vScale C.ops lam, vScale C.ops (ffNeg C.ops lam),
          fun v => gSO_A (vScale C.ops lam v), fun v => gSO_A (vScale C.ops (ffNeg C.ops lam) v)]).flatMap
          fun ta => pglB.map fun lb => (r, ta, lb)).mapM fun x =>
        c2TensorPerm? C.eT M C.ops (fun v => basisFrobPow C.ops (ffPolarBilin C.ops qMatQ)
          ((List.range M.a₀).map fun i => if i + 1 == M.a₀ then C.ops.mul (C.ops.add C.ops.one C.ops.one) S.d0
            else C.ops.add C.ops.one C.ops.one)
          S.es0 (C.ops.pow S.d0 ((M.p ^ x.1 - 1) / 2)) (M.p ^ x.1) (x.2.1 v)) x.2.2) =
      ((List.range M.dQ).flatMap fun r => (ts.map taFn).flatMap fun ta =>
          pglB.map fun lb => (r, ta, lb)).mapM
        fun x => c2TensorPerm? C.eT M C.ops (fun v => aFrobQ x.1 (x.2.1 v)) x.2.2 := by
      rw [← S.hdenoms_def, ← haActs_eq]
    exact congrArg (Option.map fun cs => (cs, S.d0, some S.gSO)) hbody
  obtain ⟨cs0, hcs0⟩ := hcomb.1
  refine ⟨⟨cs0, S.d0, some S.gSO, by rw [hcos_eq, hcs0]; rfl⟩, fun cosetsA0 dOrth gSO? hc => ?_⟩
  rw [hcos_eq] at hc
  let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
  cases hcomb_v : (((List.range M.dQ).flatMap fun r => (ts.map taFn).flatMap fun ta =>
      pglB.map fun lb => (r, ta, lb)).mapM
    fun x => c2TensorPerm? C.eT M C.ops (fun v => aFrobQ x.1 (x.2.1 v)) x.2.2) with
  | none => rw [hcomb_v] at hc; cases hc
  | some cs =>
    rw [hcomb_v, Option.map_some, Option.some.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hc
    obtain ⟨hlen, hA0, hcov_sp, huniq_sp⟩ := hcomb.2 cs hcomb_v
    obtain ⟨lb1, hlb1, hlb1_eq⟩ := c2PglB_exists_one C
    have h10_ts : (C.ops.one, false, false) ∈ ts := List.mem_flatMap.2 ⟨C.ops.one, hsq_1, List.mem_cons_self⟩
    have h1_mem : (1 : Perm (Fin f.natDegree)) ∈ cs := by
      obtain ⟨c1, hc1_mem, Bmat1, fB1, hLB1, hfB1, htmul1⟩ := hcov_sp 0 (C.ops.one, false, false) lb1 C.hdQ1 h10_ts hlb1
      have hB1_eq : Bmat1 = fun m' m => if m' = m then 1 else 0 := funext fun m' => funext fun m =>
        (RingHom.injective (@algebraMap (GaloisField M.p M.f₀) K_Q _ _ C.alg)) (by rw [← hLB1, hlb1_eq])
      refine (c2Coset_eq_of_tensor C (hA0 c1 hc1_mem) C.A₀.one_mem fun x u w hx => ?_) ▸ hc1_mem
      rw [htmul1 x u w hx]
      have hfB1_w : fB1 w = w := funext fun m' => by simp [hfB1, hB1_eq]
      have hfA1_u : (S.aFrob 0 * fA_ta (C.ops.one, false, false)) u = u := by
        have ha0_f : S.aFrob 0 u = u := by rw [S.hFrob_zero, Perm.one_apply]
        have hta1 : fA_ta (C.ops.one, false, false) u = u := by
          dsimp only [fA_ta]; rw [dif_neg (by rw [C.hT.2.1]; exact one_ne_zero)]; simp [C.hT.2.1]
        rw [Perm.mul_apply, hta1, ha0_f]
      rw [hfB1_w, hfA1_u, Perm.one_apply, ← hx]
    have hpos : 0 < cs.length := List.length_pos_of_mem h1_mem
    have hlen_le : cs.length ≤ f.natDegree := hlen.symm ▸ c2Cosets_len_bound C hts_len
    refine ⟨hpos, hlen_le, h1_mem, hA0, fun g hg => ?_, ?_, rfl, rfl⟩
    · -- Cover
      obtain ⟨r, cB, lb, hlb, Bmat, fB, fA', hr, hfA_add, hfA_smul, hfA_gam, hLB, hfB, htmul_g⟩ :=
        c2Coset_split_of_A0 C hg
      obtain ⟨L_fA, cg', hcg'0, hL_eq, hQ_LfA⟩ := c2Orth_frob_split_aux C S hr hfA_add hfA_smul hfA_gam
      let esK := S.es0.map (vecOf C.ρ); let denomsK := S.denoms.map C.ρ
      have hcg'_sq := c2Orth_odd_sim_isSquare S.Q S.hQnd ha_par L_fA esK (by simp [esK, S.he_len])
        denomsK (by simp [denomsK, S.hd_len])
        (fun i j => by
          have hi : i.1 < M.a₀ := by have := i.2; simp [esK, S.he_len] at this; exact this
          have hj : j.1 < M.a₀ := by have := j.2; simp [esK, S.he_len] at this; exact this
          have h := S.horth_d ⟨i.1, hi⟩ ⟨j.1, hj⟩
          simp only [esK, denomsK, List.getElem_map, Fin.ext_iff, List.getElem!_eq_getElem?_getD,
            List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by rw [S.hd_len]; exact hi), Option.map_some, Option.getD_some] at h ⊢
          exact h)
        (fun i => by
          have hi : i.1 < M.a₀ := by have := i.2; simp [esK, S.he_len] at this; exact this
          simp only [denomsK, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by rw [S.hd_len]; exact hi), Option.map_some, Option.getD_some]
          exact S.hdne ⟨i.1, hi⟩)
        S.hli S.htop cg' hcg'0 hQ_LfA
      rcases hcg'_sq with ⟨x, hxx⟩
      have hx0 : x ≠ 0 := fun hx => hcg'0 (by rw [hxx, hx, mul_zero])
      have hxQ_mem : C.ρ.symm x ∈ nzQ := List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 fun h =>
        hx0 (by rw [← C.ρ.apply_symm_apply x, h, C.hT.1])⟩
      obtain ⟨lam, hlam_mem, hlam_eq⟩ := hsq_cov (C.ρ.symm x) hxQ_mem
      have hlam0 : C.ρ lam ≠ 0 := hsq_ne lam hlam_mem
      have hlam_sq : C.ρ lam ^ 2 = cg' := by
        rcases hlam_eq with rfl | rfl
        · rw [C.ρ.apply_symm_apply, sq, ← hxx]
        · rw [ffNeg_eq C.ρ C.hT.1 C.hT.2.2.1, C.ρ.apply_symm_apply, neg_sq, sq, ← hxx]
      let sc : V ≃ₗ[K_Q] V := LinearEquiv.smulOfNeZero K_Q V (C.ρ lam) hlam0
      let hV : Perm V := sc.toEquiv⁻¹ * L_fA.toEquiv
      have hhV_G : hV ∈ GOV K_Q V S.Q := by
        refine ⟨L_fA.trans sc.symm, by ext u; rfl, fun v => ?_⟩
        change S.Q ((C.ρ lam)⁻¹ • L_fA v) = S.Q v
        rw [QuadraticMap.map_smul, smul_eq_mul, hQ_LfA, ← hlam_sq]; field_simp [hlam0]
      obtain ⟨_, _, _, _, _, hodd⟩ := hLit.classicalPolarTrans.2 M.p M.dQ M.a₀ S.Q C.hdQ1 S.ha5 S.hQnd
      obtain ⟨hidx_GS, hidx_SO, _⟩ := hodd S.hp2
      have hneg_G : negIL.toEquiv ∈ GOV K_Q V S.Q := ⟨negIL, rfl, hneg_Q⟩
      have hneg_nSO : negIL.toEquiv ∉ SOV K_Q V S.Q := fun hSO => by
        have := (mem_SLV_iff_det negIL).1 hSO.2
        rw [hneg_det] at this
        exact S.htwoNe (by
          calc (2 : K_Q) = 1 - (-1) := by ring
            _ = 1 - 1 := by rw [this]
            _ = 0 := sub_self 1)
      rcases subgroup_index_two_cosets (inf_le_left : SOV K_Q V S.Q ≤ GOV K_Q V S.Q) hidx_GS hneg_G hneg_nSO hV hhV_G with hSO | ⟨uV, huV, hu_eq⟩ <;>
      rcases subgroup_index_two_cosets (OmegaV_le_SOV S.Q) hidx_SO S.hgSO_SO S.hgSO_nOm (by first | exact uV | exact hV) (by first | exact huV | exact hSO) with hOm | ⟨sV, hsV, hs_eq⟩
      · obtain ⟨c0, hc0_mem, Bmat0, fB0, hLB0, hfB0, htmul_c⟩ := hcov_sp r (lam, false, false) lb hr
          (List.mem_flatMap.2 ⟨lam, hlam_mem, List.mem_cons_self⟩) hlb
        have hsA_X : hV ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by rw [S.hOm]; exact hOm
        refine ⟨c0, hc0_mem, c2Coset_cover_of_decomp C hg (hA0 c0 hc0_mem) hsA_X hLB hLB0 hfB hfB0 ?_ htmul_g htmul_c⟩
        have hfA_eq : fA_ta (lam, false, false) = sc.toEquiv := by dsimp only [fA_ta]; rw [dif_neg hlam0]; simp [sc]
        rw [hfA_eq]; change S.aFrob r * sc.toEquiv * (sc.toEquiv⁻¹ * L_fA.toEquiv) = fA'
        rw [mul_assoc, ← mul_assoc sc.toEquiv, mul_inv_cancel, one_mul, hL_eq]; simp
      · obtain ⟨c0, hc0_mem, Bmat0, fB0, hLB0, hfB0, htmul_c⟩ := hcov_sp r (lam, false, true) lb hr
          (List.mem_flatMap.2 ⟨lam, hlam_mem, List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons_self))))⟩) hlb
        have hsA_X : sV ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by rw [S.hOm]; exact hsV
        refine ⟨c0, hc0_mem, c2Coset_cover_of_decomp C hg (hA0 c0 hc0_mem) hsA_X hLB hLB0 hfB hfB0 ?_ htmul_g htmul_c⟩
        have hfA_eq : fA_ta (lam, false, true) = gSO_L.toEquiv * sc.toEquiv := by dsimp only [fA_ta]; rw [dif_neg hlam0]; simp [sc]
        have hcom : gSO_L.toEquiv * sc.toEquiv = sc.toEquiv * gSO_L.toEquiv := Equiv.ext fun v => map_smul gSO_L _ _
        have h1 := eq_mul_of_inv_mul_eq hs_eq
        rw [hfA_eq, hcom]; change S.aFrob r * (sc.toEquiv * gSO_L.toEquiv) * sV = fA'
        rw [mul_assoc (S.aFrob r), mul_assoc sc.toEquiv, ← h1, hL_eq]; simp
      · obtain ⟨c0, hc0_mem, Bmat0, fB0, hLB0, hfB0, htmul_c⟩ := hcov_sp r (lam, true, false) lb hr
          (List.mem_flatMap.2 ⟨lam, hlam_mem, List.mem_cons.2 (Or.inr (List.mem_cons_self))⟩) hlb
        have hsA_X : uV ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by rw [S.hOm]; exact hOm
        refine ⟨c0, hc0_mem, c2Coset_cover_of_decomp C hg (hA0 c0 hc0_mem) hsA_X hLB hLB0 hfB hfB0 ?_ htmul_g htmul_c⟩
        have hfA_eq : fA_ta (lam, true, false) = negIL.toEquiv * sc.toEquiv := by dsimp only [fA_ta]; rw [dif_neg hlam0]; simp [sc]
        have hcom : negIL.toEquiv * sc.toEquiv = sc.toEquiv * negIL.toEquiv := Equiv.ext fun v => map_smul negIL _ _
        have h1 := eq_mul_of_inv_mul_eq hu_eq
        rw [hfA_eq, hcom]; change S.aFrob r * (sc.toEquiv * negIL.toEquiv) * uV = fA'
        rw [mul_assoc (S.aFrob r), mul_assoc sc.toEquiv, ← h1, hL_eq]; simp
      · obtain ⟨c0, hc0_mem, Bmat0, fB0, hLB0, hfB0, htmul_c⟩ := hcov_sp r (lam, true, true) lb hr
          (List.mem_flatMap.2 ⟨lam, hlam_mem, List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))))))⟩) hlb
        have hsA_X : sV ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by rw [S.hOm]; exact hsV
        refine ⟨c0, hc0_mem, c2Coset_cover_of_decomp C hg (hA0 c0 hc0_mem) hsA_X hLB hLB0 hfB hfB0 ?_ htmul_g htmul_c⟩
        have hfA_eq : fA_ta (lam, true, true) = gSO_L.toEquiv * negIL.toEquiv * sc.toEquiv := by dsimp only [fA_ta]; rw [dif_neg hlam0]; simp [sc]
        have hcom : gSO_L.toEquiv * negIL.toEquiv * sc.toEquiv = sc.toEquiv * negIL.toEquiv * gSO_L.toEquiv := Equiv.ext fun v => by
          change gSO_L (-(C.ρ lam • v)) = C.ρ lam • (-(gSO_L v)); rw [map_neg, map_smul, smul_neg]
        have h1 := eq_mul_of_inv_mul_eq hu_eq
        have hg_eq : (reflV S.Q (vecOf C.ρ S.wQ) S.hw0_ne).trans
            (reflV S.Q (vecOf C.ρ (S.es0[0]'(by have := S.he_len; have := S.ha5; omega))) S.he0_ne) = gSO_L := rfl
        rw [hg_eq] at hs_eq
        rw [hfA_eq, hcom]; change S.aFrob r * (sc.toEquiv * negIL.toEquiv * gSO_L.toEquiv) * sV = fA'
        rw [mul_assoc (S.aFrob r), mul_assoc (sc.toEquiv * negIL.toEquiv), ← hs_eq, mul_assoc sc.toEquiv, ← h1, hL_eq]; simp
    · -- Uniqueness
      refine huniq_sp hts_nd fun r₁ hr1 ⟨lam₁, bNeg1, bSO1⟩ hj1 r₂ hr2 ⟨lam₂, bNeg2, bSO2⟩ hj2 sA hsA_X heq => ?_
      obtain ⟨sAL, hsAL⟩ := c2XToS0Hom_linear C ⟨sA, hsA_X⟩; change sAL.toEquiv = sA at hsAL
      have hsA_smul : ∀ (a : K_Q) u, sA (a • u) = a • sA u := by rw [← hsAL]; exact sAL.map_smul
      have hr_eq : r₁ = r₂ := c2Frob_eq_of_semilin C hr1 hr2
        (fun a u => by simp [Perm.mul_apply, hTa_smul, S.hFrob_smul])
        (fun a u => by simp [Perm.mul_apply, hsA_smul, hTa_smul, S.hFrob_smul])
        (by
          have hs0 : sA 0 = 0 := by rw [← hsAL]; simp
          have ht0 : fA_ta (lam₂, bNeg2, bSO2) 0 = 0 := c2_map_zero_of_add (hTa_add (lam₂, bNeg2, bSO2))
          have hf0 : S.aFrob r₂ 0 = 0 := c2_map_zero_of_add (S.hFrob_add r₂)
          simp [Perm.mul_apply, hs0, ht0, hf0]) heq
      subst hr_eq
      have hta_eq : fA_ta (lam₁, bNeg1, bSO1) = fA_ta (lam₂, bNeg2, bSO2) * sA := mul_left_cancel (a := S.aFrob r₁) (by
        simpa [mul_assoc] using heq)
      have get_lam : ∀ lam b1 b2, (lam, b1, b2) ∈ ts → lam ∈ sqReps := fun lam b1 b2 hmem => by
        rcases List.mem_flatMap.1 hmem with ⟨l', hl', hm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h <;> cases h <;> exact hl'
      have hl1_mem := get_lam lam₁ bNeg1 bSO1 hj1; have hl2_mem := get_lam lam₂ bNeg2 bSO2 hj2
      have hl1_0 := hsq_ne lam₁ hl1_mem; have hl2_0 := hsq_ne lam₂ hl2_mem
      have hsA_Om : sA ∈ OmegaV K_Q V S.Q := by rw [← S.hOm]; exact hsA_X
      have hQ_ta : ∀ lam b1 b2 (h0 : C.ρ lam ≠ 0) v, S.Q (fA_ta (lam, b1, b2) v) = C.ρ lam ^ 2 * S.Q v := fun lam b1 b2 h0 v => by
        dsimp only [fA_ta]; rw [dif_neg h0]
        have hQ_gSO : ∀ y, S.Q ((if b2 then gSO_L.toEquiv else 1) y) = S.Q y := fun y => by
          cases b2; rfl; change S.Q (re0 (rw0 y)) = S.Q y; rw [reflV_Q, reflV_Q]
        have hQ_neg : ∀ y, S.Q ((if b1 then negIL.toEquiv else 1) y) = S.Q y := fun y => by
          cases b1; rfl; exact hneg_Q y
        simp only [Perm.mul_apply, hQ_gSO, hQ_neg]
        change S.Q (C.ρ lam • v) = _; rw [QuadraticMap.map_smul, smul_eq_mul, sq]
      have hQ_sA : ∀ v, S.Q (sA v) = S.Q v := fun v => by
        rcases (OmegaV_le_SOV S.Q hsA_Om).1 with ⟨L, hL, hQL⟩; rw [hL]; exact hQL v
      have hsq_eq : C.ρ lam₁ ^ 2 = C.ρ lam₂ ^ 2 := by
        have := congrArg S.Q (congrArg (fun p : Perm V => p e₀) hta_eq)
        change S.Q (fA_ta (lam₁, bNeg1, bSO1) e₀) = S.Q (fA_ta (lam₂, bNeg2, bSO2) (sA e₀)) at this
        rw [hQ_ta lam₁ bNeg1 bSO1 hl1_0, hQ_ta lam₂ bNeg2 bSO2 hl2_0, hQ_sA, S.he0_Q, mul_one, mul_one] at this
        exact this
      have hlam_eq : lam₁ = lam₂ := hsq_inj lam₁ hl1_mem lam₂ hl2_mem hsq_eq
      subst hlam_eq
      let sc : V ≃ₗ[K_Q] V := LinearEquiv.smulOfNeZero K_Q V (C.ρ lam₁) hl1_0
      have heq_b : (if bSO1 then gSO_L.toEquiv else 1) * (if bNeg1 then negIL.toEquiv else 1) =
          (if bSO2 then gSO_L.toEquiv else 1) * (if bNeg2 then negIL.toEquiv else 1) * (sc.toEquiv * sA * sc.toEquiv⁻¹) := by
        have ht1 : fA_ta (lam₁, bNeg1, bSO1) = (if bSO1 then gSO_L.toEquiv else 1) * (if bNeg1 then negIL.toEquiv else 1) * sc.toEquiv := by
          dsimp only [fA_ta]; rw [dif_neg hl1_0]
        have ht2 : fA_ta (lam₁, bNeg2, bSO2) = (if bSO2 then gSO_L.toEquiv else 1) * (if bNeg2 then negIL.toEquiv else 1) * sc.toEquiv := by
          dsimp only [fA_ta]; rw [dif_neg hl1_0]
        rw [ht1, ht2] at hta_eq; have := congrArg (· * sc.toEquiv⁻¹) hta_eq; simpa [mul_assoc] using this
      have hsc_G : sc.toEquiv ∈ GammaOV K_Q V S.Q := ⟨GLV_le_GammaL K_Q V ⟨sc, rfl⟩, RingEquiv.refl K_Q,
        C.ρ lam₁ ^ 2, pow_ne_zero 2 hl1_0, fun a x => sc.map_smul a x, fun v => by
        change S.Q (C.ρ lam₁ • v) = _; rw [QuadraticMap.map_smul, smul_eq_mul, RingEquiv.refl_apply]; ring⟩
      have hs_conj : sc.toEquiv * sA * sc.toEquiv⁻¹ ∈ OmegaV K_Q V S.Q :=
        (c2Orth_normal_GammaOV_OmegaV (by have := S.ha5; omega) S.Q).conj_mem
          ⟨sA, GOV_le_GammaOV S.Q (OmegaV_le_GOV S.Q hsA_Om)⟩ hsA_Om ⟨sc.toEquiv, hsc_G⟩
      have hquot_Om : ((if bSO2 then gSO_L.toEquiv else 1) * (if bNeg2 then negIL.toEquiv else 1))⁻¹ *
          ((if bSO1 then gSO_L.toEquiv else 1) * (if bNeg1 then negIL.toEquiv else 1)) ∈ OmegaV K_Q V S.Q := by
        rw [heq_b, show ((if bSO2 then gSO_L.toEquiv else 1) * (if bNeg2 then negIL.toEquiv else 1))⁻¹ *
            ((if bSO2 then gSO_L.toEquiv else 1) * (if bNeg2 then negIL.toEquiv else 1) *
              (sc.toEquiv * sA * sc.toEquiv⁻¹)) = sc.toEquiv * sA * sc.toEquiv⁻¹ from by group]
        exact hs_conj
      have hSO_prod : ((if bSO2 then gSO_L.toEquiv else 1) * (if bNeg2 then negIL.toEquiv else 1))⁻¹ *
          ((if bSO1 then gSO_L.toEquiv else 1) * (if bNeg1 then negIL.toEquiv else 1)) ∈ SOV K_Q V S.Q :=
        OmegaV_le_SOV S.Q hquot_Om
      let L1 : V ≃ₗ[K_Q] V := (if bNeg1 then negIL else LinearEquiv.refl K_Q V).trans
        (if bSO1 then gSO_L else LinearEquiv.refl K_Q V)
      let L2 : V ≃ₗ[K_Q] V := (if bNeg2 then negIL else LinearEquiv.refl K_Q V).trans
        (if bSO2 then gSO_L else LinearEquiv.refl K_Q V)
      have hL12_eq : (L1.trans L2.symm).toEquiv =
          ((if bSO2 then gSO_L.toEquiv else 1) * (if bNeg2 then negIL.toEquiv else 1))⁻¹ *
          ((if bSO1 then gSO_L.toEquiv else 1) * (if bNeg1 then negIL.toEquiv else 1)) := by
        ext v; cases bSO1 <;> cases bNeg1 <;> cases bSO2 <;> cases bNeg2 <;>
          simp [L1, L2, gSO_L, re0, rw0, negIL]
      have hdet1 : LinearMap.det (L1.trans L2.symm).toLinearMap = 1 :=
        (mem_SLV_iff_det (L1.trans L2.symm)).1 (hL12_eq ▸ hSO_prod).2
      have hdet_g : LinearMap.det gSO_L.toLinearMap = 1 := (mem_SLV_iff_det gSO_L).1 S.hgSO_SO.2
      have hdet_inv : ∀ e : V ≃ₗ[K_Q] V, LinearMap.det e.symm.toLinearMap = (LinearMap.det e.toLinearMap)⁻¹ := fun e => by
        have hm : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext v; simp
        have hd := congrArg LinearMap.det hm; rw [LinearMap.det_comp, LinearMap.det_id] at hd
        exact eq_inv_of_mul_eq_one_left hd
      have hdet_prod : LinearMap.det (L1.trans L2.symm).toLinearMap =
          (if bNeg1 then (-1 : K_Q) else 1) * (if bNeg2 then (-1 : K_Q) else 1) := by
        rw [LinearEquiv.coe_trans, LinearMap.det_comp, hdet_inv,
          LinearEquiv.coe_trans, LinearMap.det_comp, LinearEquiv.coe_trans, LinearMap.det_comp]
        have dSO1 : LinearMap.det (if bSO1 then gSO_L else LinearEquiv.refl K_Q V).toLinearMap = 1 := by
          cases bSO1; simp; exact hdet_g
        have dSO2 : LinearMap.det (if bSO2 then gSO_L else LinearEquiv.refl K_Q V).toLinearMap = 1 := by
          cases bSO2; simp; exact hdet_g
        have dN1 : LinearMap.det (if bNeg1 then negIL else LinearEquiv.refl K_Q V).toLinearMap =
            if bNeg1 then -1 else 1 := by cases bNeg1; simp; exact hneg_det
        have dN2 : LinearMap.det (if bNeg2 then negIL else LinearEquiv.refl K_Q V).toLinearMap =
            if bNeg2 then -1 else 1 := by cases bNeg2; simp; exact hneg_det
        rw [dSO1, dSO2, dN1, dN2]; cases bNeg1 <;> cases bNeg2 <;> norm_num
      have hneg_eq : bNeg1 = bNeg2 := by
        rw [hdet_prod] at hdet1
        cases bNeg1 <;> cases bNeg2
        · rfl
        · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hdet1
          exact S.htwoNe (by
            calc (2 : K_Q) = 1 - (-1) := by ring
              _ = 1 - 1 := by rw [hdet1]
              _ = 0 := sub_self 1)
        · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hdet1
          exact S.htwoNe (by
            calc (2 : K_Q) = 1 - (-1) := by ring
              _ = 1 - 1 := by rw [hdet1]
              _ = 0 := sub_self 1)
        · rfl
      subst hneg_eq
      have hcom_neg : negIL.toEquiv * gSO_L.toEquiv = gSO_L.toEquiv * negIL.toEquiv := Equiv.ext fun v => by
        change -(gSO_L v) = gSO_L (-v); rw [map_neg]
      have hSO_eq : bSO1 = bSO2 := by
        cases bSO1 <;> cases bSO2
        · rfl
        · exfalso; apply S.hgSO_nOm
          have hq' := (OmegaV K_Q V S.Q).inv_mem hquot_Om
          cases bNeg1
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, inv_one] at hq'; exact hq'
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, mul_inv_rev, inv_inv] at hq'
            rw [show negIL.toEquiv⁻¹ * (gSO_L.toEquiv * negIL.toEquiv) = gSO_L.toEquiv from by
              rw [← hcom_neg]; group] at hq'
            exact hq'
        · exfalso; apply S.hgSO_nOm
          cases bNeg1
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, inv_one] at hquot_Om; exact hquot_Om
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at hquot_Om
            rw [show negIL.toEquiv⁻¹ * (gSO_L.toEquiv * negIL.toEquiv) = gSO_L.toEquiv from by
              rw [← hcom_neg]; group] at hquot_Om
            exact hquot_Om
        · rfl
      exact ⟨rfl, Prod.ext rfl (Prod.ext rfl hSO_eq)⟩

private lemma c2CosetsA0?_orth_even {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hLit : PrimitiveLiterature) {ζ : Fin (M.p ^ M.dQ)} (S : C2OrthCosetSetup C ζ) (ha_even : M.a₀ % 2 = 0) :
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
    (∃ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?)) ∧
    (∀ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?) →
      0 < cosetsA0.length ∧ cosetsA0.length ≤ f.natDegree ∧
      (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 ∧
      (∀ c ∈ cosetsA0, c ∈ C.A₀) ∧
      (∀ g ∈ C.A₀, ∃ c ∈ cosetsA0, ∃ s ∈ C.S₀, g = c * s) ∧
      (∀ (i j : Fin cosetsA0.length) s, s ∈ C.S₀ →
        cosetsA0[i.1]'i.2 = cosetsA0[j.1]'j.2 * s → i = j) ∧
      dOrth = S.d0 ∧ gSO? = some S.gSO) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q; let q := M.p ^ M.dQ
  let nzQ := (List.finRange q).filter fun c => c != C.ops.zero
  have hnz_nd : nzQ.Nodup := (List.nodup_finRange q).filter _
  have hnz_ne : ∀ lam ∈ nzQ, C.ρ lam ≠ 0 := fun lam hlam h0 =>
    bne_iff_ne.1 (List.mem_filter.1 hlam).2 (C.ρ.injective (h0.trans C.hT.1.symm))
  have hnz_len : nzQ.length ≤ q := by
    simpa [List.length_finRange] using (List.filter_sublist : List.Sublist nzQ (List.finRange q)).length_le
  let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin q := fun i j => zvecEquivFin M.p M.dQ M.hp (S.Qmat i j)
  let e₀ := vecOf C.ρ (S.es0[0]'(by have := S.he_len; have := S.ha5; omega))
  let w₀ := vecOf C.ρ S.wQ
  let re0 : V ≃ₗ[K_Q] V := reflV S.Q e₀ S.he0_ne
  let rw0 : V ≃ₗ[K_Q] V := reflV S.Q w₀ S.hw0_ne
  let gSO_L : V ≃ₗ[K_Q] V := rw0.trans re0
  let refl := fun (v x : Fin M.a₀ → Fin q) =>
    vSub C.ops x (vScale C.ops (ffDiv C.ops (ffPolarBilin C.ops qMatQ v x) (evalQuadMat C.ops M.a₀ qMatQ v)) v)
  let gSO_A (x : Fin M.a₀ → Fin q) := refl (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)) (refl S.wQ x)
  let aFrobQ (r : ℕ) := basisFrobPow C.ops (ffPolarBilin C.ops qMatQ) S.denoms S.es0
    (C.ops.pow S.d0 ((M.p ^ r - 1) / 2)) (M.p ^ r)
  let scaleEven? (lam : Fin q) : Option ((Fin M.a₀ → Fin q) → (Fin M.a₀ → Fin q)) :=
    if lam == C.ops.one then some id
    else (ffSumSqRep? q C.ops C.ops.one C.ops.one lam).bind fun (a1, b1) =>
      (ffSumSqRep? q C.ops C.ops.one S.d0 lam).map fun (a2, b2) => fun v =>
        let cs := orthoCoords C.ops (ffPolarBilin C.ops qMatQ) S.denoms S.es0 v
        orthoRecon C.ops S.es0 <| (List.range (M.a₀ / 2)).flatMap fun i =>
          let isL := i + 1 == M.a₀ / 2; let d' := if isL then S.d0 else C.ops.one
          let (α, β) := if isL then (a2, b2) else (a1, b1)
          let x := cs.getD (2 * i) C.ops.zero; let y := cs.getD (2 * i + 1) C.ops.zero
          [ffSub C.ops (C.ops.mul α x) (C.ops.mul (C.ops.mul d' β) y), C.ops.add (C.ops.mul β x) (C.ops.mul α y)]
  have hrecon_vec : ∀ v : V, v = ∑ i : Fin M.a₀,
      (QuadraticMap.polarBilin S.Q (vecOf C.ρ (S.es0[i.1]'(by have := S.he_len; omega))) v /
        C.ρ (S.denoms[i.1]'(by rw [S.hd_len]; exact i.2))) • vecOf C.ρ (S.es0[i.1]'(by have := S.he_len; omega)) := fun v => by
    conv_lhs => rw [S.hrecon v]
    exact Fintype.sum_equiv (finCongr (by simp [S.he_len] : (S.es0.map (vecOf C.ρ)).length = M.a₀)) _ _ fun i => by
      have hi : i.1 < M.a₀ := by have := i.2; simp [S.he_len] at this; exact this
      have hdk : (S.denoms.map C.ρ)[i.1]! = C.ρ (S.denoms[i.1]'(by rw [S.hd_len]; exact hi)) := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [S.hd_len, hi]), Option.getD_some]; simp
      simp [List.getElem_map, hdk]
  have hscale_ex : ∀ lam : Fin q,
      ∃ (mFn : (Fin M.a₀ → Fin q) → (Fin M.a₀ → Fin q)) (mL : V ≃ₗ[K_Q] V),
        (C.ρ lam ≠ 0 → scaleEven? lam = some mFn ∧
          (∀ v, vecOf C.ρ (mFn v) = mL (vecOf C.ρ v)) ∧
          (∀ v, S.Q (mL v) = C.ρ lam * S.Q v)) := fun lam => by
    by_cases h1 : lam = C.ops.one
    · subst h1
      refine ⟨id, LinearEquiv.refl K_Q V, fun _ => ⟨by simp [scaleEven?], fun _ => rfl, fun v => by
        rw [C.hT.2.1, one_mul]; rfl⟩⟩
    · by_cases h0 : C.ρ lam = 0
      · exact ⟨id, LinearEquiv.refl K_Q V, fun hn => absurd h0 hn⟩
      · obtain ⟨a1, b1, ha1, hab1⟩ := ffSumSqRep?_exists (a := C.ops.one) (b := C.ops.one)
          C.hdQ1 rfl S.hp2 C.ρ C.hT.2.2.1 C.hT.2.2.2.2.1
          (by rw [C.hT.2.1]; exact one_ne_zero) (by rw [C.hT.2.1]; exact one_ne_zero) lam
        obtain ⟨a2, b2, ha2, hab2⟩ := ffSumSqRep?_exists (a := C.ops.one) (b := S.d0)
          C.hdQ1 rfl S.hp2 C.ρ C.hT.2.2.1 C.hT.2.2.2.2.1
          (by rw [C.hT.2.1]; exact one_ne_zero) S.hd_ne lam
        have h1' : C.ρ a1 ^ 2 + C.ρ b1 ^ 2 = C.ρ lam := by simpa [C.hT.2.1, sq] using hab1
        have h2' : C.ρ a2 ^ 2 + C.ρ S.d0 * C.ρ b2 ^ 2 = C.ρ lam := by simpa [C.hT.2.1, sq] using hab2
        obtain ⟨mL, hmL_vec, hmL_Q⟩ := c2Orth_scaleEven_spec_aux S.hp2 C.ops C.ρ C.hT.1 C.hT.2.1
          C.hT.2.2.1 C.hT.2.2.2.2.1
          (fun x y => by rw [FFOps.sub, C.hT.2.2.1, C.hT.2.2.2.1, sub_eq_add_neg])
          C.hT.2.2.2.1 (fun x hx => C.hT.2.2.2.2.2 x hx)
          S.Q qMatQ S.hB_ff S.es0 S.he_len S.d0 lam a1 b1 a2 b2 S.denoms S.hd_len S.horth_d
          (fun i => S.hQ_last ⟨i.1, by rw [S.he_len]; exact i.2⟩) S.hdne hrecon_vec ha_even h0 h1' h2'
        refine ⟨_, mL, fun _ => ⟨?_, hmL_vec, hmL_Q⟩⟩
        dsimp only [scaleEven?]; rw [ite_eq_right (beq_iff_eq.not.2 h1), ha1, Option.bind_some]; dsimp only
        rw [ha2, Option.map_some]
  let mFnOf lam := (hscale_ex lam).choose
  let mLOf lam := (hscale_ex lam).choose_spec.choose
  have hm_spec : ∀ lam, C.ρ lam ≠ 0 → scaleEven? lam = some (mFnOf lam) ∧
      (∀ v, vecOf C.ρ (mFnOf lam v) = mLOf lam (vecOf C.ρ v)) ∧
      (∀ v, S.Q (mLOf lam v) = C.ρ lam * S.Q v) := fun lam h0 => (hscale_ex lam).choose_spec.choose_spec h0
  have hmActs_some : nzQ.mapM scaleEven? = some (nzQ.map mFnOf) := by
    have hmapM : ∀ (l : List (Fin q)), (∀ x ∈ l, C.ρ x ≠ 0) → l.mapM scaleEven? = some (l.map mFnOf) := by
      intro l hl; induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx := (hm_spec x (hl x List.mem_cons_self)).1
        have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        simp [List.mapM_cons, hx, hxs]
    exact hmapM nzQ hnz_ne
  let ts := nzQ.flatMap fun lam => [(lam, false, false), (lam, true, false), (lam, false, true), (lam, true, true)]
  have hts_nd : ts.Nodup := List.nodup_flatMap.2 ⟨fun lam _ => by simp [List.nodup_cons],
    hnz_nd.imp fun {l₁ l₂} hne p hp1 hp2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl | rfl <;> rcases hp2 with h | h | h | h <;> cases h <;> exact hne rfl⟩
  have hts_len : ts.length ≤ 4 * q := by
    rw [List.length_flatMap]; simp only [List.length_cons, List.length_nil]
    calc (nzQ.map fun _ => 4).sum = nzQ.length * 4 := by simp [List.sum_replicate, smul_eq_mul]
      _ ≤ q * 4 := Nat.mul_le_mul_right 4 hnz_len
      _ = 4 * q := Nat.mul_comm _ _
  let taFn (t : Fin q × Bool × Bool) (v : Fin M.a₀ → Fin q) : Fin M.a₀ → Fin q :=
    let s := mFnOf t.1 v
    let s1 := if t.2.1 then refl (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)) s else s
    if t.2.2 then gSO_A s1 else s1
  let fA_ta (t : Fin q × Bool × Bool) : Perm V :=
    if _ : C.ρ t.1 = 0 then 1 else
      (if t.2.2 then gSO_L.toEquiv else 1) * (if t.2.1 then re0.toEquiv else 1) * (mLOf t.1).toEquiv
  have hTa_add : ∀ t u v, fA_ta t (u + v) = fA_ta t u + fA_ta t v := fun t u v => by
    dsimp only [fA_ta]; split_ifs with h0 hg hr <;> simp [Perm.mul_apply, map_add]
  have hTa_smul : ∀ t (c : K_Q) u, fA_ta t (c • u) = c • fA_ta t u := fun t c u => by
    dsimp only [fA_ta]; split_ifs with h0 hg hr <;> simp [Perm.mul_apply, map_smul]
  have hre0_det : LinearMap.det re0.toLinearMap = -1 := reflV_det S.Q S.htwoNe e₀ S.he0_ne
  have hre0_G : re0.toEquiv ∈ GOV K_Q V S.Q := ⟨re0, rfl, fun v => reflV_Q S.Q e₀ S.he0_ne v⟩
  have hre0_nSO : re0.toEquiv ∉ SOV K_Q V S.Q := fun hSO => by
    have := (mem_SLV_iff_det re0).1 hSO.2
    rw [hre0_det] at this
    exact S.htwoNe (by
      calc (2 : K_Q) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [this]
        _ = 0 := sub_self 1)
  have hTa_gam : ∀ t ∈ ts, C.inGammaX (fA_ta t) := fun ⟨lam, bRe, bSO⟩ hmem => by
    have hlam : lam ∈ nzQ := by
      rcases List.mem_flatMap.1 hmem with ⟨l', hl', hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> cases h <;> exact hl'
    have h0 := hnz_ne lam hlam
    simp only [C2Ctx.inGammaX, S.hxt]; refine ⟨S.Qmat, S.hQ_some, S.Q, S.hQnd, S.hQeq, ?_⟩
    dsimp only [fA_ta]; rw [dif_neg h0]
    have hm_G : (mLOf lam).toEquiv ∈ GammaOV K_Q V S.Q :=
      ⟨GLV_le_GammaL K_Q V ⟨mLOf lam, rfl⟩, RingEquiv.refl K_Q, C.ρ lam, h0,
        fun a x => (mLOf lam).map_smul a x, fun v => (hm_spec lam h0).2.2 v⟩
    exact (GammaOV K_Q V S.Q).mul_mem ((GammaOV K_Q V S.Q).mul_mem
      (by cases bSO; exact (GammaOV K_Q V S.Q).one_mem; exact GOV_le_GammaOV S.Q S.hgSO_SO.1)
      (by cases bRe; exact (GammaOV K_Q V S.Q).one_mem; exact GOV_le_GammaOV S.Q hre0_G)) hm_G
  have hTa_eq : ∀ t ∈ ts, ∀ u i, C.ρ (taFn t u i) = fA_ta t (vecOf C.ρ u) i := fun ⟨lam, bRe, bSO⟩ hmem u i => by
    have hlam : lam ∈ nzQ := by
      rcases List.mem_flatMap.1 hmem with ⟨l', hl', hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> cases h <;> exact hl'
    have h0 := hnz_ne lam hlam
    dsimp only [taFn, fA_ta]; rw [dif_neg h0]
    have hrefl_vec : ∀ (a : Fin M.a₀ → Fin q) (ha : S.Q (vecOf C.ρ a) ≠ 0) (x : Fin M.a₀ → Fin q),
        vecOf C.ρ (refl a x) = reflV S.Q (vecOf C.ρ a) ha (vecOf C.ρ x) := fun a ha x => by
      dsimp only [refl]
      rw [vecOf_vSub C.ρ C.hT.1 C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1,
        ffDiv_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1 (by rw [S.hQ_ff]; exact ha), S.hQ_ff, S.hB_ff]; rfl
    have hm_vec := (hm_spec lam h0).2.1 u
    have hs1_vec : vecOf C.ρ (if bRe then refl (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)) (mFnOf lam u) else mFnOf lam u) =
        ((if bRe then re0.toEquiv else 1) * (mLOf lam).toEquiv) (vecOf C.ρ u) := by
      cases bRe
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact hm_vec
      · simp only [↓reduceIte, Perm.mul_apply]; rw [hrefl_vec _ S.he0_ne, hm_vec]; rfl
    cases bSO
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact congrFun hs1_vec i
    · simp only [↓reduceIte, Perm.mul_apply]
      change vecOf C.ρ (refl _ (refl S.wQ _) ) i = _
      rw [hrefl_vec _ S.he0_ne, hrefl_vec _ S.hw0_ne, hs1_vec]; rfl
  have hcomb := c2Combine_spec C ts taFn fA_ta hTa_add hTa_smul hTa_gam hTa_eq
    aFrobQ S.aFrob S.hFrob_add S.hFrob_smul S.hFrob_gam S.hFrob_eq
  have haActs_eq : ts.map taFn = (nzQ.map mFnOf).flatMap fun m =>
      [m, fun v => refl (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)) (m v),
        fun v => gSO_A (m v), fun v => gSO_A (refl (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)) (m v))] := by
    simp only [ts, List.map_flatMap, List.flatMap_map, List.map_cons, List.map_nil]; rfl
  have hcos_eq : ∀ pglB, c2CosetsA0? C.eT M C.ops pglB ζ =
      (((List.range M.dQ).flatMap fun r => (ts.map taFn).flatMap fun ta =>
          pglB.map fun lb => (r, ta, lb)).mapM
        fun x => c2TensorPerm? C.eT M C.ops (fun v => aFrobQ x.1 (x.2.1 v)) x.2.2).map
        fun cs => (cs, S.d0, some S.gSO) := fun pglB => by
    dsimp only [c2CosetsA0?]; rw [S.hxt, S.hQ_some, Option.bind_some, S.hδ_some, Option.bind_some, S.hes0_some, Option.bind_some]
    change (((allVecsListQ (List.finRange q) M.a₀).find? _).bind fun w => _) = _
    rw [S.hwQ_some, Option.bind_some]; dsimp only; rw [S.he0Q_hd]
    change ((c2TensorPerm? C.eT M C.ops gSO_A (idMatQ C.ops M.b)).bind fun g => _) = _
    rw [show c2TensorPerm? C.eT M C.ops gSO_A (idMatQ C.ops M.b) = some S.gSO from S.hgSO_some,
      Option.bind_some, ite_eq_right (by simp [ha_even]), ← S.hdenoms_def]
    have hbind_eq : ∀ {α β} {o1 o2 : Option α} (h : o1 = o2) (f : α → Option β), o1.bind f = o2.bind f :=
      fun h _ => h ▸ rfl
    refine (hbind_eq hmActs_some _).trans ?_
    rw [Option.bind_some]
    have hta_flat : (nzQ.map mFnOf).flatMap (fun m =>
        [m, fun v => refl (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)) (m v),
          fun v => gSO_A (m v),
          fun v => gSO_A (refl (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)) (m v))]) =
        ts.map taFn := haActs_eq.symm
    have hfrob_fn : (fun x : ℕ × ((Fin M.a₀ → Fin q) → (Fin M.a₀ → Fin q)) × (Fin M.b → Fin M.b → Fin q) =>
        c2TensorPerm? C.eT M C.ops (fun v => basisFrobPow C.ops (ffPolarBilin C.ops qMatQ) S.denoms
          S.es0 (C.ops.pow S.d0 ((M.p ^ x.1 - 1) / 2)) (M.p ^ x.1) (x.2.1 v)) x.2.2) =
        (fun x => c2TensorPerm? C.eT M C.ops (fun v => aFrobQ x.1 (x.2.1 v)) x.2.2) := rfl
    rw [hta_flat, hfrob_fn]
  obtain ⟨cs0, hcs0⟩ := hcomb.1
  refine ⟨⟨cs0, S.d0, some S.gSO, by rw [hcos_eq, hcs0]; rfl⟩, fun cosetsA0 dOrth gSO? hc => ?_⟩
  rw [hcos_eq] at hc
  let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
  cases hcomb_v : (((List.range M.dQ).flatMap fun r => (ts.map taFn).flatMap fun ta =>
      pglB.map fun lb => (r, ta, lb)).mapM
    fun x => c2TensorPerm? C.eT M C.ops (fun v => aFrobQ x.1 (x.2.1 v)) x.2.2) with
  | none => rw [hcomb_v] at hc; cases hc
  | some cs =>
    rw [hcomb_v, Option.map_some, Option.some.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hc
    obtain ⟨hlen, hA0, hcov_sp, huniq_sp⟩ := hcomb.2 cs hcomb_v
    obtain ⟨lb1, hlb1, hlb1_eq⟩ := c2PglB_exists_one C
    have h1_nz : C.ops.one ∈ nzQ := List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 C.h01.symm⟩
    have h10_ts : (C.ops.one, false, false) ∈ ts := List.mem_flatMap.2 ⟨C.ops.one, h1_nz, List.mem_cons_self⟩
    have hm1_eq : (mLOf C.ops.one).toEquiv = 1 := Equiv.ext fun u => by
      have h0 : C.ρ C.ops.one ≠ 0 := by rw [C.hT.2.1]; exact one_ne_zero
      obtain ⟨hs1, hvec1, _⟩ := hm_spec C.ops.one h0
      have hmfn : mFnOf C.ops.one = id := Option.some.inj (hs1.symm.trans (by simp [scaleEven?]))
      let uQ : Fin M.a₀ → Fin q := fun i => C.ρ.symm (u i)
      have hu : vecOf C.ρ uQ = u := funext fun i => C.ρ.apply_symm_apply _
      have hv := hvec1 uQ; rw [hmfn, id_eq, hu] at hv; exact hv.symm
    have h1_mem : (1 : Perm (Fin f.natDegree)) ∈ cs := by
      obtain ⟨c1, hc1_mem, Bmat1, fB1, hLB1, hfB1, htmul1⟩ := hcov_sp 0 (C.ops.one, false, false) lb1 C.hdQ1 h10_ts hlb1
      have hB1_eq : Bmat1 = fun m' m => if m' = m then 1 else 0 := funext fun m' => funext fun m =>
        (RingHom.injective (@algebraMap (GaloisField M.p M.f₀) K_Q _ _ C.alg)) (by rw [← hLB1, hlb1_eq])
      refine (c2Coset_eq_of_tensor C (hA0 c1 hc1_mem) C.A₀.one_mem fun x u w hx => ?_) ▸ hc1_mem
      rw [htmul1 x u w hx]
      have hfB1_w : fB1 w = w := funext fun m' => by simp [hfB1, hB1_eq]
      have hfA1_u : (S.aFrob 0 * fA_ta (C.ops.one, false, false)) u = u := by
        have ha0_f : S.aFrob 0 u = u := by rw [S.hFrob_zero, Perm.one_apply]
        have hta1 : fA_ta (C.ops.one, false, false) u = u := by
          dsimp only [fA_ta]; rw [dif_neg (by rw [C.hT.2.1]; exact one_ne_zero)]
          simp [hm1_eq]
        rw [Perm.mul_apply, hta1, ha0_f]
      rw [hfB1_w, hfA1_u, Perm.one_apply, ← hx]
    have hpos : 0 < cs.length := List.length_pos_of_mem h1_mem
    have hlen_le : cs.length ≤ f.natDegree := hlen.symm ▸ c2Cosets_len_bound C hts_len
    refine ⟨hpos, hlen_le, h1_mem, hA0, fun g hg => ?_, ?_, rfl, rfl⟩
    · -- Cover
      obtain ⟨r, cB, lb, hlb, Bmat, fB, fA', hr, hfA_add, hfA_smul, hfA_gam, hLB, hfB, htmul_g⟩ :=
        c2Coset_split_of_A0 C hg
      obtain ⟨L_fA, cg', hcg'0, hL_eq, hQ_LfA⟩ := c2Orth_frob_split_aux C S hr hfA_add hfA_smul hfA_gam
      let lam : Fin q := C.ρ.symm cg'
      have hlam_mem : lam ∈ nzQ := List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 fun h =>
        hcg'0 (by have h' : C.ρ.symm cg' = C.ops.zero := h; rw [← C.ρ.apply_symm_apply cg', h', C.hT.1])⟩
      have hlam0 : C.ρ lam ≠ 0 := hnz_ne lam hlam_mem
      have hlam_eq : C.ρ lam = cg' := C.ρ.apply_symm_apply cg'
      let mL := mLOf lam
      have hmL_Q : ∀ v, S.Q (mL v) = cg' * S.Q v := fun v => by rw [← hlam_eq]; exact (hm_spec lam hlam0).2.2 v
      have hmL_G : mL.toEquiv ∈ GammaOV K_Q V S.Q := ⟨GLV_le_GammaL K_Q V ⟨mL, rfl⟩, RingEquiv.refl K_Q,
        cg', hcg'0, fun a x => mL.map_smul a x, hmL_Q⟩
      let hV : Perm V := L_fA.toEquiv * mL.toEquiv⁻¹
      have hhV_G : hV ∈ GOV K_Q V S.Q := by
        refine ⟨mL.symm.trans L_fA, by ext u; rfl, fun v => ?_⟩
        change S.Q (L_fA (mL.symm v)) = S.Q v
        rw [hQ_LfA]; have hv := hmL_Q (mL.symm v); rw [mL.apply_symm_apply] at hv
        rw [← hv]
      obtain ⟨_, _, _, _, _, hodd⟩ := hLit.classicalPolarTrans.2 M.p M.dQ M.a₀ S.Q C.hdQ1 S.ha5 S.hQnd
      obtain ⟨hidx_GS, hidx_SO, _⟩ := hodd S.hp2
      have cover_from : ∀ (bRe bSO : Bool) (sA' : Perm V), sA' ∈ OmegaV K_Q V S.Q →
          hV = (if bSO then gSO_L.toEquiv else 1) * (if bRe then re0.toEquiv else 1) * sA' →
          ∃ c ∈ cs, ∃ s ∈ C.S₀, g = c * s := fun bRe bSO sA' hsA' hdecomp => by
        let sA : Perm V := mL.toEquiv⁻¹ * sA' * mL.toEquiv
        have hsA_Om : sA ∈ OmegaV K_Q V S.Q := by
          have := (c2Orth_normal_GammaOV_OmegaV (by have := S.ha5; omega) S.Q).conj_mem
            ⟨sA', GOV_le_GammaOV S.Q (OmegaV_le_GOV S.Q hsA')⟩ hsA'
            ⟨mL.toEquiv⁻¹, (GammaOV K_Q V S.Q).inv_mem hmL_G⟩
          simpa [sA, mul_assoc] using Subgroup.mem_subgroupOf.1 this
        have hsA_X : sA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by rw [S.hOm]; exact hsA_Om
        have hmem_ts : (lam, bRe, bSO) ∈ ts := List.mem_flatMap.2 ⟨lam, hlam_mem, by
          cases bRe <;> cases bSO <;> simp⟩
        obtain ⟨c0, hc0_mem, Bmat0, fB0, hLB0, hfB0, htmul_c⟩ := hcov_sp r (lam, bRe, bSO) lb hr hmem_ts hlb
        refine ⟨c0, hc0_mem, c2Coset_cover_of_decomp C hg (hA0 c0 hc0_mem) hsA_X hLB hLB0 hfB hfB0 ?_ htmul_g htmul_c⟩
        have hfA_eq : fA_ta (lam, bRe, bSO) =
            (if bSO then gSO_L.toEquiv else 1) * (if bRe then re0.toEquiv else 1) * mL.toEquiv := by
          dsimp only [fA_ta]; rw [dif_neg hlam0]
        rw [hfA_eq]; change S.aFrob r * ((if bSO then gSO_L.toEquiv else 1) * (if bRe then re0.toEquiv else 1) * mL.toEquiv) *
          (mL.toEquiv⁻¹ * sA' * mL.toEquiv) = fA'
        have hL_hV : L_fA.toEquiv = hV * mL.toEquiv := by simp [hV]
        rw [show S.aFrob r * ((if bSO then gSO_L.toEquiv else 1) * (if bRe then re0.toEquiv else 1) * mL.toEquiv) *
              (mL.toEquiv⁻¹ * sA' * mL.toEquiv) =
            S.aFrob r * (((if bSO then gSO_L.toEquiv else 1) * (if bRe then re0.toEquiv else 1) * sA') * mL.toEquiv) from by group]
        rw [← hdecomp, ← hL_hV, hL_eq]; simp
      by_cases hhV_SO : hV ∈ SOV K_Q V S.Q
      · rcases subgroup_index_two_cosets (OmegaV_le_SOV S.Q) hidx_SO S.hgSO_SO S.hgSO_nOm hV hhV_SO with hOm | ⟨sV, hsV, hs_eq⟩
        · exact cover_from false false hV hOm (by simp)
        · have hg_eq : (reflV S.Q (vecOf C.ρ S.wQ) S.hw0_ne).trans
              (reflV S.Q (vecOf C.ρ (S.es0[0]'(by have := S.he_len; have := S.ha5; omega))) S.he0_ne) = gSO_L := rfl
          rw [hg_eq] at hs_eq; exact cover_from false true sV hsV (by simp [hs_eq])
      · have hre_inv : re0.toEquiv⁻¹ = re0.toEquiv := Equiv.ext fun _ => rfl
        have hu1_SO : re0.toEquiv⁻¹ * hV ∈ SOV K_Q V S.Q := by
          rcases subgroup_index_two_cosets (inf_le_left : SOV K_Q V S.Q ≤ GOV K_Q V S.Q) hidx_GS hre0_G hre0_nSO hV hhV_G with h | ⟨u, hu, heq⟩
          · exact absurd h hhV_SO
          · rw [heq, ← mul_assoc, inv_mul_cancel, one_mul]; exact hu
        have hu2_SO : (gSO_L.toEquiv * re0.toEquiv)⁻¹ * hV ∈ SOV K_Q V S.Q := by
          have hgSO_inv_SO : gSO_L.toEquiv⁻¹ ∈ SOV K_Q V S.Q := (SOV K_Q V S.Q).inv_mem S.hgSO_SO
          have hconj_SO : re0.toEquiv⁻¹ * gSO_L.toEquiv⁻¹ * re0.toEquiv ∈ SOV K_Q V S.Q := by
            have hL : re0.toEquiv⁻¹ * gSO_L.toEquiv⁻¹ * re0.toEquiv ∈ GOV K_Q V S.Q :=
              (GOV K_Q V S.Q).mul_mem ((GOV K_Q V S.Q).mul_mem ((GOV K_Q V S.Q).inv_mem hre0_G)
                ((GOV K_Q V S.Q).inv_mem S.hgSO_SO.1)) hre0_G
            refine ⟨hL, (mem_SLV_iff_det (re0.trans (gSO_L.symm.trans re0.symm))).2 ?_⟩
            rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.det_comp, LinearMap.det_comp]
            have d_so : LinearMap.det gSO_L.symm.toLinearMap = 1 := by
              have h1 := (mem_SLV_iff_det gSO_L).1 S.hgSO_SO.2
              have hm : gSO_L.symm.toLinearMap.comp gSO_L.toLinearMap = LinearMap.id := by ext v; simp
              have hd := congrArg LinearMap.det hm; rw [LinearMap.det_comp, h1, mul_one, LinearMap.det_id] at hd; exact hd
            rw [hre0_det, d_so, mul_one, show LinearMap.det re0.symm.toLinearMap = -1 from by
              have hm : re0.symm.toLinearMap.comp re0.toLinearMap = LinearMap.id := by ext v; simp
              have hd := congrArg LinearMap.det hm; rw [LinearMap.det_comp, hre0_det, LinearMap.det_id] at hd
              exact (eq_inv_of_mul_eq_one_left hd).trans (by simp)]
            ring
          have hprod_eq : (gSO_L.toEquiv * re0.toEquiv)⁻¹ * hV =
              (re0.toEquiv⁻¹ * gSO_L.toEquiv⁻¹ * re0.toEquiv) * (re0.toEquiv⁻¹ * hV) := by group
          rw [hprod_eq]; exact (SOV K_Q V S.Q).mul_mem hconj_SO hu1_SO
        by_cases hu1_Om : re0.toEquiv⁻¹ * hV ∈ OmegaV K_Q V S.Q
        · exact cover_from true false (re0.toEquiv⁻¹ * hV) hu1_Om (by simp)
        · have hu2_Om : (gSO_L.toEquiv * re0.toEquiv)⁻¹ * hV ∈ OmegaV K_Q V S.Q := by
            rcases subgroup_index_two_cosets (OmegaV_le_SOV S.Q) hidx_SO
                hu1_SO hu1_Om ((gSO_L.toEquiv * re0.toEquiv)⁻¹ * hV) hu2_SO with h | ⟨s, hs, hs_eq⟩
            · exact h
            · exfalso
              have h1 : (re0.toEquiv⁻¹ * hV)⁻¹ * ((gSO_L.toEquiv * re0.toEquiv)⁻¹ * hV) = s := by
                rw [hs_eq]; group
              have h2 : (re0.toEquiv⁻¹ * hV)⁻¹ * ((gSO_L.toEquiv * re0.toEquiv)⁻¹ * hV) = hV⁻¹ * gSO_L.toEquiv⁻¹ * hV := by group
              have h3 : hV⁻¹ * gSO_L.toEquiv⁻¹ * hV = s := h2.symm.trans h1
              have h4 := (c2Orth_normal_GammaOV_OmegaV (by have := S.ha5; omega) S.Q).conj_mem
                ⟨s, GOV_le_GammaOV S.Q (OmegaV_le_GOV S.Q hs)⟩ hs ⟨hV, GOV_le_GammaOV S.Q hhV_G⟩
              have h4' : hV * s * hV⁻¹ ∈ OmegaV K_Q V S.Q := Subgroup.mem_subgroupOf.1 h4
              have h5 : hV * (hV⁻¹ * gSO_L.toEquiv⁻¹ * hV) * hV⁻¹ = gSO_L.toEquiv⁻¹ := by group
              rw [← h3, h5] at h4'
              exact S.hgSO_nOm (by change gSO_L.toEquiv ∈ OmegaV K_Q V S.Q; exact (OmegaV K_Q V S.Q).inv_mem h4')
          exact cover_from true true ((gSO_L.toEquiv * re0.toEquiv)⁻¹ * hV) hu2_Om (by simp; group)
    · -- Uniqueness
      refine huniq_sp hts_nd fun r₁ hr1 ⟨lam₁, bRe1, bSO1⟩ hj1 r₂ hr2 ⟨lam₂, bRe2, bSO2⟩ hj2 sA hsA_X heq => ?_
      obtain ⟨sAL, hsAL⟩ := c2XToS0Hom_linear C ⟨sA, hsA_X⟩; change sAL.toEquiv = sA at hsAL
      have hsA_smul : ∀ (a : K_Q) u, sA (a • u) = a • sA u := by rw [← hsAL]; exact sAL.map_smul
      have hr_eq : r₁ = r₂ := c2Frob_eq_of_semilin C hr1 hr2
        (fun a u => by simp [Perm.mul_apply, hTa_smul, S.hFrob_smul])
        (fun a u => by simp [Perm.mul_apply, hsA_smul, hTa_smul, S.hFrob_smul])
        (by
          have hs0 : sA 0 = 0 := by rw [← hsAL]; simp
          have ht0 : fA_ta (lam₂, bRe2, bSO2) 0 = 0 := c2_map_zero_of_add (hTa_add (lam₂, bRe2, bSO2))
          have hf0 : S.aFrob r₂ 0 = 0 := c2_map_zero_of_add (S.hFrob_add r₂)
          simp [Perm.mul_apply, hs0, ht0, hf0]) heq
      subst hr_eq
      have hta_eq : fA_ta (lam₁, bRe1, bSO1) = fA_ta (lam₂, bRe2, bSO2) * sA := mul_left_cancel (a := S.aFrob r₁) (by
        simpa [mul_assoc] using heq)
      have get_lam : ∀ lam b1 b2, (lam, b1, b2) ∈ ts → lam ∈ nzQ := fun lam b1 b2 hmem => by
        rcases List.mem_flatMap.1 hmem with ⟨l', hl', hm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h <;> cases h <;> exact hl'
      have hl1_mem := get_lam lam₁ bRe1 bSO1 hj1; have hl2_mem := get_lam lam₂ bRe2 bSO2 hj2
      have hl1_0 := hnz_ne lam₁ hl1_mem; have hl2_0 := hnz_ne lam₂ hl2_mem
      have hsA_Om : sA ∈ OmegaV K_Q V S.Q := by rw [← S.hOm]; exact hsA_X
      have hQ_ta : ∀ lam b1 b2 (h0 : C.ρ lam ≠ 0) v, S.Q (fA_ta (lam, b1, b2) v) = C.ρ lam * S.Q v := fun lam b1 b2 h0 v => by
        dsimp only [fA_ta]; rw [dif_neg h0]
        have hQ_gSO : ∀ y, S.Q ((if b2 then gSO_L.toEquiv else 1) y) = S.Q y := fun y => by
          cases b2; rfl; change S.Q (re0 (rw0 y)) = S.Q y; rw [reflV_Q, reflV_Q]
        have hQ_re0 : ∀ y, S.Q ((if b1 then re0.toEquiv else 1) y) = S.Q y := fun y => by
          cases b1; rfl; exact reflV_Q S.Q e₀ S.he0_ne y
        simp only [Perm.mul_apply, hQ_gSO, hQ_re0]; exact (hm_spec lam h0).2.2 v
      have hQ_sA : ∀ v, S.Q (sA v) = S.Q v := fun v => by
        rcases (OmegaV_le_SOV S.Q hsA_Om).1 with ⟨L, hL, hQL⟩; rw [hL]; exact hQL v
      have hlam_eq : lam₁ = lam₂ := C.ρ.injective (by
        have := congrArg S.Q (congrArg (fun p : Perm V => p e₀) hta_eq)
        change S.Q (fA_ta (lam₁, bRe1, bSO1) e₀) = S.Q (fA_ta (lam₂, bRe2, bSO2) (sA e₀)) at this
        rw [hQ_ta lam₁ bRe1 bSO1 hl1_0, hQ_ta lam₂ bRe2 bSO2 hl2_0, hQ_sA, S.he0_Q, mul_one, mul_one] at this
        exact this)
      subst hlam_eq
      let mL := mLOf lam₁
      have hmL_G : mL.toEquiv ∈ GammaOV K_Q V S.Q := ⟨GLV_le_GammaL K_Q V ⟨mL, rfl⟩, RingEquiv.refl K_Q,
        C.ρ lam₁, hl1_0, fun a x => mL.map_smul a x, (hm_spec lam₁ hl1_0).2.2⟩
      have heq_b : (if bSO1 then gSO_L.toEquiv else 1) * (if bRe1 then re0.toEquiv else 1) =
          (if bSO2 then gSO_L.toEquiv else 1) * (if bRe2 then re0.toEquiv else 1) * (mL.toEquiv * sA * mL.toEquiv⁻¹) := by
        have ht1 : fA_ta (lam₁, bRe1, bSO1) = (if bSO1 then gSO_L.toEquiv else 1) * (if bRe1 then re0.toEquiv else 1) * mL.toEquiv := by
          dsimp only [fA_ta]; rw [dif_neg hl1_0]
        have ht2 : fA_ta (lam₁, bRe2, bSO2) = (if bSO2 then gSO_L.toEquiv else 1) * (if bRe2 then re0.toEquiv else 1) * mL.toEquiv := by
          dsimp only [fA_ta]; rw [dif_neg hl1_0]
        rw [ht1, ht2] at hta_eq; have := congrArg (· * mL.toEquiv⁻¹) hta_eq; simpa [mul_assoc] using this
      have hs_conj : mL.toEquiv * sA * mL.toEquiv⁻¹ ∈ OmegaV K_Q V S.Q :=
        (c2Orth_normal_GammaOV_OmegaV (by have := S.ha5; omega) S.Q).conj_mem
          ⟨sA, GOV_le_GammaOV S.Q (OmegaV_le_GOV S.Q hsA_Om)⟩ hsA_Om ⟨mL.toEquiv, hmL_G⟩
      have hquot_Om : ((if bSO2 then gSO_L.toEquiv else 1) * (if bRe2 then re0.toEquiv else 1))⁻¹ *
          ((if bSO1 then gSO_L.toEquiv else 1) * (if bRe1 then re0.toEquiv else 1)) ∈ OmegaV K_Q V S.Q := by
        rw [heq_b, show ((if bSO2 then gSO_L.toEquiv else 1) * (if bRe2 then re0.toEquiv else 1))⁻¹ *
            ((if bSO2 then gSO_L.toEquiv else 1) * (if bRe2 then re0.toEquiv else 1) *
              (mL.toEquiv * sA * mL.toEquiv⁻¹)) = mL.toEquiv * sA * mL.toEquiv⁻¹ from by group]
        exact hs_conj
      let L1 : V ≃ₗ[K_Q] V := (if bRe1 then re0 else LinearEquiv.refl K_Q V).trans
        (if bSO1 then gSO_L else LinearEquiv.refl K_Q V)
      let L2 : V ≃ₗ[K_Q] V := (if bRe2 then re0 else LinearEquiv.refl K_Q V).trans
        (if bSO2 then gSO_L else LinearEquiv.refl K_Q V)
      have hL12_eq : (L1.trans L2.symm).toEquiv =
          ((if bSO2 then gSO_L.toEquiv else 1) * (if bRe2 then re0.toEquiv else 1))⁻¹ *
          ((if bSO1 then gSO_L.toEquiv else 1) * (if bRe1 then re0.toEquiv else 1)) := by
        ext v; cases bSO1 <;> cases bRe1 <;> cases bSO2 <;> cases bRe2 <;>
          simp [L1, L2, gSO_L, re0, rw0]
      have hdet1 : LinearMap.det (L1.trans L2.symm).toLinearMap = 1 :=
        (mem_SLV_iff_det (L1.trans L2.symm)).1 (OmegaV_le_SOV S.Q (hL12_eq ▸ hquot_Om)).2
      have hdet_g : LinearMap.det gSO_L.toLinearMap = 1 := (mem_SLV_iff_det gSO_L).1 S.hgSO_SO.2
      have hdet_inv : ∀ e : V ≃ₗ[K_Q] V, LinearMap.det e.symm.toLinearMap = (LinearMap.det e.toLinearMap)⁻¹ := fun e => by
        have hm : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext v; simp
        have hd := congrArg LinearMap.det hm; rw [LinearMap.det_comp, LinearMap.det_id] at hd
        exact eq_inv_of_mul_eq_one_left hd
      have hdet_prod : LinearMap.det (L1.trans L2.symm).toLinearMap =
          (if bRe1 then (-1 : K_Q) else 1) * (if bRe2 then (-1 : K_Q) else 1) := by
        rw [LinearEquiv.coe_trans, LinearMap.det_comp, hdet_inv,
          LinearEquiv.coe_trans, LinearMap.det_comp, LinearEquiv.coe_trans, LinearMap.det_comp]
        have dSO1 : LinearMap.det (if bSO1 then gSO_L else LinearEquiv.refl K_Q V).toLinearMap = 1 := by
          cases bSO1; simp; exact hdet_g
        have dSO2 : LinearMap.det (if bSO2 then gSO_L else LinearEquiv.refl K_Q V).toLinearMap = 1 := by
          cases bSO2; simp; exact hdet_g
        have dR1 : LinearMap.det (if bRe1 then re0 else LinearEquiv.refl K_Q V).toLinearMap =
            if bRe1 then -1 else 1 := by cases bRe1; simp; exact hre0_det
        have dR2 : LinearMap.det (if bRe2 then re0 else LinearEquiv.refl K_Q V).toLinearMap =
            if bRe2 then -1 else 1 := by cases bRe2; simp; exact hre0_det
        rw [dSO1, dSO2, dR1, dR2]; cases bRe1 <;> cases bRe2 <;> norm_num
      have hre_eq : bRe1 = bRe2 := by
        rw [hdet_prod] at hdet1
        cases bRe1 <;> cases bRe2
        · rfl
        · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hdet1
          exact S.htwoNe (by
            calc (2 : K_Q) = 1 - (-1) := by ring
              _ = 1 - 1 := by rw [hdet1]
              _ = 0 := sub_self 1)
        · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hdet1
          exact S.htwoNe (by
            calc (2 : K_Q) = 1 - (-1) := by ring
              _ = 1 - 1 := by rw [hdet1]
              _ = 0 := sub_self 1)
        · rfl
      subst hre_eq
      have hSO_eq : bSO1 = bSO2 := by
        have hpure : (if bSO2 then gSO_L.toEquiv else 1)⁻¹ * (if bSO1 then gSO_L.toEquiv else 1) ∈ OmegaV K_Q V S.Q := by
          have h1 : (if bRe1 then re0.toEquiv else 1) *
              (((if bSO2 then gSO_L.toEquiv else 1) * (if bRe1 then re0.toEquiv else 1))⁻¹ *
                ((if bSO1 then gSO_L.toEquiv else 1) * (if bRe1 then re0.toEquiv else 1))) *
              (if bRe1 then re0.toEquiv else 1)⁻¹ =
              (if bSO2 then gSO_L.toEquiv else 1)⁻¹ * (if bSO1 then gSO_L.toEquiv else 1) := by
            group
          have h2 := (c2Orth_normal_GammaOV_OmegaV (by have := S.ha5; omega) S.Q).conj_mem
            ⟨_, GOV_le_GammaOV S.Q (OmegaV_le_GOV S.Q hquot_Om)⟩ hquot_Om
            ⟨(if bRe1 then re0.toEquiv else 1), by cases bRe1; exact (GammaOV K_Q V S.Q).one_mem; exact GOV_le_GammaOV S.Q hre0_G⟩
          exact h1 ▸ Subgroup.mem_subgroupOf.1 h2
        cases bSO1 <;> cases bSO2
        · rfl
        · exfalso; apply S.hgSO_nOm
          have h' : gSO_L.toEquiv⁻¹ ∈ OmegaV K_Q V S.Q := by simpa using hpure
          change gSO_L.toEquiv ∈ OmegaV K_Q V S.Q
          exact inv_inv gSO_L.toEquiv ▸ (OmegaV K_Q V S.Q).inv_mem h'
        · exfalso; apply S.hgSO_nOm; simpa using hpure
        · rfl
      exact ⟨rfl, Prod.ext rfl (Prod.ext rfl hSO_eq)⟩

lemma c2CosetsA0?_orth {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hLit : PrimitiveLiterature) (hp2 : M.p ≠ 2) (hxt : M.polar.xType = .orth)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x) :
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
    (∃ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?)) ∧
    (∀ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?) →
      0 < cosetsA0.length ∧ cosetsA0.length ≤ f.natDegree ∧
      (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 ∧
      (∀ c ∈ cosetsA0, c ∈ C.A₀) ∧
      (∀ g ∈ C.A₀, ∃ c ∈ cosetsA0, ∃ s ∈ C.S₀, g = c * s) ∧
      (∀ (i j : Fin cosetsA0.length) s, s ∈ C.S₀ →
        cosetsA0[i.1]'i.2 = cosetsA0[j.1]'j.2 * s → i = j) ∧
      (∀ Qmat Q, M.polar.omegaQ = some Qmat → (QuadraticMap.polarBilin Q).Nondegenerate →
        (∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) →
        (letI := C.hpF
         ((scalarHom (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) (-1) :
           GammaL (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)) :
           Perm (Fin M.a₀ → GaloisField M.p M.dQ)) ∈
           OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q ↔
         M.a₀ % 2 = 0 ∧ dOrth = C.ops.one)) ∧
      ∃ gSO, gSO? = some gSO ∧ gSO ∈ C.A₀ ∧ gSO ∉ C.S₀ ∧
        ∃ Qmat, ∃ Q, ∃ e₀ : Fin M.a₀ → GaloisField M.p M.dQ, ∃ w₀ : Fin M.a₀ → GaloisField M.p M.dQ,
          ∃ he0 : Q e₀ ≠ 0, ∃ hw0 : Q w₀ ≠ 0,
          M.polar.omegaQ = some Qmat ∧ (QuadraticMap.polarBilin Q).Nondegenerate ∧
          (∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) ∧
          Q e₀ = 1 ∧ ¬ IsSquare (Q w₀) ∧
          (letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
           letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
           ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
             C.ι (M.vecIdx (gSO x)) = C.eA.symm (reflV Q e₀ he0 (reflV Q w₀ hw0 u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w)) := by
  obtain ⟨S⟩ := c2Orth_buildSetup C hLit hp2 hxt hζ0 hζ
  by_cases ha_par : M.a₀ % 2 = 1
  · obtain ⟨hex, hall⟩ := c2CosetsA0?_orth_odd C hLit S ha_par
    refine ⟨hex, fun cosetsA0 dOrth gSO? hc => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hall cosetsA0 dOrth gSO? hc
    exact ⟨h1, h2, h3, h4, h5, h6, S.hnegI_spec, S.gSO, rfl, S.hgSO_A0, S.hgSO_nS0,
      S.Qmat, S.Q, vecOf C.ρ (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)),
      vecOf C.ρ S.wQ, S.he0_ne, S.hw0_ne, S.hQ_some, S.hQnd, S.hQeq, S.he0_Q,
      by rw [S.hwQ_eval]; exact S.hδ_nsq, S.hgSO_tmul⟩
  · have ha_even : M.a₀ % 2 = 0 := by omega
    obtain ⟨hex, hall⟩ := c2CosetsA0?_orth_even C hLit S ha_even
    refine ⟨hex, fun cosetsA0 dOrth gSO? hc => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hall cosetsA0 dOrth gSO? hc
    exact ⟨h1, h2, h3, h4, h5, h6, S.hnegI_spec, S.gSO, rfl, S.hgSO_A0, S.hgSO_nS0,
      S.Qmat, S.Q, vecOf C.ρ (S.es0[0]'(by have := S.he_len; have := S.ha5; omega)),
      vecOf C.ρ S.wQ, S.he0_ne, S.hw0_ne, S.hQ_some, S.hQnd, S.hQeq, S.he0_Q,
      by rw [S.hwQ_eval]; exact S.hδ_nsq, S.hgSO_tmul⟩

theorem c2CosetsA0?_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hLit : PrimitiveLiterature)
    (hp2 : M.polar.xType = .orth → M.p ≠ 2) {ζ : Fin (M.p ^ M.dQ)}
    (hζ0 : C.ρ ζ ≠ 0) (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x) :
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
    (∃ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?)) ∧
    (∀ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?) →
      0 < cosetsA0.length ∧ cosetsA0.length ≤ f.natDegree ∧
      (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 ∧
      (∀ c ∈ cosetsA0, c ∈ C.A₀) ∧
      (∀ g ∈ C.A₀, ∃ c ∈ cosetsA0, ∃ s ∈ C.S₀, g = c * s) ∧
      (∀ (i j : Fin cosetsA0.length) s, s ∈ C.S₀ →
        cosetsA0[i.1]'i.2 = cosetsA0[j.1]'j.2 * s → i = j) ∧
      (M.polar.xType = .orth → ∀ Qmat Q, M.polar.omegaQ = some Qmat →
        (QuadraticMap.polarBilin Q).Nondegenerate →
        (∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) →
        (letI := C.hpF
         ((scalarHom (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) (-1) :
           GammaL (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)) :
           Perm (Fin M.a₀ → GaloisField M.p M.dQ)) ∈
           OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q ↔
         M.a₀ % 2 = 0 ∧ dOrth = C.ops.one)) ∧
      (M.polar.xType = .orth → ∃ gSO, gSO? = some gSO ∧ gSO ∈ C.A₀ ∧ gSO ∉ C.S₀ ∧
        ∃ Qmat, ∃ Q, ∃ e₀ : Fin M.a₀ → GaloisField M.p M.dQ, ∃ w₀ : Fin M.a₀ → GaloisField M.p M.dQ,
          ∃ he0 : Q e₀ ≠ 0, ∃ hw0 : Q w₀ ≠ 0,
          M.polar.omegaQ = some Qmat ∧ (QuadraticMap.polarBilin Q).Nondegenerate ∧
          (∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) ∧
          Q e₀ = 1 ∧ ¬ IsSquare (Q w₀) ∧
          (letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
           letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
           ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
             C.ι (M.vecIdx (gSO x)) = C.eA.symm (reflV Q e₀ he0 (reflV Q w₀ hw0 u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w))) := by
  cases hxt : M.polar.xType with
  | sl =>
    obtain ⟨hex, hall⟩ := c2CosetsA0?_sl C hxt ζ
    refine ⟨hex, fun cosetsA0 dOrth gSO? hc => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall cosetsA0 dOrth gSO? hc
    refine ⟨h1, h2, h3, h4, h5, h6, fun h => ?_, fun h => ?_⟩ <;> cases h
  | sp =>
    obtain ⟨hex, hall⟩ := c2CosetsA0?_sp C hxt ζ
    refine ⟨hex, fun cosetsA0 dOrth gSO? hc => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall cosetsA0 dOrth gSO? hc
    refine ⟨h1, h2, h3, h4, h5, h6, fun h => ?_, fun h => ?_⟩ <;> cases h
  | su =>
    obtain ⟨hex, hall⟩ := c2CosetsA0?_su C hxt ζ hζ0 hζ
    refine ⟨hex, fun cosetsA0 dOrth gSO? hc => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall cosetsA0 dOrth gSO? hc
    refine ⟨h1, h2, h3, h4, h5, h6, fun h => ?_, fun h => ?_⟩ <;> cases h
  | orth =>
    obtain ⟨hex, hall⟩ := c2CosetsA0?_orth C hLit (hp2 hxt) hxt hζ0 hζ
    refine ⟨hex, fun cosetsA0 dOrth gSO? hc => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hall cosetsA0 dOrth gSO? hc
    exact ⟨h1, h2, h3, h4, h5, h6, fun _ => h7, fun _ => h8⟩

end CosetsOrthMain
end
end GaloisGroups.E2E.Primitive.PhaseC_HA
