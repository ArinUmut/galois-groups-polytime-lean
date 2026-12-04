import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.ProjVerify
import GaloisGroups.E2E.Primitive.ClassicalCertPart4

/-!
# Family `F2.L`: Grassmann `k`-Subspace Equivalence and `PSL_d(q)` Certification

Provides:
1. `verifyGrassB_psi_closed`: extracts canonical length `[k]_q` and projective-line closure of
   `canonFinList (psiTop v)` from `verifyGrassB = some (d, k)`.
2. `kSubEquiv_of_verifyGrass`: lifts a `VerifiedProjGeom` + `verifyGrassB` certificate into a
   bijection `φ_K : Fin n ≃ KSubspace (GaloisField S.p S.e) S.d k` preserving incidence,
   Grassmann adjacency, and equivariance with `kSubActHom`.
3. `psl_le_of_primitive_kSubTrans`: discharges `PreservesC3FieldExt` (via
   `not_isPreprimitive_of_preservesC3FieldExt`) and `H ≤ PGammaSp` (by exhibiting totally isotropic
   and non-isotropic `k`-subspaces for `2 ≤ k < d / 2`) in `ClassicalCertPart4.psl_cert_of_aschbacher`,
   proving `PSL_d(q) ≤ H`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

noncomputable section KSubCertProofs

/-! ## 1. Line-closure extraction from `verifyGrassB` -/

theorem canonFinList_nodup {m : ℕ} (L : List (Fin m)) : (canonFinList L).Nodup :=
  (List.nodup_finRange m).filter _

theorem mem_canonFinList_iff {m : ℕ} (L : List (Fin m)) (x : Fin m) :
    x ∈ canonFinList L ↔ x ∈ L := by
  simp [canonFinList]

theorem canonFinList_eq_of_mem_iff {m : ℕ} {A B : List (Fin m)}
    (h : ∀ x : Fin m, x ∈ A ↔ x ∈ B) : canonFinList A = canonFinList B := by
  unfold canonFinList
  congr 1
  funext x
  rw [Bool.eq_iff_iff]
  simpa using h x

/-- Companion to `verifyGrassB_sound`: extracts the canonical cardinality `[k]_q` and projective
line-closure of every `canonFinList (psiTop v)`. -/
theorem verifyGrassB_psi_closed {N : ℕ} (G : CompGraph N) {q M : ℕ}
    {lines : List (List (Fin M))} {psiTop : Fin N → List (Fin M)} {d k : ℕ}
    (hv : verifyGrassB G q M lines psiTop = some (d, k)) :
    (∀ v : Fin N, (canonFinList (psiTop v)).length = qBinom q k 1) ∧
    (∀ v : Fin N, ∀ x ∈ canonFinList (psiTop v), ∀ y ∈ canonFinList (psiTop v), x ≠ y →
      ∀ z : Fin M, grassLineB lines x y z = true → z ∈ canonFinList (psiTop v)) := by
  unfold verifyGrassB at hv
  cases h1 : (!isPrimePowerB q || M < 4)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hv
    cases h2 : (!(!lines.isEmpty && lines.all fun l => l.length == q + 1 && l.Nodup))
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hv
      let lineOf := fun x y : Fin M =>
        match lines.filter fun l => x ∈ l && y ∈ l with
        | [l] => some l
        | _ => none
      let uniqueLines := (List.finRange M).all fun x => (List.finRange M).all fun y =>
        x == y || (lineOf x y).isSome
      let vyOK := Geometry.vyB fun x y z =>
        if x == y then false else match lineOf x y with | some l => decide (z ∈ l) | none => false
      have hv0 : (if (!uniqueLines || !vyOK) = true then none else
          match (List.range (M + 1)).filter fun d => decide (4 ≤ d) && (qBinom q d 1 == M) with
          | [d'] =>
            let psiOK := ((List.finRange N).all (fun v =>
                let pv := canonFinList (psiTop v)
                !pv.isEmpty && pv.all fun x => pv.all fun y =>
                  x == y || (match lineOf x y with
                    | some l => l.all fun z => z ∈ pv
                    | none => false)) &&
                (List.finRange N).all (fun u => (List.finRange N).all fun w =>
                  u == w || !(canonFinList (psiTop u) == canonFinList (psiTop w))))
            match psiOK, ((List.range (d' - 1)).filter fun k => decide (2 ≤ k)).find?
                (fun k => qBinom q d' k == N &&
                  (List.finRange N).all (fun v => (canonFinList (psiTop v)).length == qBinom q k 1) &&
                  (List.finRange N).all (fun u => (List.finRange N).all fun w =>
                    G.adj u w == (u != w &&
                      (interFinList (canonFinList (psiTop u))
                        (canonFinList (psiTop w))).length == qBinom q (k - 1) 1))) with
            | true, some k => some (d', k)
            | _, _ => none
          | _ => none) = some (d, k) := hv
      cases h3 : (!uniqueLines || !vyOK)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hv0
        rcases hd : (List.range (M + 1)).filter (fun d => decide (4 ≤ d) && (qBinom q d 1 == M)) with
          _ | ⟨d', rest⟩
        · rw [hd] at hv0; cases hv0
        · rcases rest with _ | ⟨d'', rest'⟩
          · rw [hd] at hv0
            dsimp only at hv0
            let psiOK := ((List.finRange N).all (fun v =>
                let pv := canonFinList (psiTop v)
                !pv.isEmpty && pv.all fun x => pv.all fun y =>
                  x == y || (match lineOf x y with
                    | some l => l.all fun z => z ∈ pv
                    | none => false)) &&
                (List.finRange N).all (fun u => (List.finRange N).all fun w =>
                  u == w || !(canonFinList (psiTop u) == canonFinList (psiTop w))))
            have hv' : (match psiOK, ((List.range (d' - 1)).filter fun k => decide (2 ≤ k)).find?
                (fun k => qBinom q d' k == N &&
                  (List.finRange N).all (fun v => (canonFinList (psiTop v)).length == qBinom q k 1) &&
                  (List.finRange N).all (fun u => (List.finRange N).all fun w =>
                    G.adj u w == (u != w &&
                      (interFinList (canonFinList (psiTop u))
                        (canonFinList (psiTop w))).length == qBinom q (k - 1) 1))) with
                | true, some k => some (d', k)
                | _, _ => none) = some (d, k) := hv0
            cases hpsi : psiOK with
            | false => rw [hpsi] at hv'; cases hv'
            | true =>
              rw [hpsi] at hv'
              rcases hk : ((List.range (d' - 1)).filter fun k => decide (2 ≤ k)).find?
                  (fun k => qBinom q d' k == N &&
                    (List.finRange N).all (fun v => (canonFinList (psiTop v)).length == qBinom q k 1) &&
                    (List.finRange N).all (fun u => (List.finRange N).all fun w =>
                      G.adj u w == (u != w &&
                        (interFinList (canonFinList (psiTop u))
                          (canonFinList (psiTop w))).length == qBinom q (k - 1) 1))) with
                _ | k'
              · rw [hk] at hv'; cases hv'
              · rw [hk] at hv'
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
                have hk_some := List.find?_some hk
                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
                  true_implies] at hk_some
                simp only [psiOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
                  true_implies, Bool.or_eq_true, beq_iff_eq] at hpsi
                refine ⟨hk_some.1.2, fun v x hx y hy hxy z hgl => ?_⟩
                have hcl := (hpsi.1 v).2 x hx y hy
                rcases hcl with rfl | hline
                · exact absurd rfl hxy
                · unfold grassLineB at hgl
                  simp only [beq_eq_false_iff_ne.2 hxy, Bool.false_eq_true, ↓reduceIte] at hgl
                  dsimp only [lineOf] at hline
                  cases hfilt : lines.filter (fun l => decide (x ∈ l) && decide (y ∈ l)) with
                  | nil => simp [hfilt] at hgl
                  | cons l ls =>
                    cases ls with
                    | nil =>
                      simp only [hfilt, List.all_eq_true, decide_eq_true_eq] at hline hgl
                      exact hline z hgl
                    | cons l2 ls2 => simp [hfilt] at hgl
          · rw [hd] at hv0; cases hv0
      · simp only [h3, ↓reduceIte] at hv0; cases hv0
    · simp only [h2, ↓reduceIte] at hv; cases hv
  · simp only [h1, ↓reduceIte] at hv; cases hv

/-! ## 2. Lifting `VerifiedProjGeom` + `verifyGrassB` to `Fin n ≃ KSubspace K d k` -/

open Classical in
private theorem card_projPts_of_submodule {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} [Fintype (ℙ K (Fin d → K))] (W : Submodule K (Fin d → K)) :
    (Finset.univ.filter fun p : ℙ K (Fin d → K) => p.rep ∈ W).card =
      qBinom (Fintype.card K) (Module.finrank K W) 1 := by
  let q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let P : Finset (ℙ K (Fin d → K)) := Finset.univ.filter fun p => p.rep ∈ W
  let V0 : Finset (Fin d → K) := Finset.univ.filter fun v => v ∈ W ∧ v ≠ 0
  let φ : Kˣ × P → V0 := fun ⟨c, p⟩ =>
    ⟨(c : K) • p.1.rep, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      W.smul_mem (c : K) (Finset.mem_filter.1 p.2).2,
      smul_ne_zero c.ne_zero p.1.rep_ne_zero⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨c₁, ⟨p₁, hp₁⟩⟩ ⟨c₂, ⟨p₂, hp₂⟩⟩ h
      have hv : (c₁ : K) • p₁.rep = (c₂ : K) • p₂.rep := congrArg Subtype.val h
      have hmk : Projectivization.mk K p₁.rep p₁.rep_ne_zero =
          Projectivization.mk K p₂.rep p₂.rep_ne_zero := by
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨c₁⁻¹ * c₂, by
          rw [mul_smul, Units.smul_def c₂, ← hv, ← Units.smul_def, inv_smul_smul]⟩
      rw [Projectivization.mk_rep, Projectivization.mk_rep] at hmk
      subst hmk
      have hc : (c₁ : K) = (c₂ : K) := smul_left_injective K p₁.rep_ne_zero hv
      exact Prod.ext (Units.ext hc) rfl
    · rintro ⟨v, hv⟩
      obtain ⟨hvW, hv0⟩ := (Finset.mem_filter.1 hv).2
      let p : ℙ K (Fin d → K) := Projectivization.mk K v hv0
      have hmk : Projectivization.mk K p.rep p.rep_ne_zero = Projectivization.mk K v hv0 :=
        Projectivization.mk_rep p
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ p.rep_ne_zero hv0).1 hmk
      have hpW : p.rep ∈ W := by
        have h1 : p.rep = (c : K) • v := hc.symm
        rw [h1]; exact W.smul_mem (c : K) hvW
      refine ⟨(c⁻¹, ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpW⟩⟩), Subtype.ext ?_⟩
      change ((c⁻¹ : Kˣ) : K) • p.rep = v
      rw [← hc, ← Units.smul_def, inv_smul_smul]
  have hcard_eq : (q - 1) * P.card = V0.card := by
    have h1 := Fintype.card_of_bijective hφ_bij
    rw [Fintype.card_prod, Fintype.card_units, Fintype.card_coe, Fintype.card_coe] at h1
    exact h1
  have hV0_card : V0.card = q ^ Module.finrank K W - 1 := by
    let Wfin : Finset (Fin d → K) := Finset.univ.filter fun v => v ∈ W
    have hW_card : Wfin.card = q ^ Module.finrank K W := by
      have h1 : Fintype.card W = q ^ Module.finrank K W := Module.card_eq_pow_finrank (K := K)
      rw [← h1]
      exact (Fintype.card_of_subtype Wfin fun v => by simp [Wfin]).symm
    have hV0_eq : V0 = Wfin.erase 0 := by
      ext v; simp [V0, Wfin, and_comm]
    rw [hV0_eq, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, W.zero_mem⟩),
      hW_card]
  have hqb : (q - 1) * qBinom q (Module.finrank K W) 1 = q ^ Module.finrank K W - 1 :=
    mul_qBinom_one q (Module.finrank K W) (by omega)
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) (hcard_eq.trans (hV0_card.trans hqb.symm))

private theorem qBinom_one_injective {q a b : ℕ} (hq : 2 ≤ q) (h : qBinom q a 1 = qBinom q b 1) :
    a = b := by
  have hmul : (q - 1) * qBinom q a 1 = (q - 1) * qBinom q b 1 := congrArg ((q - 1) * ·) h
  rw [mul_qBinom_one q a (by omega), mul_qBinom_one q b (by omega)] at hmul
  have hpa : 1 ≤ q ^ a := Nat.one_le_pow a q (by omega)
  have hpb : 1 ≤ q ^ b := Nat.one_le_pow b q (by omega)
  have hpow : q ^ a = q ^ b := by omega
  exact Nat.pow_right_injective (by omega) hpow

/-- Given `verifyGrassB = some (S.d, k)` and a verified projective geometry `G` on `grassLineB`,
construct an explicit bijection `φ_K : Fin n ≃ KSubspace (GaloisField S.p S.e) S.d k` preserving
point-subspace incidence, Grassmann adjacency, and `PΓL`-equivariance via `f2LInc`. -/
theorem kSubEquiv_of_verifyGrass {n M k : ℕ} {G_comp : CompGraph n} {lines : List (List (Fin M))}
    {psiTop : Fin n → List (Fin M)} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n (grassLineB lines) S)
    (hv : verifyGrassB G_comp S.q M lines psiTop = some (S.d, k)) :
    have : Fact S.p.Prime := G.hp
    ∃ φ_K : Fin n ≃ KSubspace (GaloisField S.p S.e) S.d k,
      (∀ v : Fin n, ∀ x : Fin M, x ∈ canonFinList (psiTop v) ↔ (G.ι x).rep ∈ (φ_K v).1) ∧
      (∀ u w : Fin n, G_comp.adj u w = true ↔ grassAdj (φ_K u) (φ_K w)) ∧
      (∀ (g : Perm (Fin M)) (π : PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e))
          (σ : Perm (Fin n)),
        (∀ x : Fin M, G.ι (g x) = π.1 (G.ι x)) →
        (∀ v : Fin n, f2LInc psiTop (σ v) = canonFinList ((f2LInc psiTop v).map g)) →
        ∀ v : Fin n, φ_K (σ v) = kSubActHom (GaloisField S.p S.e) S.d k π (φ_K v)) := by
  classical
  have : Fact S.p.Prime := G.hp
  let K := GaloisField S.p S.e
  let V := Fin S.d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (ℙ K V) := Fintype.ofFinite _
  have hqK : Fintype.card K = S.q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hq2 : 2 ≤ S.q := by rw [← hqK]; exact Fintype.one_lt_card
  have hvs := verifyGrassB_sound G_comp hv
  have hvpsi := verifyGrassB_psi_closed G_comp hv
  obtain ⟨-, -, -, hk2, hkd, -, hN_eq, -, hinj_psi, hadj⟩ := hvs
  obtain ⟨hlen_psi, hcl_psi⟩ := hvpsi
  -- For each `v : Fin n`, form the linear subspace `W_v ≤ V` whose projective points are `G.ι '' pv`.
  let Wof : Fin n → Submodule K V := fun v =>
    let pv := canonFinList (psiTop v)
    { carrier := { u : V | u = 0 ∨ ∃ (hu : u ≠ 0), G.ι.symm (Projectivization.mk K u hu) ∈ pv }
      zero_mem' := Or.inl rfl
      smul_mem' := fun c u hu => by
        by_cases hc : c = 0
        · left; rw [hc, zero_smul]
        · rcases hu with rfl | ⟨hu0, hxu⟩
          · left; rw [smul_zero]
          · right
            have hcu : c • u ≠ 0 := smul_ne_zero hc hu0
            refine ⟨hcu, ?_⟩
            have hmk : Projectivization.mk K (c • u) hcu = Projectivization.mk K u hu0 :=
              (Projectivization.mk_eq_mk_iff K _ _ hcu hu0).2 ⟨Units.mk0 c hc, rfl⟩
            rwa [hmk]
      add_mem' := fun {u₁ u₂} hu₁ hu₂ => by
        by_cases h12 : u₁ + u₂ = 0
        · exact Or.inl h12
        · rcases hu₁ with rfl | ⟨hu₁0, hx₁⟩
          · simpa using hu₂
          · rcases hu₂ with rfl | ⟨hu₂0, hx₂⟩
            · simpa using Or.inr ⟨hu₁0, hx₁⟩
            · right
              refine ⟨h12, ?_⟩
              let x₁ := G.ι.symm (Projectivization.mk K u₁ hu₁0)
              let x₂ := G.ι.symm (Projectivization.mk K u₂ hu₂0)
              let z := G.ι.symm (Projectivization.mk K (u₁ + u₂) h12)
              by_cases hx12 : x₁ = x₂
              · have hmk12 : Projectivization.mk K u₁ hu₁0 = Projectivization.mk K u₂ hu₂0 :=
                  G.ι.symm.injective hx12
                obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hu₁0 hu₂0).1 hmk12
                have hsum : u₁ + u₂ = (1 + (c⁻¹ : Kˣ).1) • u₁ := by
                  have hu2 : u₂ = (c⁻¹ : Kˣ).1 • u₁ := by
                    change u₂ = (c⁻¹ : Kˣ) • u₁
                    rw [← hc, inv_smul_smul]
                  rw [hu2, add_smul, one_smul]
                have h1c : (1 + (c⁻¹ : Kˣ).1) ≠ 0 := fun h0 => h12 (by rw [hsum, h0, zero_smul])
                have hmkz : Projectivization.mk K (u₁ + u₂) h12 = Projectivization.mk K u₁ hu₁0 :=
                  (Projectivization.mk_eq_mk_iff K _ _ h12 hu₁0).2 ⟨Units.mk0 _ h1c, hsum.symm⟩
                show G.ι.symm (Projectivization.mk K (u₁ + u₂) h12) ∈ canonFinList (psiTop v)
                rw [hmkz]; exact hx₁
              · have hon : OnLine (G.ι x₁) (G.ι x₂) (G.ι z) := by
                  simp only [x₁, x₂, z, Equiv.apply_symm_apply]
                  rw [onLine_mk_iff]
                  exact ⟨1, 1, by simp⟩
                have hgl : grassLineB lines x₁ x₂ z = true := (G.hiso x₁ x₂ z hx12).2 hon
                exact hcl_psi v x₁ hx₁ x₂ hx₂ hx12 z hgl }
  have hmem_Wof : ∀ (v : Fin n) (x : Fin M),
      x ∈ canonFinList (psiTop v) ↔ (G.ι x).rep ∈ Wof v := fun v x => by
    constructor
    · intro hx
      right
      refine ⟨(G.ι x).rep_ne_zero, ?_⟩
      rwa [Projectivization.mk_rep, G.ι.symm_apply_apply]
    · rintro (h0 | ⟨hrep, hx'⟩)
      · exact absurd h0 (G.ι x).rep_ne_zero
      · rwa [Projectivization.mk_rep, G.ι.symm_apply_apply] at hx'
  have hdim_Wof : ∀ v : Fin n, Module.finrank K (Wof v) = k := fun v => by
    have hcard_pts : (Finset.univ.filter fun p : ℙ K V => p.rep ∈ Wof v).card =
        (canonFinList (psiTop v)).length := by
      have hset : (Finset.univ.filter fun p : ℙ K V => p.rep ∈ Wof v) =
          (canonFinList (psiTop v)).toFinset.image G.ι := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset]
        constructor
        · intro hp
          refine ⟨G.ι.symm p, (hmem_Wof v (G.ι.symm p)).2 (by simpa using hp), G.ι.apply_symm_apply p⟩
        · rintro ⟨x, hx, rfl⟩
          exact (hmem_Wof v x).1 hx
      rw [hset, Finset.card_image_of_injective _ G.ι.injective,
        List.toFinset_card_of_nodup (canonFinList_nodup (psiTop v))]
    have hqb := card_projPts_of_submodule (Wof v)
    rw [hqK, hcard_pts, hlen_psi v] at hqb
    exact qBinom_one_injective hq2 hqb.symm
  let toKSub : Fin n → KSubspace K S.d k := fun v => ⟨Wof v, hdim_Wof v⟩
  have htoKSub_inj : Function.Injective toKSub := fun u w huw => by
    have hW : Wof u = Wof w := congrArg Subtype.val huw
    apply hinj_psi
    have hmem : ∀ x : Fin M, x ∈ canonFinList (psiTop u) ↔ x ∈ canonFinList (psiTop w) := fun x => by
      rw [hmem_Wof u x, hmem_Wof w x, hW]
    have hceq := canonFinList_eq_of_mem_iff hmem
    have hidem : ∀ L : List (Fin M), canonFinList (canonFinList L) = canonFinList L := fun L => by
      apply canonFinList_eq_of_mem_iff; intro x; exact mem_canonFinList_iff L x
    rwa [hidem, hidem] at hceq
  have hcard_eq : Fintype.card (Fin n) = Fintype.card (KSubspace K S.d k) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, card_kSubspace_eq_qBinom,
      ← Fintype.card_eq_nat_card, hqK, hN_eq]
  let φ_K : Fin n ≃ KSubspace K S.d k :=
    Equiv.ofBijective toKSub ((Fintype.bijective_iff_injective_and_card toKSub).2 ⟨htoKSub_inj, hcard_eq⟩)
  refine ⟨φ_K, fun v x => hmem_Wof v x, ?_, ?_⟩
  · intro u w
    rw [hadj u w, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    rw [grassAdj_iff_card_inter]
    have hne_iff : u ≠ w ↔ φ_K u ≠ φ_K w := ⟨fun h heq => h (φ_K.injective heq), fun h heq => h (congrArg φ_K heq)⟩
    have hinter : (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length =
        (ptFinset (φ_K u).1 ∩ ptFinset (φ_K w).1).card := by
      have hnd : (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).Nodup :=
        (canonFinList_nodup (psiTop u)).filter _
      have hset : ptFinset (φ_K u).1 ∩ ptFinset (φ_K w).1 =
          (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).toFinset.image G.ι := by
        ext p
        simp only [Finset.mem_inter, ptFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, List.mem_toFinset, interFinList, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hu, hw⟩
          have hu' : (G.ι (G.ι.symm p)).rep ∈ Wof u := by simpa [φ_K, toKSub] using hu
          have hw' : (G.ι (G.ι.symm p)).rep ∈ Wof w := by simpa [φ_K, toKSub] using hw
          exact ⟨G.ι.symm p, ⟨(hmem_Wof u _).2 hu', (hmem_Wof w _).2 hw'⟩, G.ι.apply_symm_apply p⟩
        · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
          exact ⟨(hmem_Wof u x).1 hx1, (hmem_Wof w x).1 hx2⟩
      rw [hset, Finset.card_image_of_injective _ G.ι.injective, List.toFinset_card_of_nodup hnd]
    change (u ≠ w ∧ _) ↔ (φ_K u ≠ φ_K w ∧ _ = qBinom (Fintype.card K) (k - 1) 1)
    rw [hne_iff, hinter, hqK]
  · intro g π σ hg hact v
    apply Subtype.ext; ext u
    by_cases hu0 : u = 0
    · rw [hu0]; exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
    · let p : ℙ K V := Projectivization.mk K u hu0
      have hmk_rep : ∃ c : Kˣ, (c : K) • u = p.rep := by
        have := (Projectivization.mk_eq_mk_iff K p.rep u p.rep_ne_zero hu0).1 (Projectivization.mk_rep p)
        exact this
      obtain ⟨c, hc⟩ := hmk_rep
      have hiff_rep : ∀ W : Submodule K V, u ∈ W ↔ p.rep ∈ W := fun W => by
        constructor
        · intro huW; rw [← hc]; exact W.smul_mem (c : K) huW
        · intro hpW
          rw [← inv_smul_smul c u, Units.smul_def, Units.smul_def, hc]
          exact W.smul_mem ((c⁻¹ : Kˣ) : K) hpW
      rw [hiff_rep, hiff_rep]
      let x : Fin M := G.ι.symm p
      have hp_eq : p = G.ι x := (G.ι.apply_symm_apply p).symm
      rw [hp_eq]
      change (G.ι x).rep ∈ Wof (σ v) ↔ (G.ι x).rep ∈ (kSubActHom K S.d k π (φ_K v)).1
      rw [← hmem_Wof (σ v) x]
      change x ∈ f2LInc psiTop (σ v) ↔ (G.ι x).rep ∈ (kSubActHom K S.d k π (φ_K v)).1
      rw [hact v, mem_canonFinList_iff, List.mem_map, mem_kSubActHom_pt_iff (by have := G.hd9; omega)]
      have hinv_eq : π.1⁻¹ (G.ι x) = G.ι (g⁻¹ x) := by
        rw [Perm.inv_eq_iff_eq, ← hg (g⁻¹ x), perm_apply_inv_self]
      rw [hinv_eq]
      change (∃ y ∈ canonFinList (psiTop v), g y = x) ↔ (G.ι (g⁻¹ x)).rep ∈ Wof v
      rw [← hmem_Wof v (g⁻¹ x)]
      constructor
      · rintro ⟨y, hy, hgy⟩; rw [← hgy]; simpa using hy
      · intro hx'; exact ⟨g⁻¹ x, hx', perm_apply_inv_self g x⟩

/-! ## 3. QRH-free `PSL_d(q)` certification on `KSubspace K d k` -/

private theorem exists_totIso_kSubspace {K : Type*} [Field K] {d : ℕ}
    (B : LinearMap.BilinForm K (Fin d → K)) (hAlt : B.IsAlt)
    {r : ℕ} (hr : 2 * r ≤ d) :
    ∃ W : Submodule K (Fin d → K), Module.finrank K W = r ∧
      ∀ u ∈ W, ∀ v ∈ W, B u v = 0 := by
  induction r with
  | zero =>
    refine ⟨⊥, finrank_bot K _, fun u hu v _ => ?_⟩
    rw [(Submodule.mem_bot K).1 hu, map_zero, LinearMap.zero_apply]
  | succ r ih =>
    obtain ⟨U, hU_dim, hU_iso⟩ := ih (by omega)
    -- `U^⊥ = ker(v ↦ (i ↦ B (b_i) v))` has dimension `≥ d - r > r = finrank U`.
    let bU := Module.finBasis K U
    let φ : (Fin d → K) →ₗ[K] (Fin (Module.finrank K U) → K) :=
      { toFun := fun v i => B (bU i).1 v
        map_add' := fun x y => funext fun i => map_add _ x y
        map_smul' := fun c x => funext fun i => by simp }
    have hker_dim : d - r ≤ Module.finrank K (LinearMap.ker φ) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [Module.finrank_fin_fun] at hrk
      have hrg : Module.finrank K (LinearMap.range φ) ≤ r := by
        have hle := Submodule.finrank_le (LinearMap.range φ)
        rw [Module.finrank_fin_fun] at hle
        omega
      omega
    have hnot_le : ¬ (LinearMap.ker φ ≤ U) := fun hle => by
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨w, hw_ker, hw_notU⟩ := IsConcreteLE.not_le_iff_exists.1 hnot_le
    have hw_orth : ∀ u ∈ U, B u w = 0 := fun u hu => by
      have hspan : ∀ z : U, z ∈ Submodule.span K (Set.range bU) → B z.1 w = 0 := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          exact congrFun (LinearMap.mem_ker.1 hw_ker) i
        | zero => simp
        | add x y _ _ hx hy =>
          change B (x.1 + y.1) w = 0
          rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
        | smul c x _ hx =>
          change B (c • x.1) w = 0
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero]
      exact hspan ⟨u, hu⟩ (by rw [bU.span_eq]; trivial)
    have hw0 : w ≠ 0 := fun h0 => hw_notU (h0 ▸ U.zero_mem)
    have hinf : U ⊓ Submodule.span K {w} = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxU, hxW⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxW
      by_cases hc : c = 0
      · rw [hc, zero_smul]; exact Submodule.zero_mem _
      · exfalso; apply hw_notU
        have := U.smul_mem c⁻¹ hxU
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    refine ⟨U ⊔ Submodule.span K {w}, ?_, ?_⟩
    · have hmod := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {w})
      rw [hinf, finrank_bot, add_zero, hU_dim, finrank_span_singleton hw0] at hmod
      exact hmod
    · intro x hx y hy
      rw [Submodule.mem_sup] at hx hy
      obtain ⟨u₁, hu₁, z₁, hz₁, rfl⟩ := hx
      obtain ⟨u₂, hu₂, z₂, hz₂, rfl⟩ := hy
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 hz₁
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hz₂
      have hwu2 : B w u₂ = 0 := by
        have hneg := hAlt.neg_eq w u₂
        rw [hw_orth u₂ hu₂] at hneg
        exact neg_eq_zero.1 hneg
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hU_iso u₁ hu₁ u₂ hu₂, hw_orth u₁ hu₁, hwu2, hAlt w, mul_zero, add_zero]

private theorem exists_nonIso_kSubspace {K : Type*} [Field K] {d : ℕ}
    (B : LinearMap.BilinForm K (Fin d → K)) (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    {k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) :
    ∃ W : Submodule K (Fin d → K), Module.finrank K W = k ∧
      ∃ u ∈ W, ∃ v ∈ W, B u v ≠ 0 := by
  have hd_pos : 0 < d := by omega
  let e0 : Fin d → K := Pi.single ⟨0, hd_pos⟩ 1
  have he0 : e0 ≠ 0 := fun h0 => (one_ne_zero (α := K)) (by simpa [e0] using congrFun h0 ⟨0, hd_pos⟩)
  have hex_v2 : ∃ v₂ : Fin d → K, B e0 v₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he0 (hNd.1 e0 hall)
  obtain ⟨v₂, hv₂⟩ := hex_v2
  have hv2_not : v₂ ∉ Submodule.span K {e0} := fun hmem => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hmem
    rw [map_smul, smul_eq_mul, hAlt e0, mul_zero] at hv₂
    exact hv₂ rfl
  let U0 : Submodule K (Fin d → K) := Submodule.span K {e0} ⊔ Submodule.span K {v₂}
  have hv2_ne : v₂ ≠ 0 := fun h0 => hv2_not (h0 ▸ Submodule.zero_mem _)
  have hU0_dim : Module.finrank K U0 = 2 := by
    have hinf : Submodule.span K {e0} ⊓ Submodule.span K {v₂} = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
      by_cases hc : c = 0
      · rw [hc, zero_smul]; exact Submodule.zero_mem _
      · exfalso; apply hv2_not
        have := (Submodule.span K {e0}).smul_mem c⁻¹ hx1
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {e0}) (Submodule.span K {v₂})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton he0, finrank_span_singleton hv2_ne] at hmod
    exact hmod
  -- Extend `U0` (dimension `2`) to dimension `k` by induction on `k - 2`.
  have hext : ∀ m : ℕ, 2 + m ≤ d →
      ∃ W : Submodule K (Fin d → K), U0 ≤ W ∧ Module.finrank K W = 2 + m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨U0, le_rfl, hU0_dim⟩
    | succ m ih =>
      intro hle
      obtain ⟨U, hU0, hU_dim⟩ := ih (by omega)
      have hne_top : U ≠ ⊤ := fun htop => by
        rw [htop, finrank_top, Module.finrank_fin_fun] at hU_dim; omega
      obtain ⟨w, hw⟩ : ∃ w, w ∉ U := by
        by_contra hall; push Not at hall
        exact hne_top (eq_top_iff.2 fun v _ => hall v)
      have hw0 : w ≠ 0 := fun h0 => hw (h0 ▸ U.zero_mem)
      have hinf : U ⊓ Submodule.span K {w} = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hxU, hxW⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxW
        by_cases hc : c = 0
        · rw [hc, zero_smul]; exact Submodule.zero_mem _
        · exfalso; apply hw
          have := U.smul_mem c⁻¹ hxU
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      have hdim : Module.finrank K ↥(U ⊔ Submodule.span K {w}) = 2 + (m + 1) := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {w})
        rw [hinf, finrank_bot, add_zero, hU_dim, finrank_span_singleton hw0] at hmod
        omega
      exact ⟨U ⊔ Submodule.span K {w}, hU0.trans le_sup_left, hdim⟩
  obtain ⟨W, hU0W, hW_dim⟩ := hext (k - 2) (by omega)
  refine ⟨W, by rw [hW_dim]; omega, e0, hU0W (Submodule.mem_sup_left (Submodule.subset_span rfl)),
    v₂, hU0W (Submodule.mem_sup_right (Submodule.subset_span rfl)), hv₂⟩

/-- **QRH-free `PSL_d(q)` certification**: if `H ≤ PΓL_d(q)` (`d ≥ 9`, `2 ≤ k < d / 2`) acts
preprimitively on `ℙ(V)` with `|ℙ(V)|^8 < |H|` and acts transitively on `KSubspace K d k` via
`kSubActHom`, then `PSL_d(q) ≤ H`. -/
theorem psl_le_of_primitive_kSubTrans (hPrimLit : PrimitiveLiterature)
    (p : ℕ) [Fact p.Prime] (e d k : ℕ) (he : 1 ≤ e) (hd9 : 9 ≤ d) (hk : 2 ≤ k) (hdk : 2 * k < d)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hH : H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e))
    (hprim : IsPreprimitive H (ℙ (GaloisField p e) (Fin d → GaloisField p e)))
    (hcard : Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 8 < Nat.card H)
    (htransK : ∀ W₁ W₂ : KSubspace (GaloisField p e) d k,
      ∃ π : PGammaL (GaloisField p e) (Fin d → GaloisField p e),
        π.1 ∈ H ∧ kSubActHom (GaloisField p e) d k π W₁ = W₂) :
    PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ H := by
  let K := GaloisField p e
  let V := Fin d → K
  rcases psl_cert_of_aschbacher hPrimLit p e d he hd9 H hH hprim hcard with
    hPSL | hC3 | ⟨-, B, hAlt, hNd, -, hH_Sp⟩
  · exact hPSL
  · exact absurd hprim (not_isPreprimitive_of_preservesC3FieldExt H hC3)
  · exfalso
    obtain ⟨W_iso_sub, hW_iso_dim, hW_iso⟩ := exists_totIso_kSubspace B hAlt (by omega : 2 * k ≤ d)
    obtain ⟨W_non_sub, hW_non_dim, u, hu, v, hv, hBuv⟩ :=
      exists_nonIso_kSubspace B hAlt hNd hk (by omega : k ≤ d)
    let W_iso : KSubspace K d k := ⟨W_iso_sub, hW_iso_dim⟩
    let W_non : KSubspace K d k := ⟨W_non_sub, hW_non_dim⟩
    obtain ⟨π, hπH, hπ_map⟩ := htransK W_iso W_non
    have hπSp : π.1 ∈ PGammaSp K V B := hH_Sp hπH
    have _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    rw [PGammaSp, projImage_eq_map _ (GammaSp_le_GammaL B)] at hπSp
    obtain ⟨g, hgSp, hproj_g⟩ := hπSp
    have hπ_eq : π = ⟨projHom K V g, by rw [PGammaL_eq_range]; exact ⟨g, rfl⟩⟩ := Subtype.ext hproj_g.symm
    rw [hπ_eq, kSubActHom_projHom (by omega)] at hπ_map
    have hu' : g.1.symm u ∈ W_iso.1 := by
      have : u ∈ (kSubMapGammaL g W_iso).1 := by rw [hπ_map]; exact hu
      exact (mem_kSubMapGammaL_iff g W_iso u).1 this
    have hv' : g.1.symm v ∈ W_iso.1 := by
      have : v ∈ (kSubMapGammaL g W_iso).1 := by rw [hπ_map]; exact hv
      exact (mem_kSubMapGammaL_iff g W_iso v).1 this
    obtain ⟨σ, c, -, -, -, hB_g⟩ := hgSp
    have hBg : B (g.1 (g.1.symm u)) (g.1 (g.1.symm v)) = c * σ (B (g.1.symm u) (g.1.symm v)) :=
      hB_g (g.1.symm u) (g.1.symm v)
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply, hW_iso _ hu' _ hv', map_zero, mul_zero] at hBg
    exact hBuv hBg

end KSubCertProofs

end GaloisGroups.E2E.Primitive
