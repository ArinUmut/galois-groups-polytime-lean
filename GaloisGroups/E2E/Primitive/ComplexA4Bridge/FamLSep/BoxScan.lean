import GaloisGroups.E2E.Primitive.ComplexA4Bridge.DispatchAlpha0
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamQRHFree
import GaloisGroups.E2E.Core.PairCheck
import GaloisGroups.E2E.Core.TransCost

/-!
# Deterministic `5`-parameter box scanner over `K₀ = ℚ(α₀)`

Implements and verifies `pairCheckAlpha0P`, `scan5Aux`, and `famLBoxScanP`:
* `box5Quints`: enumerates `{0, …, D}^5`;
* `pairCheckAlpha0P`: verifies pairwise separation of `cosets ⊆ A₀` conjugates of an `S₀`-invariant
  SLP over `K₀ = ℚ(α₀)` via `orbitP` transversal lifts and `Core.pairCheckP`;
* `scan5Aux` / `famLBoxScanP`: deterministic `5`-box scan with soundness, completeness, and
  polynomial cost bounds.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.OuterSubs

/-! ### Computable `5`-box scanner -/

/-- `5`-dimensional integer grid `{0..D}^5`. -/
def box5Quints (D : ℕ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  (List.range (D + 1)).flatMap fun (u : ℕ) =>
    (List.range (D + 1)).flatMap fun (w : ℕ) =>
      (List.range (D + 1)).flatMap fun (t : ℕ) =>
        (List.range (D + 1)).flatMap fun (t₀ : ℕ) =>
          (List.range (D + 1)).map fun (Λ : ℕ) =>
            ((u : ℤ), (w : ℤ), (t : ℤ), (t₀ : ℤ), (Λ : ℤ))

/-- Check whether the `S₀`-invariant `theta` separates all `cosets ⊆ A₀` over `K₀ = ℚ(α₀)`
using `Gal(f)`-stable conjugates `transv L i` (`L ← orbitP aGens 0`), `Core.labApproxP`, and
`Core.pairCheckP ((1/2)^(2 * Ksep + 2))`. -/
def pairCheckAlpha0P (f : ℤ[X]) (a : List (ℚ × ℚ))
    (aGens cosets : List (Perm (Fin f.natDegree))) (theta : SLP f.natDegree) : GProg Bool :=
  if hpos : 0 < f.natDegree ∧ 0 < cosets.length then do
    let N := cosets.length
    let L ← orbitP aGens ⟨0, hpos.1⟩
    let E : Fin N → SLP f.natDegree := fun j => theta.relabel (cosets.get j)
    let M := f.natDegree * N
    let E_all : Fin M → SLP f.natDegree := fun k =>
      let i : Fin f.natDegree := ⟨k.1 / N, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
      let j : Fin N := ⟨k.1 % N, Nat.mod_lt k.1 hpos.2⟩
      (E j).relabel (transv L i)
    let prec := Core.resPrec f M E_all
    let Ksep := Core.resK f M E_all
    let c ← Core.labApproxP f a prec
    stepsP ((List.ofFn E).map SLP.size).sum
    let vals : List (ℚ × ℚ) := List.ofFn fun j : Fin N =>
      (E j).evalApprox prec fun i => c.getD i (0, 0)
    let thresh ← Core.powQP (1 / 2) (2 * Ksep + 2)
    Core.pairCheckP thresh vals
  else pure false

/-- Scan `5`-parameter tuples with `pairCheckAlpha0P` to find a coset-separating `SLP`. -/
def scan5Aux (f : ℤ[X]) (a : List (ℚ × ℚ))
    (aGens cosets : List (Perm (Fin f.natDegree)))
    (build : ℤ → ℤ → ℤ → ℤ → ℤ → SLP f.natDegree) :
    List (ℤ × ℤ × ℤ × ℤ × ℤ) → GProg (Option (SLP f.natDegree))
  | [] => pure none
  | q :: rest => do
    let θ := build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    let ok ← pairCheckAlpha0P f a aGens cosets θ
    if ok then pure (some θ) else scan5Aux f a aGens cosets build rest

/-- Deterministic `5`-parameter box scanner over `{0..D}^5`.

Uncharged local steps: `box5Quints D` list construction (`(D + 1)^5` tuples) and per-tuple `SLP`
construction; each `pairCheckAlpha0P` call and `stepsP` iteration budget are charged. -/
def famLBoxScanP (f : ℤ[X]) (a : List (ℚ × ℚ))
    (aGens cosets : List (Perm (Fin f.natDegree)))
    (build : ℤ → ℤ → ℤ → ℤ → ℤ → SLP f.natDegree) (D : ℕ) :
    GProg (Option (SLP f.natDegree)) := do
  stepsP ((D + 1) ^ 5 + 1)
  scan5Aux f a aGens cosets build (box5Quints D)

#assert_computable box5Quints pairCheckAlpha0P scan5Aux famLBoxScanP

/-! ### Grid characterization and SLP coset stability -/

lemma mem_box5Quints {D : ℕ} {q : ℤ × ℤ × ℤ × ℤ × ℤ} :
    q ∈ box5Quints D ↔
      (0 ≤ q.1 ∧ q.1 ≤ D) ∧ (0 ≤ q.2.1 ∧ q.2.1 ≤ D) ∧ (0 ≤ q.2.2.1 ∧ q.2.2.1 ≤ D) ∧
      (0 ≤ q.2.2.2.1 ∧ q.2.2.2.1 ≤ D) ∧ (0 ≤ q.2.2.2.2 ∧ q.2.2.2.2 ≤ D) := by
  simp only [box5Quints, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨u, hu, w, hw, t, ht, t0, ht0, l, hl, rfl⟩
    dsimp only
    exact ⟨⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ hu⟩,
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ hw⟩,
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ ht⟩,
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ ht0⟩,
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ hl⟩⟩
  · rcases q with ⟨q1, q2, q3, q4, q5⟩
    rintro ⟨⟨hu0, huD⟩, ⟨hw0, hwD⟩, ⟨ht0, htD⟩, ⟨ht00, ht0D⟩, ⟨hl0, hlD⟩⟩
    lift q1 to ℕ using hu0 with u
    lift q2 to ℕ using hw0 with w
    lift q3 to ℕ using ht0 with t
    lift q4 to ℕ using ht00 with t₀
    lift q5 to ℕ using hl0 with Λ
    exact ⟨u, Nat.lt_succ_of_le (by exact_mod_cast huD),
      w, Nat.lt_succ_of_le (by exact_mod_cast hwD),
      t, Nat.lt_succ_of_le (by exact_mod_cast htD),
      t₀, Nat.lt_succ_of_le (by exact_mod_cast ht0D),
      Λ, Nat.lt_succ_of_le (by exact_mod_cast hlD), rfl⟩

lemma length_box5Quints (D : ℕ) : (box5Quints D).length = (D + 1) ^ 5 := by
  unfold box5Quints
  simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

private lemma slp_relabel_mul' {n : ℕ} (P : SLP n) (p q : Perm (Fin n)) :
    P.relabel (p * q) = (P.relabel q).relabel p := by
  cases P
  simp only [SLP.relabel, List.map_map]
  congr 1
  exact List.map_congr_left fun g _ => by cases g <;> rfl

private lemma slp_cosets_stable_sub' {n : ℕ} (S A : Subgroup (Perm (Fin n)))
    (cosets : List (Perm (Fin n)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (theta : SLP n)
    (htheta_inv : ∀ s ∈ S, ∀ x : Fin n → ℂ, (theta.relabel s).eval x = theta.eval x) :
    ∀ a ∈ A, ∀ x : Fin n → ℂ,
      Multiset.map (fun j : Fin cosets.length => ((theta.relabel (cosets.get j)).relabel a).eval x)
        Finset.univ.val =
      Multiset.map (fun j : Fin cosets.length => (theta.relabel (cosets.get j)).eval x)
        Finset.univ.val := by
  classical
  intro a ha x
  let step : Perm (Fin n) → Fin cosets.length → Fin cosets.length := fun g j =>
    if hg : g ∈ A then Classical.choose (hcos g hg j) else j
  have hstep_spec : ∀ g (hg : g ∈ A) j,
      ∃ s ∈ S, g * cosets.get j = cosets.get (step g j) * s := fun g hg j => by
    simp only [step, hg, ↓reduceDIte]
    exact Classical.choose_spec (hcos g hg j)
  have hinv : Function.LeftInverse (step a⁻¹) (step a) ∧ Function.RightInverse (step a⁻¹) (step a) := by
    constructor <;> intro j
    · obtain ⟨s₁, hs₁, h1⟩ := hstep_spec a ha j
      obtain ⟨s₂, hs₂, h2⟩ := hstep_spec a⁻¹ (A.inv_mem ha) (step a j)
      have heq : cosets.get j = cosets.get (step a⁻¹ (step a j)) * (s₂ * s₁) := by
        calc cosets.get j = a⁻¹ * (a * cosets.get j) := by group
          _ = a⁻¹ * (cosets.get (step a j) * s₁) := by rw [h1]
          _ = (a⁻¹ * cosets.get (step a j)) * s₁ := by group
          _ = (cosets.get (step a⁻¹ (step a j)) * s₂) * s₁ := by rw [h2]
          _ = cosets.get (step a⁻¹ (step a j)) * (s₂ * s₁) := by group
      exact (hcos_uniq j _ (s₂ * s₁) (S.mul_mem hs₂ hs₁) heq).symm
    · obtain ⟨s₁, hs₁, h1⟩ := hstep_spec a⁻¹ (A.inv_mem ha) j
      obtain ⟨s₂, hs₂, h2⟩ := hstep_spec a ha (step a⁻¹ j)
      have heq : cosets.get j = cosets.get (step a (step a⁻¹ j)) * (s₂ * s₁) := by
        calc cosets.get j = a * (a⁻¹ * cosets.get j) := by group
          _ = a * (cosets.get (step a⁻¹ j) * s₁) := by rw [h1]
          _ = (a * cosets.get (step a⁻¹ j)) * s₁ := by group
          _ = (cosets.get (step a (step a⁻¹ j)) * s₂) * s₁ := by rw [h2]
          _ = cosets.get (step a (step a⁻¹ j)) * (s₂ * s₁) := by group
      exact (hcos_uniq j _ (s₂ * s₁) (S.mul_mem hs₂ hs₁) heq).symm
  let σ : Perm (Fin cosets.length) := ⟨step a, step a⁻¹, hinv.1, hinv.2⟩
  have hval : ∀ j : Fin cosets.length,
      ((theta.relabel (cosets.get j)).relabel a).eval x =
        (theta.relabel (cosets.get (σ j))).eval x := fun j => by
    obtain ⟨s, hs, heq⟩ := hstep_spec a ha j
    rw [← slp_relabel_mul', heq, slp_relabel_mul', SLP.eval_relabel,
      htheta_inv s hs, ← SLP.eval_relabel]
    rfl
  calc Multiset.map (fun j => ((theta.relabel (cosets.get j)).relabel a).eval x) Finset.univ.val
      = Multiset.map (fun j => (theta.relabel (cosets.get (σ j))).eval x) Finset.univ.val :=
          Multiset.map_congr rfl fun j _ => hval j
    _ = Multiset.map (fun j => (theta.relabel (cosets.get j)).eval x) (Finset.univ.val.map σ) := by
          rw [Multiset.map_map]; rfl
    _ = Multiset.map (fun j => (theta.relabel (cosets.get j)).eval x) Finset.univ.val := by
          rw [show Finset.univ.val.map σ = (Finset.univ.map σ.toEmbedding).val from rfl,
            Finset.map_univ_equiv]

/-! ### Correctness and cost of `pairCheckAlpha0P`, `scan5Aux`, and `famLBoxScanP` -/

lemma pairCheckAlpha0P_spec {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hpos : 0 < f.natDegree)
    (S A S₀ A₀ : Subgroup (Perm (Fin f.natDegree)))
    (aGens cosets : List (Perm (Fin f.natDegree)))
    (haGens : genGroup aGens = A)
    (hSG : S ≤ GalLab f ℓ) (hGA : GalLab f ℓ ≤ A)
    (hS_trans : ∀ y : Fin f.natDegree, ∃ s ∈ S, s ⟨0, hpos⟩ = y)
    (hA0_mem : ∀ x ∈ A, x ⟨0, hpos⟩ = ⟨0, hpos⟩ → x ∈ A₀)
    (hc_pos : 0 < cosets.length)
    (hcos : ∀ x ∈ A₀, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S₀, x * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S₀,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (theta : SLP f.natDegree)
    (htheta_inv : ∀ s ∈ S₀, ∀ x : Fin f.natDegree → ℂ, (theta.relabel s).eval x = theta.eval x) :
    (pairCheckAlpha0P f a aGens cosets theta).run O = true ↔
      Function.Injective (fun j => slpVal ℓ (theta.relabel (cosets.get j))) := by
  classical
  let N := cosets.length
  let L := orbit aGens ⟨0, hpos⟩
  have hL_val := oValid_orbit aGens ⟨0, hpos⟩
  have hL_cl := orbit_closed aGens ⟨0, hpos⟩
  have hL_pref := prefix_orbit aGens ⟨0, hpos⟩
  have hL_keys : ∀ i : Fin f.natDegree, i ∈ orbKeys L := fun i => by
    rw [mem_orbKeys_iff hL_val hL_cl hL_pref]
    obtain ⟨s, hs, hsi⟩ := hS_trans i
    exact ⟨s, haGens.symm ▸ hGA (hSG hs), hsi⟩
  have htransv_mem : ∀ i : Fin f.natDegree, transv L i ∈ A := fun i => by
    rw [← haGens]; exact (transv_spec hL_val (hL_keys i)).1
  have htransv_act : ∀ i : Fin f.natDegree, transv L i ⟨0, hpos⟩ = i := fun i =>
    (transv_spec hL_val (hL_keys i)).2
  have htransv_0 : transv L ⟨0, hpos⟩ = 1 := transv_base hL_pref
  let E : Fin N → SLP f.natDegree := fun j => theta.relabel (cosets.get j)
  let M := f.natDegree * N
  let E_all : Fin M → SLP f.natDegree := fun k =>
    let i : Fin f.natDegree := ⟨k.1 / N, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
    let j : Fin N := ⟨k.1 % N, Nat.mod_lt k.1 hc_pos⟩
    (E j).relabel (transv L i)
  have hA0_stab_E : ∀ x ∈ A₀, ∀ y : Fin f.natDegree → ℂ,
      Multiset.map (fun j : Fin N => ((E j).relabel x).eval y) Finset.univ.val =
      Multiset.map (fun j : Fin N => (E j).eval y) Finset.univ.val :=
    slp_cosets_stable_sub' S₀ A₀ cosets hcos hcos_uniq theta htheta_inv
  have hGal_trans : ∀ π ∈ GalLab f ℓ, ∀ i : Fin f.natDegree,
      ∃ a₀ ∈ A₀, π * transv L i = transv L (π i) * a₀ := fun π hπ i => by
    refine ⟨(transv L (π i))⁻¹ * π * transv L i, ?_, by group⟩
    refine hA0_mem _ (A.mul_mem (A.mul_mem (A.inv_mem (htransv_mem _)) (hGA hπ)) (htransv_mem _)) ?_
    simp only [Perm.mul_apply, htransv_act i]
    rw [Perm.inv_eq_iff_eq]; exact (htransv_act (π i)).symm
  have hstab_all : ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun k : Fin M => slpVal ℓ ((E_all k).relabel π)) =
      Finset.univ.val.map fun k : Fin M => slpVal ℓ (E_all k) := by
    intro π hπ
    let eIJ : Fin f.natDegree × Fin N ≃ Fin M :=
      { toFun := fun p => ⟨p.1.1 * N + p.2.1, by
          calc p.1.1 * N + p.2.1 < p.1.1 * N + N := Nat.add_lt_add_left p.2.2 _
            _ = (p.1.1 + 1) * N := by ring
            _ ≤ f.natDegree * N := Nat.mul_le_mul_right N p.1.2⟩
        invFun := fun k =>
          (⟨k.1 / N, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩,
           ⟨k.1 % N, Nat.mod_lt k.1 hc_pos⟩)
        left_inv := fun ⟨i, j⟩ => Prod.ext
          (Fin.ext (by dsimp only; rw [add_comm (i.1 * N), Nat.add_mul_div_right _ _ hc_pos,
            Nat.div_eq_of_lt j.2, zero_add]))
          (Fin.ext (by dsimp only; rw [add_comm (i.1 * N), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]))
        right_inv := fun k => Fin.ext (by dsimp only; rw [Nat.mul_comm (k.1 / N) N, Nat.div_add_mod]) }
    have heval_pair : ∀ (i : Fin f.natDegree) (j : Fin N),
        E_all (eIJ (i, j)) = (E j).relabel (transv L i) := fun i j => by
      dsimp only [E_all, eIJ]
      have hd : (i.1 * N + j.1) / N = i.1 := by
        rw [add_comm (i.1 * N), Nat.add_mul_div_right _ _ hc_pos, Nat.div_eq_of_lt j.2, zero_add]
      have hm : (i.1 * N + j.1) % N = j.1 := by
        rw [add_comm (i.1 * N), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      exact congrArg₂ (fun j' i' => (E j').relabel (transv L i')) (Fin.ext hm) (Fin.ext hd)
    have hre_univ : (Finset.univ.val : Multiset (Fin M)) =
        (Finset.univ.val : Multiset (Fin f.natDegree × Fin N)).map eIJ :=
      (congrArg Finset.val (Finset.map_univ_equiv eIJ)).symm
    rw [hre_univ, Multiset.map_map, Multiset.map_map]
    have hprod_bind : ∀ (F : Fin f.natDegree × Fin N → ℂ),
        Multiset.map F (Finset.univ.val : Multiset (Fin f.natDegree × Fin N)) =
        (Finset.univ.val : Multiset (Fin f.natDegree)).bind fun i =>
          Multiset.map (fun j : Fin N => F (i, j)) Finset.univ.val := fun F => by
      have hval : (Finset.univ.val : Multiset (Fin f.natDegree × Fin N)) =
          (Finset.univ.val : Multiset (Fin f.natDegree)).bind fun i =>
            Multiset.map (fun j : Fin N => (i, j)) Finset.univ.val := by
        rw [← Finset.univ_product_univ, Finset.product_val]; rfl
      rw [hval, Multiset.map_bind]
      refine Multiset.bind_congr fun i _ => ?_
      rw [Multiset.map_map]; rfl
    have h_step : ∀ i : Fin f.natDegree,
        Multiset.map (fun j : Fin N => slpVal ℓ (((E j).relabel (transv L i)).relabel π))
          Finset.univ.val =
        Multiset.map (fun j : Fin N => slpVal ℓ ((E j).relabel (transv L (π i))))
          Finset.univ.val := fun i => by
      obtain ⟨a₀, ha₀, heq⟩ := hGal_trans π hπ i
      have hsub : ∀ j : Fin N,
          slpVal ℓ (((E j).relabel (transv L i)).relabel π) =
          ((E j).relabel a₀).eval (fun idx => (ℓ (transv L (π i) idx) : ℂ)) := fun j => by
        simp only [slpVal]; rw [← slp_relabel_mul', heq, slp_relabel_mul', SLP.eval_relabel]; rfl
      have hrhs : ∀ j : Fin N,
          slpVal ℓ ((E j).relabel (transv L (π i))) =
          (E j).eval (fun idx => (ℓ (transv L (π i) idx) : ℂ)) := fun j => by
        simp only [slpVal, SLP.eval_relabel]; rfl
      simp_rw [hsub, hrhs]
      exact hA0_stab_E a₀ ha₀ _
    calc Multiset.map ((fun k => slpVal ℓ ((E_all k).relabel π)) ∘ eIJ) Finset.univ.val
        = (Finset.univ.val : Multiset (Fin f.natDegree)).bind fun i =>
            Multiset.map (fun j : Fin N => slpVal ℓ ((E_all (eIJ (i, j))).relabel π)) Finset.univ.val :=
              hprod_bind _
      _ = (Finset.univ.val : Multiset (Fin f.natDegree)).bind fun i =>
            Multiset.map (fun j : Fin N => slpVal ℓ ((E j).relabel (transv L (π i))))
              Finset.univ.val := by
              refine Multiset.bind_congr fun i _ => ?_
              simp_rw [heval_pair]; exact h_step i
      _ = (Finset.univ.val.map π).bind fun i' =>
            Multiset.map (fun j : Fin N => slpVal ℓ ((E j).relabel (transv L i')))
              Finset.univ.val := by rw [Multiset.bind_map]
      _ = (Finset.univ.val : Multiset (Fin f.natDegree)).bind fun i' =>
            Multiset.map (fun j : Fin N => slpVal ℓ ((E j).relabel (transv L i')))
              Finset.univ.val := by
              rw [show (Finset.univ.val.map π : Multiset (Fin f.natDegree)) =
                (Finset.univ.map π.toEmbedding).val from rfl, Finset.map_univ_equiv]
      _ = Multiset.map ((fun k => slpVal ℓ (E_all k)) ∘ eIJ) Finset.univ.val := by
              rw [hprod_bind]; simp only [Function.comp_def, heval_pair]
  let prec := Core.resPrec f M E_all
  let Ksep := Core.resK f M E_all
  let c := (Core.labApproxP f a prec).run O
  let vals : List (ℚ × ℚ) := List.ofFn fun j : Fin N => (E j).evalApprox prec fun i => c.getD i (0, 0)
  have herr : ∀ j : Fin N, ‖toC (vals.getD j (0, 0)) - slpVal ℓ (E j)‖ ≤ ((2 : ℝ) ^ (Ksep + 3))⁻¹ := by
    intro j
    have hm := hg.1
    obtain ⟨-, hc⟩ := Core.labApprox_spec hO hg prec
    have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ polySize f := fun k => Core.norm_root_le hm (ℓ k).2
    have hxy : ∀ k : Fin f.natDegree, ‖toC (c.getD k (0, 0)) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ prec)⁻¹ := fun k => by
      have := (hc k).le; rwa [zpow_neg, zpow_natCast] at this
    let kj : Fin M := ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left N hpos)⟩
    have hE_kj : E_all kj = (E j).relabel (transv L ⟨0, hpos⟩) := by
      dsimp only [E_all, kj]
      have h0 : (⟨j.1 / N, Nat.div_lt_of_lt_mul (lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_right N hpos))⟩ :
          Fin f.natDegree) = ⟨0, hpos⟩ := Fin.ext (Nat.div_eq_of_lt j.2)
      have hj : (⟨j.1 % N, Nat.mod_lt _ hc_pos⟩ : Fin N) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
      rw [h0, hj]
    have hΔj : Core.slpΔ (E j) ≤ ((List.ofFn E_all).map Core.slpΔ).sum := by
      have hΔ_eq : Core.slpΔ (E j) = Core.slpΔ (E_all kj) := by
        rw [hE_kj]; simp only [Core.slpΔ, slp_size_relabel, slp_deg_relabel]
      rw [hΔ_eq]; exact Core.slpΔ_le_sum_ofFn E_all kj
    have hprec : prec = Ksep + 3 + ((List.ofFn E_all).map Core.slpΔ).sum * (polySize f + 4) := rfl
    have hp : Core.slpΔ (E j) * (polySize f + 4) ≤ prec := by
      rw [hprec]
      calc Core.slpΔ (E j) * (polySize f + 4) ≤ ((List.ofFn E_all).map Core.slpΔ).sum * (polySize f + 4) :=
            Nat.mul_le_mul_right _ hΔj
        _ ≤ _ := Nat.le_add_left _ _
    have hget : vals.getD j (0, 0) = (E j).evalApprox prec fun i => c.getD i (0, 0) := by
      simp [vals, List.getElem_ofFn]
    rw [hget]
    refine (Core.slp_err (E j) (fun k => (ℓ k : ℂ)) _ hroot hxy hp).trans ?_
    calc ((2 : ℝ) ^ prec)⁻¹ * 2 ^ (Core.slpΔ (E j) * (polySize f + 4))
        ≤ ((2 : ℝ) ^ prec)⁻¹ * 2 ^ (((List.ofFn E_all).map Core.slpΔ).sum * (polySize f + 4)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔj)) (by positivity)
      _ = ((2 : ℝ) ^ (Ksep + 3))⁻¹ := by
          rw [hprec, pow_add, mul_inv]; field_simp
  have hE0 : ∀ q : Fin N,
      slpVal ℓ (E_all ⟨q.1, lt_of_lt_of_le q.2 (Nat.le_mul_of_pos_left N hpos)⟩) = slpVal ℓ (E q) := by
    intro q
    dsimp only [E_all]
    have h0 : (⟨q.1 / N, Nat.div_lt_of_lt_mul (lt_of_lt_of_le q.2 (Nat.le_mul_of_pos_right N hpos))⟩ :
        Fin f.natDegree) = ⟨0, hpos⟩ := Fin.ext (Nat.div_eq_of_lt q.2)
    have hq : (⟨q.1 % N, Nat.mod_lt _ hc_pos⟩ : Fin N) = q := Fin.ext (Nat.mod_eq_of_lt q.2)
    rw [h0, hq, htransv_0]
    simp [slpVal, SLP.eval_relabel]
  have hrun_eq : (pairCheckAlpha0P f a aGens cosets theta).run O =
      (Core.pairCheckP ((1 / 2) ^ (2 * Ksep + 2)) vals).run O := by
    unfold pairCheckAlpha0P
    simp only [hpos, hc_pos, and_self, ↓reduceDIte, Prog.run_bind]
    have hL_def : (orbitP aGens ⟨0, hpos⟩).run O = L := run_orbitP O aGens ⟨0, hpos⟩
    rw [hL_def, Core.run_powQP hO]
  rw [hrun_eq, Core.run_pairCheckP hO]
  unfold Core.pairOK
  have hvlen : vals.length = N := by simp [vals]
  have hcast_half : (((((1 / 2 : ℚ) ^ (2 * Ksep + 2) : ℚ) : ℝ))) = (((2 : ℝ) ^ (Ksep + 1))⁻¹) ^ 2 := by
    push_cast
    rw [one_div, inv_pow, inv_pow, ← pow_mul]
    congr 2
    ring
  constructor
  · intro h i j heq
    by_contra hij
    have hgap := h i.1 j.1 (by omega) (by omega) (fun h' => hij (Fin.ext h'))
    rw [← Rat.cast_lt (K := ℝ), Core.distSq_cast, hcast_half] at hgap
    have h1 := herr i
    have h2 := herr j
    have htri : ‖toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))‖ ≤
        ((2 : ℝ) ^ (Ksep + 3))⁻¹ + ((2 : ℝ) ^ (Ksep + 3))⁻¹ := by
      have hsub : toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0)) =
          (toC (vals.getD i.1 (0, 0)) - slpVal ℓ (E i)) -
          (toC (vals.getD j.1 (0, 0)) - slpVal ℓ (E j)) := by
        dsimp only [E] at heq ⊢; rw [heq]; ring
      rw [hsub]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hlt : ((2 : ℝ) ^ (Ksep + 3))⁻¹ + ((2 : ℝ) ^ (Ksep + 3))⁻¹ < ((2 : ℝ) ^ (Ksep + 1))⁻¹ := by
      have hp : (0 : ℝ) < (2 : ℝ) ^ (Ksep + 1) := by positivity
      rw [show (2 : ℝ) ^ (Ksep + 3) = 4 * (2 : ℝ) ^ (Ksep + 1) by ring]
      field_simp [hp.ne']
      norm_num
    have hlt' : ‖toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))‖ < ((2 : ℝ) ^ (Ksep + 1))⁻¹ :=
      htri.trans_lt hlt
    have hsq : ‖toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))‖ ^ 2 <
        (((2 : ℝ) ^ (Ksep + 1))⁻¹) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0)))]) hlt'
    linarith
  · intro hinj i j hi hj hij
    have hi' : i < N := by omega
    have hj' : j < N := by omega
    have hne : slpVal ℓ (E ⟨i, hi'⟩) ≠ slpVal ℓ (E ⟨j, hj'⟩) :=
      fun h => hij (congrArg Fin.val (hinj h))
    have hsep := Core.res_sep hg.1 ℓ E_all hstab_all
      (i := ⟨i, lt_of_lt_of_le hi' (Nat.le_mul_of_pos_left N hpos)⟩)
      (j := ⟨j, lt_of_lt_of_le hj' (Nat.le_mul_of_pos_left N hpos)⟩) (by
        rw [hE0 ⟨i, hi'⟩, hE0 ⟨j, hj'⟩]; exact hne)
    rw [hE0 ⟨i, hi'⟩, hE0 ⟨j, hj'⟩] at hsep
    have h1 := herr ⟨i, hi'⟩
    have h2 := herr ⟨j, hj'⟩
    have htri : ‖slpVal ℓ (E ⟨i, hi'⟩) - slpVal ℓ (E ⟨j, hj'⟩)‖ ≤
        ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ +
        (‖toC (vals.getD i (0, 0)) - slpVal ℓ (E ⟨i, hi'⟩)‖ +
          ‖toC (vals.getD j (0, 0)) - slpVal ℓ (E ⟨j, hj'⟩)‖) := by
      have he : slpVal ℓ (E ⟨i, hi'⟩) - slpVal ℓ (E ⟨j, hj'⟩) =
          (toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))) -
          ((toC (vals.getD i (0, 0)) - slpVal ℓ (E ⟨i, hi'⟩)) -
            (toC (vals.getD j (0, 0)) - slpVal ℓ (E ⟨j, hj'⟩))) := by ring
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    have hlt : ((2 : ℝ) ^ (Ksep + 1))⁻¹ <
        ((2 : ℝ) ^ Ksep)⁻¹ - (((2 : ℝ) ^ (Ksep + 3))⁻¹ + ((2 : ℝ) ^ (Ksep + 3))⁻¹) := by
      have hp : (0 : ℝ) < (2 : ℝ) ^ Ksep := by positivity
      rw [show (2 : ℝ) ^ (Ksep + 1) = 2 * (2 : ℝ) ^ Ksep by ring,
          show (2 : ℝ) ^ (Ksep + 3) = 8 * (2 : ℝ) ^ Ksep by ring]
      field_simp [hp.ne']
      norm_num
    have hnorm : ((2 : ℝ) ^ (Ksep + 1))⁻¹ < ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ := by
      linarith
    rw [← Rat.cast_lt (K := ℝ), Core.distSq_cast, hcast_half]
    have hpos_half : (0 : ℝ) < ((2 : ℝ) ^ (Ksep + 1))⁻¹ := by positivity
    exact sq_lt_sq' (by linarith) hnorm

lemma pairCheckAlpha0P_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ))
      (aGens cosets : List (Perm (Fin f.natDegree))) (theta : SLP f.natDegree),
      (pairCheckAlpha0P f a aGens cosets theta).cost O ≤
        K * (f.natDegree + inSize f a + aGens.length + cosets.length + slpMeasure theta + 2) ^ K := by
  have ⟨K₀, hK₀⟩ := hO.cost
  have ⟨KA, hKA⟩ := hA
  have ⟨K₁, hK₁⟩ := Core.labApprox_cost hO hA
  let KB : ℕ → ℕ := fun Y => (((Y * Y * ((Y + 1) ^ 3 + 1)) * (Y + 2) + 2) * ((Y * Y) * (Y * Y) + 1) ^ 2)
  let PB : ℕ → ℕ := fun Y => KB Y + 3 + (Y * Y * ((Y + 1) ^ 3 + 1)) * (Y + 4)
  let E' : ℕ → ℕ := fun Y => Y + PB Y + Core.matchExp (Y + PB Y) (Y + PB Y + 2) + 2
  let W : ℕ → ℕ := fun Y => KA * (Y + E' Y + 2) ^ KA + 12
  let AV : ℕ → ℕ := fun Y => 2 * ((Y + W Y + 2) * Y + 2 * PB Y + 4) + 6
  let G : ℕ → ℕ := fun Y =>
    Y * (Y * Y * (K₀ * 3 ^ K₀)) +
    K₁ * (Y + PB Y + 2) ^ K₁ +
    (Y * Y) * (K₀ * 3 ^ K₀) +
    (2 * KB Y + 2) * (K₀ * ((2 * KB Y + 3) * 6 + 4 + 2) ^ K₀) +
    Y * Y * 6 * (K₀ * (16 * AV Y + (4 * (KB Y + 1) + 4) + 2) ^ K₀)
  have hKB : Core.PolyB KB := Core.polyB_mul
    (Core.polyB_add (Core.polyB_mul (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id)
      (Core.polyB_add (Core.polyB_pow (Core.polyB_add Core.polyB_id (Core.polyB_const 1)) 3) (Core.polyB_const 1)))
      (Core.polyB_add Core.polyB_id (Core.polyB_const 2))) (Core.polyB_const 2))
    (Core.polyB_pow (Core.polyB_add (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id)
      (Core.polyB_mul Core.polyB_id Core.polyB_id)) (Core.polyB_const 1)) 2)
  have hPB : Core.PolyB PB := Core.polyB_add (Core.polyB_add hKB (Core.polyB_const 3))
    (Core.polyB_mul (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id)
      (Core.polyB_add (Core.polyB_pow (Core.polyB_add Core.polyB_id (Core.polyB_const 1)) 3) (Core.polyB_const 1)))
      (Core.polyB_add Core.polyB_id (Core.polyB_const 4)))
  have hYPB : Core.PolyB fun Y => Y + PB Y := Core.polyB_add Core.polyB_id hPB
  have hE' : Core.PolyB E' := Core.polyB_add (Core.polyB_add hYPB
    (Core.polyB_comp (h := fun Y => Core.matchExp Y (Y + 2)) (g := fun X => X + PB X)
      Core.polyB_matchExp hYPB)) (Core.polyB_const 2)
  have hW : Core.PolyB W := Core.polyB_add (Core.polyB_mul (Core.polyB_const KA)
    (Core.polyB_pow (Core.polyB_add (Core.polyB_add Core.polyB_id hE') (Core.polyB_const 2)) KA)) (Core.polyB_const 12)
  have hAV : Core.PolyB AV := Core.polyB_add (Core.polyB_mul (Core.polyB_const 2)
    (Core.polyB_add (Core.polyB_add
      (Core.polyB_mul (Core.polyB_add (Core.polyB_add Core.polyB_id hW) (Core.polyB_const 2)) Core.polyB_id)
      (Core.polyB_mul (Core.polyB_const 2) hPB)) (Core.polyB_const 4))) (Core.polyB_const 6)
  have hG : Core.PolyB G := Core.polyB_add (Core.polyB_add (Core.polyB_add (Core.polyB_add
    (Core.polyB_mul Core.polyB_id (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id) (Core.polyB_const _)))
    (Core.polyB_mul (Core.polyB_const K₁) (Core.polyB_pow (Core.polyB_add hYPB (Core.polyB_const 2)) K₁)))
    (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id) (Core.polyB_const _)))
    (Core.polyB_mul (Core.polyB_add (Core.polyB_mul (Core.polyB_const 2) hKB) (Core.polyB_const 2))
      (Core.polyB_mul (Core.polyB_const K₀) (Core.polyB_pow
        (Core.polyB_add (Core.polyB_add (Core.polyB_mul
          (Core.polyB_add (Core.polyB_mul (Core.polyB_const 2) hKB) (Core.polyB_const 3)) (Core.polyB_const 6))
          (Core.polyB_const 4)) (Core.polyB_const 2)) K₀))))
    (Core.polyB_mul (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id) (Core.polyB_const 6))
      (Core.polyB_mul (Core.polyB_const K₀) (Core.polyB_pow (Core.polyB_add (Core.polyB_add
        (Core.polyB_mul (Core.polyB_const 16) hAV)
        (Core.polyB_add (Core.polyB_mul (Core.polyB_const 4) (Core.polyB_add hKB (Core.polyB_const 1))) (Core.polyB_const 4)))
        (Core.polyB_const 2)) K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a aGens cosets theta => le_trans ?_ (hK _)⟩
  set Y := f.natDegree + inSize f a + aGens.length + cosets.length + slpMeasure theta
  unfold pairCheckAlpha0P
  split_ifs with hpos
  · let N := cosets.length
    rw [Prog.cost_bind]
    have hc_orb : (orbitP aGens ⟨0, hpos.1⟩).cost O ≤ Y * (Y * Y * (K₀ * 3 ^ K₀)) := by
      have h1 := cost_orbitP_le O aGens ⟨0, hpos.1⟩
      have hcost : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
      exact h1.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hcost))
    let L := (orbitP aGens ⟨0, hpos.1⟩).run O
    let E : Fin N → SLP f.natDegree := fun j => theta.relabel (cosets.get j)
    let M := f.natDegree * N
    let E_all : Fin M → SLP f.natDegree := fun k =>
      (E ⟨k.1 % N, Nat.mod_lt k.1 hpos.2⟩).relabel
        (transv L ⟨k.1 / N, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩)
    let prec := Core.resPrec f M E_all
    let Ksep := Core.resK f M E_all
    have hΔ_all : ((List.ofFn E_all).map Core.slpΔ).sum ≤ Y * Y * ((Y + 1) ^ 3 + 1) := by
      have hitem : ∀ Q ∈ (List.ofFn E_all).map Core.slpΔ, Q ≤ (Y + 1) ^ 3 + 1 := fun Q hQ => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hQ
        obtain ⟨idx, rfl⟩ := List.mem_ofFn.1 hk
        have hsz : (E_all idx).size = theta.size := by simp only [E_all, E, slp_size_relabel]
        have hdg : (E_all idx).deg = theta.deg := by simp only [E_all, E, slp_deg_relabel]
        have hsz_le : theta.size ≤ Y := by have : slpMeasure theta = theta.size + theta.deg := rfl; omega
        have hdg_le : theta.deg ≤ Y := by have : slpMeasure theta = theta.size + theta.deg := rfl; omega
        simp only [Core.slpΔ, hsz, hdg]
        calc (theta.size + 1) ^ 2 * (theta.deg + 1) + 1 ≤ (Y + 1) ^ 2 * (Y + 1) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) 1
          _ = (Y + 1) ^ 3 + 1 := by ring
      have hsum := List.sum_le_length_nsmul ((List.ofFn E_all).map Core.slpΔ) ((Y + 1) ^ 3 + 1) hitem
      rw [List.length_map, List.length_ofFn, smul_eq_mul] at hsum
      exact hsum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
    have hps : polySize f ≤ Y := by
      have h1 : polySize f ≤ inSize f a := by simp [inSize]
      omega
    have hKsep_le : Ksep ≤ KB Y := by
      simp only [Ksep, Core.resK, KB]
      have hM_le : M ≤ Y * Y := Nat.mul_le_mul (by omega) (by omega)
      exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hΔ_all (by omega)) 2)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul hM_le hM_le) 1) 2)
    have hprec_le : prec ≤ PB Y := by
      simp only [prec, Core.resPrec, PB]
      exact Nat.add_le_add (Nat.add_le_add hKsep_le le_rfl) (Nat.mul_le_mul hΔ_all (by omega))
    have hc_approx : (Core.labApproxP f a prec).cost O ≤ K₁ * (Y + PB Y + 2) ^ K₁ :=
      (hK₁ f a prec).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc_st1 : (stepsP ((List.ofFn E).map SLP.size).sum).cost O ≤ (Y * Y) * (K₀ * 3 ^ K₀) := by
      refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
      have hitem : ∀ s ∈ (List.ofFn E).map SLP.size, s ≤ Y := fun s hs => by
        obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hs
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hQ
        have h1 : (E j).size = theta.size := slp_size_relabel _ _
        have h2 : slpMeasure theta = theta.size + theta.deg := rfl
        omega
      have hs := List.sum_le_length_nsmul ((List.ofFn E).map SLP.size) Y hitem
      rw [List.length_map, List.length_ofFn, smul_eq_mul] at hs
      exact hs.trans (Nat.mul_le_mul (by omega) le_rfl)
    have hr12 : ratSize (1 / 2 : ℚ) ≤ 6 := by
      have hnum : (1 / 2 : ℚ).num = 1 := by norm_num
      have hden : (1 / 2 : ℚ).den = 2 := by norm_num
      simp only [ratSize, hnum, hden, bitLen]
      decide
    have hr1 : ratSize (1 : ℚ) = 4 := by simp [ratSize, bitLen]
    have hc_pow : (Core.powQP (1 / 2) (2 * Ksep + 2)).cost O ≤
        (2 * KB Y + 2) * (K₀ * ((2 * KB Y + 3) * 6 + 4 + 2) ^ K₀) := by
      have h := Core.cost_powQP hO hK₀ (1 / 2) (2 * Ksep + 2)
      rw [hr1] at h
      refine h.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      have := Nat.mul_le_mul (by omega : 2 * Ksep + 2 + 1 ≤ 2 * KB Y + 3) hr12
      omega
    let c := (Core.labApproxP f a prec).run O
    let vals : List (ℚ × ℚ) := List.ofFn fun j : Fin N => (E j).evalApprox prec fun i => c.getD i (0, 0)
    have hP'_le : Core.matchPrec f a prec ≤ E' Y := by
      have h1 := Core.matchPrec_le f a prec
      have h2 := Core.matchExp_mono (n := inSize f a + prec) (n' := Y + PB Y)
        (T := inSize f a + prec + 2) (T' := Y + PB Y + 2) (by omega) (by omega)
      simp only [E']; omega
    have hcw : ∀ w ∈ c, approxSize w ≤ KA * (Y + E' Y + 2) ^ KA + 6 := fun w hw => by
      rcases Core.labApprox_mem hO hw with hw | rfl
      · have h1 := Core.approxSize_le_of_mem hw
        have h2 := hKA (.approxRoots f (Core.matchPrec f a prec))
        change approxListSize (ansRoots O f (Core.matchPrec f a prec)) ≤
          KA * (polySize f + Core.matchPrec f a prec + 2) ^ KA at h2
        have h3 : KA * (polySize f + Core.matchPrec f a prec + 2) ^ KA ≤ KA * (Y + E' Y + 2) ^ KA :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        omega
      · rw [Core.approxSize_zero]; omega
    have hy : ∀ i, approxSize (c.getD i (0, 0)) ≤ W Y := fun i =>
      (Core.approxSize_getD_le hcw i).trans (by simp only [W]; omega)
    have hD0 : 0 < 2 ^ prec := by positivity
    have hval : ∀ w ∈ vals, approxSize w ≤ AV Y - 6 := fun w hw => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hw
      have hszE : (E j).size ≤ Y := by
        have : (E j).size = theta.size := slp_size_relabel _ _
        have : slpMeasure theta = theta.size + theta.deg := rfl; omega
      have hdgE : (E j).deg ≤ Y := by
        have : (E j).deg = theta.deg := slp_deg_relabel _ _
        have : slpMeasure theta = theta.size + theta.deg := rfl; omega
      have hs := Core.cSmall_evalApprox (E j) prec (fun i : Fin f.natDegree => c.getD i (0, 0))
        (fun i => hy i) hszE hdgE
      have h1 := Core.ratSize_le_of_small hD0 (le_refl (2 ^ prec)) hs.1
      have h2 := Core.ratSize_le_of_small hD0 (le_refl (2 ^ prec)) hs.2
      have hsz_mono : 2 * ((Y + W Y + 2) * Y + 2 * prec + 4) ≤ AV Y - 6 := by
        simp only [AV]; omega
      show approxSize ((E j).evalApprox prec fun i => c.getD i (0, 0)) ≤ AV Y - 6
      unfold approxSize; omega
    have hrat_half : ratSize ((1 / 2 : ℚ) ^ (2 * Ksep + 2)) ≤ 4 * (KB Y + 1) + 4 := by
      have hden0 : 0 < (2 ^ (2 * Ksep + 2) : ℕ) := by positivity
      have hsm : Core.Small (2 ^ (2 * Ksep + 2)) 1 0 ((1 / 2 : ℚ) ^ (2 * Ksep + 2)) := by
        refine ⟨⟨1, ?_⟩, ?_⟩
        · push_cast
          rw [pow_one, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
        · rw [abs_of_nonneg (by positivity), pow_zero]
          exact pow_le_one₀ (by norm_num) (by norm_num)
      have hr := Core.ratSize_le_of_small hden0 (le_refl (2 ^ (2 * Ksep + 2))) hsm
      omega
    have hc_pair : (Core.pairCheckP ((1 / 2) ^ (2 * Ksep + 2)) vals).cost O ≤
        Y * Y * 6 * (K₀ * (16 * AV Y + (4 * (KB Y + 1) + 4) + 2) ^ K₀) := by
      have hv : ∀ k, approxSize (vals.getD k (0, 0)) ≤ AV Y := fun k =>
        (Core.approxSize_getD_le hval k).trans (by simp only [AV]; omega)
      refine (Core.cost_le_of_allQ_size O hK₀ _ (Core.allQ_mono O (fun q hq => ?_) _
        (Core.allQ_pairCheckP hO _ vals hv))).trans (Nat.mul_le_mul ?_ le_rfl)
      · omega
      · refine (Core.queries_pairCheckP _ vals).trans ?_
        rw [show vals.length = N by simp [vals]]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
    rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Core.run_powQP hO]
    have h1 := Nat.add_le_add hc_orb (Nat.add_le_add hc_approx (Nat.add_le_add hc_st1
      (Nat.add_le_add hc_pow hc_pair)))
    exact h1.trans (by dsimp only [G]; omega)
  · simp only [Prog.cost_pure']
    exact Nat.zero_le _

lemma scan5Aux_mem {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {aGens cosets : List (Perm (Fin f.natDegree))}
    {build : ℤ → ℤ → ℤ → ℤ → ℤ → SLP f.natDegree}
    {quints : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {theta : SLP f.natDegree}
    (hrun : (scan5Aux f a aGens cosets build quints).run O = some theta) :
    ∃ q ∈ quints, theta = build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  induction quints with
  | nil => simp [scan5Aux] at hrun
  | cons q rest ih =>
    simp only [scan5Aux, Prog.run_bind] at hrun
    cases hok : (pairCheckAlpha0P f a aGens cosets
        (build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)).run O with
    | true =>
      rw [hok] at hrun
      simp only [↓reduceIte, Prog.run_pure'] at hrun
      exact ⟨q, List.mem_cons_self, (Option.some.inj hrun).symm⟩
    | false =>
      rw [hok] at hrun
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨q', hq', heq⟩ := ih hrun
      exact ⟨q', List.mem_cons_of_mem _ hq', heq⟩

lemma scan5Aux_sound {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hpos : 0 < f.natDegree)
    (S A S₀ A₀ : Subgroup (Perm (Fin f.natDegree)))
    (aGens cosets : List (Perm (Fin f.natDegree)))
    (haGens : genGroup aGens = A)
    (hSG : S ≤ GalLab f ℓ) (hGA : GalLab f ℓ ≤ A)
    (hS_trans : ∀ y : Fin f.natDegree, ∃ s ∈ S, s ⟨0, hpos⟩ = y)
    (hA0_mem : ∀ x ∈ A, x ⟨0, hpos⟩ = ⟨0, hpos⟩ → x ∈ A₀)
    (hc_pos : 0 < cosets.length)
    (hcos : ∀ x ∈ A₀, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S₀, x * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S₀,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (build : ℤ → ℤ → ℤ → ℤ → ℤ → SLP f.natDegree)
    (hinv : ∀ q : ℤ × ℤ × ℤ × ℤ × ℤ, ∀ s ∈ S₀, ∀ x : Fin f.natDegree → ℂ,
      ((build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).relabel s).eval x =
        (build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).eval x)
    (quints : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (theta : SLP f.natDegree)
    (hrun : (scan5Aux f a aGens cosets build quints).run O = some theta) :
    ∃ q ∈ quints, theta = build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
      Function.Injective (fun j => slpVal ℓ (theta.relabel (cosets.get j))) := by
  induction quints with
  | nil => simp [scan5Aux] at hrun
  | cons q rest ih =>
    simp only [scan5Aux, Prog.run_bind] at hrun
    cases hok : (pairCheckAlpha0P f a aGens cosets
        (build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)).run O with
    | true =>
      rw [hok] at hrun
      simp only [↓reduceIte, Prog.run_pure'] at hrun
      obtain rfl := Option.some.inj hrun
      refine ⟨q, List.mem_cons_self, rfl, ?_⟩
      exact (pairCheckAlpha0P_spec hO hg hpos S A S₀ A₀ aGens cosets haGens hSG hGA hS_trans
        hA0_mem hc_pos hcos hcos_uniq _ (hinv q)).1 hok
    | false =>
      rw [hok] at hrun
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨q', hq', hth, hinj⟩ := ih hrun
      exact ⟨q', List.mem_cons_of_mem _ hq', hth, hinj⟩

lemma scan5Aux_complete {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hpos : 0 < f.natDegree)
    (S A S₀ A₀ : Subgroup (Perm (Fin f.natDegree)))
    (aGens cosets : List (Perm (Fin f.natDegree)))
    (haGens : genGroup aGens = A)
    (hSG : S ≤ GalLab f ℓ) (hGA : GalLab f ℓ ≤ A)
    (hS_trans : ∀ y : Fin f.natDegree, ∃ s ∈ S, s ⟨0, hpos⟩ = y)
    (hA0_mem : ∀ x ∈ A, x ⟨0, hpos⟩ = ⟨0, hpos⟩ → x ∈ A₀)
    (hc_pos : 0 < cosets.length)
    (hcos : ∀ x ∈ A₀, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S₀, x * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S₀,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (build : ℤ → ℤ → ℤ → ℤ → ℤ → SLP f.natDegree)
    (hinv : ∀ q : ℤ × ℤ × ℤ × ℤ × ℤ, ∀ s ∈ S₀, ∀ x : Fin f.natDegree → ℂ,
      ((build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).relabel s).eval x =
        (build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).eval x)
    (quints : List (ℤ × ℤ × ℤ × ℤ × ℤ))
    (hex : ∃ q ∈ quints, Function.Injective (fun j => slpVal ℓ
      ((build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).relabel (cosets.get j)))) :
    ∃ theta, (scan5Aux f a aGens cosets build quints).run O = some theta := by
  induction quints with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons q rest ih =>
    simp only [scan5Aux, Prog.run_bind]
    cases hok : (pairCheckAlpha0P f a aGens cosets
        (build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)).run O with
    | true =>
      simp only [↓reduceIte, Prog.run_pure']
      exact ⟨_, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨q', hq', hinj⟩ := hex
      rcases List.mem_cons.1 hq' with rfl | hqrest
      · exact absurd ((pairCheckAlpha0P_spec hO hg hpos S A S₀ A₀ aGens cosets haGens hSG hGA
          hS_trans hA0_mem hc_pos hcos hcos_uniq _ (hinv q')).2 hinj) (by rw [hok]; simp)
      · exact ih ⟨q', hqrest, hinj⟩

theorem famLBoxScanP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (aGens cosets : List (Perm (Fin f.natDegree)))
      (build : ℤ → ℤ → ℤ → ℤ → ℤ → SLP f.natDegree) (D M : ℕ),
      (∀ q ∈ box5Quints D, slpMeasure (build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ M) →
      (famLBoxScanP f a aGens cosets build D).cost O ≤
        K * ((D + 1) ^ 5 + f.natDegree + inSize f a + aGens.length + cosets.length + M + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kp, hKp⟩ := pairCheckAlpha0P_cost hO hA
  let Bfn : ℕ → ℕ := fun Y => (Y + 1) * (K₀ * 3 ^ K₀) + Y * (Kp * (Y + 2) ^ Kp)
  have hB : PolyB Bfn := polyB_add
    (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀)))
    (polyB_mul polyB_id (polyB_mul (polyB_const Kp) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kp)))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a aGens cosets build D M hM => le_trans ?_ (hK _)⟩
  let Y := (D + 1) ^ 5 + f.natDegree + inSize f a + aGens.length + cosets.length + M
  have haux : ∀ quints : List (ℤ × ℤ × ℤ × ℤ × ℤ),
      (∀ q ∈ quints, slpMeasure (build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ M) →
      (scan5Aux f a aGens cosets build quints).cost O ≤
        quints.length * (Kp * (Y + 2) ^ Kp) := by
    intro quints hqM
    induction quints with
    | nil => simp [scan5Aux]
    | cons q rest ih =>
      simp only [scan5Aux, Prog.cost_bind, List.length_cons]
      have h1 : (pairCheckAlpha0P f a aGens cosets
          (build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)).cost O ≤ Kp * (Y + 2) ^ Kp :=
        (hKp f a aGens cosets _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by have := hqM q List.mem_cons_self; omega) Kp))
      have h2 := ih (fun q' hq' => hqM q' (List.mem_cons_of_mem _ hq'))
      have hite : (if (pairCheckAlpha0P f a aGens cosets
            (build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)).run O = true then
            (pure (some (build q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : GProg (Option (SLP f.natDegree)))
          else scan5Aux f a aGens cosets build rest).cost O ≤
            rest.length * (Kp * (Y + 2) ^ Kp) := by
        split_ifs
        · simp
        · exact h2
      calc _ ≤ Kp * (Y + 2) ^ Kp + rest.length * (Kp * (Y + 2) ^ Kp) := add_le_add h1 hite
        _ = (rest.length + 1) * (Kp * (Y + 2) ^ Kp) := by ring
  simp only [famLBoxScanP, Prog.cost_bind]
  have hc1 : (stepsP ((D + 1) ^ 5 + 1) : GProg Unit).cost O ≤ (Y + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
  have hc2 : (scan5Aux f a aGens cosets build (box5Quints D)).cost O ≤ Y * (Kp * (Y + 2) ^ Kp) :=
    (haux _ hM).trans (Nat.mul_le_mul_right _ (by rw [length_box5Quints]; omega))
  exact add_le_add hc1 hc2

end GaloisGroups.E2E.Primitive.ComplexA4Bridge
