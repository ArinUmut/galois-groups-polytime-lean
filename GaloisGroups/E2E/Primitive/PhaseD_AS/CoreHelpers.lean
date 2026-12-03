import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Core.ContractsWP1
import GaloisGroups.E2E.Core.OrbitRes
import GaloisGroups.E2E.CameronGalois.SLPBuild
import GaloisGroups.E2E.CameronGalois.Orbitals
import GaloisGroups.E2E.CameronGalois.LabelsH
import GaloisGroups.E2E.CameronGalois.Resolvents
import GaloisGroups.E2E.Geometry.CompPerm
import GaloisGroups.E2E.Geometry.CompVY
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PolyTools

/-!
# Shared algebraic, resolvent, orbit, and Grassmann helpers (`GaloisGroups.E2E.Primitive.PhaseD_AS`)

Provides foundational reusable building blocks for the `PhaseD_AS` pipelines (`F1`, `G5`, `G4`, `G3`):

1. **Ported `PrimitivePBCD` lemmas** (`symplectic_triple_similitude_cube`,
   `orth_even_spinor_fix_parity`, `orth_minus_ell2_flip_odd`, `universal_tensor_partner_unique`,
   `f3alt_root_scalar_const`, `g5_char2_s3_edge_invariants`, `g5_two_step_connectivity`,
   `g4_nondeg_partner_isometry`, `g3_rpol_infinite_family_nonconj`, `g3_degree_bound_log`).
2. **Cost composition & charged-loop utilities** (`stepAll`, `polyB_max_ext`, `polyB_log2_ext`,
   `cost_stepsP_polyB_ext`, `cost_mapM_le_const`, `cost_foldlM_le_const`).
3. **Shared subset-family resolvent** (`subsetProdSLP`, `subsetFamilyResolventP`,
   `IsSubsetFamily`, `subsetFamilyHom`, `subsetFamilyResolventP_sound`,
   `subsetFamilyResolventP_galois_hom`, `subsetFamilyResolventP_complete`,
   `subsetFamilyResolventP_cost`).
4. **Shared `labResP`-factor orbit extraction** (`factorOrbitsP`, `factorOrbitsOfP`,
   `factorOrbitsP_spec`, `factorOrbitsP_cost`, `factorOrbitsOfP_cost`).
5. **Grassmann `Algorithm G` and `VerifyGrass`** (`grassDescent`, `verifyGrassB`, `algorithmGP`,
   `verifyGrassB_sound`, `algorithmGP_cost`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

/-! ## 1. Ported `PrimitivePBCD` algebraic, geometric, and obstruction lemmas -/

section PrimitivePBCDPort

/-- Under a similitude of multiplier `μ` and projective rescalings `c₁, c₂, c₃`,
the triple product `B(v₁, v₂) B(v₂, v₃) B(v₃, v₁)` scales by `μ³ (c₁ c₂ c₃)²`. -/
theorem symplectic_triple_similitude_cube {R : Type*} [CommRing R]
    (b12 b23 b31 μ c1 c2 c3 : R) :
    (μ * c1 * c2 * b12) * (μ * c2 * c3 * b23) * (μ * c3 * c1 * b31) =
    μ ^ 3 * (c1 * c2 * c3) ^ 2 * (b12 * b23 * b31) := by
  ring

/-- For every odd integer `q` and every `m₀ ≥ 1`, letting `η = 1` if `q % 4 = 1` and `-1` otherwise,
we have `(η * q) ^ (m₀ - 1) ≡ 1 [ZMOD 4]`, hence `1 + (η * q) ^ (m₀ - 1) ≡ 2 [ZMOD 4]`. -/
theorem orth_even_spinor_fix_parity (q : ℤ) (hq : q % 2 = 1) (m₀ : ℕ) :
    let η : ℤ := if q % 4 = 1 then 1 else -1
    (η * q) ^ (m₀ - 1) % 4 = 1 ∧ (1 + (η * q) ^ (m₀ - 1)) % 4 = 2 := by
  intro η
  have hηq : (η * q) % 4 = 1 := by
    have hcases : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · simp only [η, ↓reduceIte, one_mul, h1]
    · have hne : q % 4 ≠ 1 := by omega
      simp only [η, hne, ↓reduceIte]
      omega
  have hpow : ∀ n : ℕ, (η * q) ^ n % 4 = 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Int.mul_emod, ih, hηq]
      norm_num
  have h1 := hpow (m₀ - 1)
  exact ⟨h1, by omega⟩

/-- For every `q ≡ 1 (mod 4)` and `m₀ ≥ 2`, `(q^(2*m₀ - 2) + q^(m₀ - 1)) / 2` is odd. -/
theorem orth_minus_ell2_flip_odd {q m₀ : ℕ} (hq : q % 4 = 1) :
    ((q ^ (2 * m₀ - 2) + q ^ (m₀ - 1)) / 2) % 2 = 1 := by
  have hpow : ∀ n : ℕ, q ^ n % 4 = 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih, hq]
  have h1 := hpow (2 * m₀ - 2)
  have h2 := hpow (m₀ - 1)
  omega

/-- Algebraic core of Lemma C.1: in `M₂(K)`, for a rank-1 idempotent `u = c rᵀ` (`rᵀ c = 1`)
and its partner `w = I - u`, `det(u - w) = -1 ≠ 0` and any rank-1 idempotent `v = c_v r_vᵀ`
orthogonal to `u` equals `I - u`. -/
theorem universal_tensor_partner_unique {K : Type*} [Field K]
    (c1 c2 r1 r2 cv1 cv2 rv1 rv2 : K)
    (hrc : r1 * c1 + r2 * c2 = 1)
    (hrvcv : rv1 * cv1 + rv2 * cv2 = 1) :
    ((2 * c1 * r1 - 1) * (2 * c2 * r2 - 1) - (2 * c1 * r2) * (2 * c2 * r1) = -1) ∧
    (r1 * cv1 + r2 * cv2 = 0 → rv1 * c1 + rv2 * c2 = 0 →
      cv1 * rv1 = 1 - c1 * r1 ∧ cv1 * rv2 = -c1 * r2 ∧
      cv2 * rv1 = -c2 * r1 ∧ cv2 * rv2 = 1 - c2 * r2) := by
  constructor
  · calc (2 * c1 * r1 - 1) * (2 * c2 * r2 - 1) - (2 * c1 * r2) * (2 * c2 * r1)
        = 1 - 2 * (r1 * c1 + r2 * c2) := by ring
      _ = 1 - 2 * 1 := by rw [hrc]
      _ = -1 := by ring
  · intro h1 h2
    let A : Matrix (Fin 2) (Fin 2) K := !![c1, cv1; c2, cv2]
    let B : Matrix (Fin 2) (Fin 2) K := !![r1, r2; rv1, rv2]
    have hBA : B * A = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_two, hrc, hrvcv, h1, h2]
    have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
    have h00 := congrArg (fun M => M 0 0) hAB
    have h01 := congrArg (fun M => M 0 1) hAB
    have h10 := congrArg (fun M => M 1 0) hAB
    have h11 := congrArg (fun M => M 1 1) hAB
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h00
    · linear_combination h01
    · linear_combination h10
    · linear_combination h11

/-- F3.alt Defect 9 core: if a linear map `T` scales linearly independent `u, v` and `u + v`,
all three scalars are equal. -/
theorem f3alt_root_scalar_const {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) {u v : V} (hind : ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0)
    (lu lv luv : K) (hu : T u = lu • u) (hv : T v = lv • v) (huv : T (u + v) = luv • (u + v)) :
    lu = luv ∧ lv = luv := by
  have h1 : (lu - luv) • u + (lv - luv) • v = 0 := by
    have hadd : T (u + v) = lu • u + lv • v := by rw [map_add, hu, hv]
    rw [huv, smul_add] at hadd
    calc (lu - luv) • u + (lv - luv) • v
        = (lu • u + lv • v) - (luv • u + luv • v) := by
            rw [sub_smul, sub_smul]; abel
      _ = 0 := sub_eq_zero.mpr hadd.symm
  obtain ⟨hdu, hdv⟩ := hind (lu - luv) (lv - luv) h1
  exact ⟨sub_eq_zero.mp hdu, sub_eq_zero.mp hdv⟩

/-- `G5` S₃-symmetry identity in characteristic 2: for `c₁ = Q₀(v)`, `c₂ = Q₀(w)`, `b = B(v, w)`,
the third edge invariant `c₁ + c₂ + b + b²` equals `c₁` and `c₂` iff `c₁ = c₂ = b + b²`. -/
theorem g5_char2_s3_edge_invariants {F : Type*} [CommRing F] [CharP F 2]
    (c1 c2 b : F) :
    (c1 = c2 ∧ c1 = c1 + c2 + b + b ^ 2) ↔ (c1 = b + b ^ 2 ∧ c2 = b + b ^ 2) := by
  have h2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  constructor
  · rintro ⟨h12, h13⟩
    rw [← h12] at h13
    have hzero : c1 + c1 = 0 := h2 c1
    rw [hzero, zero_add] at h13
    exact ⟨h13, h12.symm.trans h13⟩
  · rintro ⟨h1, h2'⟩
    refine ⟨h1.trans h2'.symm, ?_⟩
    rw [h1, h2']
    have hz : (b + b ^ 2) + (b + b ^ 2) = 0 := h2 (b + b ^ 2)
    calc b + b ^ 2 = 0 + (b + b ^ 2) := by rw [zero_add]
      _ = ((b + b ^ 2) + (b + b ^ 2)) + (b + b ^ 2) := by rw [hz]
      _ = (b + b ^ 2) + (b + b ^ 2) + b + b ^ 2 := by ring

/-- `G5` Artin–Schreier 2-step connectivity identity in characteristic 2. -/
theorem g5_two_step_connectivity {F : Type*} [CommRing F] [CharP F 2]
    (Qy Qw1 Byw1 t : F) (hQw1 : Qw1 = 0) (hB : Byw1 = t) (hAS : t + t ^ 2 = Qy) :
    Qy + Qw1 + Byw1 + Byw1 ^ 2 = 0 := by
  rw [hQw1, hB, add_zero]
  have : Qy + t + t ^ 2 = Qy + (t + t ^ 2) := by ring
  rw [this, hAS]
  exact CharTwo.add_self_eq_zero Qy

/-- `G4` non-degenerate `k`-space partner isometry: if `Q(s) = 0` and `B(h, s) = B(u, s) = 0`,
then `W = H ⊕ ⟨u + s⟩` preserves `Q` and `B(-, s) = 0`. -/
theorem g4_nondeg_partner_isometry {R : Type*} [CommRing R]
    (Qh Qu Qs Bhu Bhs Bus lam : R)
    (hQs : Qs = 0) (hBhs : Bhs = 0) (hBus : Bus = 0) :
    (Qh + lam ^ 2 * (Qu + Qs + Bus) + lam * (Bhu + Bhs) = Qh + lam ^ 2 * Qu + lam * Bhu) ∧
    (Bhs + lam * (Bus + 2 * Qs) = 0) := by
  rw [hQs, hBhs, hBus]
  constructor <;> ring

/-- Infinite `R_pol` obstruction family `(K₁, K₂)` for every `k ≥ 3` (`g = 2^k`). -/
theorem g3_rpol_infinite_family_nonconj {k : ℕ} (hk : 3 ≤ k) :
    let g : ℕ := 2 ^ k
    let h : ℕ := 2 ^ (k - 1)
    let p : ℕ := h - 1
    (p ^ 2 % g = 1) ∧
    ((2 * (1 + p)) % g = 0) ∧
    (∃ x : ZMod g, ((1 - (p : ZMod g)) * x = 2)) ∧
    (∀ x : ZMod g, (h : ZMod g) * x = 0 → (2 : ZMod g) * x ≠ 2) ∧
    ((1 - (p : ZMod h)) * 1 = (2 : ZMod h) ∧ (2 : ZMod h) * 1 = 2) := by
  intro g h p
  have hg : g = 2 * h := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [show g = 2 ^ k from rfl, hk1, pow_succ']
  have hge4 : 4 ≤ h := by
    have : 2 ≤ k - 1 := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) this
  have h1p : 1 + p = h := by omega
  have hp2 : p ^ 2 % g = 1 := by
    have hdiv : 2 ∣ h := by
      have : 1 ≤ k - 1 := by omega
      exact dvd_pow_self 2 (by omega)
    obtain ⟨q, hq⟩ := hdiv
    have hval : p ^ 2 = g * (q - 1) + 1 := by
      have hp_eq : p = 2 * q - 1 := by omega
      have hg_eq : g = 4 * q := by omega
      have hq2 : 2 ≤ q := by omega
      zify [hq2, hp_eq, hg_eq]
      have : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by omega
      have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      nlinarith
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h2_1p : (2 * (1 + p)) % g = 0 := by
    rw [h1p, ← hg, Nat.mod_self]
  have h4h : 4 ∣ h := by
    have hk2 : k - 1 = (k - 3) + 2 := by omega
    show 4 ∣ 2 ^ (k - 1)
    rw [hk2, pow_add]
    exact dvd_mul_left 4 _
  have hex_x : ∃ x : ZMod g, (1 - (p : ZMod g)) * x = 2 := by
    have hneg_h : (-(h : ZMod g)) = (h : ZMod g) := by
      have h2h : (2 : ZMod g) * (h : ZMod g) = 0 := by
        norm_cast
        rw [← hg, ZMod.natCast_self]
      linear_combination -h2h
    have h1mp : (1 - (p : ZMod g)) = 2 + (h : ZMod g) := by
      have hp_nat : p + 1 = h := by omega
      have hp_cast : (p : ZMod g) + 1 = (h : ZMod g) := by
        have := congrArg (fun n : ℕ => (n : ZMod g)) hp_nat
        simpa using this
      linear_combination -hp_cast + hneg_h
    obtain ⟨t, ht⟩ := h4h
    refine ⟨1 + (2 * t : ℕ), ?_⟩
    rw [h1mp]
    have hg8 : g = 8 * t := by omega
    have hcast_h : (h : ZMod g) = 4 * (t : ZMod g) := by
      have : h = 4 * t := ht
      rw [this]; push_cast; ring
    have hg0 : (8 : ZMod g) * (t : ZMod g) = 0 := by
      norm_cast
      rw [← hg8, ZMod.natCast_self]
    rw [hcast_h]
    push_cast
    calc (2 + 4 * (t : ZMod g)) * (1 + 2 * (t : ZMod g))
        = 2 + (8 * (t : ZMod g)) + (8 * (t : ZMod g)) * (t : ZMod g) := by ring
      _ = 2 + 0 + 0 * (t : ZMod g) := by rw [hg0]
      _ = 2 := by ring
  have hnonconj : ∀ x : ZMod g, (h : ZMod g) * x = 0 → (2 : ZMod g) * x ≠ 2 := by
    intro x hhx h2x
    have hg_ne : NeZero g := ⟨by omega⟩
    have hval_h : (h * x.val) % g = 0 := by
      have h1 := congrArg ZMod.val hhx
      rw [ZMod.val_mul, ZMod.val_natCast_of_lt (by omega : h < g), ZMod.val_zero] at h1
      exact h1
    have heven : 2 ∣ x.val := by
      have hdvd : g ∣ h * x.val := Nat.dvd_of_mod_eq_zero hval_h
      have hdvd' : 2 * h ∣ h * x.val := hg ▸ hdvd
      rw [mul_comm 2 h] at hdvd'
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < h)).mp hdvd'
    have hval_2 : (2 * x.val) % g = 2 := by
      have h1 := congrArg ZMod.val h2x
      have h2_eq : (2 : ZMod g) = ((2 : ℕ) : ZMod g) := rfl
      rw [ZMod.val_mul, h2_eq, ZMod.val_natCast_of_lt (by omega : 2 < g)] at h1
      exact h1
    have h4g : 4 ∣ g := by
      have : 4 ∣ 2 * h := dvd_mul_of_dvd_right h4h 2
      exact hg.symm ▸ this
    have h4_2x : 4 ∣ 2 * x.val := by
      obtain ⟨q, hq⟩ := heven
      exact ⟨q, by omega⟩
    have hmod4 : (2 * x.val) % 4 = 2 := by
      have h1 : ((2 * x.val) % g) % 4 = (2 * x.val) % 4 := Nat.mod_mod_of_dvd (2 * x.val) h4g
      rw [hval_2] at h1
      exact h1.symm
    omega
  have hconj_mod_h : (1 - (p : ZMod h)) * 1 = (2 : ZMod h) ∧ (2 : ZMod h) * 1 = 2 := by
    have hp_nat : p + 1 = h := by omega
    have hp_mod : (p : ZMod h) + 1 = 0 := by
      have : ((p + 1 : ℕ) : ZMod h) = 0 := by rw [hp_nat, ZMod.natCast_self]
      simpa using this
    refine ⟨?_, mul_one 2⟩
    linear_combination -hp_mod
  exact ⟨hp2, h2_1p, hex_x, hnonconj, hconj_mod_h⟩

/-- Elementary bound supporting `m* ≤ log n / (2 log log n)` for `G3`. -/
theorem g3_degree_bound_log {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (2 * m - 3) < (m + 1) ^ (2 * m - 3) := by
  exact Nat.pow_lt_pow_left (by omega) (by omega)

end PrimitivePBCDPort

/-! ## 2. Polynomial cost helpers -/

noncomputable section CostExt

theorem polyB_max_ext {g h : ℕ → ℕ} (hg : PolyB g) (hh : PolyB h) :
    PolyB fun X => max (g X) (h X) :=
  polyB_mono (polyB_add hg hh) fun _ => Nat.max_le.2 ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

theorem polyB_log2_ext : PolyB fun X => Nat.log 2 X :=
  polyB_mono polyB_id fun X => Nat.log_le_self 2 X

theorem polyB_sub_const_ext {g : ℕ → ℕ} (hg : PolyB g) (c : ℕ) :
    PolyB fun X => g X - c :=
  polyB_mono hg fun X => Nat.sub_le (g X) c

theorem polyB_div_const_ext {g : ℕ → ℕ} (hg : PolyB g) (d : ℕ) :
    PolyB fun X => g X / d :=
  polyB_mono hg fun X => Nat.div_le_self (g X) d

theorem cost_stepsP_polyB_ext {O : GOracle} (hO : Level0Spec O) {B : ℕ → ℕ} (hB : PolyB B) :
    ∃ K : ℕ, ∀ X k : ℕ, k ≤ B X → (stepsP k).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨K, hK⟩ := polyB_mul hB (polyB_const (K₀ * 3 ^ K₀))
  refine ⟨K, fun X k hk => ?_⟩
  exact ((cost_stepsP hK₀ k).trans (Nat.mul_le_mul_right _ hk)).trans (hK X)

theorem cost_mapM_le_const {O : GOracle} {α β : Type} (f : α → GProg β) (l : List α) {C : ℕ}
    (hC : ∀ x ∈ l, (f x).cost O ≤ C) : (l.mapM f).cost O ≤ l.length * C := by
  induction l with
  | nil => simp [List.mapM_nil]
  | cons x l ih =>
    have hx := hC x List.mem_cons_self
    have hl := ih fun y hy => hC y (List.mem_cons_of_mem x hy)
    simp only [List.mapM_cons, Prog.cost_bind, Prog.cost_pure', List.length_cons, Nat.succ_mul]
    omega

theorem cost_foldlM_le_const {O : GOracle} {α β : Type} (f : β → α → GProg β) (l : List α)
    (init : β) {C : ℕ} (hC : ∀ s, ∀ x ∈ l, (f s x).cost O ≤ C) :
    (l.foldlM f init).cost O ≤ l.length * C := by
  induction l generalizing init with
  | nil => simp [List.foldlM_nil]
  | cons x l ih =>
    have hx := hC init x List.mem_cons_self
    have hl := ih ((f init x).run O) fun s y hy => hC s y (List.mem_cons_of_mem x hy)
    simp only [List.foldlM_cons, Prog.cost_bind, List.length_cons, Nat.succ_mul]
    omega

end CostExt

/-! ## 3. Shared subset-family resolvent (`subsetFamilyResolventP`) -/

/-- Canonical duplicate-free representation of a subset `S` of `Fin n` of length at most `n`. -/
def normSubset {n : ℕ} (S : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ∈ S)

theorem mem_normSubset {n : ℕ} (S : List (Fin n)) (i : Fin n) :
    i ∈ normSubset S ↔ i ∈ S := by
  simp [normSubset]

theorem nodup_normSubset {n : ℕ} (S : List (Fin n)) : (normSubset S).Nodup :=
  (List.nodup_finRange n).filter _

theorem length_normSubset_le {n : ℕ} (S : List (Fin n)) : (normSubset S).length ≤ n := by
  simpa [normSubset] using List.length_filter_le (fun i => decide (i ∈ S)) (List.finRange n)

theorem toFinset_normSubset {n : ℕ} (S : List (Fin n)) :
    (normSubset S).toFinset = S.toFinset := by
  ext i
  simp [mem_normSubset]

/-- Expression tree `∏_{i ∈ normSubset S} (c - X_i)`. -/
def subsetProdE {n : ℕ} (c : ℤ) (S : List (Fin n)) : SExpr n :=
  SExpr.prodE ((normSubset S).map fun i => SExpr.sub (SExpr.const c) (SExpr.var i))

/-- Straight-line program computing `∏_{i ∈ normSubset S} (c - X_i)`. -/
def subsetProdSLP {n : ℕ} (c : ℤ) (S : List (Fin n)) : SLP n :=
  (subsetProdE c S).toSLP

/-- Search `c = 0, 1, ..., k - 1` for the first separating constant for `Core.labResP` on `B`.

Uncharged local steps: constructing `subsetProdSLP (c : ℤ) (B idx)` (`O(M n)` gates per `c`)
and matching on the `Option` output of `Core.labResP`. -/
def subsetFamilyLoopP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : Fin M → List (Fin f.natDegree)) : ℕ → GProg (Option (ℤ[X] × List (ℚ × ℚ)))
  | 0 => pure none
  | k + 1 => do
    let res ← Core.labResP f a M (fun idx => subsetProdSLP (k : ℤ) (B idx))
    match res with
    | some hb => pure (some hb)
    | none => subsetFamilyLoopP f a M B k

/-- Shared subset-family resolvent: computes `H(X) = ∏_{k : Fin M} (X - ∏_{i ∈ B k} (c - α_i))`
and root approximations `b` via `Core.labResP` over `c ≤ M^2 * n`.

Uncharged local steps: those of `subsetFamilyLoopP`. -/
def subsetFamilyResolventP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : Fin M → List (Fin f.natDegree)) : GProg (Option (ℤ[X] × List (ℚ × ℚ))) :=
  subsetFamilyLoopP f a M B (M * M * f.natDegree + 1)

/-- `IsSubsetFamily G B`: `k ↦ (B k).toFinset` is injective and `G`-invariant as a set family. -/
def IsSubsetFamily {n M : ℕ} (G : Subgroup (Perm (Fin n))) (B : Fin M → List (Fin n)) : Prop :=
  Function.Injective (fun k : Fin M => (B k).toFinset) ∧
    ∀ π ∈ G, ∀ k : Fin M, ∃ k' : Fin M, (B k).toFinset.map π.toEmbedding = (B k').toFinset

/-- Computable check that `k ↦ (B k).toFinset` is injective on `Fin M`. -/
def isInjectiveSubsetsB {n M : ℕ} (B : Fin M → List (Fin n)) : Bool :=
  (List.finRange M).all fun k₁ => (List.finRange M).all fun k₂ =>
    k₁ == k₂ || !((normSubset (B k₁)) == (normSubset (B k₂)))

theorem isInjectiveSubsetsB_iff {n M : ℕ} (B : Fin M → List (Fin n)) :
    isInjectiveSubsetsB B = true ↔ Function.Injective (fun k : Fin M => (B k).toFinset) := by
  have heq : ∀ k₁ k₂ : Fin M,
      normSubset (B k₁) = normSubset (B k₂) ↔ (B k₁).toFinset = (B k₂).toFinset := by
    intro k₁ k₂
    constructor
    · intro h
      rw [← toFinset_normSubset (B k₁), ← toFinset_normSubset (B k₂), h]
    · intro h
      have hmem : ∀ i : Fin n, decide (i ∈ B k₁) = decide (i ∈ B k₂) := fun i => by
        have := congrArg (i ∈ ·) h
        simpa [List.mem_toFinset] using this
      simp only [normSubset]
      congr 1
      funext i
      exact hmem i
  simp only [isInjectiveSubsetsB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  constructor
  · intro h k₁ k₂ hset
    rcases h k₁ k₂ with hEq | hNe
    · exact hEq
    · exact False.elim (hNe ((heq k₁ k₂).2 hset))
  · intro hinj k₁ k₂
    by_cases hk : k₁ = k₂
    · exact Or.inl hk
    · refine Or.inr ?_
      intro hns
      exact hk (hinj ((heq k₁ k₂).1 hns))

/-- Permuted index of `B k` under `π ∈ G` (by searching `Fin M` computably). -/
def actOnSubset {n M : ℕ} (B : Fin M → List (Fin n)) (π : Perm (Fin n)) (k : Fin M) : Fin M :=
  ((List.finRange M).find? fun k' =>
    decide (normSubset ((B k).map π) == normSubset (B k'))).getD k

/-- Permutation of `Fin M` induced by `π : Perm (Fin n)` on a subset family `B`. -/
def permOnSubsetFamily {n M : ℕ} (B : Fin M → List (Fin n)) (π : Perm (Fin n)) : Perm (Fin M) :=
  permOfFun (actOnSubset B π)

noncomputable section SubsetFamilyProofs

theorem eval_subsetProdSLP {n : ℕ} (c : ℤ) (S : List (Fin n)) {R : Type*} [CommRing R]
    (x : Fin n → R) :
    (subsetProdSLP c S).eval x = ∏ i ∈ S.toFinset, ((c : R) - x i) := by
  rw [subsetProdSLP, SExpr.eval_toSLP, subsetProdE, SExpr.eval_prodE, List.map_map]
  have hmap : ((normSubset S).map ((SExpr.eval x) ∘ fun i => SExpr.sub (SExpr.const c) (SExpr.var i))).prod =
      ((normSubset S).map fun i => (c : R) - x i).prod := by
    congr 1
  rw [hmap, ← List.prod_toFinset _ (nodup_normSubset S), toFinset_normSubset]

theorem slpVal_subsetProdSLP {f : ℤ[X]} (ℓ : Labelling f) (c : ℤ) (S : List (Fin f.natDegree)) :
    slpVal ℓ (subsetProdSLP c S) = ∏ i ∈ S.toFinset, ((c : ℂ) - (ℓ i : ℂ)) := by
  unfold slpVal
  exact eval_subsetProdSLP c S fun i => (ℓ i : ℂ)

theorem slpVal_relabel_subsetProdSLP {f : ℤ[X]} (ℓ : Labelling f) (c : ℤ)
    (S : List (Fin f.natDegree)) (π : Perm (Fin f.natDegree)) :
    slpVal ℓ ((subsetProdSLP c S).relabel π) =
      ∏ i ∈ S.toFinset.map π.toEmbedding, ((c : ℂ) - (ℓ i : ℂ)) := by
  rw [slpVal_relabel, eval_subsetProdSLP]
  rw [Finset.prod_map]
  rfl

theorem slpMeasure_subsetProdSLP_le {n : ℕ} (c : ℤ) (S : List (Fin n)) :
    slpMeasure (subsetProdSLP c S) ≤ (n + 1) * (bitLen c + 7) := by
  have hlen : (normSubset S).length ≤ n := length_normSubset_le S
  set L := (normSubset S).map fun i => SExpr.sub (SExpr.const c) (SExpr.var i)
  have hLlen : L.length = (normSubset S).length := List.length_map _
  have hnodes : (subsetProdE c S).nodes ≤ 4 * n + 1 := by
    rw [subsetProdE, SExpr.nodes_prodE]
    have hle : ∀ e ∈ L, SExpr.nodes e + 1 ≤ 4 := by
      intro e he
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      simp [SExpr.nodes]
    have hsum := SExpr.sum_map_le L (fun e => SExpr.nodes e + 1) 4 hle
    rw [hLlen] at hsum; nlinarith
  have hcbits : (subsetProdE c S).cbits ≤ n * bitLen c + 2 := by
    rw [subsetProdE, SExpr.cbits_prodE]
    have hle : ∀ e ∈ L, SExpr.cbits e ≤ bitLen c := by
      intro e he
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      simp [SExpr.cbits]
    have hsum := SExpr.sum_map_le L SExpr.cbits (bitLen c) hle
    rw [hLlen] at hsum; nlinarith
  have htdeg : (subsetProdE c S).tdeg ≤ 2 * n + 1 := by
    rw [subsetProdE, SExpr.tdeg_prodE]
    have hle : ∀ e ∈ L, SExpr.tdeg e ≤ 2 := by
      intro e he
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      simp [SExpr.tdeg]
    have hsum := SExpr.sum_map_le L SExpr.tdeg 2 hle
    rw [hLlen] at hsum; nlinarith
  have hsize : (subsetProdSLP c S).size = (subsetProdE c S).nodes + (subsetProdE c S).cbits :=
    SExpr.size_toSLP _
  have hdeg : (subsetProdSLP c S).deg ≤ (subsetProdE c S).tdeg := SExpr.deg_toSLP_le _
  unfold slpMeasure
  have hmul : n * bitLen c ≤ (n + 1) * bitLen c := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem actOnSubset_spec {n M : ℕ} {G : Subgroup (Perm (Fin n))} {B : Fin M → List (Fin n)}
    (hB : IsSubsetFamily G B) {π : Perm (Fin n)} (hπ : π ∈ G) (k : Fin M) :
    (B k).toFinset.map π.toEmbedding = (B (actOnSubset B π k)).toFinset := by
  obtain ⟨hinj, hinv⟩ := hB
  obtain ⟨k₀, hk₀⟩ := hinv π hπ k
  have hpred : ∀ j : Fin M,
      decide (normSubset ((B k).map π) == normSubset (B j)) = true ↔
        (B k).toFinset.map π.toEmbedding = (B j).toFinset := by
    intro j
    rw [decide_eq_true_eq, beq_iff_eq]
    have hmap : ((B k).map π).toFinset = (B k).toFinset.map π.toEmbedding := by
      ext y; simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro he
      rw [← hmap, ← toFinset_normSubset ((B k).map π), he, toFinset_normSubset]
    · intro hset
      have h1 : (normSubset ((B k).map π)).toFinset = (normSubset (B j)).toFinset := by
        rw [toFinset_normSubset, toFinset_normSubset, hmap, hset]
      have hmem : ∀ i : Fin n, decide (i ∈ (B k).map π) = decide (i ∈ B j) := fun i => by
        have := congrArg (i ∈ ·) h1
        simpa [mem_normSubset] using this
      simp only [normSubset]
      congr 1; funext i; exact hmem i
  unfold actOnSubset
  rcases hf : (List.finRange M).find? (fun k' =>
      decide (normSubset ((B k).map π) == normSubset (B k'))) with _ | k'
  · exfalso
    have hn := List.find?_eq_none.1 hf k₀ (List.mem_finRange k₀)
    rw [(hpred k₀).2 hk₀] at hn
    simp at hn
  · have hs := List.find?_some hf
    exact (hpred k').1 hs

theorem permOnSubsetFamily_apply {n M : ℕ} {G : Subgroup (Perm (Fin n))}
    {B : Fin M → List (Fin n)} (hB : IsSubsetFamily G B) {π : Perm (Fin n)} (hπ : π ∈ G)
    (k : Fin M) :
    (B k).toFinset.map π.toEmbedding = (B (permOnSubsetFamily B π k)).toFinset := by
  have hinjAct : Function.Injective (actOnSubset B π) := by
    intro k₁ k₂ hk
    have h1 := actOnSubset_spec hB hπ k₁
    have h2 := actOnSubset_spec hB hπ k₂
    rw [hk] at h1
    exact hB.1 (Finset.map_injective π.toEmbedding (h1.trans h2.symm))
  rw [permOnSubsetFamily, permOfFun_apply hinjAct]
  exact actOnSubset_spec hB hπ k

/-- Action homomorphism `GalLab f ℓ →* Perm (Fin M)` on a `G`-stable subset family `B`. -/
def subsetFamilyHom {f : ℤ[X]} (ℓ : Labelling f) {M : ℕ}
    {B : Fin M → List (Fin f.natDegree)} (hB : IsSubsetFamily (GalLab f ℓ) B) :
    GalLab f ℓ →* Perm (Fin M) where
  toFun g := permOnSubsetFamily B g.1
  map_one' := by
    ext k
    refine congrArg Fin.val (hB.1 ?_)
    have h := permOnSubsetFamily_apply hB (GalLab f ℓ).one_mem k
    have h1 : (B k).toFinset.map (1 : Perm (Fin f.natDegree)).toEmbedding = (B k).toFinset := by
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨u, hu, he⟩ => by simp only [Perm.coe_one, id_eq] at he; exact he ▸ hu,
        fun hz => ⟨z, hz, rfl⟩⟩
    exact h1.symm.trans h |>.symm
  map_mul' g₁ g₂ := by
    ext k
    refine congrArg Fin.val (hB.1 ?_)
    have h12 := permOnSubsetFamily_apply hB ((GalLab f ℓ).mul_mem g₁.2 g₂.2) k
    have h2 := permOnSubsetFamily_apply hB g₂.2 k
    have h1 := permOnSubsetFamily_apply hB g₁.2 (permOnSubsetFamily B g₂.1 k)
    have hcomp : (B k).toFinset.map (g₁.1 * g₂.1).toEmbedding =
        ((B k).toFinset.map g₂.1.toEmbedding).map g₁.1.toEmbedding := by
      rw [Finset.map_map]; rfl
    have hcomp' := hcomp
    rw [h2, h1] at hcomp'
    exact h12.symm.trans hcomp'

theorem subsetProd_stable {f : ℤ[X]} (ℓ : Labelling f) {M : ℕ}
    {B : Fin M → List (Fin f.natDegree)} (hB : IsSubsetFamily (GalLab f ℓ) B) (c : ℤ) :
    ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun k => slpVal ℓ ((subsetProdSLP c (B k)).relabel π)) =
        Finset.univ.val.map fun k => slpVal ℓ (subsetProdSLP c (B k)) := by
  intro π hπ
  let σ : Perm (Fin M) := permOnSubsetFamily B π
  have hpt : ∀ k : Fin M,
      slpVal ℓ ((subsetProdSLP c (B k)).relabel π) =
        slpVal ℓ (subsetProdSLP c (B (σ k))) := fun k => by
    rw [slpVal_relabel_subsetProdSLP, slpVal_subsetProdSLP,
      permOnSubsetFamily_apply hB hπ k]
  have huniv : (Finset.univ : Finset (Fin M)).val = (Finset.univ : Finset (Fin M)).val.map σ := by
    have := congrArg Finset.val (Finset.map_univ_equiv σ)
    simpa [Finset.map_val] using this.symm
  calc (Finset.univ.val.map fun k => slpVal ℓ ((subsetProdSLP c (B k)).relabel π))
      = Finset.univ.val.map (fun k => slpVal ℓ (subsetProdSLP c (B (σ k)))) := by
          congr 1; funext k; exact hpt k
    _ = (Finset.univ.val.map σ).map (fun k => slpVal ℓ (subsetProdSLP c (B k))) := by
          rw [Multiset.map_map]; rfl
    _ = Finset.univ.val.map fun k => slpVal ℓ (subsetProdSLP c (B k)) := by
          rw [← huniv]

theorem exists_subsetProd_injective {f : ℤ[X]} (ℓ : Labelling f) {M : ℕ}
    (B : Fin M → List (Fin f.natDegree))
    (hinj : Function.Injective (fun k : Fin M => (B k).toFinset)) :
    ∃ c : ℕ, c < M * M * f.natDegree + 1 ∧
      Function.Injective fun k : Fin M => slpVal ℓ (subsetProdSLP (c : ℤ) (B k)) := by
  classical
  by_cases hM : M ≤ 1
  · refine ⟨0, Nat.zero_lt_succ _, fun k₁ k₂ _ => ?_⟩
    exact Fin.ext (by omega)
  have hM2 : 2 ≤ M := by omega
  let P : Fin M → ℂ[X] := fun k => ∏ i ∈ (B k).toFinset, (X - C (ℓ i : ℂ))
  have hP_eval : ∀ (c : ℤ) (k : Fin M),
      (P k).eval (c : ℂ) = slpVal ℓ (subsetProdSLP c (B k)) := fun c k => by
    rw [slpVal_subsetProdSLP]
    simp [P, Polynomial.eval_prod]
  have hP_inj : Function.Injective P := by
    intro k₁ k₂ hPk
    apply hinj
    have hmem_root : ∀ k : Fin M, ∀ z : ℂ,
        (P k).eval z = 0 ↔ ∃ i ∈ (B k).toFinset, (ℓ i : ℂ) = z := fun k z => by
      simp only [P, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_coe, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
      exact exists_congr fun i => and_congr_right fun _ => eq_comm
    have hinjL : Function.Injective (fun i : Fin f.natDegree => (ℓ i : ℂ)) :=
      fun i j hij => ℓ.injective (Subtype.ext hij)
    ext i
    have h1 := (hmem_root k₁ (ℓ i : ℂ)).symm
    have h2 := (hmem_root k₂ (ℓ i : ℂ)).symm
    rw [hPk] at h1
    have heqv := h1.trans h2.symm
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := heqv.1 ⟨i, hi, rfl⟩
      exact (hinjL hji) ▸ hj
    · intro hi
      obtain ⟨j, hj, hji⟩ := heqv.2 ⟨i, hi, rfl⟩
      exact (hinjL hji) ▸ hj
  let pairs := (Finset.univ : Finset (Fin M × Fin M)).filter fun p => p.1 ≠ p.2
  have hpairs_card : pairs.card ≤ M * M - 1 := by
    have hsub : pairs ⊆ (Finset.univ : Finset (Fin M × Fin M)).erase (⟨0, by omega⟩, ⟨0, by omega⟩) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_erase]
      exact ⟨fun h0 => hp.2 (by rw [h0]), Finset.mem_univ _⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  let badFor : Fin M × Fin M → Finset (Fin (M * M * f.natDegree + 1)) := fun p =>
    (Finset.univ : Finset (Fin (M * M * f.natDegree + 1))).filter fun c =>
      (P p.1 - P p.2).eval ((c : ℕ) : ℂ) = 0
  have hbad_card : ∀ p ∈ pairs, (badFor p).card ≤ f.natDegree := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    have hPne : P p.1 - P p.2 ≠ 0 := sub_ne_zero.2 (fun h => hne (hP_inj h))
    have hdeg_le : ∀ k : Fin M, (P k).natDegree ≤ f.natDegree := fun k => by
      calc (P k).natDegree ≤ ∑ _i ∈ (B k).toFinset, (X - C (ℓ _i : ℂ)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ = (B k).toFinset.card := by simp [Polynomial.natDegree_X_sub_C]
        _ ≤ Fintype.card (Fin f.natDegree) := Finset.card_le_univ _
        _ = f.natDegree := Fintype.card_fin _
    have hsub_deg : (P p.1 - P p.2).natDegree ≤ f.natDegree :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg_le p.1) (hdeg_le p.2))
    have hinjC : Function.Injective (fun c : Fin (M * M * f.natDegree + 1) => (c.1 : ℂ)) :=
      fun c₁ c₂ h => Fin.ext (Nat.cast_injective h)
    let img := (badFor p).image fun c => (c.1 : ℂ)
    have himg_sub : img ⊆ (P p.1 - P p.2).roots.toFinset := by
      intro z hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
      exact (Finset.mem_filter.1 hc).2
    calc (badFor p).card = img.card := (Finset.card_image_of_injective _ hinjC).symm
      _ ≤ (P p.1 - P p.2).roots.toFinset.card := Finset.card_le_card himg_sub
      _ ≤ (P p.1 - P p.2).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P p.1 - P p.2).natDegree := Polynomial.card_roots' _
      _ ≤ f.natDegree := hsub_deg
  let allBad := pairs.biUnion badFor
  have hallBad_card : allBad.card < (Finset.univ : Finset (Fin (M * M * f.natDegree + 1))).card := by
    calc allBad.card ≤ ∑ p ∈ pairs, (badFor p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, f.natDegree := Finset.sum_le_sum hbad_card
      _ = pairs.card * f.natDegree := Finset.sum_const _
      _ ≤ (M * M - 1) * f.natDegree := Nat.mul_le_mul_right _ hpairs_card
      _ < M * M * f.natDegree + 1 := by
          have hMM : 1 ≤ M * M := by nlinarith
          rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
          · simp [h0]
          · nlinarith [Nat.sub_add_cancel hMM]
      _ = (Finset.univ : Finset (Fin (M * M * f.natDegree + 1))).card := by simp
  obtain ⟨c, -, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_card
  refine ⟨c.1, c.2, fun k₁ k₂ heq => ?_⟩
  by_contra hne
  apply hcnot
  refine Finset.mem_biUnion.2 ⟨(k₁, k₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, ?_⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [Polynomial.eval_sub, show ((c.1 : ℕ) : ℂ) = ((c.1 : ℤ) : ℂ) from by push_cast; rfl,
    hP_eval (c.1 : ℤ) k₁, hP_eval (c.1 : ℤ) k₂]
  exact sub_eq_zero.2 heq

theorem run_subsetFamilyLoopP_eq_some {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : Fin M → List (Fin f.natDegree)) :
    ∀ k H b, (subsetFamilyLoopP f a M B k).run O = some (H, b) →
      ∃ c : ℕ, c < k ∧ (Core.labResP f a M (fun idx => subsetProdSLP (c : ℤ) (B idx))).run O = some (H, b)
  | 0, H, b, h => by simp [subsetFamilyLoopP] at h
  | k + 1, H, b, h => by
    simp only [subsetFamilyLoopP, Prog.run_bind] at h
    rcases hr : (Core.labResP f a M (fun idx => subsetProdSLP (k : ℤ) (B idx))).run O with _ | ⟨H₀, b₀⟩
    · rw [hr] at h
      obtain ⟨c, hc, hrec⟩ := run_subsetFamilyLoopP_eq_some f a M B k H b h
      exact ⟨c, Nat.lt_trans hc (Nat.lt_succ_self k), hrec⟩
    · rw [hr] at h
      simp only [Prog.run_pure'] at h
      obtain ⟨rfl⟩ := Option.some.inj h
      exact ⟨k, Nat.lt_succ_self k, hr⟩

theorem run_subsetFamilyLoopP_isSome {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : Fin M → List (Fin f.natDegree)) :
    ∀ k, (∃ c : ℕ, c < k ∧
        ∃ H₀ b₀, (Core.labResP f a M (fun idx => subsetProdSLP (c : ℤ) (B idx))).run O = some (H₀, b₀)) →
      ∃ H b, (subsetFamilyLoopP f a M B k).run O = some (H, b)
  | 0, ⟨_, hc, _⟩ => by omega
  | k + 1, ⟨c, hc, H₀, b₀, hres⟩ => by
    simp only [subsetFamilyLoopP, Prog.run_bind]
    rcases hr : (Core.labResP f a M (fun idx => subsetProdSLP (k : ℤ) (B idx))).run O with _ | ⟨H₁, b₁⟩
    · simp only [hr]
      have hck : c < k := by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hc) with hlt | rfl
        · exact hlt
        · rw [hr] at hres; cases hres
      exact run_subsetFamilyLoopP_isSome f a M B k ⟨c, hck, H₀, b₀, hres⟩
    · exact ⟨H₁, b₁, by simp [hr, Prog.run_pure']⟩

/-- **Soundness of `subsetFamilyResolventP`**. -/
theorem subsetFamilyResolventP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (M : ℕ) (B : Fin M → List (Fin f.natDegree)) (hB : IsSubsetFamily (GalLab f ℓ) B)
    {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (hrun : (subsetFamilyResolventP f a M B).run O = some (H, b)) :
    ∃ c : ℕ, c < M * M * f.natDegree + 1 ∧
      Function.Injective (fun idx : Fin M => slpVal ℓ (subsetProdSLP (c : ℤ) (B idx))) ∧
      H.map (Int.castRingHom ℂ) = ∏ idx : Fin M, (X - C (slpVal ℓ (subsetProdSLP (c : ℤ) (B idx)))) ∧
      ApproxLabels b (fun idx : Fin M => slpVal ℓ (subsetProdSLP (c : ℤ) (B idx))) := by
  obtain ⟨c, hc, hres⟩ := run_subsetFamilyLoopP_eq_some f a M B _ H b hrun
  have hspec := Core.labRes_spec hO hg M (fun idx => subsetProdSLP (c : ℤ) (B idx))
    (subsetProd_stable ℓ hB (c : ℤ))
  have hinj : Function.Injective fun idx : Fin M => slpVal ℓ (subsetProdSLP (c : ℤ) (B idx)) := by
    by_contra hnot
    have hnone := hspec.1.2 hnot
    rw [hnone] at hres
    cases hres
  obtain ⟨hH, hb⟩ := hspec.2 H b hres
  exact ⟨c, hc, hinj, hH, hb⟩

/-- **Galois group correspondence for `subsetFamilyResolventP`**: the Galois group of `H` on
`labelOfProd hv hH` is the image of `subsetFamilyHom ℓ hB : GalLab f ℓ →* Perm (Fin M)`. -/
theorem subsetFamilyResolventP_galois_hom {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (M : ℕ) (B : Fin M → List (Fin f.natDegree)) (hB : IsSubsetFamily (GalLab f ℓ) B)
    {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (hrun : (subsetFamilyResolventP f a M B).run O = some (H, b)) :
    ∃ (c : ℕ) (hv : Function.Injective (fun idx : Fin M => slpVal ℓ (subsetProdSLP (c : ℤ) (B idx))))
      (hH : H.map (Int.castRingHom ℂ) =
        ∏ idx : Fin M, (X - C (slpVal ℓ (subsetProdSLP (c : ℤ) (B idx))))),
      H.Monic ∧ (fQ H).Separable ∧ H.natDegree = M ∧
      LabelledBy (fQ H) b (labelOfProd hv hH) ∧
      ∀ σ : Perm (Fin H.natDegree), σ ∈ GalLab H (labelOfProd hv hH) ↔
        ∃ π ∈ GalLab f ℓ, σ = Equiv.permCongr (finCongr (natDegree_of_prod hH)).symm (permOnSubsetFamily B π) := by
  obtain ⟨c, -, hv, hH, hb⟩ := subsetFamilyResolventP_sound hO hg M B hB hrun
  have hHm : H.Monic := monic_of_prod hH
  have hHs : (fQ H).Separable := separable_of_prod hv hH
  have hHdeg : H.natDegree = M := natDegree_of_prod hH
  have hLab : LabelledBy (fQ H) b (labelOfProd hv hH) := labelledBy_of_approx hv hH hb
  refine ⟨c, hv, hH, hHm, hHs, hHdeg, hLab, fun π => ?_⟩
  let L := rootField (fQ f) ℂ
  have hirr : Irreducible (fQ f) := irreducible_map_rat hg.1.isPrimitive hg.2.1
  have hsep : (fQ f).Separable := hirr.separable
  haveI : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  haveI : FiniteDimensional ℚ L := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
  haveI : IsGalois ℚ L := isGalois_adjoin_rootSet (fQ f) hsep (IsAlgClosed.splits _)
  let toGalLab : Gal(L/ℚ) →* GalLab f ℓ :=
    { toFun := fun σ => ⟨permOfAut (fQ f) ℂ ℓ σ, permOfAut_mem (fQ f) ℂ ℓ σ⟩
      map_one' := by
        apply Subtype.ext; apply Equiv.ext; intro i; apply ℓ.injective; apply Subtype.ext
        rw [coe_permOfAut]; rfl
      map_mul' := fun σ τ => by
        apply Subtype.ext; apply Equiv.ext; intro i; apply ℓ.injective; apply Subtype.ext
        rw [coe_permOfAut, AlgEquiv.mul_apply, Subgroup.coe_mul, Perm.mul_apply, coe_permOfAut]
        congr 1; congr 1; apply Subtype.ext; rw [coe_permOfAut] }
  let act : Gal(L/ℚ) →* Perm (Fin M) := (subsetFamilyHom ℓ hB).comp toGalLab
  let vL : Fin M → L := fun idx => ⟨slpVal ℓ (subsetProdSLP (c : ℤ) (B idx)), by
    rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ _⟩
  have hvL : Function.Injective vL := fun i j h => hv (congrArg Subtype.val h)
  have hveq : ∀ (σ : Gal(L/ℚ)) (idx : Fin M), vL (act σ idx) = σ (vL idx) := by
    intro σ idx
    apply Subtype.ext
    change slpVal ℓ (subsetProdSLP (c : ℤ) (B (permOnSubsetFamily B (permOfAut (fQ f) ℂ ℓ σ) idx))) =
      (σ (vL idx) : ℂ)
    have h1 : slpVal ℓ ((subsetProdSLP (c : ℤ) (B idx)).relabel (permOfAut (fQ f) ℂ ℓ σ)) =
        slpVal ℓ (subsetProdSLP (c : ℤ) (B (permOnSubsetFamily B (permOfAut (fQ f) ℂ ℓ σ) idx))) := by
      rw [slpVal_relabel_subsetProdSLP, slpVal_subsetProdSLP]
      congr 1
      exact permOnSubsetFamily_apply hB (permOfAut_mem (fQ f) ℂ ℓ σ) idx
    rw [← h1, slpVal_relabel_eq_exprVal_rename, ← coe_aeval_labL, ← algEquiv_aeval_labL]
    congr 1; congr 1; apply Subtype.ext
    rw [coe_aeval_labL, ← slpVal_eq_exprVal]
  have hH_L : (fQ H).map (algebraMap ℚ L) = ∏ idx : Fin M, (X - C (vL idx)) := by
    apply Polynomial.map_injective (algebraMap L ℂ) (RingHom.injective _)
    rw [Polynomial.map_map, show (algebraMap L ℂ).comp (algebraMap ℚ L) = algebraMap ℚ ℂ from rfl,
      map_fQ_of_prod hH, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun idx _ => ?_
    simp [vL]
  haveI : Fact (((fQ H).map (algebraMap ℚ ℂ)).Splits) := by
    refine ⟨?_⟩
    rw [map_fQ_of_prod hH]
    exact prodSplits _
  have hres := mem_galPermGroup_resolvent_of_tower (K := ℚ) (L := L) (E := ℂ)
    act vL hvL hveq (fQ H) hH_L (finCongr hHdeg) (labelOfProd hv hH)
    (fun i => by rw [labelOfProd_apply]; rfl) π
  change π ∈ galPermGroup (fQ H) ℂ (labelOfProd hv hH) ↔ _
  rw [hres]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨permOfAut (fQ f) ℂ ℓ σ, permOfAut_mem (fQ f) ℂ ℓ σ, ?_⟩
    apply Equiv.ext; intro i
    have hi := hσ i
    exact (finCongr hHdeg).injective (by simpa [act, subsetFamilyHom, toGalLab] using hi.symm)
  · rintro ⟨g, hg_mem, rfl⟩
    obtain ⟨σ, hσ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ g).1 hg_mem
    have hperm : permOfAut (fQ f) ℂ ℓ σ = g := by
      apply Equiv.ext; intro i; apply ℓ.injective; apply Subtype.ext; rw [coe_permOfAut, hσ i]
    refine ⟨σ, fun i => ?_⟩
    have : toGalLab σ = ⟨g, hg_mem⟩ := Subtype.ext hperm
    simp [act, this, subsetFamilyHom]

/-- **Completeness of `subsetFamilyResolventP`**. -/
theorem subsetFamilyResolventP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (M : ℕ) (B : Fin M → List (Fin f.natDegree)) (hB : IsSubsetFamily (GalLab f ℓ) B) :
    ∃ H b, (subsetFamilyResolventP f a M B).run O = some (H, b) := by
  obtain ⟨c, hc, hinj⟩ := exists_subsetProd_injective ℓ B hB.1
  have hspec := Core.labRes_spec hO hg M (fun idx => subsetProdSLP (c : ℤ) (B idx))
    (subsetProd_stable ℓ hB (c : ℤ))
  have hne : (Core.labResP f a M (fun idx => subsetProdSLP (c : ℤ) (B idx))).run O ≠ none :=
    fun hnone => (hspec.1.1 hnone) hinj
  obtain ⟨⟨H₀, b₀⟩, hres⟩ := Option.ne_none_iff_exists'.1 hne
  exact run_subsetFamilyLoopP_isSome f a M B (M * M * f.natDegree + 1) ⟨c, hc, H₀, b₀, hres⟩

/-- **Output size and cost of `subsetFamilyResolventP`**. -/
theorem subsetFamilyResolventP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a M B,
      (∀ H b, (subsetFamilyResolventP f a M B).run O = some (H, b) →
        polySize H + approxListSize b ≤ K * (f.natDegree + inSize f a + M + 2) ^ K) ∧
      (subsetFamilyResolventP f a M B).cost O ≤ K * (f.natDegree + inSize f a + M + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := Core.labRes_cost hO hA
  let Bbit : ℕ → ℕ := fun X => X * X * X + 1 + 2
  let Mslp : ℕ → ℕ := fun X => X * ((X + 1) * (Bbit X + 7))
  let Yb : ℕ → ℕ := fun X => X + X + X + Mslp X
  let C : ℕ → ℕ := fun X => Kl * (Yb X + 2) ^ Kl
  let G : ℕ → ℕ := fun X => C X + (X * X * X + 1) * C X
  have hBbit : PolyB Bbit := polyB_add (polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id)
    (polyB_const 1)) (polyB_const 2)
  have hMslp : PolyB Mslp := polyB_mul polyB_id (polyB_mul (polyB_add polyB_id (polyB_const 1))
    (polyB_add hBbit (polyB_const 7)))
  have hYb : PolyB Yb := polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) hMslp
  have hC : PolyB C := polyB_mul (polyB_const Kl) (polyB_pow (polyB_add hYb (polyB_const 2)) Kl)
  have hG : PolyB G := polyB_add hC (polyB_mul (polyB_add (polyB_mul (polyB_mul polyB_id polyB_id)
    polyB_id) (polyB_const 1)) hC)
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a M B => ?_⟩
  set X := f.natDegree + inSize f a + M
  have hKX := hK X
  have hc_bnd : ∀ c < M * M * f.natDegree + 1,
      f.natDegree + inSize f a + M +
        ∑ idx : Fin M, slpMeasure (subsetProdSLP (c : ℤ) (B idx)) ≤ Yb X := by
    intro c hc
    have hbit : bitLen (c : ℤ) ≤ Bbit X := by
      have hcX : c ≤ X * X * X := by
        have : M * M * f.natDegree ≤ X * X * X :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        omega
      have hbl := Core.bitLen_nat_le c
      simp only [Bbit]; omega
    have hsum : ∑ idx : Fin M, slpMeasure (subsetProdSLP (c : ℤ) (B idx)) ≤ Mslp X := by
      calc ∑ idx : Fin M, slpMeasure (subsetProdSLP (c : ℤ) (B idx))
          ≤ ∑ _idx : Fin M, (f.natDegree + 1) * (bitLen (c : ℤ) + 7) :=
            Finset.sum_le_sum fun idx _ => slpMeasure_subsetProdSLP_le (c : ℤ) (B idx)
        _ = M * ((f.natDegree + 1) * (bitLen (c : ℤ) + 7)) := by simp
        _ ≤ X * ((X + 1) * (Bbit X + 7)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    simp only [Yb]; omega
  constructor
  · intro H b hrun
    obtain ⟨c, hc, hres⟩ := run_subsetFamilyLoopP_eq_some f a M B _ H b hrun
    have hsz := (hKl f a M (fun idx => subsetProdSLP (c : ℤ) (B idx))).1 H b hres
    have hyb := hc_bnd c hc
    have hsz' : polySize H + approxListSize b ≤ C X :=
      hsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    refine hsz'.trans (le_trans ?_ hKX)
    simp only [G]; omega
  · have hloop : ∀ k ≤ M * M * f.natDegree + 1,
        (subsetFamilyLoopP f a M B k).cost O ≤ k * C X := by
      intro k hk
      induction k with
      | zero => simp [subsetFamilyLoopP]
      | succ k ih =>
        have ih' := ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))
        have hcost_lr : (Core.labResP f a M (fun idx => subsetProdSLP (k : ℤ) (B idx))).cost O ≤ C X :=
          ((hKl f a M _).2).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (by have := hc_bnd k hk; omega) _))
        simp only [subsetFamilyLoopP, Prog.cost_bind]
        rcases hr : (Core.labResP f a M (fun idx => subsetProdSLP (k : ℤ) (B idx))).run O with _ | ⟨H₀, b₀⟩
        · simp only [Nat.succ_mul]
          omega
        · simp only [Prog.cost_pure', add_zero, Nat.succ_mul]
          omega
    have hk_le : M * M * f.natDegree + 1 ≤ X * X * X + 1 := by
      have : M * M * f.natDegree ≤ X * X * X :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      omega
    have hfull := (hloop (M * M * f.natDegree + 1) le_rfl).trans (Nat.mul_le_mul_right _ hk_le)
    refine hfull.trans (le_trans ?_ hKX)
    simp only [G]; omega

end SubsetFamilyProofs

/-! ## 4. Shared `labResP`-factor orbit extraction (`factorOrbitsP`) -/

/-- Extract the `G`-orbits on `Fin H.natDegree` from a `labResP`-certified `(H, b)` by factoring
`H` over `ℚ` (`Core.factorQP`), approximating each factor's roots to `Core.sepPrec H` bits, and
matching each root back to `Fin H.natDegree` via `Core.matchLabelP H b`.

Uncharged local steps: filtering `Option`s via `filterMap id` (`O(deg h)` per factor). -/
def factorOrbitsP (H : ℤ[X]) (b : List (ℚ × ℚ)) :
    GProg (List (List (Fin H.natDegree))) := do
  let F ← Core.factorQP H
  F.mapM fun h => do
    let rs ← Core.approxP h (Core.sepPrec H)
    let ms ← rs.mapM (Core.matchLabelP H b)
    pure (ms.filterMap id)

/-- Cast `Fin M` to `Option (Fin N)` computably. -/
def castFin? (N : ℕ) {M : ℕ} (x : Fin M) : Option (Fin N) :=
  if h : x.1 < N then some ⟨x.1, h⟩ else none

/-- Extract the `G`-orbits on `Fin N` from `(H, b)` (when `H.natDegree = N`).

Uncharged local steps: `castFin?` mapping across the blocks of `factorOrbitsP` (`O(N)` cells). -/
def factorOrbitsOfP (N : ℕ) (H : ℤ[X]) (b : List (ℚ × ℚ)) :
    GProg (List (List (Fin N))) := do
  let bs ← factorOrbitsP H b
  pure (bs.map fun blk => blk.filterMap (castFin? N))

noncomputable section FactorOrbitsProofs

theorem factorOrbitsP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {ℓ : Labelling f} {N : ℕ} {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (E : Fin N → SLP f.natDegree)
    (act : Perm (Fin f.natDegree) → Fin N → Fin N)
    (heq : Core.Equivariant ℓ act fun j => (E j).toMvPolynomial)
    (hinj : Function.Injective fun j : Fin N => slpVal ℓ (E j))
    (hH : H.map (Int.castRingHom ℂ) = ∏ j : Fin N, (X - C (slpVal ℓ (E j))))
    (hb : ApproxLabels b fun j : Fin N => slpVal ℓ (E j)) :
    (∀ x : Fin N, ∃ B ∈ (factorOrbitsOfP N H b).run O, x ∈ B) ∧
      (∀ x y : Fin N,
        ((∃ B ∈ (factorOrbitsOfP N H b).run O, x ∈ B ∧ y ∈ B) ↔
          ∃ π ∈ GalLab f ℓ, act π x = y)) ∧
      (∀ B ∈ (factorOrbitsOfP N H b).run O, ∀ x ∈ B, ∀ π ∈ GalLab f ℓ, act π x ∈ B) := by
  have hHm : H.Monic := monic_of_prod hH
  have hHs : (fQ H).Separable := separable_of_prod hinj hH
  have hdeg : H.natDegree = N := natDegree_of_prod hH
  let ℓH := labelOfProd hinj hH
  have hSep : Core.SepInput H b ℓH := ⟨hHm, hHs, labelledBy_of_approx hinj hH hb⟩
  obtain ⟨hF1, hF2⟩ := hO.lll H hHm
  set F := ansFactorQ O H
  set v : Fin N → ℂ := fun j => slpVal ℓ (E j)
  have hv_eq : ∀ j : Fin N, v j = exprVal ℓ (E j).toMvPolynomial := fun j =>
    slpVal_eq_exprVal ℓ (E j)
  have hinj_ex : Function.Injective fun j : Fin N => exprVal ℓ (E j).toMvPolynomial := by
    intro i j h; apply hinj; exact (hv_eq i).trans (h.trans (hv_eq j).symm)
  have haevalH : ∀ z : ℂ, Polynomial.aeval z H = ∏ j : Fin N, (z - v j) := by
    intro z
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      show algebraMap ℤ ℂ = Int.castRingHom ℂ from RingHom.ext_int _ _, hH, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rfl
  have hmatch : ∀ h ∈ F, ∀ x : Fin N,
      x ∈ (((((Core.approxP h (Core.sepPrec H)).run O).map
          fun r => (Core.matchLabelP H b r).run O).filterMap id).filterMap (castFin? N)) ↔
        Polynomial.aeval (v x) h = 0 := by
    intro h hh x
    have hh_mon : h.Monic := (hF1 h hh).1
    have hh_irr : Irreducible h := (hF1 h hh).2
    have hh_sep : (fQ h).Separable := (irreducible_map_rat hh_mon.isPrimitive hh_irr).separable
    set rs := (Core.approxP h (Core.sepPrec H)).run O
    obtain ⟨e, he⟩ := hO.pan h (Core.sepPrec H) hh_mon hh_sep
    have hdvd : h ∣ H := hF2 ▸ List.dvd_prod hh
    have hroot_of_r : ∀ idx : Fin rs.length, ∃ j' : Fin H.natDegree,
        (e idx : ℂ) = (ℓH j' : ℂ) ∧ (Core.matchLabelP H b rs[idx]).run O = some j' := by
      intro idx
      have hρ : (e idx : ℂ) ∈ (fQ h).rootSet ℂ := (e idx).2
      have haev_h : Polynomial.aeval (e idx : ℂ) h = 0 := by
        rw [← Core.aeval_fQ]; exact (Polynomial.mem_rootSet.1 hρ).2
      have haev_H : Polynomial.aeval (e idx : ℂ) H = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        have ha1 : Polynomial.aeval (e idx : ℂ) H = Polynomial.aeval (e idx : ℂ) (h * q) :=
          congrArg (Polynomial.aeval (e idx : ℂ)) hq
        rw [ha1, map_mul, haev_h, zero_mul]
      rw [haevalH] at haev_H
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 haev_H
      have heq_vj : (e idx : ℂ) = v j := sub_eq_zero.1 hj
      let j' : Fin H.natDegree := (finCongr hdeg).symm j
      have hj'val : (ℓH j' : ℂ) = (e idx : ℂ) := by
        rw [labelOfProd_apply, Equiv.apply_symm_apply]; exact heq_vj.symm
      refine ⟨j', hj'val.symm, Core.matchLabel_spec' hO hSep rs[idx] j' fun k hkj' => ?_⟩
      have hdist : ‖toC rs[idx] - (ℓH j' : ℂ)‖ < (2 : ℝ) ^ (-((Core.sepPrec H : ℕ) : ℤ)) := by
        rw [hj'val]
        exact he idx
      have hsep := Core.rootSep hHm hHs (ℓH j').2 (ℓH k).2
        (fun h => hkj' (ℓH.injective (Subtype.ext h)).symm)
      set s : ℝ := ((2 : ℝ) ^ ((polySize H + 1) * H.natDegree ^ 2))⁻¹
      have hpow : (2 : ℝ) ^ (-((Core.sepPrec H : ℕ) : ℤ)) = s / 8 := by
        simp only [Core.sepPrec, s, zpow_neg, zpow_natCast, pow_add]
        norm_num; ring
      rw [hpow] at hdist
      have hspos : 0 < s := by positivity
      linarith
    simp only [List.mem_filterMap, List.mem_map, id_eq]
    constructor
    · rintro ⟨j', ⟨ms_el, ⟨r, hr, hmr⟩, rfl⟩, hcast⟩
      have hj'_eq : j'.1 = x.1 := by
        unfold castFin? at hcast
        split_ifs at hcast with hlt
        exact congrArg Fin.val (Option.some.inj hcast)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨k', hk'val, hk'm⟩ := hroot_of_r ⟨idx, hidx⟩
      have hk'm' : (Core.matchLabelP H b rs[idx]).run O = some k' := hk'm
      rw [hk'm', Option.some.injEq] at hmr
      subst hmr
      have hxj : x = finCongr hdeg k' := Fin.ext hj'_eq.symm
      rw [hxj]
      let idxF : Fin (ansRoots O h (Core.sepPrec H)).length := ⟨idx, hidx⟩
      have hρ : (e idxF : ℂ) ∈ (fQ h).rootSet ℂ := (e idxF).2
      have haev_h : Polynomial.aeval (e idxF : ℂ) h = 0 := by
        rw [← Core.aeval_fQ]; exact (Polynomial.mem_rootSet.1 hρ).2
      have hk'val' : (e idxF : ℂ) = (ℓH k' : ℂ) := hk'val
      rwa [hk'val', labelOfProd_apply] at haev_h
    · intro hx
      let j' : Fin H.natDegree := (finCongr hdeg).symm x
      have haev_j' : Polynomial.aeval (ℓH j' : ℂ) h = 0 := by
        rw [labelOfProd_apply, Equiv.apply_symm_apply]; exact hx
      have hmem_rs : (ℓH j' : ℂ) ∈ (fQ h).rootSet ℂ :=
        (Polynomial.mem_rootSet).2 ⟨(hh_mon.map _).ne_zero, by rw [Core.aeval_fQ]; exact haev_j'⟩
      let idx := e.symm ⟨(ℓH j' : ℂ), hmem_rs⟩
      obtain ⟨k', hk'val, hk'm⟩ := hroot_of_r idx
      have hk'_eq : k' = j' := by
        apply ℓH.injective
        apply Subtype.ext
        rw [← hk'val]
        simp [idx]
      rw [hk'_eq] at hk'm
      refine ⟨j', ⟨some j', ⟨rs[idx], List.getElem_mem _, ?_⟩, rfl⟩, ?_⟩
      · exact hk'm
      · unfold castFin?
        have hlt : j'.1 < N := by change ((finCongr hdeg).symm x).1 < N; exact x.2
        simp [hlt]
        rfl
  have hrun : (factorOrbitsOfP N H b).run O = F.map fun h =>
      ((((Core.approxP h (Core.sepPrec H)).run O).map
        fun r => (Core.matchLabelP H b r).run O).filterMap id).filterMap (castFin? N) := by
    simp [factorOrbitsOfP, factorOrbitsP, Prog.run_bind, Prog.run_mapM, Core.run_factorQP,
      List.map_map, F]
  have hcover : ∀ x : Fin N, ∃ h ∈ F, Polynomial.aeval (v x) h = 0 := by
    intro x
    have h0 : Polynomial.aeval (v x) H = 0 := by
      rw [haevalH]; exact Finset.prod_eq_zero (Finset.mem_univ x) (sub_self _)
    rw [← hF2, map_list_prod, List.prod_eq_zero_iff, List.mem_map] at h0
    obtain ⟨h, hh, h0⟩ := h0
    exact ⟨h, hh, h0⟩
  rw [hrun]
  refine ⟨fun x => ?_, fun x y => ?_, fun B hB x hx π hπ => ?_⟩
  · obtain ⟨h, hh, hx⟩ := hcover x
    exact ⟨_, List.mem_map.2 ⟨h, hh, rfl⟩, (hmatch h hh x).2 hx⟩
  · constructor
    · rintro ⟨B, hB, hxB, hyB⟩
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hB
      have hx' := (hmatch h hh x).1 hxB
      have hy' := (hmatch h hh y).1 hyB
      rw [hv_eq x] at hx'
      rw [hv_eq y] at hy'
      exact Core.orbit_of_factor ℓ act (fun j => (E j).toMvPolynomial) heq hinj_ex
        (hF1 h hh).1 (hF1 h hh).2 hx' hy'
    · rintro ⟨π, hπ, he⟩
      obtain ⟨h, hh, hx⟩ := hcover x
      refine ⟨_, List.mem_map.2 ⟨h, hh, rfl⟩, (hmatch h hh x).2 hx, (hmatch h hh y).2 ?_⟩
      rw [hv_eq y]
      rw [hv_eq x] at hx
      exact Core.factor_of_orbit ℓ act (fun j => (E j).toMvPolynomial) heq hinj_ex
        ⟨π, hπ, he⟩ hx
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hB
    have hx' := (hmatch h hh x).1 hx
    rw [hv_eq x] at hx'
    refine (hmatch h hh (act π x)).2 ?_
    rw [hv_eq (act π x)]
    exact Core.factor_of_orbit ℓ act (fun j => (E j).toMvPolynomial) heq hinj_ex
      ⟨π, hπ, rfl⟩ hx'

theorem factorOrbitsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ H b, (factorOrbitsP H b).cost O ≤ K * (polySize H + approxListSize b + 2) ^ K := by
  obtain ⟨Km, hKm⟩ := Core.matchLabel_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let SP : ℕ → ℕ := fun X => (X + 1) * X ^ 2 + 3
  let FH : ℕ → ℕ := fun X => KA * (X + 2) ^ KA
  let RS : ℕ → ℕ := fun X => KA * (FH X + SP X + 2) ^ KA
  let Mc : ℕ → ℕ := fun X => Km * (X + X + RS X + 2) ^ Km
  let Ac : ℕ → ℕ := fun X => K₀ * (FH X + SP X + 2) ^ K₀
  let G : ℕ → ℕ := fun X => K₀ * (X + 2) ^ K₀ + FH X * (Ac X + RS X * Mc X)
  have hSP : PolyB SP := polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
    (polyB_pow polyB_id 2)) (polyB_const 3)
  have hFH : PolyB FH := polyB_mul (polyB_const KA) (polyB_pow (polyB_add polyB_id (polyB_const 2)) KA)
  have hRS : PolyB RS := polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add hFH hSP) (polyB_const 2)) KA)
  have hMc : PolyB Mc := polyB_mul (polyB_const Km)
    (polyB_pow (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hRS) (polyB_const 2)) Km)
  have hAc : PolyB Ac := polyB_mul (polyB_const K₀)
    (polyB_pow (polyB_add (polyB_add hFH hSP) (polyB_const 2)) K₀)
  have hG : PolyB G := polyB_add (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₀))
    (polyB_mul hFH (polyB_add hAc (polyB_mul hRS hMc)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun H b => ?_⟩
  set X := polySize H + approxListSize b
  have hKX := hK X
  have hHdeg : H.natDegree ≤ X := (Core.natDegree_le_polySize H).trans (by omega)
  have hHin : inSize H b ≤ X := by simp [inSize, X]
  have hSPX : Core.sepPrec H ≤ SP X := by
    unfold Core.sepPrec
    have := Nat.mul_le_mul (by omega : polySize H + 1 ≤ X + 1) (Nat.pow_le_pow_left hHdeg 2)
    simp only [SP]; omega
  set F := ansFactorQ O H
  have hFsz : (F.map polySize).sum + 1 ≤ FH X := by
    have h := hKA (.factorQ H)
    change (F.map polySize).sum + 1 ≤ KA * (polySize H + 2) ^ KA at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hFlen : F.length ≤ FH X := by
    have := List.length_le_sum_of_one_le (F.map polySize) fun s hs => by
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hs; exact one_le_polySize h
    rw [List.length_map] at this; omega
  have hFh : ∀ h ∈ F, polySize h ≤ FH X := fun h hh => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := polySize) hh)
    omega
  have hc1 : (Core.factorQP H).cost O ≤ K₀ * (X + 2) ^ K₀ := by
    change O.cost (.factorQ H) ≤ _
    exact (hK₀ (.factorQ H)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      show polySize H + 2 ≤ X + 2; omega) _))
  have hc_item : ∀ h ∈ F, (do
      let rs ← Core.approxP h (Core.sepPrec H)
      let ms ← rs.mapM (Core.matchLabelP H b)
      pure (ms.filterMap id)).cost O ≤ Ac X + RS X * Mc X := by
    intro h hh
    have hhs := hFh h hh
    set rs := (Core.approxP h (Core.sepPrec H)).run O
    have hRsz : approxListSize rs ≤ RS X := by
      have hsz := hKA (.approxRoots h (Core.sepPrec H))
      change approxListSize rs ≤ KA * (polySize h + Core.sepPrec H + 2) ^ KA at hsz
      exact hsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hRlen : rs.length ≤ RS X := (Core.length_le_approxListSize rs).trans hRsz
    have hc_app : (Core.approxP h (Core.sepPrec H)).cost O ≤ Ac X := by
      change O.cost (.approxRoots h (Core.sepPrec H)) ≤ _
      exact (hK₀ (.approxRoots h (Core.sepPrec H))).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by show polySize h + Core.sepPrec H + 2 ≤ _; omega) _))
    have hc_ms : (rs.mapM (Core.matchLabelP H b)).cost O ≤ RS X * Mc X := by
      refine (cost_mapM_le_const (Core.matchLabelP H b) rs (C := Mc X) fun r hr => ?_).trans
        (Nat.mul_le_mul_right _ hRlen)
      have hrs : approxSize r ≤ RS X := (Core.approxSize_le_of_mem hr).trans hRsz
      exact (hKm H b r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    exact Nat.add_le_add hc_app hc_ms
  have hc2 := (cost_mapM_le_const _ F hc_item).trans (Nat.mul_le_mul_right _ hFlen)
  simp only [factorOrbitsP, Prog.cost_bind, Core.run_factorQP]
  refine le_trans (Nat.add_le_add hc1 hc2) (le_trans ?_ hKX)
  simp only [G]; omega

theorem factorOrbitsOfP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ N H b, (factorOrbitsOfP N H b).cost O ≤ K * (polySize H + approxListSize b + 2) ^ K := by
  obtain ⟨K, hK⟩ := factorOrbitsP_cost hO hA
  refine ⟨K, fun N H b => ?_⟩
  simp only [factorOrbitsOfP, Prog.cost_bind, Prog.cost_pure', add_zero]
  exact hK H b

end FactorOrbitsProofs

/-! ## 5. Grassmann `Algorithm G` & `VerifyGrass` (`algorithmGP`) -/

/-- Check prime `p ≥ 2` computably by trial division. -/
def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun d => decide (d < 2) || (p % d != 0)

/-- Check prime power `q ≥ 2` computably. -/
def isPrimePowerB (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range (q + 1)).any fun p =>
    isPrimeB p && (List.range (q + 1)).any fun e => decide (1 ≤ e ∧ p ^ e == q)

/-- Canonical sorted duplicate-free list of `Fin m`. -/
def canonFinList {m : ℕ} (L : List (Fin m)) : List (Fin m) :=
  (List.finRange m).filter fun x => decide (x ∈ L)

/-- Intersection of canonical sorted lists over `Fin m`. -/
def interFinList {m : ℕ} (A B : List (Fin m)) : List (Fin m) :=
  A.filter fun x => decide (x ∈ B)

/-- Simple graph on `Fin m` represented as an explicit computable adjacency predicate. -/
structure CompGraph (m : ℕ) : Type where
  adj : Fin m → Fin m → Bool

/-- Test if `G` is a complete graph on all `Fin m` vertices. -/
def isCompleteGraphB {m : ℕ} (G : CompGraph m) : Bool :=
  (List.finRange m).all fun u => (List.finRange m).all fun w => u == w || G.adj u w

/-- Test if `S` is a clique in `G`. -/
def isCliqueB {m : ℕ} (G : CompGraph m) (S : List (Fin m)) : Bool :=
  S.all fun x => S.all fun y => x == y || G.adj x y

/-- Connected components / two-clique split of `R = C(e) \ L'(e)` using `O(|R|^2)` neighbor checks. -/
def splitTwoCliquesB {m : ℕ} (G : CompGraph m) (R : List (Fin m)) :
    Option (List (Fin m) × List (Fin m)) :=
  match R with
  | [] => none
  | a₀ :: _ =>
    let K₁ := R.filter fun x => x == a₀ || G.adj a₀ x
    let K₂ := R.filter fun x => !(x == a₀ || G.adj a₀ x)
    if !K₁.isEmpty && !K₂.isEmpty && isCliqueB G K₁ && isCliqueB G K₂ &&
        K₁.all (fun x => K₂.all fun y => !G.adj x y) then
      some (K₁, K₂)
    else none

/-- BFS reachability & bipartition test on a `CompGraph m` (`m` rounds). -/
def isConnectedBipartiteB {m : ℕ} (G : CompGraph m) :
    Option (List (Fin m) × List (Fin m)) :=
  if hm : 0 < m then
    let v₀ : Fin m := ⟨0, hm⟩
    let rec loop : ℕ → List (Fin m) → List (Fin m) → (List (Fin m) × List (Fin m))
      | 0, c0, c1 => (c0, c1)
      | r + 1, c0, c1 =>
        let c1' := (List.finRange m).filter fun y =>
          decide (y ∈ c1) || (c0.any fun x => x != y && G.adj x y)
        let c0' := (List.finRange m).filter fun y =>
          decide (y ∈ c0) || (c1'.any fun x => x != y && G.adj x y)
        loop r c0' c1'
    let (c0, c1) := loop m [v₀] []
    let disjoint := c0.all fun x => !(x ∈ c1)
    let covers := (List.finRange m).all fun x => decide (x ∈ c0 || x ∈ c1)
    let indep0 := c0.all fun x => c0.all fun y => x == y || !G.adj x y
    let indep1 := c1.all fun x => c1.all fun y => x == y || !G.adj x y
    if disjoint && covers && !c1.isEmpty && indep0 && indep1 then some (c0, c1) else none
  else none

/-- One level of `Algorithm G` descent on `G : CompGraph m`, returning `(q, 𝒮, G')`. -/
def grassStep {m : ℕ} (G : CompGraph m) :
    Option (ℕ × (Σ m' : ℕ, (Fin m' → List (Fin m)) × CompGraph m')) :=
  let edges := (List.finRange m).flatMap fun u =>
    (List.finRange m).filterMap fun w =>
      if u.1 < w.1 && G.adj u w then some (u, w) else none
  match edges with
  | [] => none
  | _ =>
    let edgeResults := edges.map fun (u, w) =>
      let C := (List.finRange m).filter fun x => x != u && x != w && G.adj u x && G.adj w x
      let L' := C.filter fun x => C.all fun y => x == y || G.adj x y
      let R := C.filter fun x => !(x ∈ L')
      match splitTwoCliquesB G R with
      | none => none
      | some (K₁, K₂) =>
        let σ₁ := canonFinList ([u, w] ++ L' ++ K₁)
        let σ₂ := canonFinList ([u, w] ++ L' ++ K₂)
        some (L'.length + 1, σ₁, σ₂)
    if edgeResults.any Option.isNone then none
    else
      let unboxed := edgeResults.filterMap id
      let qs := (unboxed.map (·.1)).eraseDups
      match qs with
      | [q] =>
        if !isPrimePowerB q then none
        else
          let calC := ((unboxed.flatMap fun p => [p.2.1, p.2.2])).eraseDups
          let sizes := (calC.map List.length).eraseDups
          let selectS : Option (List (List (Fin m))) :=
            match sizes with
            | [s₁, s₂] =>
              let big := max s₁ s₂
              some (calC.filter fun s => s.length == big)
            | [_] =>
              let K := calC.length
              let B_adj : CompGraph K :=
                ⟨fun i j =>
                  let σi := calC[i.1]'i.2
                  let σj := calC[j.1]'j.2
                  i != j && (interFinList σi σj).length == q + 1⟩
              match isConnectedBipartiteB B_adj with
              | some (c0, _) => some (c0.map fun i => calC[i.1]'i.2)
              | none => none
            | _ => none
          match selectS with
          | none => none
          | some S =>
            if S.length < m then
              let K := S.length
              let okInter := (List.finRange K).all fun i => (List.finRange K).all fun j =>
                i == j || (interFinList (S[i.1]'i.2) (S[j.1]'j.2)).length ≤ 1
              if !okInter then none
              else
                let G' : CompGraph K := ⟨fun i j =>
                  i != j && !(interFinList (S[i.1]'i.2) (S[j.1]'j.2)).isEmpty⟩
                some (q, ⟨K, (fun i => S[i.1]'i.2), G'⟩)
            else none
      | _ => none

/-- Result of `Algorithm G` / `VerifyGrass` on an `N`-vertex graph. -/
structure GrassResult (N : ℕ) : Type where
  q : ℕ
  d : ℕ
  k : ℕ
  numPts : ℕ
  lines : List (List (Fin numPts))
  psiTop : Fin N → List (Fin numPts)

/-- Gaussian binomial `[n choose k]_q`. -/
def qBinom (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom q n (k + 1) + q ^ (n - k) * qBinom q n k

/-- `VerifyGrass` computable linear-space, closure, count, and adjacency checks (`primitive_next.md` §16.11). -/
def verifyGrassB {N : ℕ} (G : CompGraph N) (q M : ℕ)
    (lines : List (List (Fin M))) (psiTop : Fin N → List (Fin M)) : Option (ℕ × ℕ) :=
  if !isPrimePowerB q || M < 4 then none
  else
    let lineSized := !lines.isEmpty && lines.all fun l => l.length == q + 1 && l.Nodup
    if !lineSized then none
    else
      let lineOf (x y : Fin M) : Option (List (Fin M)) :=
        match lines.filter fun l => x ∈ l && y ∈ l with
        | [l] => some l
        | _ => none
      let uniqueLines := (List.finRange M).all fun x => (List.finRange M).all fun y =>
        x == y || (lineOf x y).isSome
      let lb : Fin M → Fin M → Fin M → Bool := fun x y z =>
        if x == y then false
        else match lineOf x y with
          | some l => decide (z ∈ l)
          | none => false
      let vyOK := Geometry.vyB lb
      if !uniqueLines || !vyOK then none
      else
        let candsD := (List.range (M + 1)).filter fun d =>
          4 ≤ d && qBinom q d 1 == M
        match candsD with
        | [d] =>
          let psiSorted (v : Fin N) := canonFinList (psiTop v)
          let psiClosed := (List.finRange N).all fun v =>
            let pv := psiSorted v
            !pv.isEmpty && (pv.all fun x => pv.all fun y =>
              x == y || match lineOf x y with
                | some l => l.all fun z => z ∈ pv
                | none => false)
          let psiInj := (List.finRange N).all fun u => (List.finRange N).all fun w =>
            u == w || !(psiSorted u == psiSorted w)
          let matchK := ((List.range (d - 1)).filter fun k => 2 ≤ k).find? fun k =>
            qBinom q d k == N &&
            (List.finRange N).all (fun v => (psiSorted v).length == qBinom q k 1) &&
            (List.finRange N).all (fun u => (List.finRange N).all fun w =>
              G.adj u w == (u != w && (interFinList (psiSorted u) (psiSorted w)).length == qBinom q (k - 1) 1))
          match psiClosed && psiInj, matchK with
          | true, some k => some (d, k)
          | _, _ => none
        | _ => none

/-- Full recursive `Algorithm G` descent on `G : CompGraph m`, terminating by `m` strictly shrinking. -/
def grassDescent {m : ℕ} (G : CompGraph m) :
    Option (Σ (_q : ℕ) (numPts : ℕ), List (List (Fin numPts)) × (Fin m → List (Fin numPts))) :=
  if isCompleteGraphB G then none
  else match grassStep G with
    | none => none
    | some (q, ⟨m', S, G'⟩) =>
      if _hm' : m' < m then
        if isCompleteGraphB G' then
          let psiTop : Fin m → List (Fin m') := fun v => (List.finRange m').filter fun p => v ∈ S p
          some ⟨q, m', ((List.finRange m).map psiTop).eraseDups, psiTop⟩
        else
          match grassDescent G' with
          | none => none
          | some ⟨q', numPts, lines', psi'⟩ =>
            if q' != q then none
            else
              let psiTop : Fin m → List (Fin numPts) := fun v =>
                canonFinList ((List.finRange m').flatMap fun s =>
                  if v ∈ S s then psi' s else [])
              some ⟨q, numPts, lines', psiTop⟩
      else none
termination_by m

/-- **Algorithm G + `VerifyGrass`** on `Γd : GraphData`, charging `Γd.N^4 + 1` steps via `stepsP`.

Uncharged local steps: `grassDescent` and `verifyGrassB` perform `O(N^4)` graph neighborhood and
linear-space incidence table operations over `Fin Γd.N`. -/
def algorithmGP (Γd : GraphData) : GProg (Option (GrassResult Γd.N)) := do
  stepsP (Γd.N ^ 4 + 1)
  let G : CompGraph Γd.N := ⟨fun u w => u != w && (Γd.adj u w || Γd.adj w u)⟩
  match grassDescent G with
  | none => pure none
  | some ⟨q, numPts, lines, psiTop⟩ =>
    match verifyGrassB G q numPts lines psiTop with
    | none => pure none
    | some (d, k) => pure (some ⟨q, d, k, numPts, lines, psiTop⟩)

noncomputable section GrassProofs

/-- Verified geometric invariant guaranteed whenever `algorithmGP` returns `some res`. -/
def VerifyGrassSpec {N : ℕ} (G : GraphData) (res : GrassResult N) (hN : G.N = N) : Prop :=
  isPrimePowerB res.q = true ∧
  4 ≤ res.d ∧ 2 ≤ res.k ∧ res.k ≤ res.d - 2 ∧
  res.numPts = qBinom res.q res.d 1 ∧
  N = qBinom res.q res.d res.k ∧
  Geometry.VYHolds (Geometry.LR fun x y z =>
    if x == y then false
    else match res.lines.filter (fun l => x ∈ l && y ∈ l) with
      | [l] => decide (z ∈ l)
      | _ => false) ∧
  Function.Injective (fun v : Fin N => canonFinList (res.psiTop v)) ∧
  ∀ u w : Fin N, G.adj (Fin.cast hN.symm u) (Fin.cast hN.symm w) ↔
    (u ≠ w ∧
      (interFinList (canonFinList (res.psiTop u)) (canonFinList (res.psiTop w))).length =
        qBinom res.q (res.k - 1) 1)

theorem verifyGrassB_sound {N : ℕ} (G : CompGraph N) {q M : ℕ}
    {lines : List (List (Fin M))} {psiTop : Fin N → List (Fin M)} {d k : ℕ}
    (hv : verifyGrassB G q M lines psiTop = some (d, k)) :
    isPrimePowerB q = true ∧
    4 ≤ M ∧ 4 ≤ d ∧ 2 ≤ k ∧ k ≤ d - 2 ∧
    qBinom q d 1 = M ∧ qBinom q d k = N ∧
    Geometry.VYHolds (Geometry.LR fun x y z =>
      if x == y then false
      else match lines.filter (fun l => x ∈ l && y ∈ l) with
        | [l] => decide (z ∈ l)
        | _ => false) ∧
    Function.Injective (fun v : Fin N => canonFinList (psiTop v)) ∧
    ∀ u w : Fin N, G.adj u w = (u != w &&
      (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length ==
        qBinom q (k - 1) 1) := by
  unfold verifyGrassB at hv
  by_cases h1 : (!isPrimePowerB q || M < 4) = true
  · simp only [h1, ↓reduceIte] at hv; cases hv
  · simp only [h1, ↓reduceIte] at hv
    by_cases h2 : (!(!lines.isEmpty && lines.all fun l => l.length == q + 1 && l.Nodup)) = true
    · simp only [h2, ↓reduceIte] at hv; cases hv
    · simp only [h2, ↓reduceIte] at hv
      set lineOf := fun x y : Fin M =>
        match lines.filter fun l => x ∈ l && y ∈ l with
        | [l] => some l
        | _ => none
      set uniqueLines := (List.finRange M).all fun x => (List.finRange M).all fun y =>
        x == y || (lineOf x y).isSome
      set vyOK := Geometry.vyB fun x y z =>
        if x == y then false else match lineOf x y with | some l => decide (z ∈ l) | none => false
      by_cases h3 : (!uniqueLines || !vyOK) = true
      · simp only [h3, ↓reduceIte] at hv; cases hv
      · simp only [h3, ↓reduceIte] at hv
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, not_lt, not_and, not_not,
          Bool.and_eq_true] at h1 h2 h3
        rcases hd : (List.range (M + 1)).filter (fun d => decide (4 ≤ d) && (qBinom q d 1 == M)) with
          _ | ⟨d', rest⟩
        · rw [hd] at hv; cases hv
        · rcases rest with _ | ⟨d'', rest'⟩
          · rw [hd] at hv
            dsimp only at hv
            have hd_mem : d' ∈ (List.range (M + 1)).filter (fun d => decide (4 ≤ d) && (qBinom q d 1 == M)) := by
              rw [hd]; simp
            simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq] at hd_mem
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
                | _, _ => none) = some (d, k) := hv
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
                  have hk_mem := List.mem_of_find?_eq_some hk
                  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk_mem
                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
                    true_implies] at hk_some
                  have hvy : vyOK = true := by
                    by_contra hnot
                    exact h3.2 (Bool.eq_false_iff.2 hnot)
                  have hinj : Function.Injective (fun v : Fin N => canonFinList (psiTop v)) := by
                    simp only [psiOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
                      true_implies, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpsi
                    intro u w hcw
                    rcases hpsi.2 u w with heq | hne
                    · exact heq
                    · simp [hcw] at hne
                  have hcol_eq : (fun x y z : Fin M =>
                      if (x == y) = true then false
                      else match (match List.filter (fun l => decide (x ∈ l) && decide (y ∈ l)) lines with
                        | [l] => some l | _ => none) with
                      | some l => decide (z ∈ l) | none => false) =
                    (fun x y z : Fin M =>
                      if x == y then false
                      else match lines.filter (fun l => x ∈ l && y ∈ l) with
                        | [l] => decide (z ∈ l) | _ => false) := by
                    funext x y z
                    by_cases hxy : (x == y) = true
                    · simp [hxy]
                    · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
                      cases List.filter (fun l => decide (x ∈ l) && decide (y ∈ l)) lines with
                      | nil => rfl
                      | cons l ls => cases ls <;> rfl
                  refine ⟨by by_contra hq; exact h1.1 (Bool.eq_false_iff.2 hq),
                    by omega, hd_mem.2.1, hk_mem.2, by omega, hd_mem.2.2, hk_some.1.1,
                    by dsimp only [vyOK, lineOf] at hvy; rw [hcol_eq] at hvy; exact (Geometry.vyB_iff _).1 hvy,
                    hinj, fun u w => ?_⟩
                  exact hk_some.2 u w
          · rw [hd] at hv; cases hv

theorem algorithmGP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ Γd : GraphData, (algorithmGP Γd).cost O ≤ K * (Γd.N + 2) ^ K := by
  let B : ℕ → ℕ := fun X => X ^ 4 + 1
  have hB : PolyB B := polyB_add (polyB_pow polyB_id 4) (polyB_const 1)
  obtain ⟨K, hK⟩ := cost_stepsP_polyB_ext hO hB
  refine ⟨K, fun Γd => ?_⟩
  have hrun : (algorithmGP Γd).cost O = (stepsP (Γd.N ^ 4 + 1)).cost O := by
    simp only [algorithmGP, Prog.cost_bind]
    set gd := grassDescent (⟨fun u w => u != w && (Γd.adj u w || Γd.adj w u)⟩ : CompGraph Γd.N)
    cases gd with
    | none => simp [Prog.cost_pure']
    | some val =>
      rcases val with ⟨q, numPts, lines, psiTop⟩
      dsimp only
      cases hvb : verifyGrassB _ q numPts lines psiTop with
      | none => simp [Prog.cost_pure']
      | some dk => simp [Prog.cost_pure']
  rw [hrun]
  exact hK Γd.N (Γd.N ^ 4 + 1) le_rfl

end GrassProofs

/-! ## 6. Computability and axiom hygiene audit -/

#assert_computable normSubset subsetProdE subsetProdSLP subsetFamilyLoopP
  subsetFamilyResolventP isInjectiveSubsetsB actOnSubset permOnSubsetFamily
  factorOrbitsP castFin? factorOrbitsOfP isPrimeB isPrimePowerB canonFinList interFinList
  isCompleteGraphB isCliqueB splitTwoCliquesB isConnectedBipartiteB grassStep qBinom
  verifyGrassB grassDescent algorithmGP

end GaloisGroups.E2E.Primitive

#print axioms GaloisGroups.E2E.Primitive.symplectic_triple_similitude_cube
#print axioms GaloisGroups.E2E.Primitive.orth_even_spinor_fix_parity
#print axioms GaloisGroups.E2E.Primitive.orth_minus_ell2_flip_odd
#print axioms GaloisGroups.E2E.Primitive.universal_tensor_partner_unique
#print axioms GaloisGroups.E2E.Primitive.f3alt_root_scalar_const
#print axioms GaloisGroups.E2E.Primitive.g5_char2_s3_edge_invariants
#print axioms GaloisGroups.E2E.Primitive.g5_two_step_connectivity
#print axioms GaloisGroups.E2E.Primitive.g4_nondeg_partner_isometry
#print axioms GaloisGroups.E2E.Primitive.g3_rpol_infinite_family_nonconj
#print axioms GaloisGroups.E2E.Primitive.g3_degree_bound_log
#print axioms GaloisGroups.E2E.Primitive.subsetFamilyResolventP_sound
#print axioms GaloisGroups.E2E.Primitive.subsetFamilyResolventP_galois_hom
#print axioms GaloisGroups.E2E.Primitive.subsetFamilyResolventP_complete
#print axioms GaloisGroups.E2E.Primitive.subsetFamilyResolventP_cost
#print axioms GaloisGroups.E2E.Primitive.factorOrbitsP_spec
#print axioms GaloisGroups.E2E.Primitive.factorOrbitsOfP_cost
#print axioms GaloisGroups.E2E.Primitive.verifyGrassB_sound
#print axioms GaloisGroups.E2E.Primitive.algorithmGP_cost
