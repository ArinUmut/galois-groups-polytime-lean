import Mathlib
import GaloisGroups.E2E.Interface.ClassicalDefs
import GaloisGroups.E2E.Classical.Orders
import GaloisGroups.E2E.Classical.Transvections

/-!
# The outer quotient `A/S` of Proposition 4.8 (WP-5; inventory D.20)

Family (P): `S = PSL_d(q) ⊴ A = PΓL_d(q)`; family (L): `S = ASL_a(q) ⊴ A = AΓL_a(q)`. In both cases
`A/S` is solvable (the second derived subgroup of `A` lies in `S`) and `|A/S| ≤ n`.

* `ringAut_mul_comm`: the automorphism group of a finite field is commutative (it is cyclic,
  Mathlib's instance for `Gal(L/K)`).
* `commutator_GammaL_le_GL`, `commutator_GL_le_SL`, `derivedSeries_GammaL_two_le`:
  `[ΓL, ΓL] ≤ GL` (the map `g ↦ σ_g` to the commutative group `Aut K`) and `[GL, GL] ≤ SL`
  (the determinant), so `ΓL^{(2)} ≤ SL`.
* `index_SL_GammaL`: `[ΓL_d(q) : SL_d(q)] = (q - 1) e`.
* Family (P): `PSL_normal_PGammaL`, `derivedSeries_PGammaL_two_le`,
  `index_PSL_PGammaL_le`: `[PΓL_d(q) : PSL_d(q)] ≤ gcd(d, q-1) · e`, and
  `index_PSL_PGammaL_mul_le`: `[PΓL_d(q) : PSL_d(q)] · (q - 1) ≤ q^d - 1` for `d ≥ 2`.
* Family (L): `linHom : AΓL(V) → ΓL(V)` (the linear part `x ↦ π x - π 0`), with
  `ASL(V) = linHom⁻¹(SL(V))`; `ASL_normal_AGammaL`, `derivedSeries_AGammaL_two_le`,
  `index_ASL_AGammaL`: `[AΓL_a(q) : ASL_a(q)] = (q - 1) e ≤ q^a` for `a ≥ 2`.
* `outerQuotient_proof`: the contract `OuterQuotientSpec` of WP-0 with `2 ≤ a` in family (L).
-/

noncomputable section

namespace GaloisGroups.E2E

open Equiv

open scoped LinearAlgebra.Projectivization commutatorElement

/-! ### Field automorphisms commute -/

theorem ringAut_mul_comm {K : Type*} [Field K] [Finite K] (σ τ : RingAut K) :
    σ * τ = τ * σ := by
  obtain ⟨p, hp⟩ := CharP.exists K
  have hp0 : p ≠ 0 := CharP.char_ne_zero_of_finite K p
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp0⟩
  let _ := ZMod.algebra K p
  let e := ringAutEquivAlgEquiv K p
  have hm : ∀ a b : RingAut K, e (a * b) = e a * e b := fun _ _ => AlgEquiv.ext fun _ => rfl
  apply e.injective
  rw [hm, hm]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K ≃ₐ[ZMod p] K)
  obtain ⟨m, hm'⟩ := Subgroup.mem_zpowers_iff.1 (hg (e σ))
  obtain ⟨n, hn'⟩ := Subgroup.mem_zpowers_iff.1 (hg (e τ))
  rw [← hm', ← hn']
  exact zpow_mul_comm g m n

/-! ### The derived series of `ΓL` -/

section Derived

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Nontrivial V]

theorem commutator_GammaL_le_GL :
    ⁅(⊤ : Subgroup (GammaL K V)), ⊤⁆ ≤ (GLV K V).subgroupOf (GammaL K V) := by
  rw [← ker_gammaSigma, Subgroup.commutator_le]
  intro a _ b _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact ringAut_mul_comm _ _

theorem commutator_GL_le_SL :
    ⁅(GLV K V).subgroupOf (GammaL K V), (GLV K V).subgroupOf (GammaL K V)⁆ ≤
      (SLV K V).subgroupOf (GammaL K V) := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_subgroupOf] at ha hb ⊢
  obtain ⟨La, hLa⟩ := ha
  obtain ⟨Lb, hLb⟩ := hb
  refine ⟨⁅La, Lb⁆, ?_, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  · rw [map_commutatorElement, hLa, hLb]
    rfl

/-- `ΓL(V)^{(2)} ≤ SL(V)`: `ΓL(V)/SL(V)` is solvable. -/
theorem derivedSeries_GammaL_two_le :
    Subgroup.derivedSeries (GammaL K V) 2 ≤ (SLV K V).subgroupOf (GammaL K V) := by
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
  exact (Subgroup.commutator_mono commutator_GammaL_le_GL commutator_GammaL_le_GL).trans
    commutator_GL_le_SL

end Derived

/-! ### `[ΓL : SL]` -/

theorem index_SL_GammaL {K : Type*} [Field K] [Fintype K] (d : ℕ) [NeZero d] :
    ((SLV K (Fin d → K)).subgroupOf (GammaL K (Fin d → K))).index =
      (Fintype.card K - 1) * Nat.card (RingAut K) := by
  have h := Subgroup.card_mul_index ((SLV K (Fin d → K)).subgroupOf (GammaL K (Fin d → K)))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      ((SLV_le_GLV K _).trans (GLV_le_GammaL K _))).toEquiv, card_GammaL, ← card_SLV_mul K d,
    mul_assoc] at h
  have hpos : 0 < Nat.card (SLV K (Fin d → K)) := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos h

/-! ### Family (P) -/

section FamilyP

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]

theorem PSL_le_PGammaL : PSL K V ≤ PGammaL K V := by
  rw [PSL_eq_map, PGammaL_eq_range]
  exact Subgroup.map_le_range _ _

/-- `ΓL(V) → PΓL(V)`, onto. -/
def toPGammaL : GammaL K V →* PGammaL K V :=
  (projHom K V).codRestrict (PGammaL K V) fun g => by rw [PGammaL_eq_range]; exact ⟨g, rfl⟩

theorem toPGammaL_surjective : Function.Surjective (toPGammaL (K := K) (V := V)) := by
  rintro ⟨π, hπ⟩
  rw [PGammaL_eq_range] at hπ
  obtain ⟨g, rfl⟩ := hπ
  exact ⟨g, rfl⟩

theorem map_SL_le_PSL :
    ((SLV K V).subgroupOf (GammaL K V)).map toPGammaL ≤ (PSL K V).subgroupOf (PGammaL K V) := by
  rintro _ ⟨h, hh, rfl⟩
  rw [Subgroup.mem_subgroupOf, PSL_eq_map]
  exact ⟨h, hh, rfl⟩

theorem PSL_normal_PGammaL (hN : ((SLV K V).subgroupOf (GammaL K V)).Normal) :
    ((PSL K V).subgroupOf (PGammaL K V)).Normal := by
  refine ⟨fun n hn π => ?_⟩
  rw [Subgroup.mem_subgroupOf, PSL_eq_map] at hn ⊢
  obtain ⟨h, hh, hhn⟩ := hn
  obtain ⟨g, rfl⟩ := toPGammaL_surjective π
  refine ⟨g * h * g⁻¹, hN.conj_mem h hh g, ?_⟩
  rw [map_mul, map_mul, map_inv, hhn]
  rfl

theorem derivedSeries_PGammaL_two_le [Finite K] :
    Subgroup.derivedSeries (PGammaL K V) 2 ≤ (PSL K V).subgroupOf (PGammaL K V) := by
  rw [← Subgroup.map_derivedSeries_eq toPGammaL_surjective]
  exact (Subgroup.map_mono derivedSeries_GammaL_two_le).trans map_SL_le_PSL

end FamilyP

/-- **`[PΓL_d(q) : PSL_d(q)] ≤ gcd(d, q-1) · |Aut 𝔽_q|`.** -/
theorem index_PSL_PGammaL_le {K : Type*} [Field K] [Fintype K] (d : ℕ) [NeZero d] :
    ((PSL K (Fin d → K)).subgroupOf (PGammaL K (Fin d → K))).index ≤
      Nat.gcd d (Fintype.card K - 1) * Nat.card (RingAut K) := by
  have h := Subgroup.card_mul_index ((PSL K (Fin d → K)).subgroupOf (PGammaL K (Fin d → K)))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe PSL_le_PGammaL).toEquiv] at h
  have h1 := card_PGammaL_mul_le_prod K d
  have h2 := card_PSL_mul (K := K) d
  rw [card_GLV] at h2
  have hpos : 0 < Nat.card (PSL K (Fin d → K)) * (Fintype.card K - 1) :=
    Nat.mul_pos Nat.card_pos (by have := Fintype.one_lt_card (α := K); omega)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc Nat.card (PSL K (Fin d → K)) * (Fintype.card K - 1) *
        ((PSL K (Fin d → K)).subgroupOf (PGammaL K (Fin d → K))).index
      = Nat.card (PGammaL K (Fin d → K)) * (Fintype.card K - 1) := by rw [← h]; ring
    _ ≤ (∏ i : Fin d, (Fintype.card K ^ d - Fintype.card K ^ (i : ℕ))) * Nat.card (RingAut K) := h1
    _ = Nat.card (PSL K (Fin d → K)) * (Fintype.card K - 1) *
        (Nat.gcd d (Fintype.card K - 1) * Nat.card (RingAut K)) := by rw [← h2]; ring

/-! ### Arithmetic -/

theorem two_mul_le_two_pow_add_one (e : ℕ) (he : 1 ≤ e) : 2 * e ≤ 2 ^ e + 1 := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_succ]
    omega

/-- `gcd(d, q-1) · e · (q - 1) ≤ q^d - 1` for `q = p^e`, `d ≥ 2`. -/
theorem gcd_mul_le (p e d : ℕ) (hp : 2 ≤ p) (he : 1 ≤ e) (hd : 2 ≤ d) :
    Nat.gcd d (p ^ e - 1) * e * (p ^ e - 1) ≤ (p ^ e) ^ d - 1 := by
  set q := p ^ e with hq
  have hq2 : 2 ^ e ≤ q := Nat.pow_le_pow_left hp e
  have heq : e < q := lt_of_lt_of_le Nat.lt_two_pow_self hq2
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hr1 : 1 ≤ r := by
    have : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    omega
  rw [hr, Nat.add_sub_cancel]
  have her : e ≤ r := by omega
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · have hd2 : d = 2 := by omega
    subst hd2
    have hg : Nat.gcd 2 r ≤ 2 := Nat.gcd_le_left _ (by norm_num)
    have h2e : 2 * e ≤ r + 2 := by
      have := two_mul_le_two_pow_add_one e he
      omega
    have key1 : Nat.gcd 2 r * e * r ≤ 2 * e * r := by gcongr
    have key2 : 2 * e * r ≤ (r + 2) * r := by gcongr
    have key3 : (r + 2) * r = r * (r + 2) := by ring
    have : (r + 1) ^ 2 - 1 = r * (r + 2) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring
    omega
  · have hg : Nat.gcd d r ≤ r := Nat.gcd_le_right _ (by omega)
    have key : Nat.gcd d r * e * r ≤ r * r * r := by gcongr
    have hpow3 : r * r * r + 1 ≤ (r + 1) ^ 3 := by nlinarith
    have hpowd : (r + 1) ^ 3 ≤ (r + 1) ^ d := Nat.pow_le_pow_right (by omega) h3
    omega

/-! ### Family (L) -/

section FamilyL

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]

/-- The linear part `x ↦ π x - π 0` of an affine permutation. -/
def linPerm (π : Perm V) : Perm V := Equiv.addRight (-(π 0)) * π

theorem linPerm_apply (π : Perm V) (x : V) : linPerm π x = π x - π 0 := by
  simp [linPerm, sub_eq_add_neg]

theorem linPerm_affPerm {g : Perm V} (hg : g ∈ GammaL K V) (b : V) : linPerm (affPerm g b) = g :=
  Equiv.ext fun x => by
    rw [linPerm_apply, affPerm_apply, affPerm_apply, GammaL_map_zero K V hg, zero_add,
      add_sub_cancel_right]

theorem mem_AGammaL_iff {π : Perm V} :
    π ∈ AGammaL K V ↔ linPerm π ∈ GammaL K V ∧ π = affPerm (linPerm π) (π 0) := by
  constructor
  · rintro ⟨g, hg, b, hπ⟩
    have hπe : π = affPerm g b := Equiv.ext hπ
    have hl : linPerm π = g := by rw [hπe]; exact linPerm_affPerm hg b
    refine ⟨hl ▸ hg, Equiv.ext fun x => ?_⟩
    rw [affPerm_apply, linPerm_apply, sub_add_cancel]
  · rintro ⟨h, hπ⟩
    exact ⟨linPerm π, h, π 0, fun x =>
      (congrArg (fun σ : Perm V => σ x) hπ).trans (affPerm_apply _ _ _)⟩

/-- The linear part, a homomorphism `AΓL(V) → ΓL(V)`. -/
def linHom : AGammaL K V →* GammaL K V where
  toFun π := ⟨linPerm π, (mem_AGammaL_iff.1 π.2).1⟩
  map_one' := Subtype.ext (Equiv.ext fun x => by simp [linPerm_apply])
  map_mul' π₁ π₂ := Subtype.ext (Equiv.ext fun x => by
    obtain ⟨h1g, h1⟩ := mem_AGammaL_iff.1 π₁.2
    have hadd : ∀ a b, linPerm (π₁ : Perm V) (a + b) =
        linPerm (π₁ : Perm V) a + linPerm (π₁ : Perm V) b :=
      GammaL_map_add (⟨linPerm (π₁ : Perm V), h1g⟩ : GammaL K V)
    have e1 : ∀ y, (π₁ : Perm V) y = linPerm (π₁ : Perm V) y + (π₁ : Perm V) 0 := fun y =>
      (congrArg (fun σ : Perm V => σ y) h1).trans (affPerm_apply _ _ _)
    have hsub : ∀ a b, linPerm (π₁ : Perm V) a - linPerm (π₁ : Perm V) b =
        linPerm (π₁ : Perm V) (a - b) := fun a b => by
      have := hadd (a - b) b
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    show linPerm ((π₁ : Perm V) * (π₂ : Perm V)) x =
      linPerm (π₁ : Perm V) (linPerm (π₂ : Perm V) x)
    rw [linPerm_apply ((π₁ : Perm V) * (π₂ : Perm V)) x, linPerm_apply (π₂ : Perm V) x,
      Perm.mul_apply, Perm.mul_apply, e1 ((π₂ : Perm V) x), e1 ((π₂ : Perm V) 0),
      add_sub_add_right_eq_sub]
    exact hsub _ _)

theorem linHom_surjective : Function.Surjective (linHom (K := K) (V := V)) := by
  rintro ⟨g, hg⟩
  refine ⟨⟨affPerm g 0, g, hg, 0, fun _ => rfl⟩, Subtype.ext ?_⟩
  exact linPerm_affPerm hg 0

theorem ASL_eq_comap :
    (ASL K V).subgroupOf (AGammaL K V) = ((SLV K V).subgroupOf (GammaL K V)).comap linHom := by
  ext π
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨g, hg, b, hπ⟩
    have hπe : (π : Perm V) = affPerm g b := Equiv.ext hπ
    change linPerm (π : Perm V) ∈ SLV K V
    rw [hπe, linPerm_affPerm ((SLV_le_GLV K V).trans (GLV_le_GammaL K V) hg)]
    exact hg
  · intro h
    have hπ := (mem_AGammaL_iff.1 π.2).2
    exact ⟨linPerm π, h, (π : Perm V) 0, fun x =>
      (congrArg (fun σ : Perm V => σ x) hπ).trans (affPerm_apply _ _ _)⟩

theorem ASL_normal_AGammaL (hN : ((SLV K V).subgroupOf (GammaL K V)).Normal) :
    ((ASL K V).subgroupOf (AGammaL K V)).Normal := by
  rw [ASL_eq_comap]
  exact hN.comap _

theorem derivedSeries_AGammaL_two_le [Finite K] :
    Subgroup.derivedSeries (AGammaL K V) 2 ≤ (ASL K V).subgroupOf (AGammaL K V) := by
  rw [ASL_eq_comap, ← Subgroup.map_le_iff_le_comap]
  exact (Subgroup.map_derivedSeries_le_derivedSeries _ 2).trans derivedSeries_GammaL_two_le

end FamilyL

theorem index_ASL_AGammaL {K : Type*} [Field K] [Fintype K] (a : ℕ) [NeZero a] :
    ((ASL K (Fin a → K)).subgroupOf (AGammaL K (Fin a → K))).index =
      (Fintype.card K - 1) * Nat.card (RingAut K) := by
  rw [ASL_eq_comap, Subgroup.index_comap_of_surjective _ linHom_surjective, index_SL_GammaL]

/-! ### The contract `OuterQuotientSpec` -/

theorem fintype_card_galoisField' (p : ℕ) [Fact p.Prime] (e : ℕ) (he : e ≠ 0)
    [Fintype (GaloisField p e)] : Fintype.card (GaloisField p e) = p ^ e := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]

/-- **`OuterQuotientSpec`** (Proposition 4.8, D.20), with `2 ≤ a` in family (L): for `a = 1` the
index `[AΓL_1(q) : ASL_1(q)] = (q - 1) e` exceeds `q` when `q = 4`. -/
theorem outerQuotient_proof (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 1 ≤ e) :
    (∀ d : ℕ, 2 ≤ d →
      ((PSL (GaloisField p e) (Fin d → GaloisField p e)).subgroupOf
          (PGammaL (GaloisField p e) (Fin d → GaloisField p e))).Normal ∧
      (∃ k, Subgroup.derivedSeries (PGammaL (GaloisField p e) (Fin d → GaloisField p e)) k ≤
        (PSL (GaloisField p e) (Fin d → GaloisField p e)).subgroupOf
          (PGammaL (GaloisField p e) (Fin d → GaloisField p e))) ∧
      ((PSL (GaloisField p e) (Fin d → GaloisField p e)).subgroupOf
          (PGammaL (GaloisField p e) (Fin d → GaloisField p e))).index * (p ^ e - 1) ≤
        (p ^ e) ^ d - 1) ∧
    (∀ a : ℕ, 2 ≤ a →
      ((ASL (GaloisField p e) (Fin a → GaloisField p e)).subgroupOf
          (AGammaL (GaloisField p e) (Fin a → GaloisField p e))).Normal ∧
      (∃ k, Subgroup.derivedSeries (AGammaL (GaloisField p e) (Fin a → GaloisField p e)) k ≤
        (ASL (GaloisField p e) (Fin a → GaloisField p e)).subgroupOf
          (AGammaL (GaloisField p e) (Fin a → GaloisField p e))) ∧
      ((ASL (GaloisField p e) (Fin a → GaloisField p e)).subgroupOf
          (AGammaL (GaloisField p e) (Fin a → GaloisField p e))).index ≤ (p ^ e) ^ a) := by
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hq := fintype_card_galoisField' p e (by omega)
  have hA := card_ringAut_galoisField p (by omega : e ≠ 0)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨fun d hd => ?_, fun a ha => ?_⟩
  · have : NeZero d := ⟨by omega⟩
    have : Nontrivial (Fin d → GaloisField p e) := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      infer_instance
    refine ⟨PSL_normal_PGammaL (SLV_normal_GammaL hd), ⟨2, derivedSeries_PGammaL_two_le⟩, ?_⟩
    have h := index_PSL_PGammaL_le (K := GaloisField p e) d
    rw [hq, hA] at h
    calc _ ≤ Nat.gcd d (p ^ e - 1) * e * (p ^ e - 1) := Nat.mul_le_mul_right _ h
      _ ≤ (p ^ e) ^ d - 1 := gcd_mul_le p e d hp2 he hd
  · have : NeZero a := ⟨by omega⟩
    have : Nontrivial (Fin a → GaloisField p e) := by
      have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
      infer_instance
    refine ⟨ASL_normal_AGammaL (SLV_normal_GammaL ha), ⟨2, derivedSeries_AGammaL_two_le⟩, ?_⟩
    rw [index_ASL_AGammaL, hq, hA]
    have hq2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
    have heq : e < p ^ e := lt_of_lt_of_le Nat.lt_two_pow_self hq2
    calc (p ^ e - 1) * e ≤ p ^ e * p ^ e := Nat.mul_le_mul (Nat.sub_le _ _) heq.le
      _ = (p ^ e) ^ 2 := by ring
      _ ≤ (p ^ e) ^ a := Nat.pow_le_pow_right (by positivity) ha

end GaloisGroups.E2E

end
