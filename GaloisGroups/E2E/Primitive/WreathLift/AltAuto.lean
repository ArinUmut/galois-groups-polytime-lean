import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.AltAutoBase

/-!
# Automorphisms of `A_m` (`m ≠ 6`) and Index-`m` Subgroups (`AltAuto`)

Provides:
1. `altPointStab m x₀`: point stabilizer `{g ∈ A_m | g x₀ = x₀}` and `alt_trans_pair`.
2. `aut_alternating_eq_conj_ge_seven`: every automorphism of `alternatingGroup (Fin m)` (`m ≥ 7`)
   is conjugation by some `σ : Perm (Fin m)` (elementary, CFSG-free).
3. `index_two_subgroup_perm_eq_alt`: any index-`2` subgroup of `Perm (Fin m)` (`m ≥ 5`) is `A_m`.
4. `alt_sub_index_five_pointStab`: every index-`5` subgroup of `alternatingGroup (Fin 5)` is a
   point stabilizer.
5. `alt_sub_index_m_pointStab`: for `5 ≤ m` and `m ≠ 6`, every index-`m` subgroup of `A_m` is a
   point stabilizer (hence `A_m`-conjugate to `altPointStab m 0`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset
open GaloisGroups.E2E.Primitive.SimpleQuotients

/-! ## 1. Point Stabilizers and Index-`2` Subgroups of `S_m` -/

section BasicAlt

/-- Point stabilizer `{g ∈ A_m | g x₀ = x₀}` as a subgroup of `alternatingGroup (Fin m)`. -/
def altPointStab (m : ℕ) (x₀ : Fin m) : Subgroup (alternatingGroup (Fin m)) where
  carrier := { g | g.1 x₀ = x₀ }
  one_mem' := rfl
  mul_mem' := fun {g h} hg hh => by
    change (g.1 * h.1) x₀ = x₀
    rw [Perm.mul_apply, hh, hg]
  inv_mem' := fun {g} hg => by
    change g.1⁻¹ x₀ = x₀
    exact g.1.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hg])

@[simp] lemma mem_altPointStab {m : ℕ} {x₀ : Fin m} {g : alternatingGroup (Fin m)} :
    g ∈ altPointStab m x₀ ↔ g.1 x₀ = x₀ := Iff.rfl

lemma alt_trans_pair {m : ℕ} (hm : 3 ≤ m) (x y : Fin m) :
    ∃ g ∈ alternatingGroup (Fin m), g x = y := by
  by_cases hxy : x = y
  · exact ⟨1, (alternatingGroup (Fin m)).one_mem, by simp [hxy]⟩
  · have hne : (Finset.univ \ ({x, y} : Finset (Fin m))).Nonempty := by
      rw [← Finset.card_pos]
      have hd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) {x, y}
      have hi : (Finset.univ ∩ ({x, y} : Finset (Fin m))).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin] at hd
      omega
    obtain ⟨z, hz⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
    have hxz : x ≠ z := fun h => hz.2 (Or.inl h.symm)
    have hyz : y ≠ z := fun h => hz.2 (Or.inr h.symm)
    exact ⟨cyc3 x y z, cyc3_mem_alt hxy hxz, cyc3_fst hxy hxz hyz⟩

lemma card_altPointStab {m : ℕ} (hm : 3 ≤ m) (x₀ : Fin m) :
    (altPointStab m x₀).index = m := by
  have hm1 : 1 ≤ m := by omega
  have hmem : ∀ y : Fin m, ∃ g : alternatingGroup (Fin m), g.1 x₀ = y := fun y => by
    obtain ⟨g, hgA, hgx⟩ := alt_trans_pair hm x₀ y
    exact ⟨⟨g, hgA⟩, hgx⟩
  let f : alternatingGroup (Fin m) ⧸ altPointStab m x₀ → Fin m :=
    Quotient.lift (fun g : alternatingGroup (Fin m) => g.1 x₀) fun g₁ g₂ hr => by
      replace hr : g₁⁻¹ * g₂ ∈ altPointStab m x₀ := QuotientGroup.leftRel_apply.1 hr
      rw [mem_altPointStab] at hr
      have : (g₁.1⁻¹ * g₂.1) x₀ = x₀ := hr
      rw [Perm.mul_apply] at this
      have := congrArg g₁.1 this
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
      exact this.symm
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h => ?_, fun y => ?_⟩
    · induction q₁ using Quotient.inductionOn' with | _ g₁ =>
      induction q₂ using Quotient.inductionOn' with | _ g₂ =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, mem_altPointStab]
      change (g₁.1⁻¹ * g₂.1) x₀ = x₀
      rw [Perm.mul_apply]
      exact g₁.1.injective (by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        exact h.symm)
    · obtain ⟨g, hg⟩ := hmem y
      exact ⟨Quotient.mk'' g, hg⟩
  have heq := Nat.card_congr (Equiv.ofBijective f hf_bij)
  have hFin : Nat.card (Fin m) = m := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact heq.trans hFin

lemma altPointStab_conj {m : ℕ} (hm : 3 ≤ m) (x₀ : Fin m) :
    ∃ g : alternatingGroup (Fin m),
      (altPointStab m x₀).map (MulAut.conj g).toMonoidHom = altPointStab m ⟨0, by omega⟩ := by
  obtain ⟨g, hgA, hgx⟩ := alt_trans_pair hm x₀ ⟨0, by omega⟩
  refine ⟨⟨g, hgA⟩, Subgroup.ext fun h => ?_⟩
  simp only [Subgroup.mem_map, mem_altPointStab]
  have hginv0 : g⁻¹ ⟨0, by omega⟩ = x₀ := g.injective (by
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hgx])
  constructor
  · rintro ⟨k, hk, rfl⟩
    change (g * k.1 * g⁻¹) ⟨0, by omega⟩ = ⟨0, by omega⟩
    rw [Perm.mul_apply, Perm.mul_apply, hginv0, hk, hgx]
  · intro hh
    refine ⟨(⟨g, hgA⟩)⁻¹ * h * ⟨g, hgA⟩, ?_, Subtype.ext (by
      change g * (g⁻¹ * h.1 * g) * g⁻¹ = h.1; group)⟩
    change (g⁻¹ * h.1 * g) x₀ = x₀
    rw [Perm.mul_apply, Perm.mul_apply, hgx, hh, hginv0]

lemma index_two_subgroup_perm_eq_alt {m : ℕ} (hm : 5 ≤ m)
    (K : Subgroup (Perm (Fin m))) (hidx : K.index = 2) :
    K = alternatingGroup (Fin m) := by
  have : IsSimpleGroup (alternatingGroup (Fin m)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hm)
  let KA : Subgroup (alternatingGroup (Fin m)) := K.comap (alternatingGroup (Fin m)).subtype
  have hKA_norm : KA.Normal := by
    have hK_norm : K.Normal := Subgroup.normal_of_index_eq_two hidx
    exact Subgroup.Normal.comap hK_norm (alternatingGroup (Fin m)).subtype
  have hcardA := card_alt_eq_half_fact (m := m) (by omega)
  have hPerm : Nat.card (Perm (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hcardK : Nat.card K = Nat.card (alternatingGroup (Fin m)) := by
    have h1 := Subgroup.index_mul_card K
    rw [hidx, hPerm] at h1
    omega
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal KA with hbot | htop
  · exfalso
    let toQ : alternatingGroup (Fin m) → Perm (Fin m) ⧸ K := fun g => QuotientGroup.mk g.1
    have htoQ_inj : Function.Injective toQ := fun g₁ g₂ h => by
      have hq : g₁.1⁻¹ * g₂.1 ∈ K := QuotientGroup.eq.1 h
      have hKA : g₁⁻¹ * g₂ ∈ KA := hq
      rw [hbot, Subgroup.mem_bot] at hKA
      exact eq_of_inv_mul_eq_one hKA
    have hle := Nat.card_le_card_of_injective toQ htoQ_inj
    have hq_eq : Nat.card (Perm (Fin m) ⧸ K) = 2 := hidx
    have h5 : 120 ≤ m.factorial := by
      have h5f : Nat.factorial 5 = 120 := by decide
      exact h5f ▸ Nat.factorial_le hm
    omega
  · have hsub : alternatingGroup (Fin m) ≤ K := fun g hg => by
      have : (⟨g, hg⟩ : alternatingGroup (Fin m)) ∈ KA := htop ▸ Subgroup.mem_top _
      exact this
    exact (Subgroup.eq_of_le_of_card_ge hsub hcardK.le).symm

end BasicAlt

/-! ## 2. `Aut(A_m) = S_m` (`m ≥ 7`) -/

section AutGeSeven

private lemma aut_maps_cyc3_to_cyc3 {m : ℕ} (hm : 7 ≤ m)
    (α : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m))
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ a' b' c' : Fin m, a' ≠ b' ∧ a' ≠ c' ∧ b' ≠ c' ∧
      (α ⟨cyc3 a b c, cyc3_mem_alt hab hac⟩).1 = cyc3 a' b' c' := by
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  let c0 : alternatingGroup (Fin m) := ⟨cyc3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩,
    cyc3_mem_alt h01 h02⟩
  let g := α c0
  have hg3 : g.1 ^ 3 = 1 := by
    have h1 : c0 ^ 3 = 1 := Subtype.ext (cyc3_pow_three h01 h02 h12)
    have h2 := congrArg α h1
    rw [map_pow, map_one] at h2
    exact congrArg Subtype.val h2
  have hg1 : g.1 ≠ 1 := fun h => by
    have h2 : α c0 = 1 := Subtype.ext h
    have h3 : c0 = 1 := α.injective (h2.trans (map_one α).symm)
    have h4 := congrArg (fun p : alternatingGroup (Fin m) => p.1 ⟨0, by omega⟩) h3
    rw [show c0.1 ⟨0, by omega⟩ = ⟨1, by omega⟩ from cyc3_fst h01 h02 h12] at h4
    simp [Fin.ext_iff] at h4
  obtain ⟨k, hk1, h3k, hk_cyc3, hk_card⟩ := centralizer_order3_upper_bound hg3 hg1
  have hcent_eq : Nat.card (Subgroup.centralizer ({g} : Set (alternatingGroup (Fin m)))) =
      Nat.card (Subgroup.centralizer ({c0} : Set (alternatingGroup (Fin m)))) := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨x, hx⟩ => ⟨α.symm x, by
          rw [Subgroup.mem_centralizer_iff]; intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
          have hc := Subgroup.mem_centralizer_iff.1 hx g rfl
          simpa [g] using congrArg α.symm hc⟩
        invFun := fun ⟨y, hy⟩ => ⟨α y, by
          rw [Subgroup.mem_centralizer_iff]; intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
          have hc := Subgroup.mem_centralizer_iff.1 hy c0 rfl
          simpa [g] using congrArg α hc⟩
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun ⟨_, _⟩ => by simp }
  have hcent_le : Nat.card (Subgroup.centralizer ({g} : Set (alternatingGroup (Fin m)))) ≤
      Nat.card (Subgroup.centralizer ({g.1} : Set (Perm (Fin m)))) :=
    Nat.card_le_card_of_injective
      (fun ⟨x, hx⟩ => ⟨x.1, Subgroup.mem_centralizer_iff.2 fun y hy => by
        rw [Set.mem_singleton_iff] at hy; subst hy
        exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.1 hx g rfl)⟩)
      fun _ _ h => Subtype.ext (Subtype.ext
        (congrArg (fun t : Subgroup.centralizer ({g.1} : Set (Perm (Fin m))) => t.1) h))
  have hlow := centralizer_cyc3_lower_bound (by omega : 5 ≤ m)
  have hk_eq_one : k = 1 := by
    by_contra hk_ne
    have hk2 : 2 ≤ k := by omega
    have hlt := nat_pow3_fact_lt hm hk2 h3k
    have hcmp : 3 * (m - 3).factorial ≤
        2 * Nat.card (Subgroup.centralizer ({c0} : Set (alternatingGroup (Fin m)))) := hlow
    omega
  obtain ⟨u0, v0, w0, huv, huw, hvw, hg_cyc⟩ := hk_cyc3 hk_eq_one
  obtain ⟨σ, hσ_alt, hσ_conj⟩ := cyc3_conj_alt (by omega : 5 ≤ m) h01 h02 h12 hab hac hbc
  let τ : alternatingGroup (Fin m) := α ⟨σ, hσ_alt⟩
  refine ⟨τ.1 u0, τ.1 v0, τ.1 w0, fun h => huv (τ.1.injective h),
    fun h => huw (τ.1.injective h), fun h => hvw (τ.1.injective h), ?_⟩
  have hrel : (⟨cyc3 a b c, cyc3_mem_alt hab hac⟩ : alternatingGroup (Fin m)) =
      ⟨σ, hσ_alt⟩ * c0 * (⟨σ, hσ_alt⟩)⁻¹ := Subtype.ext hσ_conj.symm
  calc (α ⟨cyc3 a b c, cyc3_mem_alt hab hac⟩).1
      = (α (⟨σ, hσ_alt⟩ * c0 * (⟨σ, hσ_alt⟩)⁻¹)).1 := by rw [hrel]
    _ = (τ * g * τ⁻¹).1 := by simp [τ, g, map_mul, map_inv]
    _ = τ.1 * g.1 * τ.1⁻¹ := rfl
    _ = cyc3 (τ.1 u0) (τ.1 v0) (τ.1 w0) := by rw [hg_cyc, cyc3_conj]

private lemma cyc3_of_triple_eq {m : ℕ} {a b c p q r : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : a = p ∨ a = q ∨ a = r) (hb : b = p ∨ b = q ∨ b = r) (hc : c = p ∨ c = q ∨ c = r) :
    cyc3 a b c = cyc3 p q r ∨ cyc3 a b c = cyc3 q p r := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    | (left; rfl)
    | (right; rfl)
    | (left; exact cyc3_rot hpq hpr hqr)
    | (left; exact (cyc3_rot hqr hpq.symm hpr.symm).trans (cyc3_rot hpq hpr hqr))
    | (right; exact cyc3_rot hpq.symm hqr hpr)
    | (right; exact (cyc3_rot hpr hpq hqr.symm).trans (cyc3_rot hpq.symm hqr hpr))

private lemma cyc3_pair_sq_one {m : ℕ} {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    (cyc3 a b c * cyc3 a b d) ^ 2 = 1 := by
  let p0 := cyc3 a b c * cyc3 a b d
  have hp_a : p0 a = c := by
    change cyc3 a b c (cyc3 a b d a) = c
    rw [cyc3_fst hab had hbd, cyc3_snd hab hac hbc]
  have hp_c : p0 c = a := by
    change cyc3 a b c (cyc3 a b d c) = a
    rw [cyc3_other hac.symm hbc.symm hcd, cyc3_thd hab hac hbc]
  have hp_b : p0 b = d := by
    change cyc3 a b c (cyc3 a b d b) = d
    rw [cyc3_snd hab had hbd, cyc3_other had.symm hbd.symm hcd.symm]
  have hp_d : p0 d = b := by
    change cyc3 a b c (cyc3 a b d d) = b
    rw [cyc3_thd hab had hbd, cyc3_fst hab hac hbc]
  apply Equiv.Perm.ext; intro w
  rw [pow_two]
  change (p0 * p0) w = (1 : Perm (Fin m)) w
  rw [Perm.mul_apply, Perm.one_apply]
  by_cases hwa : w = a
  · subst hwa; rw [hp_a, hp_c]
  · by_cases hwb : w = b
    · subst hwb; rw [hp_b, hp_d]
    · by_cases hwc : w = c
      · subst hwc; rw [hp_c, hp_a]
      · by_cases hwd : w = d
        · subst hwd; rw [hp_d, hp_b]
        · have hfix : p0 w = w := by
            change cyc3 a b c (cyc3 a b d w) = w
            rw [cyc3_other hwa hwb hwd, cyc3_other hwa hwb hwc]
          rw [hfix, hfix]

private lemma cyc3_share_two_iff {m : ℕ}
    {a b c a' b' c' : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    (({a, b, c} : Finset (Fin m)) ∩ {a', b', c'}).card = 2 ↔
      cyc3 a b c * cyc3 a' b' c' ≠ cyc3 a' b' c' * cyc3 a b c ∧
      (cyc3 a b c * cyc3 a' b' c') ^ 5 ≠ 1 := by
  let S₁ : Finset (Fin m) := {a, b, c}
  let S₂ : Finset (Fin m) := {a', b', c'}
  have hS₁ : S₁.card = 3 := by simp [S₁, hab, hac, hbc]
  have hS₂ : S₂.card = 3 := by simp [S₂, hab', hac', hbc']
  have hle3 : (S₁ ∩ S₂).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans hS₁.le
  constructor
  · intro hcard2
    let U : Finset (Fin m) := S₁ ∪ S₂
    have hU : U.card = 4 := by
      have := Finset.card_union_add_card_inter S₁ S₂
      rw [hS₁, hS₂, hcard2] at this
      exact Nat.add_right_cancel this
    have hfixU : ∀ p ∈ Subgroup.closure ({cyc3 a b c, cyc3 a' b' c'} : Set (Perm (Fin m))),
        ∀ x ∉ U, p x = x := by
      intro p hp
      induction hp using Subgroup.closure_induction with
      | mem q hq =>
        intro x hxU
        rcases hq with rfl | rfl
        · apply cyc3_other <;> intro h <;> apply hxU <;> simp [U, S₁, h]
        · apply cyc3_other <;> intro h <;> apply hxU <;> simp [U, S₂, h]
      | one => intro _ _; rfl
      | mul _ _ _ _ ih1 ih2 =>
        intro x hx; simp only [Perm.mul_apply, ih2 x hx, ih1 x hx]
      | inv q _ ih =>
        intro x hx
        have hqx : q x = x := ih x hx
        exact q.injective (by simpa [Perm.inv_def] using hqx.symm)
    let K := Subgroup.closure ({cyc3 a b c, cyc3 a' b' c'} : Set (Perm (Fin m)))
    let toPU : K →* Perm U :=
      { toFun := fun ⟨p, hp⟩ =>
          { toFun := fun ⟨x, hx⟩ => ⟨p x, by
              by_contra hn
              have hfix := hfixU (p⁻¹) (K.inv_mem hp) (p x) hn
              rw [Perm.inv_def, Equiv.symm_apply_apply] at hfix
              exact hn (hfix ▸ hx)⟩
            invFun := fun ⟨y, hy⟩ => ⟨p⁻¹ y, by
              by_contra hn
              have hfix := hfixU p hp (p⁻¹ y) hn
              rw [Perm.inv_def, Equiv.apply_symm_apply] at hfix
              exact hn (hfix ▸ hy)⟩
            left_inv := fun ⟨_, _⟩ => by ext; simp
            right_inv := fun ⟨_, _⟩ => by ext; simp }
        map_one' := by ext ⟨_, _⟩; simp
        map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ => by ext ⟨_, _⟩; simp [Perm.mul_apply] }
    have htoPU_inj : Function.Injective toPU := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h => by
      apply Subtype.ext; apply Equiv.Perm.ext; intro x
      by_cases hx : x ∈ U
      · exact congrArg (fun s : Perm U => (s ⟨x, hx⟩).1) h
      · rw [hfixU p₁ hp₁ x hx, hfixU p₂ hp₂ x hx]
    have hK_dvd : Nat.card K ∣ 24 := by
      have hsub := Subgroup.card_dvd_of_injective toPU htoPU_inj
      have hcardU : Nat.card (Perm U) = 24 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe, hU]
        decide
      exact hcardU ▸ hsub
    have hcomm_ne : cyc3 a b c * cyc3 a' b' c' ≠ cyc3 a' b' c' * cyc3 a b c := by
      intro hcomm
      have hex₂ : ∃ w ∈ S₂, w ∉ S₁ := by
        by_contra h; push Not at h
        have hss : S₂ ⊆ S₁ := fun x hx => h x hx
        rw [Finset.inter_eq_right.2 hss, hS₂] at hcard2; omega
      obtain ⟨w, hw2, hw1⟩ := hex₂
      have hw_fix1 : cyc3 a b c w = w :=
        cyc3_other (fun h' => hw1 (by simp [S₁, h'])) (fun h' => hw1 (by simp [S₁, h']))
          (fun h' => hw1 (by simp [S₁, h']))
      have hcomm_w := congrArg (fun p : Perm (Fin m) => p w) hcomm
      simp only [Perm.mul_apply, hw_fix1] at hcomm_w
      have hmw1 : cyc3 a' b' c' w ∈ S₁ ∨ cyc3 a' b' c' w = w := by
        by_cases hmem : cyc3 a' b' c' w ∈ S₁
        · exact Or.inl hmem
        · right
          have hdiff1 : (S₂ \ S₁).card = 1 := by
            have hd := Finset.card_sdiff_add_card_inter S₂ S₁
            rw [Finset.inter_comm S₂ S₁, hcard2, hS₂] at hd
            omega
          obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hdiff1
          have hw_eq : w = u := Finset.mem_singleton.1 (hu ▸ Finset.mem_sdiff.2 ⟨hw2, hw1⟩)
          have himg_S2 : cyc3 a' b' c' w ∈ S₂ := by
            simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hw2 ⊢
            rcases hw2 with rfl | rfl | rfl
            · rw [cyc3_fst hab' hac' hbc']; right; left; rfl
            · rw [cyc3_snd hab' hac' hbc']; right; right; rfl
            · rw [cyc3_thd hab' hac' hbc']; left; rfl
          have himg_eq : cyc3 a' b' c' w = u :=
            Finset.mem_singleton.1 (hu ▸ Finset.mem_sdiff.2 ⟨himg_S2, hmem⟩)
          exact himg_eq.trans hw_eq.symm
      have hw_ne_img : cyc3 a' b' c' w ≠ w := by
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with rfl | rfl | rfl
        · rw [cyc3_fst hab' hac' hbc']; exact hab'.symm
        · rw [cyc3_snd hab' hac' hbc']; exact hbc'.symm
        · rw [cyc3_thd hab' hac' hbc']; exact hac'
      have himg_in : cyc3 a' b' c' w ∈ S₁ := hmw1.resolve_right hw_ne_img
      have hmv : cyc3 a b c (cyc3 a' b' c' w) ≠ cyc3 a' b' c' w := by
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at himg_in
        rcases himg_in with h' | h' | h' <;> rw [h']
        · rw [cyc3_fst hab hac hbc]; exact hab.symm
        · rw [cyc3_snd hab hac hbc]; exact hbc.symm
        · rw [cyc3_thd hab hac hbc]; exact hac
      exact hmv hcomm_w
    refine ⟨hcomm_ne, fun hpow5 => ?_⟩
    let uv : K := ⟨cyc3 a b c * cyc3 a' b' c',
      K.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))⟩
    have huv5 : uv ^ 5 = 1 := Subtype.ext hpow5
    have hord5 : orderOf uv ∣ 5 := orderOf_dvd_of_pow_eq_one huv5
    have hordK : orderOf uv ∣ Nat.card K := orderOf_dvd_natCard uv
    have hgcd : Nat.gcd 5 24 = 1 := by decide
    have hord1 : orderOf uv = 1 := Nat.dvd_one.1 (hgcd ▸ Nat.dvd_gcd hord5 (hordK.trans hK_dvd))
    have huv1 : uv = 1 := orderOf_eq_one_iff.1 hord1
    have hmul1 : cyc3 a b c * cyc3 a' b' c' = 1 := congrArg Subtype.val huv1
    apply hcomm_ne
    have hinv : cyc3 a' b' c' = (cyc3 a b c)⁻¹ := eq_inv_of_mul_eq_one_right hmul1
    rw [hinv, mul_inv_cancel, inv_mul_cancel]
  · rintro ⟨hcomm_ne, hpow5⟩
    have hne0 : (S₁ ∩ S₂).card ≠ 0 := fun h0 => by
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 h0)
      apply hcomm_ne
      apply Equiv.Perm.ext; intro x
      simp only [Perm.mul_apply]
      by_cases hx1 : x ∈ S₁
      · have hx2 : x ∉ S₂ := Finset.disjoint_left.1 hdisj hx1
        have hfx2 : cyc3 a' b' c' x = x := cyc3_other (fun h' => hx2 (by simp [S₂, h']))
          (fun h' => hx2 (by simp [S₂, h'])) (fun h' => hx2 (by simp [S₂, h']))
        have hmx1 : cyc3 a b c x ∈ S₁ := by
          simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx1 ⊢
          rcases hx1 with rfl | rfl | rfl
          · rw [cyc3_fst hab hac hbc]; right; left; rfl
          · rw [cyc3_snd hab hac hbc]; right; right; rfl
          · rw [cyc3_thd hab hac hbc]; left; rfl
        have hm2 : cyc3 a' b' c' (cyc3 a b c x) = cyc3 a b c x := by
          have hdisj_x := Finset.disjoint_left.1 hdisj hmx1
          exact cyc3_other (fun h' => hdisj_x (by simp [S₂, h'])) (fun h' => hdisj_x (by simp [S₂, h']))
            (fun h' => hdisj_x (by simp [S₂, h']))
        rw [hfx2, hm2]
      · by_cases hx2 : x ∈ S₂
        · have hfx1 : cyc3 a b c x = x := cyc3_other (fun h' => hx1 (by simp [S₁, h']))
            (fun h' => hx1 (by simp [S₁, h'])) (fun h' => hx1 (by simp [S₁, h']))
          have hmx2 : cyc3 a' b' c' x ∈ S₂ := by
            simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl | rfl | rfl
            · rw [cyc3_fst hab' hac' hbc']; right; left; rfl
            · rw [cyc3_snd hab' hac' hbc']; right; right; rfl
            · rw [cyc3_thd hab' hac' hbc']; left; rfl
          have hm1 : cyc3 a b c (cyc3 a' b' c' x) = cyc3 a' b' c' x := by
            have hdisj_x := Finset.disjoint_right.1 hdisj hmx2
            exact cyc3_other (fun h' => hdisj_x (by simp [S₁, h'])) (fun h' => hdisj_x (by simp [S₁, h']))
              (fun h' => hdisj_x (by simp [S₁, h']))
          rw [hfx1, hm1]
        · have h1 : cyc3 a b c x = x := cyc3_other (fun h' => hx1 (by simp [S₁, h']))
            (fun h' => hx1 (by simp [S₁, h'])) (fun h' => hx1 (by simp [S₁, h']))
          have h2 : cyc3 a' b' c' x = x := cyc3_other (fun h' => hx2 (by simp [S₂, h']))
            (fun h' => hx2 (by simp [S₂, h'])) (fun h' => hx2 (by simp [S₂, h']))
          rw [h1, h2, h1]
    have hne3 : (S₁ ∩ S₂).card ≠ 3 := fun h3 => by
      have hsub1 : S₁ ∩ S₂ = S₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub2 : S₁ ∩ S₂ = S₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have heqS : S₁ = S₂ := hsub1.symm.trans hsub2
      have ha' : a' ∈ S₁ := heqS ▸ (by simp [S₂])
      have hb' : b' ∈ S₁ := heqS ▸ (by simp [S₂])
      have hc' : c' ∈ S₁ := heqS ▸ (by simp [S₂])
      have hc_eq : cyc3 a' b' c' = cyc3 a b c ∨ cyc3 a' b' c' = (cyc3 a b c)⁻¹ := by
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at ha' hb' hc'
        rcases cyc3_of_triple_eq hab' hac' hbc' hab hac hbc ha' hb' hc' with h | h
        · exact Or.inl h
        · exact Or.inr (h.trans ((cyc3_inv a b c).trans (cyc3_rot hab.symm hbc hac)).symm)
      apply hcomm_ne
      rcases hc_eq with h | h
      · rw [h]
      · rw [h, mul_inv_cancel, inv_mul_cancel]
    have hne1 : (S₁ ∩ S₂).card ≠ 1 := fun h1 => by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
      have hz1 : z ∈ S₁ := (Finset.mem_inter.1 (hz ▸ Finset.mem_singleton_self z)).1
      have hz2 : z ∈ S₂ := (Finset.mem_inter.1 (hz ▸ Finset.mem_singleton_self z)).2
      have huniq : ∀ x ∈ S₁, x ∈ S₂ → x = z := fun x hx1 hx2 =>
        Finset.mem_singleton.1 (hz ▸ Finset.mem_inter.2 ⟨hx1, hx2⟩)
      have rot1 : ∃ x₁ x₂ : Fin m, x₁ ≠ z ∧ x₂ ≠ z ∧ x₁ ≠ x₂ ∧
          x₁ ∈ S₁ ∧ x₂ ∈ S₁ ∧ x₁ ∉ S₂ ∧ x₂ ∉ S₂ ∧
          cyc3 a b c = cyc3 z x₁ x₂ := by
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl | rfl
        · exact ⟨b, c, hab.symm, hac.symm, hbc, by simp [S₁], by simp [S₁],
            fun h => hab (huniq b (by simp [S₁]) h).symm,
            fun h => hac (huniq c (by simp [S₁]) h).symm, rfl⟩
        · exact ⟨c, a, hbc.symm, hab, hac.symm, by simp [S₁], by simp [S₁],
            fun h => hbc (huniq c (by simp [S₁]) h).symm,
            fun h => hab.symm (huniq a (by simp [S₁]) h).symm, (cyc3_rot hab hac hbc).symm⟩
        · exact ⟨a, b, hac, hbc, hab, by simp [S₁], by simp [S₁],
            fun h => hac.symm (huniq a (by simp [S₁]) h).symm,
            fun h => hbc.symm (huniq b (by simp [S₁]) h).symm,
            ((cyc3_rot hbc hab.symm hac.symm).trans (cyc3_rot hab hac hbc)).symm⟩
      have rot2 : ∃ y₁ y₂ : Fin m, y₁ ≠ z ∧ y₂ ≠ z ∧ y₁ ≠ y₂ ∧
          y₁ ∉ S₁ ∧ y₂ ∉ S₁ ∧
          cyc3 a' b' c' = cyc3 z y₁ y₂ := by
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with rfl | rfl | rfl
        · exact ⟨b', c', hab'.symm, hac'.symm, hbc', fun h => hab' (huniq b' h (by simp [S₂])).symm,
            fun h => hac' (huniq c' h (by simp [S₂])).symm, rfl⟩
        · exact ⟨c', a', hbc'.symm, hab', hac'.symm, fun h => hbc' (huniq c' h (by simp [S₂])).symm,
            fun h => hab'.symm (huniq a' h (by simp [S₂])).symm, (cyc3_rot hab' hac' hbc').symm⟩
        · exact ⟨a', b', hac', hbc', hab', fun h => hac'.symm (huniq a' h (by simp [S₂])).symm,
            fun h => hbc'.symm (huniq b' h (by simp [S₂])).symm,
            ((cyc3_rot hbc' hab'.symm hac'.symm).trans (cyc3_rot hab' hac' hbc')).symm⟩
      obtain ⟨x₁, x₂, hx1z, hx2z, hx12, hx1S, hx2S, _, _, hcyc1⟩ := rot1
      obtain ⟨y₁, y₂, hy1z, hy2z, hy12, hy1S, hy2S, hcyc2⟩ := rot2
      have hne_xy : x₁ ≠ y₁ ∧ x₁ ≠ y₂ ∧ x₂ ≠ y₁ ∧ x₂ ≠ y₂ :=
        ⟨fun h => hy1S (h ▸ hx1S), fun h => hy2S (h ▸ hx1S),
         fun h => hy1S (h ▸ hx2S), fun h => hy2S (h ▸ hx2S)⟩
      apply hpow5
      rw [hcyc1, hcyc2]
      let p := cyc3 z x₁ x₂ * cyc3 z y₁ y₂
      have hpz : p z = y₁ := by
        change cyc3 z x₁ x₂ (cyc3 z y₁ y₂ z) = y₁
        rw [cyc3_fst hy1z.symm hy2z.symm hy12]
        exact cyc3_other hy1z hne_xy.1.symm hne_xy.2.2.1.symm
      have hpy1 : p y₁ = y₂ := by
        change cyc3 z x₁ x₂ (cyc3 z y₁ y₂ y₁) = y₂
        rw [cyc3_snd hy1z.symm hy2z.symm hy12]
        exact cyc3_other hy2z hne_xy.2.1.symm hne_xy.2.2.2.symm
      have hpy2 : p y₂ = x₁ := by
        change cyc3 z x₁ x₂ (cyc3 z y₁ y₂ y₂) = x₁
        rw [cyc3_thd hy1z.symm hy2z.symm hy12, cyc3_fst hx1z.symm hx2z.symm hx12]
      have hpx1 : p x₁ = x₂ := by
        change cyc3 z x₁ x₂ (cyc3 z y₁ y₂ x₁) = x₂
        rw [cyc3_other hx1z hne_xy.1 hne_xy.2.1, cyc3_snd hx1z.symm hx2z.symm hx12]
      have hpx2 : p x₂ = z := by
        change cyc3 z x₁ x₂ (cyc3 z y₁ y₂ x₂) = z
        rw [cyc3_other hx2z hne_xy.2.2.1 hne_xy.2.2.2, cyc3_thd hx1z.symm hx2z.symm hx12]
      have hp_other : ∀ w : Fin m, w ≠ z → w ≠ y₁ → w ≠ y₂ → w ≠ x₁ → w ≠ x₂ → p w = w :=
        fun w hwz hwy1 hwy2 hwx1 hwx2 => by
          change cyc3 z x₁ x₂ (cyc3 z y₁ y₂ w) = w
          rw [cyc3_other hwz hwy1 hwy2, cyc3_other hwz hwx1 hwx2]
      apply Equiv.Perm.ext; intro w
      change (p ^ 5) w = w
      by_cases hwz : w = z
      · subst hwz; simp [pow_succ, pow_zero, one_mul, Perm.mul_apply, hpz, hpy1, hpy2, hpx1, hpx2]
      · by_cases hwy1 : w = y₁
        · subst hwy1; simp [pow_succ, pow_zero, one_mul, Perm.mul_apply, hpz, hpy1, hpy2, hpx1, hpx2]
        · by_cases hwy2 : w = y₂
          · subst hwy2; simp [pow_succ, pow_zero, one_mul, Perm.mul_apply, hpz, hpy1, hpy2, hpx1, hpx2]
          · by_cases hwx1 : w = x₁
            · subst hwx1; simp [pow_succ, pow_zero, one_mul, Perm.mul_apply, hpz, hpy1, hpy2, hpx1, hpx2]
            · by_cases hwx2 : w = x₂
              · subst hwx2; simp [pow_succ, pow_zero, one_mul, Perm.mul_apply, hpz, hpy1, hpy2, hpx1, hpx2]
              · simp [pow_succ, pow_zero, one_mul, Perm.mul_apply, hp_other w hwz hwy1 hwy2 hwx1 hwx2]
    dsimp only [S₁, S₂] at hle3 hne0 hne1 hne3 ⊢
    omega

private lemma inter_pair_cyc3 {α : Type*} [DecidableEq α] {a b c d : α} (hcd : c ≠ d) :
    ({a, b, c} : Finset α) ∩ {a, b, d} = {a, b} := by
  ext w
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hw1, hw2⟩
    rcases hw1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hw2 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hcd
  · rintro (rfl | rfl) <;> simp

theorem aut_alternating_eq_conj_ge_seven {m : ℕ} (hm : 7 ≤ m)
    (α : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m)) :
    ∃ σ : Perm (Fin m), ∀ g : alternatingGroup (Fin m),
      (α g).1 = σ * g.1 * σ⁻¹ := by
  let z0 : Fin m := ⟨0, by omega⟩
  let z1 : Fin m := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  let tail : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun x => x ≠ z0 ∧ x ≠ z1)
  have htail_card : tail.card = m - 2 := by
    have heq : tail = (Finset.univ : Finset (Fin m)) \ {z0, z1} := by
      ext x; simp [tail, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : ({z0, z1} : Finset (Fin m)).card = 2 := by simp [hz01]
    rw [h2]
  have h5_tail : 5 ≤ tail.card := by omega
  have hspec : ∀ x : tail, ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (α ⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x.2).2.1.symm⟩).1 = cyc3 a b c := by
    intro ⟨x, hx⟩
    have hx0 : z0 ≠ x := (Finset.mem_filter.1 hx).2.1.symm
    have hx1 : z1 ≠ x := (Finset.mem_filter.1 hx).2.2.symm
    exact aut_maps_cyc3_to_cyc3 hm α hz01 hx0 hx1
  let A : tail → Fin m := fun x => (hspec x).choose
  let B : tail → Fin m := fun x => (hspec x).choose_spec.choose
  let C : tail → Fin m := fun x => (hspec x).choose_spec.choose_spec.choose
  have hABC : ∀ x : tail, A x ≠ B x ∧ A x ≠ C x ∧ B x ≠ C x ∧
      (α ⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x.2).2.1.symm⟩).1 =
        cyc3 (A x) (B x) (C x) := fun x =>
    ⟨(hspec x).choose_spec.choose_spec.choose_spec.1,
     (hspec x).choose_spec.choose_spec.choose_spec.2.1,
     (hspec x).choose_spec.choose_spec.choose_spec.2.2.1,
     (hspec x).choose_spec.choose_spec.choose_spec.2.2.2⟩
  let S : tail → Finset (Fin m) := fun x => {A x, B x, C x}
  have hS_pair : ∀ x y : tail, x ≠ y → (S x ∩ S y).card = 2 := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : x ≠ y := fun h => hxy (Subtype.ext h)
    have hx0 : z0 ≠ x := (Finset.mem_filter.1 hx).2.1.symm
    have hx1 : z1 ≠ x := (Finset.mem_filter.1 hx).2.2.symm
    have hy0 : z0 ≠ y := (Finset.mem_filter.1 hy).2.1.symm
    have hy1 : z1 ≠ y := (Finset.mem_filter.1 hy).2.2.symm
    have hpre := (cyc3_share_two_iff hz01 hx0 hx1 hz01 hy0 hy1).1 (by
      rw [inter_pair_cyc3 hxy']; simp [hz01])
    have hα_comm : cyc3 (A ⟨x, hx⟩) (B ⟨x, hx⟩) (C ⟨x, hx⟩) *
        cyc3 (A ⟨y, hy⟩) (B ⟨y, hy⟩) (C ⟨y, hy⟩) ≠
        cyc3 (A ⟨y, hy⟩) (B ⟨y, hy⟩) (C ⟨y, hy⟩) *
        cyc3 (A ⟨x, hx⟩) (B ⟨x, hx⟩) (C ⟨x, hx⟩) := by
      rw [← (hABC ⟨x, hx⟩).2.2.2, ← (hABC ⟨y, hy⟩).2.2.2]
      intro h
      apply hpre.1
      have hs : α (⟨cyc3 z0 z1 x, cyc3_mem_alt hz01 hx0⟩ * ⟨cyc3 z0 z1 y, cyc3_mem_alt hz01 hy0⟩) =
          α (⟨cyc3 z0 z1 y, cyc3_mem_alt hz01 hy0⟩ * ⟨cyc3 z0 z1 x, cyc3_mem_alt hz01 hx0⟩) := by
        rw [map_mul, map_mul]; exact Subtype.ext h
      exact congrArg Subtype.val (α.injective hs)
    have hα_pow5 : (cyc3 (A ⟨x, hx⟩) (B ⟨x, hx⟩) (C ⟨x, hx⟩) *
        cyc3 (A ⟨y, hy⟩) (B ⟨y, hy⟩) (C ⟨y, hy⟩)) ^ 5 ≠ 1 := by
      rw [← (hABC ⟨x, hx⟩).2.2.2, ← (hABC ⟨y, hy⟩).2.2.2]
      intro h
      apply hpre.2
      have h1 : (⟨cyc3 z0 z1 x, cyc3_mem_alt hz01 hx0⟩ *
          ⟨cyc3 z0 z1 y, cyc3_mem_alt hz01 hy0⟩ : alternatingGroup (Fin m)) ^ 5 = 1 :=
        α.injective (by rw [map_pow, map_mul, map_one]; exact Subtype.ext h)
      have hval := congrArg Subtype.val h1
      rw [SubmonoidClass.coe_pow, Subgroup.coe_mul, OneMemClass.coe_one] at hval
      exact hval
    exact (cyc3_share_two_iff (hABC ⟨x, hx⟩).1 (hABC ⟨x, hx⟩).2.1 (hABC ⟨x, hx⟩).2.2.1
      (hABC ⟨y, hy⟩).1 (hABC ⟨y, hy⟩).2.1 (hABC ⟨y, hy⟩).2.2.1).2 ⟨hα_comm, hα_pow5⟩
  obtain ⟨x2, x3, hx23⟩ : ∃ x2 x3 : tail, x2 ≠ x3 := by
    have h1 : 1 < (Finset.univ : Finset tail).card := by rw [Finset.card_univ, Fintype.card_coe]; omega
    obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.1 h1
    exact ⟨u, v, huv⟩
  let U4 : Finset (Fin m) := S x2 ∪ S x3
  have hU4_card : U4.card = 4 := by
    have hS2 : (S x2).card = 3 := by simp [S, (hABC x2).1, (hABC x2).2.1, (hABC x2).2.2.1]
    have hS3 : (S x3).card = 3 := by simp [S, (hABC x3).1, (hABC x3).2.1, (hABC x3).2.2.1]
    have hu := Finset.card_union_add_card_inter (S x2) (S x3)
    rw [hS2, hS3, hS_pair x2 x3 hx23] at hu
    dsimp only [U4]; omega
  have hS_inj : Function.Injective S := fun x y heq => by
    by_contra hne
    have hp := hS_pair x y hne
    rw [heq, Finset.inter_self] at hp
    have hSy : (S y).card = 3 := by simp [S, (hABC y).1, (hABC y).2.1, (hABC y).2.2.1]
    omega
  obtain ⟨x4, hx4_not⟩ : ∃ x4 : tail, ¬ (S x4 ⊆ U4) := by
    by_contra h; push Not at h
    let imageS := (Finset.univ : Finset tail).image S
    have hsub_pow : imageS ⊆ U4.powersetCard 3 := by
      intro s hs
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hs
      exact Finset.mem_powersetCard.2 ⟨h x, by simp [S, (hABC x).1, (hABC x).2.1, (hABC x).2.2.1]⟩
    have him_card : imageS.card = tail.card := by
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_coe]
    have hpow_card : (U4.powersetCard 3).card = 4 := by
      rw [Finset.card_powersetCard, hU4_card]; decide
    have hle := Finset.card_le_card hsub_pow
    omega
  let P2 : Finset (Fin m) := S x2 ∩ S x3
  have hP2_sub : ∀ x : tail, P2 ⊆ S x := fun x => by
    by_cases hsub : P2 ⊆ S x
    · exact hsub
    · exfalso
      have hne2 : x ≠ x2 := fun h => hsub (h ▸ Finset.inter_subset_left)
      have hne3 : x ≠ x3 := fun h => hsub (h ▸ Finset.inter_subset_right)
      have hSxU : S x ⊆ U4 := by
        obtain ⟨p, hpP, hpNx⟩ : ∃ p ∈ P2, p ∉ S x := Finset.not_subset.1 hsub
        have hi2 : (S x ∩ S x2).card = 2 := hS_pair x x2 hne2
        have hi3 : (S x ∩ S x3).card = 2 := hS_pair x x3 hne3
        have hpS2 : p ∈ S x2 := (Finset.mem_inter.1 hpP).1
        have hpS3 : p ∈ S x3 := (Finset.mem_inter.1 hpP).2
        have hpN_int2 : S x ∩ S x2 ⊆ S x2 \ {p} := fun w hw =>
          Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hw).2,
            fun h => hpNx ((Finset.mem_singleton.1 h) ▸ (Finset.mem_inter.1 hw).1)⟩
        have heq2 : S x ∩ S x2 = S x2 \ {p} := Finset.eq_of_subset_of_card_le hpN_int2 (by
          have hS2 : (S x2).card = 3 := by simp [S, (hABC x2).1, (hABC x2).2.1, (hABC x2).2.2.1]
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hpS2), hS2, Finset.card_singleton]; omega)
        have hpN_int3 : S x ∩ S x3 ⊆ S x3 \ {p} := fun w hw =>
          Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hw).2,
            fun h => hpNx ((Finset.mem_singleton.1 h) ▸ (Finset.mem_inter.1 hw).1)⟩
        have heq3 : S x ∩ S x3 = S x3 \ {p} := Finset.eq_of_subset_of_card_le hpN_int3 (by
          have hS3 : (S x3).card = 3 := by simp [S, (hABC x3).1, (hABC x3).2.1, (hABC x3).2.2.1]
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hpS3), hS3, Finset.card_singleton]; omega)
        have hU_sub : (S x2 \ {p}) ∪ (S x3 \ {p}) ⊆ S x :=
          Finset.union_subset (heq2 ▸ Finset.inter_subset_left) (heq3 ▸ Finset.inter_subset_left)
        have hU_card : ((S x2 \ {p}) ∪ (S x3 \ {p})).card = 3 := by
          have hS2d : (S x2 \ {p}).card = 2 := by rw [← heq2, hi2]
          have hS3d : (S x3 \ {p}).card = 2 := by rw [← heq3, hi3]
          have hinter : (S x2 \ {p}) ∩ (S x3 \ {p}) = P2 \ {p} := by
            ext w; simp [P2, Finset.mem_inter, Finset.mem_sdiff]; tauto
          have hP2d : (P2 \ {p}).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hpP), hS_pair x2 x3 hx23, Finset.card_singleton]
          have hu := Finset.card_union_add_card_inter (S x2 \ {p}) (S x3 \ {p})
          rw [hS2d, hS3d, hinter, hP2d] at hu; omega
        have hS_eq := Finset.eq_of_subset_of_card_le hU_sub
          (by rw [hU_card]; simp [S, (hABC x).1, (hABC x).2.1, (hABC x).2.2.1])
        rw [← hS_eq]
        exact Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
          (Finset.sdiff_subset.trans Finset.subset_union_right)
      obtain ⟨e, he4, heU⟩ := Finset.not_subset.1 hx4_not
      have hx_ne4 : x ≠ x4 := fun h => heU (hSxU (h ▸ he4))
      have hi4 := hS_pair x x4 hx_ne4
      have hsub_4 : S x ∩ S x4 ⊆ S x4 \ {e} := fun w hw =>
        Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hw).2,
          fun h => heU (hSxU ((Finset.mem_singleton.1 h) ▸ (Finset.mem_inter.1 hw).1))⟩
      have heq4 : S x ∩ S x4 = S x4 \ {e} := Finset.eq_of_subset_of_card_le hsub_4 (by
        have hS4 : (S x4).card = 3 := by simp [S, (hABC x4).1, (hABC x4).2.1, (hABC x4).2.2.1]
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 he4), hS4, Finset.card_singleton]; omega)
      have h42 : S x4 \ {e} ⊆ S x2 := by
        have hx4_2 : x4 ≠ x2 := fun h => heU (Finset.subset_union_left (h ▸ he4))
        have hsub' : S x4 ∩ S x2 ⊆ S x4 \ {e} := fun w hw =>
          Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hw).1,
            fun h => heU (Finset.subset_union_left ((Finset.mem_singleton.1 h) ▸ (Finset.mem_inter.1 hw).2))⟩
        have heq' : S x4 ∩ S x2 = S x4 \ {e} := Finset.eq_of_subset_of_card_le hsub' (by
          have hS4 : (S x4).card = 3 := by simp [S, (hABC x4).1, (hABC x4).2.1, (hABC x4).2.2.1]
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 he4), hS4, Finset.card_singleton, hS_pair x4 x2 hx4_2])
        exact heq' ▸ Finset.inter_subset_right
      have h43 : S x4 \ {e} ⊆ S x3 := by
        have hx4_3 : x4 ≠ x3 := fun h => heU (Finset.subset_union_right (h ▸ he4))
        have hsub' : S x4 ∩ S x3 ⊆ S x4 \ {e} := fun w hw =>
          Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hw).1,
            fun h => heU (Finset.subset_union_right ((Finset.mem_singleton.1 h) ▸ (Finset.mem_inter.1 hw).2))⟩
        have heq' : S x4 ∩ S x3 = S x4 \ {e} := Finset.eq_of_subset_of_card_le hsub' (by
          have hS4 : (S x4).card = 3 := by simp [S, (hABC x4).1, (hABC x4).2.1, (hABC x4).2.2.1]
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 he4), hS4, Finset.card_singleton, hS_pair x4 x3 hx4_3])
        exact heq' ▸ Finset.inter_subset_right
      have heq_p2 : S x4 \ {e} = P2 := Finset.eq_of_subset_of_card_le (Finset.subset_inter h42 h43) (by
        have hS4 : (S x4).card = 3 := by simp [S, (hABC x4).1, (hABC x4).2.1, (hABC x4).2.2.1]
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 he4), hS4, Finset.card_singleton, hS_pair x2 x3 hx23])
      exact hsub (heq_p2 ▸ (heq4 ▸ Finset.inter_subset_left))
  obtain ⟨p0, p1, hp01, hP2_eq⟩ := Finset.card_eq_two.1 (hS_pair x2 x3 hx23)
  have hp0_mem : p0 ∈ S x2 := hP2_sub x2 (show p0 ∈ P2 from by dsimp [P2]; rw [hP2_eq]; simp)
  have hp1_mem : p1 ∈ S x2 := hP2_sub x2 (show p1 ∈ P2 from by dsimp [P2]; rw [hP2_eq]; simp)
  have hex_y2 : ∃ y2 ∈ S x2, y2 ≠ p0 ∧ y2 ≠ p1 := by
    have hS2 : (S x2).card = 3 := by simp [S, (hABC x2).1, (hABC x2).2.1, (hABC x2).2.2.1]
    have hne : S x2 \ {p0, p1} ≠ ∅ := by
      intro he
      have := Finset.card_sdiff_of_subset (Finset.insert_subset hp0_mem (Finset.singleton_subset_iff.2 hp1_mem))
      rw [he, Finset.card_empty, hS2] at this
      have h2 : ({p0, p1} : Finset (Fin m)).card = 2 := by simp [hp01]
      omega
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hne
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
    exact ⟨y, hy.1, fun h => hy.2 (Or.inl h), fun h => hy.2 (Or.inr h)⟩
  obtain ⟨y2, hy2S, hy20, hy21⟩ := hex_y2
  have hS2_eq : S x2 = {p0, p1, y2} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hp0_mem (Finset.insert_subset hp1_mem (Finset.singleton_subset_iff.2 hy2S)))
    (by simp [hp01, hy20.symm, hy21.symm, S, (hABC x2).1, (hABC x2).2.1, (hABC x2).2.2.1])).symm
  have hu2_form : (α ⟨cyc3 z0 z1 x2.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x2.2).2.1.symm⟩).1 =
      cyc3 p0 p1 y2 ∨
      (α ⟨cyc3 z0 z1 x2.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x2.2).2.1.symm⟩).1 =
      cyc3 p1 p0 y2 := by
    rw [(hABC x2).2.2.2]
    have hA : A x2 ∈ ({p0, p1, y2} : Finset (Fin m)) := hS2_eq ▸ (by simp [S])
    have hB : B x2 ∈ ({p0, p1, y2} : Finset (Fin m)) := hS2_eq ▸ (by simp [S])
    have hC : C x2 ∈ ({p0, p1, y2} : Finset (Fin m)) := hS2_eq ▸ (by simp [S])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hC
    exact cyc3_of_triple_eq (hABC x2).1 (hABC x2).2.1 (hABC x2).2.2.1 hp01 hy20.symm hy21.symm hA hB hC
  classical
  let dec := ((α ⟨cyc3 z0 z1 x2.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x2.2).2.1.symm⟩).1 = cyc3 p0 p1 y2)
  let a0 : Fin m := if dec then p0 else p1
  let b0 : Fin m := if dec then p1 else p0
  have ha0b0 : a0 ≠ b0 := by dsimp [a0, b0]; split_ifs <;> [exact hp01; exact hp01.symm]
  have hP2_ab : P2 = {a0, b0} := by
    dsimp [a0, b0]; split_ifs <;> [exact hP2_eq; exact hP2_eq.trans (Finset.pair_comm p0 p1)]
  have hy2a : y2 ≠ a0 := by dsimp [a0]; split_ifs <;> [exact hy20; exact hy21]
  have hy2b : y2 ≠ b0 := by dsimp [b0]; split_ifs <;> [exact hy21; exact hy20]
  have hu2_eq : (α ⟨cyc3 z0 z1 x2.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x2.2).2.1.symm⟩).1 =
      cyc3 a0 b0 y2 := by
    dsimp [a0, b0]; split_ifs with h
    · exact h
    · exact hu2_form.resolve_left h
  have hux_form : ∀ x : tail, ∃! y : Fin m, y ≠ a0 ∧ y ≠ b0 ∧
      (α ⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x.2).2.1.symm⟩).1 = cyc3 a0 b0 y := by
    intro x
    have haS : a0 ∈ S x := hP2_sub x (hP2_ab ▸ by simp)
    have hbS : b0 ∈ S x := hP2_sub x (hP2_ab ▸ by simp)
    have hex_y : ∃ y ∈ S x, y ≠ a0 ∧ y ≠ b0 := by
      have hSx : (S x).card = 3 := by simp [S, (hABC x).1, (hABC x).2.1, (hABC x).2.2.1]
      have hne : S x \ {a0, b0} ≠ ∅ := by
        intro he
        have := Finset.card_sdiff_of_subset (Finset.insert_subset haS (Finset.singleton_subset_iff.2 hbS))
        rw [he, Finset.card_empty, hSx] at this
        have h2 : ({a0, b0} : Finset (Fin m)).card = 2 := by simp [ha0b0]
        omega
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hne
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
      exact ⟨y, hy.1, fun h => hy.2 (Or.inl h), fun h => hy.2 (Or.inr h)⟩
    obtain ⟨y, hyS, hya, hyb⟩ := hex_y
    have hSx_eq : S x = {a0, b0, y} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset haS (Finset.insert_subset hbS (Finset.singleton_subset_iff.2 hyS)))
      (by simp [ha0b0, hya.symm, hyb.symm, S, (hABC x).1, (hABC x).2.1, (hABC x).2.2.1])).symm
    have hform : (α ⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x.2).2.1.symm⟩).1 =
        cyc3 a0 b0 y ∨
        (α ⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x.2).2.1.symm⟩).1 =
        cyc3 b0 a0 y := by
      rw [(hABC x).2.2.2]
      have hA : A x ∈ ({a0, b0, y} : Finset (Fin m)) := hSx_eq ▸ (by simp [S])
      have hB : B x ∈ ({a0, b0, y} : Finset (Fin m)) := hSx_eq ▸ (by simp [S])
      have hC : C x ∈ ({a0, b0, y} : Finset (Fin m)) := hSx_eq ▸ (by simp [S])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hC
      exact cyc3_of_triple_eq (hABC x).1 (hABC x).2.1 (hABC x).2.2.1 ha0b0 hya.symm hyb.symm hA hB hC
    have horient : (α ⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x.2).2.1.symm⟩).1 =
        cyc3 a0 b0 y := by
      rcases hform with h | h
      · exact h
      · exfalso
        by_cases hxx2 : x = x2
        · subst hxx2
          rw [hu2_eq] at h
          have ha_eq := congrArg (fun p : Perm (Fin m) => p a0) h
          rw [cyc3_fst ha0b0 hy2a.symm hy2b.symm, cyc3_snd ha0b0.symm hyb.symm hya.symm] at ha_eq
          exact hyb ha_eq.symm
        · have hx0 : z0 ≠ x.1 := (Finset.mem_filter.1 x.2).2.1.symm
          have hx1 : z1 ≠ x.1 := (Finset.mem_filter.1 x.2).2.2.symm
          have hx20 : z0 ≠ x2.1 := (Finset.mem_filter.1 x2.2).2.1.symm
          have hx21 : z1 ≠ x2.1 := (Finset.mem_filter.1 x2.2).2.2.symm
          have hxx2' : x2.1 ≠ x.1 := fun h1 => hxx2 (Subtype.ext h1.symm)
          have hsq1 : (cyc3 z0 z1 x2.1 * cyc3 z0 z1 x.1) ^ 2 = 1 :=
            cyc3_pair_sq_one hz01 hx20 hx21 hx0 hx1 hxx2'
          have hα_sq : (cyc3 a0 b0 y2 * cyc3 b0 a0 y) ^ 2 = 1 := by
            let g₂ : alternatingGroup (Fin m) := ⟨cyc3 z0 z1 x2.1, cyc3_mem_alt hz01 hx20⟩
            let g₁ : alternatingGroup (Fin m) := ⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 hx0⟩
            have h1 : (g₂ * g₁) ^ 2 = 1 := Subtype.ext hsq1
            have hα1 : α (g₂ * g₁) ^ 2 = 1 := by rw [← map_pow, h1, map_one]
            have hαv := congrArg Subtype.val hα1
            rw [SubmonoidClass.coe_pow, map_mul, Subgroup.coe_mul, OneMemClass.coe_one] at hαv
            have hEq : (cyc3 a0 b0 y2 * cyc3 b0 a0 y) ^ 2 = ((α g₂).1 * (α g₁).1) ^ 2 := by
              rw [← hu2_eq, ← h]
            exact hEq.trans hαv
          by_cases hyy2 : y = y2
          · subst hyy2
            have hinv_c : cyc3 b0 a0 y = (cyc3 a0 b0 y)⁻¹ := by
              rw [cyc3_inv]
              have hr1 : cyc3 b0 a0 y = cyc3 y b0 a0 := cyc3_rot hyb hya ha0b0.symm
              have hr2 : cyc3 y b0 a0 = cyc3 a0 y b0 := cyc3_rot hya.symm ha0b0 hyb
              exact hr1.trans hr2
            have hα_inv : α ⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 hx0⟩ =
                (α ⟨cyc3 z0 z1 x2.1, cyc3_mem_alt hz01 hx20⟩)⁻¹ :=
              Subtype.ext (h.trans (hinv_c.trans (congrArg Inv.inv hu2_eq.symm)))
            have hpre_inv : (⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 hx0⟩ : alternatingGroup (Fin m)) =
                (⟨cyc3 z0 z1 x2.1, cyc3_mem_alt hz01 hx20⟩)⁻¹ :=
              α.injective (hα_inv.trans (map_inv α _).symm)
            have hval := congrArg (fun g : alternatingGroup (Fin m) => g.1 z0) hpre_inv
            change cyc3 z0 z1 x.1 z0 = (cyc3 z0 z1 x2.1)⁻¹ z0 at hval
            rw [cyc3_inv, cyc3_fst hz01 hx0 hx1, cyc3_fst hx20 hz01 hx21.symm] at hval
            exact hx21 hval
          · have hq := congrArg (fun p : Perm (Fin m) => p a0) hα_sq
            simp only [pow_two, Perm.mul_apply, Perm.one_apply] at hq
            have hs1 : cyc3 b0 a0 y a0 = y := cyc3_snd ha0b0.symm hyb.symm hya.symm
            have hs2 : cyc3 a0 b0 y2 y = y := cyc3_other hya hyb hyy2
            have hs3 : cyc3 b0 a0 y y = b0 := cyc3_thd ha0b0.symm hyb.symm hya.symm
            have hs4 : cyc3 a0 b0 y2 b0 = y2 := cyc3_snd ha0b0 hy2a.symm hy2b.symm
            rw [hs1, hs2, hs3, hs4] at hq
            exact hy2a hq
    refine ⟨y, ⟨hya, hyb, horient⟩, fun y' ⟨hy'a, hy'b, heq'⟩ => ?_⟩
    have heq_p := congrArg (fun p : Perm (Fin m) => p b0) (horient.symm.trans heq')
    rw [cyc3_snd ha0b0 hya.symm hyb.symm, cyc3_snd ha0b0 hy'a.symm hy'b.symm] at heq_p
    exact heq_p.symm
  let tail' : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun w => w ≠ a0 ∧ w ≠ b0)
  have htail'_card : tail'.card = m - 2 := by
    have heq : tail' = (Finset.univ : Finset (Fin m)) \ {a0, b0} := by
      ext w; simp [tail', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : ({a0, b0} : Finset (Fin m)).card = 2 := by simp [ha0b0]
    rw [h2]
  let f : tail → tail' := fun x =>
    ⟨(hux_form x).choose, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hux_form x).choose_spec.1.1, (hux_form x).choose_spec.1.2.1⟩⟩
  have hf_eq : ∀ x : tail, (α ⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x.2).2.1.symm⟩).1 =
      cyc3 a0 b0 (f x).1 := fun x => (hux_form x).choose_spec.1.2.2
  have hf_inj : Function.Injective f := fun x x' heq => by
    have hval : (f x).1 = (f x').1 := congrArg Subtype.val heq
    have hα_eq : α ⟨cyc3 z0 z1 x.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x.2).2.1.symm⟩ =
        α ⟨cyc3 z0 z1 x'.1, cyc3_mem_alt hz01 (Finset.mem_filter.1 x'.2).2.1.symm⟩ :=
      Subtype.ext (by rw [hf_eq x, hf_eq x', hval])
    have hpre := congrArg (fun g : alternatingGroup (Fin m) => g.1 z1) (α.injective hα_eq)
    rw [cyc3_snd hz01 (Finset.mem_filter.1 x.2).2.1.symm (Finset.mem_filter.1 x.2).2.2.symm,
      cyc3_snd hz01 (Finset.mem_filter.1 x'.2).2.1.symm (Finset.mem_filter.1 x'.2).2.2.symm] at hpre
    exact Subtype.ext hpre
  have hf_bij : Function.Bijective f := by
    have hequivCard : Fintype.card tail = Fintype.card tail' := by
      simp [Fintype.card_coe, htail_card, htail'_card]
    exact (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, hequivCard⟩
  let fEquiv : tail ≃ tail' := Equiv.ofBijective f hf_bij
  let σ : Perm (Fin m) :=
    { toFun := fun w =>
        if h0 : w = z0 then a0
        else if h1 : w = z1 then b0
        else (fEquiv ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, h1⟩⟩).1
      invFun := fun w =>
        if h0 : w = a0 then z0
        else if h1 : w = b0 then z1
        else (fEquiv.symm ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, h1⟩⟩).1
      left_inv := fun w => by
        by_cases h0 : w = z0
        · subst h0; simp
        · by_cases h1 : w = z1
          · subst h1; simp [hz01.symm, ha0b0.symm]
          · simp only [h0, h1, ↓reduceDIte]
            have hfmem := (Finset.mem_filter.1 (fEquiv ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, h1⟩⟩).2).2
            simp [hfmem.1, hfmem.2]
      right_inv := fun w => by
        by_cases h0 : w = a0
        · subst h0; simp
        · by_cases h1 : w = b0
          · subst h1; simp [ha0b0.symm, hz01.symm]
          · simp only [h0, h1, ↓reduceDIte]
            have hfmem := (Finset.mem_filter.1 (fEquiv.symm ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, h1⟩⟩).2).2
            simp [hfmem.1, hfmem.2] }
  have hσ0 : σ z0 = a0 := by simp [σ]
  have hσ1 : σ z1 = b0 := by simp [σ, hz01.symm]
  have hσx : ∀ x : tail, σ x.1 = (f x).1 := fun x => by
    have hmem := (Finset.mem_filter.1 x.2).2
    simp [σ, hmem.1, hmem.2, fEquiv]
  let β : alternatingGroup (Fin m) →* alternatingGroup (Fin m) :=
    { toFun := fun g => ⟨σ⁻¹ * (α g).1 * σ, by
        rw [Equiv.Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_mul,
          Perm.sign_inv, Equiv.Perm.mem_alternatingGroup.1 (α g).2]
        simp⟩
      map_one' := by apply Subtype.ext; simp [map_one]
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        change σ⁻¹ * (α (g₁ * g₂)).1 * σ = (σ⁻¹ * (α g₁).1 * σ) * (σ⁻¹ * (α g₂).1 * σ)
        rw [map_mul, Subgroup.coe_mul]
        group }
  let Hgen : Subgroup (Perm (Fin m)) :=
    (MonoidHom.eqLocus β (MonoidHom.id (alternatingGroup (Fin m)))).map
      (alternatingGroup (Fin m)).subtype
  have hle : alternatingGroup (Fin m) ≤ Hgen := by
    apply genGroup_cyc3_zero_one_eq_alt (by omega : 3 ≤ m)
    intro x hx0 hx1
    let xt : tail := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0, hx1⟩⟩
    let c : alternatingGroup (Fin m) := ⟨cyc3 z0 z1 x, cyc3_mem_alt hz01 (Ne.symm hx0)⟩
    refine ⟨c, ?_, rfl⟩
    change β c = c
    apply Subtype.ext
    change σ⁻¹ * (α c).1 * σ = cyc3 z0 z1 x
    have hconj : σ * cyc3 z0 z1 x * σ⁻¹ = cyc3 a0 b0 (f xt).1 := by
      rw [cyc3_conj, hσ0, hσ1, hσx xt]
    calc σ⁻¹ * (α c).1 * σ
        = σ⁻¹ * cyc3 a0 b0 (f xt).1 * σ := by rw [hf_eq xt]
      _ = σ⁻¹ * (σ * cyc3 z0 z1 x * σ⁻¹) * σ := by rw [← hconj]
      _ = cyc3 z0 z1 x := by group
  refine ⟨σ, fun g => ?_⟩
  have hgH : g.1 ∈ Hgen := hle g.2
  obtain ⟨g', hg'eq, hg'val⟩ := hgH
  have hgg' : g' = g := Subtype.ext hg'val
  subst hgg'
  have hβ : β g' = g' := hg'eq
  have hval : σ⁻¹ * (α g').1 * σ = g'.1 := congrArg Subtype.val hβ
  calc (α g').1 = σ * (σ⁻¹ * (α g').1 * σ) * σ⁻¹ := by group
    _ = σ * g'.1 * σ⁻¹ := by rw [hval]

end AutGeSeven

/-! ## 3. Index-`5` Subgroups of `A_5` and General `m ≠ 6` Index-`m` Classification -/

section IndexFiveAndGeneral

private lemma perm5_fix_two_cases {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (q : Perm (Fin 5)) (hqa : q a = a) (hqb : q b = b) :
    q ∈ ({1, cyc3 c d e, cyc3 c e d, Equiv.swap c d, Equiv.swap c e, Equiv.swap d e} :
      Finset (Perm (Fin 5))) := by
  have hcov : ∀ w : Fin 5, w = a ∨ w = b ∨ w = c ∨ w = d ∨ w = e := by
    have hs : ({a, b, c, d, e} : Finset (Fin 5)).card = 5 := by
      simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
    have heq : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hs)
    intro w
    have hw : w ∈ ({a, b, c, d, e} : Finset (Fin 5)) := heq ▸ Finset.mem_univ w
    simpa [Finset.mem_insert, Finset.mem_singleton] using hw
  have hq_sub : ∀ x, x = c ∨ x = d ∨ x = e → q x = c ∨ q x = d ∨ q x = e := fun x hx => by
    have hna : q x ≠ a := fun h => by
      have : x = a := q.injective (h.trans hqa.symm)
      rcases hx with rfl | rfl | rfl
      · exact hac this.symm
      · exact had this.symm
      · exact hae this.symm
    have hnb : q x ≠ b := fun h => by
      have : x = b := q.injective (h.trans hqb.symm)
      rcases hx with rfl | rfl | rfl
      · exact hbc this.symm
      · exact hbd this.symm
      · exact hbe this.symm
    rcases hcov (q x) with h | h | h | h | h
    · exact False.elim (hna h)
    · exact False.elim (hnb h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have heq_perm : ∀ p : Perm (Fin 5), p a = a → p b = b → p c = q c → p d = q d → p e = q e → q = p := by
    intro p hpa hpb hpc hpd hpe
    apply Equiv.Perm.ext; intro w
    rcases hcov w with rfl | rfl | rfl | rfl | rfl
    · exact hqa.trans hpa.symm
    · exact hqb.trans hpb.symm
    · exact hpc.symm
    · exact hpd.symm
    · exact hpe.symm
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hq_sub c (Or.inl rfl) with hqc | hqc | hqc
  · rcases hq_sub d (Or.inr (Or.inl rfl)) with hqd | hqd | hqd
    · exact False.elim (hcd (q.injective (hqc.trans hqd.symm)))
    · rcases hq_sub e (Or.inr (Or.inr rfl)) with hqe | hqe | hqe
      · exact False.elim (hce (q.injective (hqc.trans hqe.symm)))
      · exact False.elim (hde (q.injective (hqd.trans hqe.symm)))
      · left; exact heq_perm 1 rfl rfl hqc.symm hqd.symm hqe.symm
    · rcases hq_sub e (Or.inr (Or.inr rfl)) with hqe | hqe | hqe
      · exact False.elim (hce (q.injective (hqc.trans hqe.symm)))
      · right; right; right; right; right
        exact heq_perm (Equiv.swap d e) (Equiv.swap_apply_of_ne_of_ne had hae)
          (Equiv.swap_apply_of_ne_of_ne hbd hbe)
          ((Equiv.swap_apply_of_ne_of_ne hcd hce).trans hqc.symm)
          (by rw [hqd, Equiv.swap_apply_left]) (by rw [hqe, Equiv.swap_apply_right])
      · exact False.elim (hde (q.injective (hqd.trans hqe.symm)))
  · rcases hq_sub d (Or.inr (Or.inl rfl)) with hqd | hqd | hqd
    · rcases hq_sub e (Or.inr (Or.inr rfl)) with hqe | hqe | hqe
      · exact False.elim (hde (q.injective (hqd.trans hqe.symm)))
      · exact False.elim (hce (q.injective (hqc.trans hqe.symm)))
      · right; right; right; left
        exact heq_perm (Equiv.swap c d) (Equiv.swap_apply_of_ne_of_ne hac had)
          (Equiv.swap_apply_of_ne_of_ne hbc hbd) (by rw [hqc, Equiv.swap_apply_left])
          (by rw [hqd, Equiv.swap_apply_right])
          ((Equiv.swap_apply_of_ne_of_ne hce.symm hde.symm).trans hqe.symm)
    · exact False.elim (hcd (q.injective (hqc.trans hqd.symm)))
    · rcases hq_sub e (Or.inr (Or.inr rfl)) with hqe | hqe | hqe
      · right; left
        exact heq_perm (cyc3 c d e) (cyc3_other hac had hae) (cyc3_other hbc hbd hbe)
          (by rw [hqc, cyc3_fst hcd hce hde]) (by rw [hqd, cyc3_snd hcd hce hde])
          (by rw [hqe, cyc3_thd hcd hce hde])
      · exact False.elim (hce (q.injective (hqc.trans hqe.symm)))
      · exact False.elim (hde (q.injective (hqd.trans hqe.symm)))
  · rcases hq_sub d (Or.inr (Or.inl rfl)) with hqd | hqd | hqd
    · rcases hq_sub e (Or.inr (Or.inr rfl)) with hqe | hqe | hqe
      · exact False.elim (hde (q.injective (hqd.trans hqe.symm)))
      · right; right; left
        exact heq_perm (cyc3 c e d) (cyc3_other hac hae had) (cyc3_other hbc hbe hbd)
          (by rw [hqc, cyc3_fst hce hcd hde.symm])
          (by rw [hqd, cyc3_thd hce hcd hde.symm])
          (by rw [hqe, cyc3_snd hce hcd hde.symm])
      · exact False.elim (hce (q.injective (hqc.trans hqe.symm)))
    · rcases hq_sub e (Or.inr (Or.inr rfl)) with hqe | hqe | hqe
      · right; right; right; right; left
        exact heq_perm (Equiv.swap c e) (Equiv.swap_apply_of_ne_of_ne hac hae)
          (Equiv.swap_apply_of_ne_of_ne hbc hbe) (by rw [hqc, Equiv.swap_apply_left])
          ((Equiv.swap_apply_of_ne_of_ne hcd.symm hde).trans hqd.symm)
          (by rw [hqe, Equiv.swap_apply_right])
      · exact False.elim (hde (q.injective (hqd.trans hqe.symm)))
      · exact False.elim (hce (q.injective (hqc.trans hqe.symm)))
    · exact False.elim (hcd (q.injective (hqc.trans hqd.symm)))

theorem alt_sub_index_five_pointStab (H : Subgroup (alternatingGroup (Fin 5)))
    (hidx : H.index = 5) :
    ∃ x₀ : Fin 5, H = altPointStab 5 x₀ := by
  classical
  have hcard5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have h := card_alt_eq_half_fact (m := 5) (by decide)
    have hf5 : Nat.factorial 5 = 120 := by decide
    rw [hf5] at h
    omega
  have hcardH : Nat.card H = 12 := by
    have h := Subgroup.index_mul_card H
    rw [hidx, hcard5] at h
    omega
  let orb (x : Fin 5) : Finset (Fin 5) :=
    Finset.univ.filter (fun y => ∃ g ∈ H, g.1 x = y)
  have horb_mem : ∀ x : Fin 5, x ∈ orb x := fun x =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (1 : alternatingGroup (Fin 5)), H.one_mem, rfl⟩
  have horb_inv : ∀ x g, g ∈ H → ∀ y ∈ orb x, g.1 y ∈ orb x := by
    intro x g hg y hy
    obtain ⟨k, hk, hkx⟩ := (Finset.mem_filter.1 hy).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, g * k, H.mul_mem hg hk,
      by change (g.1 * k.1) x = _; rw [Perm.mul_apply, hkx]⟩
  have horb_dvd : ∀ x : Fin 5, (orb x).card ∣ 12 := by
    intro x
    let Hx : Subgroup H := (altPointStab 5 x).comap H.subtype
    let f : H ⧸ Hx → orb x :=
      Quotient.lift (fun g : H => ⟨g.1.1 x, Finset.mem_filter.2 ⟨Finset.mem_univ _, g.1, g.2, rfl⟩⟩)
        fun g₁ g₂ hr => by
          replace hr : g₁⁻¹ * g₂ ∈ Hx := QuotientGroup.leftRel_apply.1 hr
          have hmem : (g₁.1⁻¹ * g₂.1).1 x = x := hr
          apply Subtype.ext; change g₁.1.1 x = g₂.1.1 x
          have := congrArg g₁.1.1 hmem
          simpa [Perm.mul_apply] using this.symm
    have hf_bij : Function.Bijective f := by
      refine ⟨fun q₁ q₂ h => ?_, fun ⟨y, hy⟩ => ?_⟩
      · induction q₁ using Quotient.inductionOn' with | _ g₁ =>
        induction q₂ using Quotient.inductionOn' with | _ g₂ =>
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        change (g₁.1.1⁻¹ * g₂.1.1) x = x
        rw [Perm.mul_apply]
        exact g₁.1.1.injective (by simp; exact (congrArg Subtype.val h).symm)
      · obtain ⟨g, hg, hgx⟩ := (Finset.mem_filter.1 hy).2
        exact ⟨Quotient.mk'' ⟨g, hg⟩, Subtype.ext hgx⟩
    have hcard_eq : (orb x).card = Hx.index := by
      have hc := Nat.card_congr (Equiv.ofBijective f hf_bij)
      have hFinOrb : Nat.card ↥(orb x) = (orb x).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact hFinOrb.symm.trans hc.symm
    have hmul := Subgroup.index_mul_card Hx
    rw [← hcard_eq, hcardH] at hmul
    exact ⟨Nat.card Hx, hmul.symm⟩
  by_cases hfix : ∃ x₀ : Fin 5, (orb x₀).card = 1
  · obtain ⟨x₀, hx0⟩ := hfix
    have hsub : H ≤ altPointStab 5 x₀ := fun g hg => by
      have hg_in : g.1 x₀ ∈ orb x₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, g, hg, rfl⟩
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hx0
      have hx_eq : x₀ = y := Finset.mem_singleton.1 (hy ▸ horb_mem x₀)
      have hg_eq : g.1 x₀ = y := Finset.mem_singleton.1 (hy ▸ hg_in)
      exact hg_eq.trans hx_eq.symm
    have hcardS : Nat.card (altPointStab 5 x₀) = 12 := by
      have h := Subgroup.index_mul_card (altPointStab 5 x₀)
      rw [card_altPointStab (by decide) x₀, hcard5] at h
      omega
    exact ⟨x₀, Subgroup.eq_of_le_of_card_ge hsub (by omega)⟩
  · exfalso
    push Not at hfix
    have horb_23 : ∀ x : Fin 5, (orb x).card = 2 ∨ (orb x).card = 3 := by
      intro x
      have hd := horb_dvd x
      have hpos : 1 ≤ (orb x).card := Finset.card_pos.2 ⟨x, horb_mem x⟩
      have hle : (orb x).card ≤ 5 := (Finset.card_le_univ _).trans (by simp [Fintype.card_fin])
      have hne1 := hfix x
      have hne4 : (orb x).card ≠ 4 := fun h4 => by
        have hne_comp : (Finset.univ \ orb x).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, h4]
          omega
        obtain ⟨y, hy_diff⟩ := hne_comp
        have hy : y ∉ orb x := (Finset.mem_sdiff.1 hy_diff).2
        have hdisj : Disjoint (orb y) (orb x) := Finset.disjoint_left.2 fun z hzy hzx => by
          obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.1 hzy).2
          obtain ⟨k, hk, hkx⟩ := (Finset.mem_filter.1 hzx).2
          apply hy
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, g⁻¹ * k, H.mul_mem (H.inv_mem hg) hk, ?_⟩
          change (g.1⁻¹ * k.1) x = y
          rw [Perm.mul_apply, hkx]
          exact g.1.injective (by simp)
        have hsum := Finset.card_union_of_disjoint hdisj
        have hle5 : (orb y ∪ orb x).card ≤ 5 := (Finset.card_le_univ _).trans (by simp [Fintype.card_fin])
        have hpos_y : 1 ≤ (orb y).card := Finset.card_pos.2 ⟨y, horb_mem y⟩
        have hne1_y := hfix y
        omega
      rcases hd with ⟨q, hq⟩
      have hc_val : (orb x).card = 2 ∨ (orb x).card = 3 ∨ (orb x).card = 5 := by omega
      rcases hc_val with h2 | h3 | h5
      · exact Or.inl h2
      · exact Or.inr h3
      · exfalso; rw [h5] at hq; omega
    obtain ⟨O, hO_card, hO_inv⟩ : ∃ O : Finset (Fin 5), O.card = 2 ∧
        ∀ g ∈ H, ∀ x ∈ O, g.1 x ∈ O := by
      rcases horb_23 0 with h2 | h3
      · exact ⟨orb 0, h2, horb_inv 0⟩
      · refine ⟨Finset.univ \ orb 0, ?_, fun g hg x hx => ?_⟩
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3]
        · rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨Finset.mem_univ _, fun hmem => hx.2 ?_⟩
          have := horb_inv 0 g⁻¹ (H.inv_mem hg) (g.1 x) hmem
          simpa using this
    obtain ⟨a, b, hab, hO_eq⟩ := Finset.card_eq_two.1 hO_card
    let Oc : Finset (Fin 5) := Finset.univ \ O
    have hOc_card : Oc.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hO_card]
    obtain ⟨c, d, e, hcd, hce, hde, hOc_eq⟩ := Finset.card_eq_three.1 hOc_card
    have hnotO : ∀ z, z ∈ Oc → z ≠ a ∧ z ≠ b := fun z hz => by
      have := (Finset.mem_sdiff.1 hz).2
      rw [hO_eq] at this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
      exact this
    have hc_ab := hnotO c (hOc_eq ▸ by simp)
    have hd_ab := hnotO d (hOc_eq ▸ by simp)
    have he_ab := hnotO e (hOc_eq ▸ by simp)
    let S6 : Finset (Perm (Fin 5)) :=
      {1, cyc3 c d e, cyc3 c e d,
        Equiv.swap a b * Equiv.swap c d,
        Equiv.swap a b * Equiv.swap c e,
        Equiv.swap a b * Equiv.swap d e}
    have hH_sub_S6 : ∀ g : alternatingGroup (Fin 5), g ∈ H → g.1 ∈ S6 := by
      intro g hg
      have haO : g.1 a ∈ O := hO_inv g hg a (hO_eq ▸ by simp)
      have hbO : g.1 b ∈ O := hO_inv g hg b (hO_eq ▸ by simp)
      rw [hO_eq] at haO hbO
      simp only [Finset.mem_insert, Finset.mem_singleton] at haO hbO
      rcases haO with hga | hga <;> rcases hbO with hgb | hgb
      · exact False.elim (hab (g.1.injective (hga.trans hgb.symm)))
      · have hmem6 := perm5_fix_two_cases hab hc_ab.1.symm hd_ab.1.symm he_ab.1.symm
          hc_ab.2.symm hd_ab.2.symm he_ab.2.symm hcd hce hde g.1 hga hgb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem6
        rcases hmem6 with h | h | h | h | h | h
        · simp [S6, h]
        · simp [S6, h]
        · simp [S6, h]
        · exfalso; have hs := Equiv.Perm.mem_alternatingGroup.1 g.2; rw [h, Perm.sign_swap hcd] at hs; simp at hs
        · exfalso; have hs := Equiv.Perm.mem_alternatingGroup.1 g.2; rw [h, Perm.sign_swap hce] at hs; simp at hs
        · exfalso; have hs := Equiv.Perm.mem_alternatingGroup.1 g.2; rw [h, Perm.sign_swap hde] at hs; simp at hs
      · have hmem6 := perm5_fix_two_cases hab hc_ab.1.symm hd_ab.1.symm he_ab.1.symm
          hc_ab.2.symm hd_ab.2.symm he_ab.2.symm hcd hce hde (Equiv.swap a b * g.1)
          (by rw [Perm.mul_apply, hga, Equiv.swap_apply_right])
          (by rw [Perm.mul_apply, hgb, Equiv.swap_apply_left])
        have hsign : Equiv.Perm.sign (Equiv.swap a b * g.1) = -1 := by
          rw [Perm.sign_mul, Perm.sign_swap hab, Equiv.Perm.mem_alternatingGroup.1 g.2]; decide
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem6
        rcases hmem6 with h | h | h | h | h | h
        · exfalso; rw [h, Perm.sign_one] at hsign; simp at hsign
        · exfalso; have hm := cyc3_mem_alt hcd hce; rw [Equiv.Perm.mem_alternatingGroup, ← h, hsign] at hm; simp at hm
        · exfalso; have hm := cyc3_mem_alt hce hcd; rw [Equiv.Perm.mem_alternatingGroup, ← h, hsign] at hm; simp at hm
        · have hge : g.1 = Equiv.swap a b * Equiv.swap c d := by
            calc g.1 = Equiv.swap a b * (Equiv.swap a b * g.1) := by
                  rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
              _ = Equiv.swap a b * Equiv.swap c d := by rw [h]
          simp [S6, hge]
        · have hge : g.1 = Equiv.swap a b * Equiv.swap c e := by
            calc g.1 = Equiv.swap a b * (Equiv.swap a b * g.1) := by
                  rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
              _ = Equiv.swap a b * Equiv.swap c e := by rw [h]
          simp [S6, hge]
        · have hge : g.1 = Equiv.swap a b * Equiv.swap d e := by
            calc g.1 = Equiv.swap a b * (Equiv.swap a b * g.1) := by
                  rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
              _ = Equiv.swap a b * Equiv.swap d e := by rw [h]
          simp [S6, hge]
      · exact False.elim (hab (g.1.injective (hga.trans hgb.symm)))
    have hinj_S6 : Function.Injective (fun g : H =>
        (⟨g.1.1, hH_sub_S6 g.1 g.2⟩ : S6)) := fun g₁ g₂ h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : S6 => x.1) h))
    have hle6 : Nat.card H ≤ S6.card := by
      have h1 := Nat.card_le_card_of_injective _ hinj_S6
      have hS6c : Nat.card S6 = S6.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact h1.trans_eq hS6c
    have hS6_le : S6.card ≤ 6 := by
      dsimp only [S6]
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    omega

theorem alt_sub_index_m_pointStab {m : ℕ} (hm : 5 ≤ m) (hm6 : m ≠ 6)
    (H : Subgroup (alternatingGroup (Fin m))) (hidx : H.index = m) :
    ∃ x₀ : Fin m, H = altPointStab m x₀ := by
  classical
  by_cases hm5 : m = 5
  · subst hm5; exact alt_sub_index_five_pointStab H hidx
  · have hm7 : 7 ≤ m := by omega
    have : IsSimpleGroup (alternatingGroup (Fin m)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hm)
    let φ : alternatingGroup (Fin m) →* Perm (alternatingGroup (Fin m) ⧸ H) :=
      MulAction.toPermHom (alternatingGroup (Fin m)) (alternatingGroup (Fin m) ⧸ H)
    let q0 : alternatingGroup (Fin m) ⧸ H := QuotientGroup.mk 1
    have hmem_iff : ∀ g : alternatingGroup (Fin m), g ∈ H ↔ g • q0 = q0 := fun g => by
      change g ∈ H ↔ (QuotientGroup.mk (g * 1) : alternatingGroup (Fin m) ⧸ H) = QuotientGroup.mk 1
      rw [mul_one, QuotientGroup.eq, mul_one, H.inv_mem_iff]
    have hker_le : φ.ker ≤ H := fun g hg => by
      have h1 : φ g q0 = q0 := by rw [hg, Perm.one_apply]
      change g • q0 = q0 at h1
      exact (hmem_iff g).2 h1
    have hH_ne : H ≠ ⊤ := fun htop => by
      rw [htop, Subgroup.index_top] at hidx
      omega
    have hker_ne : φ.ker ≠ ⊤ := fun htop => hH_ne (top_unique (htop ▸ hker_le))
    have hker_bot : φ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hker_ne
    have hφ_inj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).1 hker_bot
    have hcardQ : Fintype.card (alternatingGroup (Fin m) ⧸ H) = Fintype.card (Fin m) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact hidx
    let e : (alternatingGroup (Fin m) ⧸ H) ≃ Fin m :=
      Fintype.equivFinOfCardEq (hcardQ.trans (Fintype.card_fin m))
    let ψ₀ : alternatingGroup (Fin m) →* Perm (Fin m) :=
      { toFun := fun g => Equiv.permCongr e (φ g)
        map_one' := by
          apply Equiv.Perm.ext; intro x
          simp [map_one, Equiv.permCongr_apply, Perm.one_apply, Equiv.apply_symm_apply]
        map_mul' := fun g₁ g₂ => by
          apply Equiv.Perm.ext; intro x
          simp [map_mul, Equiv.permCongr_apply, Perm.mul_apply, Equiv.symm_apply_apply] }
    have hψ₀_inj : Function.Injective ψ₀ := fun g₁ g₂ h =>
      hφ_inj ((Equiv.permCongr e).injective h)
    have hrange_idx : ψ₀.range.index = 2 := by
      have hcR : Nat.card ψ₀.range = Nat.card (alternatingGroup (Fin m)) :=
        Nat.card_congr (Equiv.ofInjective ψ₀ hψ₀_inj).symm
      have hmR := Subgroup.index_mul_card ψ₀.range
      have hcA := card_alt_eq_half_fact (m := m) (by omega)
      have hPerm : Nat.card (Perm (Fin m)) = m.factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      rw [hcR, hPerm] at hmR
      have hpos : 0 < Nat.card (alternatingGroup (Fin m)) := Nat.card_pos
      nlinarith
    have hrange_eq : ψ₀.range = alternatingGroup (Fin m) :=
      index_two_subgroup_perm_eq_alt hm ψ₀.range hrange_idx
    let αhom : alternatingGroup (Fin m) →* alternatingGroup (Fin m) :=
      { toFun := fun g => ⟨ψ₀ g, by have hg : ψ₀ g ∈ ψ₀.range := ⟨g, rfl⟩; rwa [hrange_eq] at hg⟩
        map_one' := Subtype.ext (map_one ψ₀)
        map_mul' := fun g₁ g₂ => Subtype.ext (map_mul ψ₀ g₁ g₂) }
    let α : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m) :=
      MulEquiv.ofBijective αhom
        ⟨fun g₁ g₂ h => hψ₀_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          rw [← hrange_eq] at hy
          obtain ⟨g, rfl⟩ := hy
          exact ⟨g, rfl⟩⟩
    obtain ⟨σ, hσ⟩ := aut_alternating_eq_conj_ge_seven hm7 α
    let x₀ : Fin m := σ⁻¹ (e q0)
    refine ⟨x₀, Subgroup.ext fun g => ?_⟩
    rw [mem_altPointStab]
    have hψ_val : ψ₀ g = σ * g.1 * σ⁻¹ := hσ g
    rw [hmem_iff g]
    constructor
    · intro h1
      have h2 : (ψ₀ g) (e q0) = e q0 := by
        change (Equiv.permCongr e (φ g)) (e q0) = e q0
        rw [Equiv.permCongr_apply, e.symm_apply_apply]
        change e (g • q0) = e q0
        rw [h1]
      rw [hψ_val, Perm.mul_apply, Perm.mul_apply] at h2
      have h3 := congrArg (fun z : Fin m => σ⁻¹ z) h2
      rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] at h3
      exact h3
    · intro hx
      have h2 : (ψ₀ g) (e q0) = e q0 := by
        rw [hψ_val, Perm.mul_apply, Perm.mul_apply]
        rw [show σ⁻¹ (e q0) = x₀ from rfl, hx, show x₀ = σ⁻¹ (e q0) from rfl,
          Perm.inv_def, Equiv.apply_symm_apply]
      have h3 : Equiv.permCongr e (φ g) (e q0) = e q0 := h2
      rw [Equiv.permCongr_apply, e.symm_apply_apply] at h3
      exact e.injective h3

end IndexFiveAndGeneral

end GaloisGroups.E2E.Primitive
