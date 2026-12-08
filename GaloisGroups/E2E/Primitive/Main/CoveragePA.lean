import GaloisGroups.E2E.Primitive.Main.CoverageAS
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Algebra
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PALargeOrderBranch

/-!
# Residual `PA` Coverage (`Main.CoveragePA`)

Reduces `ResidualPA` (`IsPAType (GalLab f ℓ)`, `n^{10} < |G|`, `¬ IsPAF1Comp f ℓ`,
`¬ IsCameronGroup (GalLab f ℓ)`) into:
* `PhaseB_PA_Classical.IsResidualPASmallComp f ℓ` (handled computably by `paResidualPASmallProg`:
  `|G| ≤ n^{10}`, non-standard almost-simple components such as `M₁₁ ≀ S_r` via
  `BurnessLiebeckShalev2009`, `A_6` components, `a = 2` `F1` components, `d ≤ 8` classical
  components, `m₀ ≤ 4` `PΩ^±_{2m₀}(2^f)` components, and `ClassicalSmallDimResidual`
  components); and
* `OpenPAResidual f ℓ`: the exact remaining `PA` frontier where `n^{10} < |G|`,
  `¬ IsResidualPASmallComp f ℓ`, and every `PA` decomposition either fails component orbital-graph
  primality or has a standard classical component (`IsClassicalSubspaceAction`) of order `> |Δ|^{10}`
  outside `ClassicalSmallDimResidual` (forced `9 ≤ d`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.Main

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

/-! ### Explicit open boundary for `ResidualPA` -/

/-- Exact open boundary for `ResidualPA`: `GalLab f ℓ` is of type `PA` with `n^{10} < |G|` and
`¬ IsResidualPASmallComp f ℓ`, and every `PA` product decomposition `Fin r → Δ` (`2 ≤ r`) either
has a non-prime component orbital graph or has a large (`|Hc| > |Δ|^{10}`) classical standard
component `IsClassicalSubspaceAction S p e d` outside `ClassicalSmallDimResidual` (forced `9 ≤ d`). -/
def OpenPAResidual (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsPAType (GalLab f ℓ) ∧
  f.natDegree ^ 10 < Nat.card (GalLab f ℓ) ∧
  ¬ IsResidualPASmallComp f ℓ ∧
  ∀ (Δ : Type) (_ : Fintype Δ) (_ : DecidableEq Δ) (r : ℕ) (H S : Subgroup (Perm Δ))
    (_ : 2 ≤ r) (_ : IsPreprimitive H Δ) (_ : IsAlmostSimple H)
    (_ : S ≤ H) (_ : (S.subgroupOf H).Normal) (_ : IsSimpleGroup S) (_ : ∃ x y : S, x * y ≠ y * x)
    (ι : Fin f.natDegree ≃ (Fin r → Δ)),
    let G' := (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom
    baseGroup S r ≤ G' → G' ≤ productGroup H r →
    (∀ i j : Fin r, ∃ g ∈ G', ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm Δ,
      (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j) →
    (∃ (c₀ : Fin r) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
      ¬ IsPrimeGraph (symOrbGraph (prodCompGroup G' c₀) x₀ y₀ hne)) ∨
    ∃ (c₀ : Fin r) (p e d : ℕ) (_ : Fact p.Prime),
      let Hc := prodCompGroup G' c₀
      let eΔ := Fintype.equivFin Δ
      let Hc' := Hc.map (Equiv.permCongrHom eΔ).toMonoidHom
      let S' := S.map (Equiv.permCongrHom eΔ).toMonoidHom
      1 ≤ e ∧ 2 ≤ d ∧ Fintype.card Δ ^ 10 < Nat.card Hc ∧
      IsClassicalSubspaceAction S p e d ∧
      ¬ ClassicalSmallDimResidual S' p e d ∧
      (IsMultiplyPretransitive Hc' (Fin (Fintype.card Δ)) 2 ∨
        IsF2LKSpaceGroup Hc' ∨ IsG3FlagGroup Hc' ∨
        IsF2P_G4 (Fintype.card Δ) Hc' ∨ IsF2Q_G5Group Hc')

/-! ### Component helpers for `IsPAType` -/

private theorem card_ge_five_of_nonabelian_simple {Δ : Type} [Fintype Δ]
    (hKohl60 : ∀ (T : Type) [Group T] [Finite T],
      IsSimpleGroup T → (∃ x y : T, x * y ≠ y * x) → 60 ≤ Nat.card T)
    {S : Subgroup (Perm Δ)} (hSsimp : IsSimpleGroup S) (hSnonab : ∃ x y : S, x * y ≠ y * x) :
    5 ≤ Fintype.card Δ := by
  have h60 : 60 ≤ Nat.card S := hKohl60 S hSsimp hSnonab
  have hS_le : Nat.card S ≤ Nat.factorial (Fintype.card Δ) := by
    calc Nat.card S ≤ Nat.card (Perm Δ) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.factorial (Fintype.card Δ) := by
          rw [Nat.card_perm, Nat.card_eq_fintype_card]
  by_contra hlt
  have h4 : Fintype.card Δ ≤ 4 := by omega
  have hfac : Nat.factorial (Fintype.card Δ) ≤ Nat.factorial 4 := Nat.factorial_le h4
  have h24 : Nat.factorial 4 = 24 := by decide
  omega

private theorem isPretransitive_of_normal_nonab {Δ : Type} {H S : Subgroup (Perm Δ)}
    (hprim : IsPreprimitive H Δ) (hSH : S ≤ H) (hSn : (S.subgroupOf H).Normal)
    (hSnonab : ∃ x y : S, x * y ≠ y * x) : IsPretransitive S Δ := by
  have hnt : S.subgroupOf H ≠ ⊥ := by
    intro hbot
    obtain ⟨x, y, hxy⟩ := hSnonab
    have hx : (⟨x.1, hSH x.2⟩ : H) ∈ S.subgroupOf H := x.2
    have hy : (⟨y.1, hSH y.2⟩ : H) ∈ S.subgroupOf H := y.2
    rw [hbot, Subgroup.mem_bot] at hx hy
    have hxy_eq : x = y := Subtype.ext ((congrArg Subtype.val hx).trans (congrArg Subtype.val hy).symm)
    exact hxy (by rw [hxy_eq])
  haveI : IsPreprimitive H Δ := hprim
  haveI : (S.subgroupOf H).Normal := hSn
  have htr := IsQuasiPreprimitive.isPretransitive_of_normal (G := H) (X := Δ)
    (N := S.subgroupOf H) fun hfix =>
    hnt (eq_bot_iff.2 fun a ha => Subgroup.mem_bot.2 <| Subtype.ext <| Equiv.ext fun x =>
      MulAction.mem_fixedPoints.mp (hfix ▸ Set.mem_univ x) ⟨a, ha⟩)
  exact ⟨fun a b => let ⟨⟨g, hg⟩, hgab⟩ := htr.exists_smul_eq a b; ⟨⟨g.1, hg⟩, hgab⟩⟩

private theorem simple_unique_socle_eq {Ω : Type*} {H S T : Subgroup (Perm Ω)}
    (hSH : S ≤ H) (hSn : (S.subgroupOf H).Normal) (hSsimp : IsSimpleGroup S)
    (hTH : T ≤ H) (hTn : (T.subgroupOf H).Normal) (hTsimp : IsSimpleGroup T)
    (hTnonab : ∃ x y : T, x * y ≠ y * x)
    (hcentT : Subgroup.centralizer (T : Set (Perm Ω)) ⊓ H = ⊥) :
    T = S := by
  have hT_ne : T ≠ ⊥ := by
    intro hbot
    obtain ⟨x, y, hxy⟩ := hTnonab
    have hx : x.1 = 1 := Subgroup.mem_bot.1 (hbot ▸ x.2)
    have hy : y.1 = 1 := Subgroup.mem_bot.1 (hbot ▸ y.2)
    exact hxy (Subtype.ext (by simp [hx, hy]))
  let interT : Subgroup T := (S ⊓ T).subgroupOf T
  have hinterT_norm : interT.Normal := ⟨fun ⟨n, hnT⟩ ⟨hnS, _⟩ ⟨t, htT⟩ => by
    refine ⟨?_, T.mul_mem (T.mul_mem htT hnT) (T.inv_mem htT)⟩
    have hc := hSn.conj_mem ⟨n, hSH hnS⟩ hnS ⟨t, hTH htT⟩
    simpa [Subgroup.mem_subgroupOf] using hc⟩
  have hT_le_S : T ≤ S := by
    rcases hTsimp.eq_bot_or_eq_top_of_normal interT with hbot | htop
    · exfalso
      have hdisj : S ⊓ T = ⊥ := eq_bot_iff.2 fun x ⟨hxS, hxT⟩ => by
        have hxI : (⟨x, hxT⟩ : T) ∈ interT := ⟨hxS, hxT⟩
        rw [hbot, Subgroup.mem_bot] at hxI
        exact congrArg Subtype.val hxI
      have hcomm : S ≤ Subgroup.centralizer (T : Set (Perm Ω)) := by
        intro s hs
        rw [Subgroup.mem_centralizer_iff]
        intro t ht
        have hst : t * s * t⁻¹ * s⁻¹ ∈ S ⊓ T := by
          refine ⟨S.mul_mem ?_ (S.inv_mem hs), ?_⟩
          · simpa [Subgroup.mem_subgroupOf] using hSn.conj_mem ⟨s, hSH hs⟩ hs ⟨t, hTH ht⟩
          · have hinv : s * t⁻¹ * s⁻¹ ∈ T := by
              simpa [Subgroup.mem_subgroupOf] using
                hTn.conj_mem ⟨t⁻¹, hTH (T.inv_mem ht)⟩ (T.inv_mem ht) ⟨s, hSH hs⟩
            simpa [mul_assoc] using T.mul_mem ht hinv
        rw [hdisj, Subgroup.mem_bot] at hst
        calc t * s = (t * s * t⁻¹ * s⁻¹) * (s * t) := by group
          _ = s * t := by rw [hst, one_mul]
      have hS_bot : S = ⊥ := eq_bot_iff.2 fun s hs => by
        have hmem : s ∈ Subgroup.centralizer (T : Set (Perm Ω)) ⊓ H := ⟨hcomm hs, hSH hs⟩
        rwa [hcentT, Subgroup.mem_bot] at hmem
      have : Nontrivial S := inferInstance
      obtain ⟨a, b, hab⟩ := exists_pair_ne S
      have ha : a.1 = 1 := Subgroup.mem_bot.1 (hS_bot ▸ a.2)
      have hb : b.1 = 1 := Subgroup.mem_bot.1 (hS_bot ▸ b.2)
      exact hab (Subtype.ext (ha.trans hb.symm))
    · intro t ht
      have hmem : (⟨t, ht⟩ : T) ∈ interT := htop.symm ▸ Subgroup.mem_top _
      exact hmem.1
  let interS : Subgroup S := (T ⊓ S).subgroupOf S
  have hinterS_norm : interS.Normal := ⟨fun ⟨n, hnS⟩ ⟨hnT, _⟩ ⟨s, hsS⟩ => by
    refine ⟨?_, S.mul_mem (S.mul_mem hsS hnS) (S.inv_mem hsS)⟩
    have hc := hTn.conj_mem ⟨n, hTH hnT⟩ hnT ⟨s, hSH hsS⟩
    simpa [Subgroup.mem_subgroupOf] using hc⟩
  rcases hSsimp.eq_bot_or_eq_top_of_normal interS with hbot | htop
  · exfalso
    apply hT_ne
    rw [eq_bot_iff]
    intro t ht
    have htI : (⟨t, hT_le_S ht⟩ : S) ∈ interS := ⟨ht, hT_le_S ht⟩
    rw [hbot, Subgroup.mem_bot] at htI
    exact congrArg Subtype.val htI
  · refine le_antisymm hT_le_S fun s hs => ?_
    have hsI : (⟨s, hs⟩ : S) ∈ interS := htop.symm ▸ Subgroup.mem_top _
    exact hsI.1

private theorem almostSimple_comp_of_pa {Δ : Type} [Nontrivial Δ]
    {H S : Subgroup (Perm Δ)} {r : ℕ}
    {G' : Subgroup (Perm (Fin r → Δ))} (hHAS : IsAlmostSimple H)
    (hSH : S ≤ H) (hSn : (S.subgroupOf H).Normal) (hSsimp : IsSimpleGroup S)
    (hSnonab : ∃ x y : S, x * y ≠ y * x)
    (hBase : baseGroup S r ≤ G') (hTop : G' ≤ productGroup H r) (c₀ : Fin r) :
    let Hc := prodCompGroup G' c₀
    S ≤ Hc ∧ Hc ≤ H ∧ (S.subgroupOf Hc).Normal ∧
      Subgroup.centralizer (S : Set (Perm Δ)) ⊓ H = ⊥ ∧ IsAlmostSimple Hc := by
  intro Hc
  have hS_Hc : S ≤ Hc := le_prodCompGroup_of_baseGroup_le hBase c₀
  have hHc_H : Hc ≤ H := prodCompGroup_le_of_le_productGroup hTop c₀
  have hSn_Hc : (S.subgroupOf Hc).Normal := ⟨fun ⟨n, _⟩ hn ⟨g, hg⟩ => by
    simpa [Subgroup.mem_subgroupOf] using hSn.conj_mem ⟨n, hSH hn⟩ hn ⟨g, hHc_H hg⟩⟩
  obtain ⟨T₀, hT₀H, hT₀n, hT₀simp, ⟨x, hx, y, hy, hxy⟩, hcentT₀⟩ := hHAS
  have hT₀_eq_S : T₀ = S :=
    simple_unique_socle_eq hSH hSn hSsimp hT₀H hT₀n hT₀simp ⟨⟨x, hx⟩, ⟨y, hy⟩, by
      intro h; exact hxy (congrArg Subtype.val h)⟩ hcentT₀
  have hcentH : Subgroup.centralizer (S : Set (Perm Δ)) ⊓ H = ⊥ := hT₀_eq_S ▸ hcentT₀
  have hcentHc : Subgroup.centralizer (S : Set (Perm Δ)) ⊓ Hc = ⊥ := by
    rw [eq_bot_iff]
    intro g ⟨hgC, hgHc⟩
    have : g ∈ Subgroup.centralizer (S : Set (Perm Δ)) ⊓ H := ⟨hgC, hHc_H hgHc⟩
    rwa [hcentH] at this
  exact ⟨hS_Hc, hHc_H, hSn_Hc, hcentH,
    ⟨S, hS_Hc, hSn_Hc, hSsimp, let ⟨a, b, hab⟩ := hSnonab; ⟨a.1, a.2, b.1, b.2, by
      intro h; exact hab (Subtype.ext h)⟩, hcentHc⟩⟩

/-! ### Small-dimension classical order bound (`≤ |Δ|^{10}`) -/

private theorem card_le_pow10_of_smallDim {m : ℕ} {Hc T : Subgroup (Perm (Fin m))}
    {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hm5 : 5 ≤ m)
    (hHc_le : Nat.card Hc ≤ Nat.card T * (24 * e * d))
    (hres : ClassicalSmallDimResidual T p e d) :
    Nat.card Hc ≤ m ^ 10 := by
  set q := p ^ e
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have he_le_q : e ≤ q := (Nat.lt_two_pow_self (n := e)).le.trans (Nat.pow_le_pow_left hp2 e)
  rcases hres with ⟨rfl, hT, hq4m⟩ | ⟨rfl, hT, hq4m⟩ | ⟨rfl, hT, hq2m⟩ | ⟨rfl, hT, hq6m⟩ |
      ⟨hd6, hdEv, hT, hqm⟩
  · have hHc_q : Nat.card Hc ≤ 48 * q ^ 4 := by
      calc Nat.card Hc ≤ Nat.card T * (24 * e * 2) := hHc_le
        _ ≤ q ^ 3 * (48 * q) := Nat.mul_le_mul hT (by nlinarith)
        _ = 48 * q ^ 4 := by ring
    have hq4_m : q ^ 4 ≤ 16 * m ^ 2 := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ ≤ (4 * m) ^ 2 := Nat.pow_le_pow_left hq4m 2
        _ = 16 * m ^ 2 := by ring
    have h768 : 768 ≤ m ^ 8 := by
      have hm8 : 5 ^ 8 ≤ m ^ 8 := Nat.pow_le_pow_left hm5 8
      omega
    calc Nat.card Hc ≤ 48 * q ^ 4 := hHc_q
      _ ≤ 48 * (16 * m ^ 2) := Nat.mul_le_mul_left 48 hq4_m
      _ = 768 * m ^ 2 := by ring
      _ ≤ m ^ 8 * m ^ 2 := Nat.mul_le_mul_right _ h768
      _ = m ^ 10 := by ring
  · have hHc_q : Nat.card Hc ≤ 72 * q ^ 5 := by
      calc Nat.card Hc ≤ Nat.card T * (24 * e * 3) := hHc_le
        _ ≤ q ^ 4 * (72 * q) := Nat.mul_le_mul hT (by nlinarith)
        _ = 72 * q ^ 5 := by ring
    have hsq : Nat.card Hc ^ 2 ≤ (m ^ 10) ^ 2 := by
      have hq10 : q ^ 10 ≤ (4 * m) ^ 5 := by
        calc q ^ 10 = (q ^ 2) ^ 5 := by ring
          _ ≤ (4 * m) ^ 5 := Nat.pow_le_pow_left hq4m 5
      have h72 : 72 ^ 2 * 4 ^ 5 ≤ m ^ 15 := by
        have hm15 : 5 ^ 15 ≤ m ^ 15 := Nat.pow_le_pow_left hm5 15
        omega
      calc Nat.card Hc ^ 2 ≤ (72 * q ^ 5) ^ 2 := Nat.pow_le_pow_left hHc_q 2
        _ = 72 ^ 2 * q ^ 10 := by ring
        _ ≤ 72 ^ 2 * (4 * m) ^ 5 := Nat.mul_le_mul_left _ hq10
        _ = (72 ^ 2 * 4 ^ 5) * m ^ 5 := by ring
        _ ≤ m ^ 15 * m ^ 5 := Nat.mul_le_mul_right _ h72
        _ = (m ^ 10) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hsq
  · have hHc_q : Nat.card Hc ≤ 96 * q ^ 11 := by
      calc Nat.card Hc ≤ Nat.card T * (24 * e * 4) := hHc_le
        _ ≤ q ^ 10 * (96 * q) := Nat.mul_le_mul hT (by nlinarith)
        _ = 96 * q ^ 11 := by ring
    have hcube : Nat.card Hc ^ 3 ≤ (m ^ 10) ^ 3 := by
      have hq33 : q ^ 33 ≤ (2 * m) ^ 11 := by
        calc q ^ 33 = (q ^ 3) ^ 11 := by ring
          _ ≤ (2 * m) ^ 11 := Nat.pow_le_pow_left hq2m 11
      have h96 : 96 ^ 3 * 2 ^ 11 ≤ m ^ 19 := by
        have hm19 : 5 ^ 19 ≤ m ^ 19 := Nat.pow_le_pow_left hm5 19
        omega
      calc Nat.card Hc ^ 3 ≤ (96 * q ^ 11) ^ 3 := Nat.pow_le_pow_left hHc_q 3
        _ = 96 ^ 3 * q ^ 33 := by ring
        _ ≤ 96 ^ 3 * (2 * m) ^ 11 := Nat.mul_le_mul_left _ hq33
        _ = (96 ^ 3 * 2 ^ 11) * m ^ 11 := by ring
        _ ≤ m ^ 19 * m ^ 11 := Nat.mul_le_mul_right _ h96
        _ = (m ^ 10) ^ 3 := by ring
    exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hcube
  · have hHc_q : Nat.card Hc ≤ 192 * q ^ 30 := by
      calc Nat.card Hc ≤ Nat.card T * (24 * e * 8) := hHc_le
        _ ≤ q ^ 28 * (192 * q) := Nat.mul_le_mul hT (by nlinarith)
        _ = 192 * q ^ 29 := by ring
        _ ≤ 192 * q ^ 30 := Nat.mul_le_mul_left 192 (Nat.pow_le_pow_right (by omega) (by omega))
    have hm64 : 64 ≤ m := by
      change q ^ 6 ≤ m at hq6m
      have h26 : (2 : ℕ) ^ 6 = 64 := by decide
      have hle : 2 ^ 6 ≤ q ^ 6 := Nat.pow_le_pow_left hq2 6
      rw [h26] at hle
      omega
    have hq30 : q ^ 30 ≤ m ^ 5 := by
      calc q ^ 30 = (q ^ 6) ^ 5 := by ring
        _ ≤ m ^ 5 := Nat.pow_le_pow_left hq6m 5
    have h192 : 192 ≤ m ^ 5 := by
      have : 64 ^ 5 ≤ m ^ 5 := Nat.pow_le_pow_left hm64 5
      omega
    calc Nat.card Hc ≤ 192 * q ^ 30 := hHc_q
      _ ≤ 192 * m ^ 5 := Nat.mul_le_mul_left 192 hq30
      _ ≤ m ^ 5 * m ^ 5 := Nat.mul_le_mul_right _ h192
      _ = m ^ 10 := by ring
  · obtain ⟨k, hk⟩ := hdEv
    have hd_eq : d = 2 * k := by omega
    have hk3 : 3 ≤ k := by omega
    have hk_half : d / 2 = k := by omega
    have hdd : d * (d - 1) / 2 = 2 * k * k - k := by
      rw [hd_eq]
      have hdiv : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
      rw [hdiv, Nat.mul_div_right _ (by omega)]
      zify [show 1 ≤ 2 * k by omega, show k ≤ 2 * k * k by nlinarith]
      ring
    rw [hk_half] at hqm
    change q ^ (k ^ 2) ≤ 4 * m at hqm
    rw [hdd] at hT
    have hm128 : 128 ≤ m := by
      have h9 : 9 ≤ k ^ 2 := by nlinarith
      have h1 : 2 ^ 9 ≤ 2 ^ (k ^ 2) := Nat.pow_le_pow_right (by decide) h9
      have h2 : 2 ^ (k ^ 2) ≤ q ^ (k ^ 2) := Nat.pow_le_pow_left hq2 (k ^ 2)
      have h512 : (2 : ℕ) ^ 9 = 512 := by decide
      rw [h512] at h1
      have h512q : 512 ≤ q ^ (k ^ 2) := h1.trans h2
      omega
    have hexp_le : 2 * k * k - k + 1 ≤ 2 * k ^ 2 := by
      zify [show k ≤ 2 * k * k by nlinarith]
      nlinarith
    have hk_le_4m : k ≤ 4 * m := by
      have h1 : k ≤ 2 ^ (k ^ 2) := (Nat.lt_two_pow_self (n := k)).le.trans
        (Nat.pow_le_pow_right (by decide) (by nlinarith))
      exact h1.trans ((Nat.pow_le_pow_left hq2 (k ^ 2)).trans hqm)
    have hq2k : q ^ (2 * k ^ 2) ≤ (4 * m) ^ 2 := by
      calc q ^ (2 * k ^ 2) = (q ^ (k ^ 2)) ^ 2 := by ring
        _ ≤ (4 * m) ^ 2 := Nat.pow_le_pow_left hqm 2
    have h3072 : 3072 ≤ m ^ 7 := by
      have : 128 ^ 7 ≤ m ^ 7 := Nat.pow_le_pow_left hm128 7
      omega
    calc Nat.card Hc ≤ Nat.card T * (24 * e * d) := hHc_le
      _ ≤ q ^ (2 * k * k - k) * (48 * k * q) := by
          refine Nat.mul_le_mul hT ?_
          rw [hd_eq]; nlinarith
      _ = 48 * k * q ^ (2 * k * k - k + 1) := by ring
      _ ≤ 48 * k * q ^ (2 * k ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_le)
      _ ≤ 48 * (4 * m) * (4 * m) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 48 hk_le_4m) hq2k
      _ = 3072 * m ^ 3 := by ring
      _ ≤ m ^ 7 * m ^ 3 := Nat.mul_le_mul_right _ h3072
      _ = m ^ 10 := by ring

/-! ### Extending `A_m` normalizer to `H` on `KSet` and `Equipartition` -/

private theorem perm_mem_range_of_normal_alt
    (hAut : AutAlternating) {m : ℕ} (hm5 : 5 ≤ m) (hm6 : m ≠ 6)
    {Δ₀ : Type*} (φ : Perm (Fin m) →* Perm Δ₀) (hφ : Function.Injective φ)
    (hStab : ∀ y₁ y₂ : Δ₀,
      (∀ a ∈ alternatingGroup (Fin m), φ a y₁ = y₁ → φ a y₂ = y₂) → y₁ = y₂)
    {h : Perm Δ₀}
    (hnorm : ∀ a ∈ alternatingGroup (Fin m),
      h * φ a * h⁻¹ ∈ (alternatingGroup (Fin m)).map φ ∧
      h⁻¹ * φ a * h ∈ (alternatingGroup (Fin m)).map φ) :
    h ∈ φ.range := by
  classical
  let A_im := (alternatingGroup (Fin m)).map φ
  let eA : alternatingGroup (Fin m) ≃* A_im :=
    MulEquiv.ofBijective ((φ.comp (alternatingGroup (Fin m)).subtype).codRestrict A_im
      fun a => ⟨a.1, a.2, rfl⟩)
      ⟨fun a b hab => Subtype.ext (hφ (congrArg Subtype.val hab)),
       fun ⟨_, a, ha, rfl⟩ => ⟨⟨a, ha⟩, rfl⟩⟩
  have heA_val : ∀ a : alternatingGroup (Fin m), (eA a).1 = φ a.1 := fun _ => rfl
  let α : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m) :=
    { toFun := fun a => eA.symm ⟨h * φ a.1 * h⁻¹, (hnorm a.1 a.2).1⟩
      invFun := fun b => eA.symm ⟨h⁻¹ * φ b.1 * h, (hnorm b.1 b.2).2⟩
      left_inv := fun a => by
        apply eA.injective
        apply Subtype.ext
        rw [eA.apply_symm_apply]
        change h⁻¹ * (eA (eA.symm ⟨h * φ a.1 * h⁻¹, (hnorm a.1 a.2).1⟩)).1 * h = φ a.1
        rw [eA.apply_symm_apply]
        group
      right_inv := fun b => by
        apply eA.injective
        apply Subtype.ext
        rw [eA.apply_symm_apply]
        change h * (eA (eA.symm ⟨h⁻¹ * φ b.1 * h, (hnorm b.1 b.2).2⟩)).1 * h⁻¹ = φ b.1
        rw [eA.apply_symm_apply]
        group
      map_mul' := fun a b => by
        apply eA.injective
        apply Subtype.ext
        rw [eA.apply_symm_apply, map_mul]
        change _ = (eA (eA.symm ⟨h * φ a.1 * h⁻¹, _⟩)).1 *
          (eA (eA.symm ⟨h * φ b.1 * h⁻¹, _⟩)).1
        rw [eA.apply_symm_apply, eA.apply_symm_apply]
        simp only [Subgroup.coe_mul, map_mul]
        group }
  obtain ⟨σ, hσ⟩ := hAut m hm5 hm6 α
  have hconj : ∀ a ∈ alternatingGroup (Fin m), h * φ a * h⁻¹ = φ (σ * a * σ⁻¹) := by
    intro a ha
    have h1 := congrArg φ (hσ ⟨a, ha⟩)
    have h2 : φ (α ⟨a, ha⟩).1 = (eA (α ⟨a, ha⟩)).1 := rfl
    have h3 : (eA (α ⟨a, ha⟩)).1 = h * φ a * h⁻¹ := by
      dsimp only [α, MulEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [eA.apply_symm_apply]
    simpa [h2, h3] using h1
  refine ⟨σ, Equiv.ext fun y => ?_⟩
  have heq := hStab y ((φ σ)⁻¹ (h y)) fun a ha hfix => by
    have hL : (h * φ a * h⁻¹) (h y) = h y := by
      change h (φ a (h⁻¹ (h y))) = h y
      simp [hfix]
    rw [hconj a ha, map_mul, map_mul, map_inv] at hL
    have hR := congrArg (fun x : Δ₀ => (φ σ)⁻¹ x) hL
    simpa [Perm.mul_apply] using hR
  exact (Perm.inv_eq_iff_eq.1 heq.symm).symm

private theorem kset_eq_of_same_alt_stab {m k : ℕ} (hm5 : 5 ≤ m) (hk1 : 1 ≤ k) (h2k : 2 * k < m)
    (y₁ y₂ : KSet m k)
    (h : ∀ a ∈ alternatingGroup (Fin m),
      ksetHom (Fin m) k a y₁ = y₁ → ksetHom (Fin m) k a y₂ = y₂) :
    y₁ = y₂ := by
  classical
  by_contra hne
  have hne1 : y₁.1 ≠ y₂.1 := fun heq => hne (Subtype.ext heq)
  have hnotSub : ¬ y₂.1 ⊆ y₁.1 := fun hsub =>
    hne1 (Finset.eq_of_subset_of_card_le hsub (by rw [y₁.2, y₂.2])).symm
  obtain ⟨j, hj2, hj1⟩ := Finset.not_subset.1 hnotSub
  let U : Finset (Fin m) := Finset.univ \ (y₁.1 ∪ y₂.1)
  have hU_card : 1 ≤ U.card := by
    have h12 : (y₁.1 ∪ y₂.1).card ≤ 2 * k := by
      calc (y₁.1 ∪ y₂.1).card ≤ y₁.1.card + y₂.1.card := Finset.card_union_le _ _
        _ = 2 * k := by rw [y₁.2, y₂.2]; ring
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) (y₁.1 ∪ y₂.1)
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hs
    change U.card + (y₁.1 ∪ y₂.1).card = m at hs
    omega
  by_cases hU2 : 2 ≤ U.card
  · obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.1 hU2
    have hjU : j ∉ U := fun hjU => (Finset.mem_sdiff.1 hjU).2 (Finset.mem_union_right _ hj2)
    have hju1 : j ≠ u₁ := fun heq => hjU (heq ▸ hu₁)
    have hju2 : j ≠ u₂ := fun heq => hjU (heq ▸ hu₂)
    have hu1_y1 : u₁ ∉ y₁.1 := fun hx => (Finset.mem_sdiff.1 hu₁).2 (Finset.mem_union_left _ hx)
    have hu2_y1 : u₂ ∉ y₁.1 := fun hx => (Finset.mem_sdiff.1 hu₂).2 (Finset.mem_union_left _ hx)
    have hu1_y2 : u₁ ∉ y₂.1 := fun hx => (Finset.mem_sdiff.1 hu₁).2 (Finset.mem_union_right _ hx)
    let σ : Perm (Fin m) := Equiv.swap j u₁ * Equiv.swap u₁ u₂
    have hσ_alt : σ ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap hju1, Equiv.Perm.sign_swap hu12]
      decide
    have hfix1 : ksetHom (Fin m) k σ y₁ = y₁ := by
      apply Subtype.ext
      ext x
      simp only [ksetHom_apply_val, Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨t, ht, htx⟩ => ?_, fun hx => ⟨x, hx, ?_⟩⟩
      · have ht_ne : t ≠ j ∧ t ≠ u₁ ∧ t ≠ u₂ :=
          ⟨fun h => hj1 (h ▸ ht), fun h => hu1_y1 (h ▸ ht), fun h => hu2_y1 (h ▸ ht)⟩
        have hσt : σ t = t := by simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, ht_ne.1, ht_ne.2.1, ht_ne.2.2]
        rwa [← htx, hσt]
      · have hx_ne : x ≠ j ∧ x ≠ u₁ ∧ x ≠ u₂ :=
          ⟨fun h => hj1 (h ▸ hx), fun h => hu1_y1 (h ▸ hx), fun h => hu2_y1 (h ▸ hx)⟩
        simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hx_ne.1, hx_ne.2.1, hx_ne.2.2]
    have hfix2 := h σ hσ_alt hfix1
    have hu1_mem : u₁ ∈ (ksetHom (Fin m) k σ y₂).1 := by
      simp only [ksetHom_apply_val, Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨j, hj2, ?_⟩
      simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hju1 hju2]
    rw [hfix2] at hu1_mem
    exact hu1_y2 hu1_mem
  · obtain ⟨u, hu⟩ := Finset.card_pos.1 hU_card
    have hdisj : Disjoint y₁.1 y₂.1 := by
      by_contra hnd
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.1 hnd
      have hcard_un : (y₁.1 ∪ y₂.1).card + 1 ≤ y₁.1.card + y₂.1.card := by
        have := Finset.card_union_add_card_inter y₁.1 y₂.1
        have hpos : 1 ≤ (y₁.1 ∩ y₂.1).card := Finset.card_pos.2 ⟨w, Finset.mem_inter.2 ⟨hw1, hw2⟩⟩
        omega
      have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) (y₁.1 ∪ y₂.1)
      rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hs
      change U.card + (y₁.1 ∪ y₂.1).card = m at hs
      rw [y₁.2, y₂.2] at hcard_un
      omega
    have hk2 : 2 ≤ k := by
      have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) (y₁.1 ∪ y₂.1)
      rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hs
      change U.card + (y₁.1 ∪ y₂.1).card = m at hs
      have h12 : (y₁.1 ∪ y₂.1).card ≤ 2 * k := by
        calc (y₁.1 ∪ y₂.1).card ≤ y₁.1.card + y₂.1.card := Finset.card_union_le _ _
          _ = 2 * k := by rw [y₁.2, y₂.2]; ring
      omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.1 (by rw [y₂.2]; omega : 1 < y₂.1.card)
    have hu_y1 : u ∉ y₁.1 := fun hx => (Finset.mem_sdiff.1 hu).2 (Finset.mem_union_left _ hx)
    have hu_y2 : u ∉ y₂.1 := fun hx => (Finset.mem_sdiff.1 hu).2 (Finset.mem_union_right _ hx)
    have hj1_y1 : j₁ ∉ y₁.1 := Finset.disjoint_right.1 hdisj hj₁
    have hj2_y1 : j₂ ∉ y₁.1 := Finset.disjoint_right.1 hdisj hj₂
    have hj1u : j₁ ≠ u := fun h => hu_y2 (h ▸ hj₁)
    have hj2u : j₂ ≠ u := fun h => hu_y2 (h ▸ hj₂)
    let σ : Perm (Fin m) := Equiv.swap j₁ j₂ * Equiv.swap j₂ u
    have hσ_alt : σ ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap hj12, Equiv.Perm.sign_swap hj2u]
      decide
    have hfix1 : ksetHom (Fin m) k σ y₁ = y₁ := by
      apply Subtype.ext
      ext x
      simp only [ksetHom_apply_val, Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨t, ht, htx⟩ => ?_, fun hx => ⟨x, hx, ?_⟩⟩
      · have ht_ne : t ≠ j₁ ∧ t ≠ j₂ ∧ t ≠ u :=
          ⟨fun h => hj1_y1 (h ▸ ht), fun h => hj2_y1 (h ▸ ht), fun h => hu_y1 (h ▸ ht)⟩
        have hσt : σ t = t := by simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, ht_ne.1, ht_ne.2.1, ht_ne.2.2]
        rwa [← htx, hσt]
      · have hx_ne : x ≠ j₁ ∧ x ≠ j₂ ∧ x ≠ u :=
          ⟨fun h => hj1_y1 (h ▸ hx), fun h => hj2_y1 (h ▸ hx), fun h => hu_y1 (h ▸ hx)⟩
        simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hx_ne.1, hx_ne.2.1, hx_ne.2.2]
    have hfix2 := h σ hσ_alt hfix1
    have hu_mem : u ∈ (ksetHom (Fin m) k σ y₂).1 := by
      simp only [ksetHom_apply_val, Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨j₂, hj₂, ?_⟩
      simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj1u.symm hj2u.symm]
    rw [hfix2] at hu_mem
    exact hu_y2 hu_mem

private theorem equipartition_eq_of_same_alt_stab {a b : ℕ} (ha : 3 ≤ a) (_hb : 2 ≤ b)
    (P₁ P₂ : Equipartition a b (a * b))
    (h : ∀ σ ∈ alternatingGroup (Fin (a * b)),
      partActHom a b (a * b) σ P₁ = P₁ → partActHom a b (a * b) σ P₂ = P₂) :
    P₁ = P₂ := by
  classical
  by_contra hne
  have hne1 : P₁.1 ≠ P₂.1 := fun heq => hne (Subtype.ext heq)
  obtain ⟨hcard1, hsz1, hdisj1, hcov1⟩ := P₁.2
  obtain ⟨hcard2, hsz2, hdisj2, hcov2⟩ := P₂.2
  have hnotSub : ¬ P₁.1 ⊆ P₂.1 := fun hsub =>
    hne1 (Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcard2]))
  obtain ⟨B, hBP1, hBnP2⟩ := Finset.not_subset.1 hnotSub
  have hB_card : B.card = a := hsz1 B hBP1
  obtain ⟨x, hxB⟩ := Finset.card_pos.1 (by omega : 0 < B.card)
  have hx_cov : x ∈ P₂.1.sup id := by rw [hcov2]; exact Finset.mem_univ x
  obtain ⟨B₁, hB1P2, hxB1⟩ := Finset.mem_sup.1 hx_cov
  have hB1_card : B₁.card = a := hsz2 B₁ hB1P2
  have hBB1 : B ≠ B₁ := fun heq => hBnP2 (heq ▸ hB1P2)
  have hnotB : ¬ B ⊆ B₁ := fun hsub =>
    hBB1 (Finset.eq_of_subset_of_card_le hsub (by rw [hB_card, hB1_card]))
  obtain ⟨y, hyB, hyB1⟩ := Finset.not_subset.1 hnotB
  have hxy : x ≠ y := fun heq => hyB1 (heq ▸ hxB1)
  have hB_sdiff : (B \ {x, y}).Nonempty := by
    rw [← Finset.card_pos]
    have hle : (B \ {x, y}).card + ({x, y} : Finset (Fin (a * b))).card ≥ B.card := by
      have := Finset.card_sdiff_add_card_inter B ({x, y} : Finset (Fin (a * b)))
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := B) (s₂ := ({x, y} : Finset _)))
      omega
    have hc2 : ({x, y} : Finset (Fin (a * b))).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨z, hz⟩ := hB_sdiff
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  obtain ⟨hzB, hzx, hzy⟩ := hz
  have hxz : x ≠ z := Ne.symm hzx
  have hyz : y ≠ z := Ne.symm hzy
  let σ : Perm (Fin (a * b)) := Equiv.swap x y * Equiv.swap y z
  have hσ_alt : σ ∈ alternatingGroup (Fin (a * b)) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hyz]
    decide
  have hσ_fixB : B.map σ.toEmbedding = B := by
    ext t
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨u, huB, hut⟩ => ?_, fun htB => ⟨σ⁻¹ t, ?_, by simp⟩⟩
    · by_cases hux : u = x
      · have hσx : σ x = y := by
          dsimp only [σ]
          rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left]
        rwa [← hut, hux, hσx]
      · by_cases huy : u = y
        · have hσy : σ y = z := by
            dsimp only [σ]
            rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
          rwa [← hut, huy, hσy]
        · by_cases huz : u = z
          · have hσz : σ z = x := by simp [σ, Perm.mul_apply]
            rwa [← hut, huz, hσz]
          · have : σ u = u := by
              simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huy huz,
                Equiv.swap_apply_of_ne_of_ne hux huy]
            rwa [← hut, this]
    · by_cases htx : t = x
      · have hσix : σ⁻¹ x = z := by
          rw [Perm.inv_eq_iff_eq]
          simp [σ, Perm.mul_apply]
        rwa [htx, hσix]
      · by_cases hty : t = y
        · have hσiy : σ⁻¹ y = x := by
            rw [Perm.inv_eq_iff_eq]
            simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxz]
          rwa [hty, hσiy]
        · by_cases htz : t = z
          · have hσiz : σ⁻¹ z = y := by
              rw [Perm.inv_eq_iff_eq]
              simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
            rwa [htz, hσiz]
          · have : σ⁻¹ t = t := by
              rw [Perm.inv_eq_iff_eq]
              simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hty htz,
                Equiv.swap_apply_of_ne_of_ne htx hty]
            rwa [this]
  have hfix1 : partActHom a b (a * b) σ P₁ = P₁ := by
    apply Subtype.ext
    ext B₀
    change B₀ ∈ (partAct σ P₁).1 ↔ B₀ ∈ P₁.1
    rw [partAct_swap_mem_iff]
    have hfix_ne : ∀ B₁' ∈ P₁.1, B₁' ≠ B → B₁'.map σ.toEmbedding = B₁' := by
      intro B₁' hB1' hne
      have hdisjB1 := hdisj1 B₁' hB1' B hBP1 hne
      have hσ_fix : ∀ w ∈ B₁', σ w = w := fun w hw => by
        have hwx : w ≠ x := fun h => Finset.disjoint_left.1 hdisjB1 hw (h ▸ hxB)
        have hwy : w ≠ y := fun h => Finset.disjoint_left.1 hdisjB1 hw (h ▸ hyB)
        have hwz : w ≠ z := fun h => Finset.disjoint_left.1 hdisjB1 hw (h ▸ hzB)
        simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwy hwz,
          Equiv.swap_apply_of_ne_of_ne hwx hwy]
      ext t; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨u, hu, hut⟩ => by rwa [← hut, hσ_fix u hu], fun ht => ⟨t, ht, hσ_fix t ht⟩⟩
    refine ⟨fun ⟨B', hB'P1, hB'⟩ => ?_, fun hB0 => ?_⟩
    · by_cases hB'B : B' = B
      · rw [hB'B] at hB' hB'P1; rw [hB', hσ_fixB]; exact hBP1
      · rwa [hB', hfix_ne B' hB'P1 hB'B]
    · by_cases hB0B : B₀ = B
      · rw [hB0B]; exact ⟨B, hBP1, hσ_fixB.symm⟩
      · exact ⟨B₀, hB0, (hfix_ne B₀ hB0 hB0B).symm⟩
  have hfix2 := h σ hσ_alt hfix1
  have hB1_sdiff : (B₁ \ {x, z}).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter B₁ ({x, z} : Finset (Fin (a * b)))
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := B₁) (s₂ := ({x, z} : Finset _)))
    have : ({x, z} : Finset (Fin (a * b))).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨w, hw⟩ := hB1_sdiff
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwB1, hwx, hwz⟩ := hw
  have hwy : w ≠ y := fun h => hyB1 (h ▸ hwB1)
  have hσw : σ w = w := by
    simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwy hwz,
      Equiv.swap_apply_of_ne_of_ne hwx hwy]
  have hB1m_P2 : B₁.map σ.toEmbedding ∈ P₂.1 := by
    rw [← hfix2]
    change B₁.map σ.toEmbedding ∈ (partAct σ P₂).1
    rw [partAct_swap_mem_iff]
    exact ⟨B₁, hB1P2, rfl⟩
  have hw_m : w ∈ B₁.map σ.toEmbedding := Finset.mem_map.2 ⟨w, hwB1, hσw⟩
  have hB1_eq : B₁.map σ.toEmbedding = B₁ := by
    by_contra hneB1
    exact Finset.disjoint_left.1 (hdisj2 _ hB1m_P2 _ hB1P2 hneB1) hw_m hwB1
  have hy_mem : y ∈ B₁.map σ.toEmbedding := by
    refine Finset.mem_map.2 ⟨x, hxB1, ?_⟩
    simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxz]
  rw [hB1_eq] at hy_mem
  exact hyB1 hy_mem

/-! ### Alternating-type elimination helpers for `ResidualPA` -/

private theorem ksetHom_one_surjective (n : ℕ) :
    Function.Surjective (ksetHom (Fin n) 1) := by
  intro π
  let sgn : Fin n → KSet n 1 := fun i => ⟨{i}, Finset.card_singleton i⟩
  have hex : ∀ i : Fin n, ∃ j : Fin n, π (sgn i) = sgn j := fun i => by
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (π (sgn i)).2
    exact ⟨j, Subtype.ext hj⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := fun i₁ i₂ h => by
    have h1 : π (sgn i₁) = π (sgn i₂) := (hf i₁).trans (h ▸ (hf i₂).symm)
    have h2 : sgn i₁ = sgn i₂ := π.injective h1
    have h3 : ({i₁} : Finset (Fin n)) = {i₂} := congrArg Subtype.val h2
    exact Finset.singleton_injective h3
  let σ : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
  refine ⟨σ, Equiv.ext fun A => Subtype.ext ?_⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 A.2
  have hA : A = sgn i := Subtype.ext hi
  rw [hA]
  have hσi : σ i = f i := rfl
  calc (ksetHom (Fin n) 1 σ (sgn i)).1 = ({i} : Finset (Fin n)).map σ.toEmbedding := rfl
    _ = {f i} := by simp [σ, hσi]
    _ = (sgn (f i)).1 := rfl
    _ = (π (sgn i)).1 := congrArg Subtype.val (hf i).symm

private theorem isSimple_alternating_map {m : ℕ} (hm5 : 5 ≤ m) {Δ₀ : Type*} [Finite Δ₀]
    (φ : Perm (Fin m) →* Perm Δ₀) (hφ : Function.Injective φ) :
    IsSimpleGroup ((alternatingGroup (Fin m)).map φ) := by
  have : IsSimpleGroup (alternatingGroup (Fin m)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hm5)
  let e : alternatingGroup (Fin m) ≃* (alternatingGroup (Fin m)).map φ :=
    MulEquiv.ofBijective
      ((φ.comp (alternatingGroup (Fin m)).subtype).codRestrict
        ((alternatingGroup (Fin m)).map φ) fun a => ⟨a.1, a.2, rfl⟩)
      ⟨fun a b h => Subtype.ext (hφ (congrArg Subtype.val h)), fun ⟨_, a, ha, rfl⟩ => ⟨⟨a, ha⟩, rfl⟩⟩
  exact MulEquiv.isSimpleGroup e.symm

private theorem eq_alt_map_of_normal_in_range {m : ℕ} (hm5 : 5 ≤ m) {Δ₀ : Type*} [Fintype Δ₀]
    (φ : Perm (Fin m) →* Perm Δ₀) (hφ : Function.Injective φ)
    {Hc T : Subgroup (Perm Δ₀)}
    (hA_Hc : (alternatingGroup (Fin m)).map φ ≤ Hc)
    (hHc_range : Hc ≤ φ.range)
    (hT_Hc : T ≤ Hc) (hTn : (T.subgroupOf Hc).Normal)
    (hTsimp : IsSimpleGroup T) (hTnonab : ∃ x y : T, x * y ≠ y * x) :
    T = (alternatingGroup (Fin m)).map φ := by
  let A := (alternatingGroup (Fin m)).map φ
  have hAn : (A.subgroupOf Hc).Normal := ⟨fun ⟨a, haHc⟩ ha ⟨h, hhHc⟩ => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    obtain ⟨x, hxA, rfl⟩ := ha
    obtain ⟨σ, rfl⟩ := hHc_range hhHc
    refine ⟨σ * x * σ⁻¹, (alternatingGroup.normal (α := Fin m)).conj_mem x hxA σ, ?_⟩
    change φ (σ * x * σ⁻¹) = φ σ * φ x * (φ σ)⁻¹
    simp [map_mul, map_inv]⟩
  have hAsimp : IsSimpleGroup A := isSimple_alternating_map hm5 φ hφ
  let interT : Subgroup T := (A ⊓ T).subgroupOf T
  have hinterT : interT.Normal := ⟨fun ⟨n, hnT⟩ ⟨hnA, _⟩ ⟨t, htT⟩ => by
    refine ⟨?_, T.mul_mem (T.mul_mem htT hnT) (T.inv_mem htT)⟩
    simpa [Subgroup.mem_subgroupOf] using hAn.conj_mem ⟨n, hT_Hc hnT⟩ hnA ⟨t, hT_Hc htT⟩⟩
  have hA_le_T : A ≤ T := by
    rcases hTsimp.eq_bot_or_eq_top_of_normal interT with hbot | htop
    · exfalso
      have hdisj : A ⊓ T = ⊥ := eq_bot_iff.2 fun x ⟨hxA, hxT⟩ => by
        have hxI : (⟨x, hxT⟩ : T) ∈ interT := ⟨hxA, hxT⟩
        rw [hbot, Subgroup.mem_bot] at hxI
        exact congrArg Subtype.val hxI
      let eR : Perm (Fin m) ≃* φ.range :=
        MulEquiv.ofBijective φ.rangeRestrict
          ⟨fun _ _ h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
      let sgnT : T →* ℤˣ :=
        Equiv.Perm.sign.comp (eR.symm.toMonoidHom.comp (Subgroup.inclusion (hT_Hc.trans hHc_range)))
      have hsgn_inj : Function.Injective sgnT := (injective_iff_map_eq_one sgnT).2 fun x hx => by
        have hx' : Equiv.Perm.sign (eR.symm ⟨x.1, hHc_range (hT_Hc x.2)⟩) = 1 := hx
        have hmemA : x.1 ∈ A := by
          refine ⟨eR.symm ⟨x.1, hHc_range (hT_Hc x.2)⟩, Equiv.Perm.mem_alternatingGroup.2 hx', ?_⟩
          exact congrArg Subtype.val (eR.apply_symm_apply ⟨x.1, hHc_range (hT_Hc x.2)⟩)
        have hbotx : x.1 ∈ (⊥ : Subgroup (Perm Δ₀)) := hdisj ▸ ⟨hmemA, x.2⟩
        exact Subtype.ext (Subgroup.mem_bot.1 hbotx)
      obtain ⟨x, y, hxy⟩ := hTnonab
      exact hxy (hsgn_inj (by rw [map_mul, map_mul, mul_comm]))
    · have hT_le_A : T ≤ A := fun t ht => by
        have htI : (⟨t, ht⟩ : T) ∈ interT := htop.symm ▸ Subgroup.mem_top _
        exact htI.1
      have hTn_A : (T.subgroupOf A).Normal := ⟨fun ⟨n, _⟩ hn ⟨a, haA⟩ => by
        simpa [Subgroup.mem_subgroupOf] using hTn.conj_mem ⟨n, hT_Hc hn⟩ hn ⟨a, hA_Hc haA⟩⟩
      have hT_ne_A : T.subgroupOf A ≠ ⊥ := fun hbot => by
        obtain ⟨x, y, hxy⟩ := hTnonab
        have hxA : (⟨x.1, hT_le_A x.2⟩ : A) ∈ (⊥ : Subgroup A) := hbot ▸ x.2
        have hyA : (⟨y.1, hT_le_A y.2⟩ : A) ∈ (⊥ : Subgroup A) := hbot ▸ y.2
        rw [Subgroup.mem_bot] at hxA hyA
        have hxy_eq : x = y := Subtype.ext ((congrArg Subtype.val hxA).trans (congrArg Subtype.val hyA).symm)
        exact hxy (by rw [hxy_eq])
      rcases hAsimp.eq_bot_or_eq_top_of_normal (T.subgroupOf A) with hbotA | htopA
      · exact absurd hbotA hT_ne_A
      · intro a haA
        have haT : (⟨a, haA⟩ : A) ∈ T.subgroupOf A := htopA.symm ▸ Subgroup.mem_top _
        exact haT
  have hAn_T : (A.subgroupOf T).Normal := ⟨fun ⟨n, _⟩ hn ⟨t, htT⟩ => by
    simpa [Subgroup.mem_subgroupOf] using hAn.conj_mem ⟨n, hT_Hc (hA_le_T hn)⟩ hn ⟨t, hT_Hc htT⟩⟩
  have hA_ne : A.subgroupOf T ≠ ⊥ := fun hbot => by
    obtain ⟨a₁, a₂, ha12⟩ := alternatingGroup_nonabelian (k := m) (by omega)
    have hx : φ a₁.1 ∈ A := ⟨a₁.1, a₁.2, rfl⟩
    have hy : φ a₂.1 ∈ A := ⟨a₂.1, a₂.2, rfl⟩
    have hxB : (⟨φ a₁.1, hA_le_T hx⟩ : T) ∈ (⊥ : Subgroup T) := hbot ▸ hx
    have hyB : (⟨φ a₂.1, hA_le_T hy⟩ : T) ∈ (⊥ : Subgroup T) := hbot ▸ hy
    rw [Subgroup.mem_bot] at hxB hyB
    have ha_eq : a₁ = a₂ := Subtype.ext (hφ ((congrArg Subtype.val hxB).trans (congrArg Subtype.val hyB).symm))
    exact ha12 (by rw [ha_eq])
  rcases hTsimp.eq_bot_or_eq_top_of_normal (A.subgroupOf T) with hbot | htop
  · exact absurd hbot hA_ne
  · refine le_antisymm (fun t ht => ?_) hA_le_T
    have htA : (⟨t, ht⟩ : T) ∈ A.subgroupOf T := htop.symm ▸ Subgroup.mem_top _
    exact htA

private theorem card_le_factorial_of_iso_alt_pa {Ω : Type} [Finite Ω]
    (Hc T : Subgroup (Perm Ω))
    (hTHc : T ≤ Hc) (hTn : (T.subgroupOf Hc).Normal)
    (hcent : Subgroup.centralizer (T : Set (Perm Ω)) ⊓ Hc = ⊥)
    {m : ℕ} (hm5 : 5 ≤ m) (hm6 : m ≠ 6)
    (φ : T ≃* alternatingGroup (Fin m)) (hAut : AutAlternating) :
    Nat.card Hc ≤ Nat.factorial m := by
  classical
  have : Finite (MulAut T) :=
    Finite.of_injective (fun α : MulAut T => (α : T → T)) DFunLike.coe_injective
  have : Finite (MulAut (alternatingGroup (Fin m))) :=
    Finite.of_injective (fun α : MulAut (alternatingGroup (Fin m)) => (α : _ → _))
      DFunLike.coe_injective
  let conjHc : Hc →* MulAut T :=
    { toFun := fun g =>
        { toFun := fun t => ⟨g.1 * t.1 * g.1⁻¹,
            by simpa [Subgroup.mem_subgroupOf] using hTn.conj_mem ⟨t.1, hTHc t.2⟩ t.2 g⟩
          invFun := fun t => ⟨g.1⁻¹ * t.1 * g.1,
            by simpa [Subgroup.mem_subgroupOf] using hTn.conj_mem ⟨t.1, hTHc t.2⟩ t.2 g⁻¹⟩
          left_inv := fun _ => Subtype.ext (by group)
          right_inv := fun _ => Subtype.ext (by group)
          map_mul' := fun _ _ => Subtype.ext (by simp [mul_assoc]) }
      map_one' := MulEquiv.ext fun _ => Subtype.ext (by simp)
      map_mul' := fun _ _ => MulEquiv.ext fun _ => Subtype.ext (by simp [mul_assoc]) }
  have hconj_inj : Function.Injective conjHc := (injective_iff_map_eq_one conjHc).2 fun g hg => by
    have hg_c : g.1 ∈ Subgroup.centralizer (T : Set (Perm Ω)) := by
      rw [Subgroup.mem_centralizer_iff]
      intro t ht
      have h1 : g.1 * t * g.1⁻¹ = t :=
        congrArg (fun α : MulAut T => (α ⟨t, ht⟩).1) hg
      calc t * g.1 = (g.1 * t * g.1⁻¹) * g.1 := by rw [h1]
        _ = g.1 * t := by group
    have hmem : g.1 ∈ Subgroup.centralizer (T : Set (Perm Ω)) ⊓ Hc := ⟨hg_c, g.2⟩
    rw [hcent, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  let mapAut : MulAut T → MulAut (alternatingGroup (Fin m)) := fun α =>
    φ.symm.trans (α.trans φ)
  have hmap_inj : Function.Injective mapAut := fun α₁ α₂ h => by
    apply MulEquiv.ext; intro t
    have ht := congrArg (fun β : MulAut (alternatingGroup (Fin m)) => φ.symm (β (φ t))) h
    simpa [mapAut] using ht
  let conjAlt : Perm (Fin m) →* MulAut (alternatingGroup (Fin m)) :=
    { toFun := fun σ =>
        { toFun := fun x => ⟨σ * x.1 * σ⁻¹,
            (alternatingGroup.normal (α := Fin m)).conj_mem x.1 x.2 σ⟩
          invFun := fun x => ⟨σ⁻¹ * x.1 * σ,
            (alternatingGroup.normal (α := Fin m)).conj_mem x.1 x.2 σ⁻¹⟩
          left_inv := fun _ => Subtype.ext (by group)
          right_inv := fun _ => Subtype.ext (by group)
          map_mul' := fun _ _ => Subtype.ext (by simp [mul_assoc]) }
      map_one' := MulEquiv.ext fun _ => Subtype.ext (by simp)
      map_mul' := fun _ _ => MulEquiv.ext fun _ => Subtype.ext (by simp [mul_assoc]) }
  have hsurj : Function.Surjective conjAlt := fun ψ => by
    obtain ⟨σ, hσ⟩ := hAut m hm5 hm6 ψ
    exact ⟨σ, MulEquiv.ext fun x => Subtype.ext (hσ x).symm⟩
  calc Nat.card Hc ≤ Nat.card (MulAut T) := Nat.card_le_card_of_injective conjHc hconj_inj
    _ ≤ Nat.card (MulAut (alternatingGroup (Fin m))) := Nat.card_le_card_of_injective mapAut hmap_inj
    _ ≤ Nat.card (Perm (Fin m)) := Nat.card_le_card_of_surjective conjAlt hsurj
    _ = Nat.factorial m := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private theorem isClassicalSubspaceAction_map {Δ : Type} [Fintype Δ]
    (eΔ : Δ ≃ Fin (Fintype.card Δ))
    {T : Subgroup (Perm Δ)} {p e d : ℕ} [Fact p.Prime]
    (h : IsClassicalSubspaceAction T p e d) :
    IsClassicalSubspaceAction (T.map (Equiv.permCongrHom eΔ).toMonoidHom) p e d := by
  obtain ⟨T_mat, hTmat, ψ, hψ, x₀, hx₀⟩ := h
  let T' := T.map (Equiv.permCongrHom eΔ).toMonoidHom
  let eT : T ≃* T' := Subgroup.equivMapOfInjective T (Equiv.permCongrHom eΔ).toMonoidHom
    (Equiv.permCongrHom eΔ).injective
  refine ⟨T_mat, hTmat, eT.toMonoidHom.comp ψ, eT.surjective.comp hψ, eΔ x₀, ?_⟩
  have hfix : ∀ (g : T_mat), ((eT.toMonoidHom.comp ψ g : T') : Perm (Fin (Fintype.card Δ))) (eΔ x₀) = eΔ x₀ ↔
      ((ψ g : T) : Perm Δ) x₀ = x₀ := fun g => by
    change eΔ ((ψ g : Perm Δ) (eΔ.symm (eΔ x₀))) = eΔ x₀ ↔ _
    rw [eΔ.symm_apply_apply, eΔ.injective.eq_iff]
  rcases hx₀ with ⟨U₀, hU0b, hU0t, hU0⟩ | ⟨U₁, U₂, h1b, h1t, h2b, h2t, hU12⟩ |
      ⟨hp2, Q₀, hQ0, hQ0iff⟩
  · exact Or.inl ⟨U₀, hU0b, hU0t, fun g => (hfix g).trans (hU0 g)⟩
  · exact Or.inr (Or.inl ⟨U₁, U₂, h1b, h1t, h2b, h2t, fun g => (hfix g).trans (hU12 g)⟩)
  · exact Or.inr (Or.inr ⟨hp2, Q₀, hQ0, fun L hL => (hfix ⟨L.toEquiv, hL⟩).trans (hQ0iff L hL)⟩)

private theorem normal_map_permCongr {α β : Type*} (e : α ≃ β)
    {H S : Subgroup (Perm α)} (hSH : S ≤ H) (hSn : (S.subgroupOf H).Normal) :
    ((S.map (permCongrHom e).toMonoidHom).subgroupOf
      (H.map (permCongrHom e).toMonoidHom)).Normal :=
  ⟨fun n' hns g' => by
    rw [Subgroup.mem_subgroupOf] at hns ⊢
    obtain ⟨t, ht, hteq⟩ := hns
    obtain ⟨g, hg, hgeq⟩ := g'.2
    have hc : g * t * g⁻¹ ∈ S := by
      simpa [Subgroup.mem_subgroupOf] using hSn.conj_mem ⟨t, hSH ht⟩ ht ⟨g, hg⟩
    refine ⟨g * t * g⁻¹, hc, ?_⟩
    change (permCongrHom e).toMonoidHom (g * t * g⁻¹) = g'.1 * n'.1 * g'.1⁻¹
    rw [map_mul, map_mul, map_inv, hgeq, hteq]⟩

private theorem nonab_map_permCongr {α β : Type*} (e : α ≃ β)
    {S : Subgroup (Perm α)} (hnonab : ∃ x y : S, x * y ≠ y * x) :
    ∃ x y : S.map (permCongrHom e).toMonoidHom, x * y ≠ y * x := by
  obtain ⟨x, y, hxy⟩ := hnonab
  let φ := Subgroup.equivMapOfInjective S (permCongrHom e).toMonoidHom (permCongrHom e).injective
  exact ⟨φ x, φ y, fun h => hxy (φ.injective (by rw [map_mul, map_mul]; exact h))⟩

/-! ### Main `ResidualPA` theorem -/

/-- **Main `ResidualPA` reduction theorem**: any primitive `IsPAType` Galois group outside
`IsCameronGroup` and `IsPAF1Comp` either lies in `IsResidualPASmallComp` (handled computably by
`paResidualPASmallProg`) or lies in the explicit large-classical / non-prime component boundary
`OpenPAResidual`. -/
theorem residualPA_covered_or_open
    (hAut : AutAlternating)
    (hOutLe : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T →
      (∃ x y : T, x * y ≠ y * x) → Nat.card (MulAut T ⧸ innAut T) ≤ Nat.card T)
    (hPrimLit : PrimitiveLiterature)
    (hAltMax : AlternatingMaximalNonPrim)
    (hClAut : ClassicalAutOutBound)
    (hClSub : ClassicalMaximalSubspaceAction)
    {f : ℤ[X]} {ℓ : Labelling f}
    (hprim : IsPrimitiveGal f)
    (hPA : IsPAType (GalLab f ℓ))
    (hn10 : f.natDegree ^ 10 < Nat.card (GalLab f ℓ))
    (hnotCam : ¬ IsCameronGroup (GalLab f ℓ))
    (hnotF1 : ¬ IsPAF1Comp f ℓ) :
    IsResidualPASmallComp f ℓ ∨ OpenPAResidual f ℓ := by
  classical
  by_cases hsmall : IsResidualPASmallComp f ℓ
  · exact Or.inl hsmall
  refine Or.inr ⟨hPA, hn10, hsmall, ?_⟩
  intro Δ _ _ r H S hr2 hHprim hHAS hSH hSn hSsimp hSnonab ι G' hBase hTop hTrans
  by_cases hprime : ∀ (c₀ : Fin r) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
      IsPrimeGraph (symOrbGraph (prodCompGroup G' c₀) x₀ y₀ hne)
  · right
    let c₀ : Fin r := ⟨0, by omega⟩
    let Hc := prodCompGroup G' c₀
    have hΔ5 : 5 ≤ Fintype.card Δ :=
      card_ge_five_of_nonabelian_simple (fun T _ _ hT hN => (hPrimLit.kohl T hT hN).1) hSsimp hSnonab
    have hΔnt : Nontrivial Δ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have hG'_prim : IsPreprimitive G' (Fin r → Δ) :=
      PhaseA_TW_HC_CD.isPreprimitive_map_permCongr ι ((isPrimitiveGal_iff ℓ).1 hprim)
    have hHc_prim : IsPreprimitive Hc Δ :=
      prodCompGroup_isPreprimitive_of_global hG'_prim (hTop.trans (productGroup_mono le_top r)) c₀
    have hS_tr : IsPretransitive S Δ := isPretransitive_of_normal_nonab hHprim hSH hSn hSnonab
    obtain ⟨hS_Hc, hHc_H, hSn_Hc, hcentH, hHc_AS⟩ :=
      almostSimple_comp_of_pa hHAS hSH hSn hSsimp hSnonab hBase hTop c₀
    have hHc_big : Fintype.card Δ ^ 10 < Nat.card Hc := by
      by_contra hle
      exact hsmall ⟨hPA, Or.inr ⟨r, hr2, Δ, inferInstance, inferInstance, by omega, ι, S, H,
        hS_tr, hBase, hTop, hprime, c₀, not_lt.1 hle⟩⟩
    have hHc_std : IsStandardAS Hc := by
      by_contra hnotStd
      exact hsmall (pa_residual_nonstandardAS_smallComp hPrimLit hPA hr2 (by omega) ι hS_tr
        hBase hTop hprime c₀ hHc_prim hHc_AS hnotStd)
    obtain ⟨T_std, hTHc, hTn_Hc, hTsimp, hTnonab, hcentHc, hcase⟩ := hHc_std
    have hT_eq_S : T_std = S :=
      simple_unique_socle_eq hS_Hc hSn_Hc hSsimp hTHc hTn_Hc hTsimp hTnonab hcentHc
    subst hT_eq_S
    rcases hcase with ⟨m, hm5, φ, x₀, hx₀⟩ | ⟨p, hp, e, d, he, hd2, hclass⟩
    · exfalso
      by_cases hm6 : m = 6
      · subst hm6
        have hS6 : Nat.card T_std ≤ 720 := by
          have h1 : Nat.card T_std = Nat.card (alternatingGroup (Fin 6)) := Nat.card_congr φ.toEquiv
          have h2 : Nat.card (alternatingGroup (Fin 6)) ≤ Nat.factorial 6 := by
            calc Nat.card (alternatingGroup (Fin 6))
                ≤ Nat.card (Perm (Fin 6)) :=
                  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
              _ = Nat.factorial 6 := by
                  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
          have h720 : Nat.factorial 6 = 720 := by decide
          omega
        have : Finite (MulAut T_std) :=
          Finite.of_injective (fun α : MulAut T_std => (α : T_std → T_std)) DFunLike.coe_injective
        let conjHc : Hc →* MulAut T_std :=
          { toFun := fun g =>
              { toFun := fun t => ⟨g.1 * t.1 * g.1⁻¹,
                  by simpa [Subgroup.mem_subgroupOf] using hTn_Hc.conj_mem ⟨t.1, hTHc t.2⟩ t.2 g⟩
                invFun := fun t => ⟨g.1⁻¹ * t.1 * g.1,
                  by simpa [Subgroup.mem_subgroupOf] using hTn_Hc.conj_mem ⟨t.1, hTHc t.2⟩ t.2 g⁻¹⟩
                left_inv := fun _ => Subtype.ext (by group)
                right_inv := fun _ => Subtype.ext (by group)
                map_mul' := fun _ _ => Subtype.ext (by simp [mul_assoc]) }
            map_one' := MulEquiv.ext fun _ => Subtype.ext (by simp)
            map_mul' := fun _ _ => MulEquiv.ext fun _ => Subtype.ext (by simp [mul_assoc]) }
        have hconj_inj : Function.Injective conjHc := (injective_iff_map_eq_one conjHc).2 fun g hg => by
          have hg_c : g.1 ∈ Subgroup.centralizer (T_std : Set (Perm Δ)) := by
            rw [Subgroup.mem_centralizer_iff]
            intro t ht
            have h1 : g.1 * t * g.1⁻¹ = t :=
              congrArg (fun α : MulAut T_std => (α ⟨t, ht⟩).1) hg
            calc t * g.1 = (g.1 * t * g.1⁻¹) * g.1 := by rw [h1]
              _ = g.1 * t := by group
          have hmem : g.1 ∈ Subgroup.centralizer (T_std : Set (Perm Δ)) ⊓ Hc := ⟨hg_c, g.2⟩
          rw [hcentHc, Subgroup.mem_bot] at hmem
          exact Subtype.ext hmem
        have hHc_le_aut : Nat.card Hc ≤ Nat.card (MulAut T_std) :=
          Nat.card_le_card_of_injective conjHc hconj_inj
        have hinn_le : Nat.card (innAut T_std) ≤ Nat.card T_std :=
          Nat.card_le_card_of_surjective (innAutHom T_std).rangeRestrict
            (innAutHom T_std).rangeRestrict_surjective
        have hAut_eq : Nat.card (MulAut T_std) =
            Nat.card (MulAut T_std ⧸ innAut T_std) * Nat.card (innAut T_std) := by
          rw [← Subgroup.index_eq_card (innAut T_std)]
          exact (Subgroup.index_mul_card (innAut T_std)).symm
        have hOut : Nat.card (MulAut T_std ⧸ innAut T_std) ≤ Nat.card T_std :=
          hOutLe T_std hTsimp hTnonab
        have hHc_le : Nat.card Hc ≤ 720 * 720 := by
          calc Nat.card Hc ≤ Nat.card (MulAut T_std) := hHc_le_aut
            _ = Nat.card (MulAut T_std ⧸ innAut T_std) * Nat.card (innAut T_std) := hAut_eq
            _ ≤ Nat.card T_std * Nat.card T_std := Nat.mul_le_mul hOut hinn_le
            _ ≤ 720 * 720 := Nat.mul_le_mul hS6 hS6
        have h720 : 720 * 720 ≤ Fintype.card Δ ^ 10 := by
          have h5_10 : 720 * 720 ≤ 5 ^ 10 := by decide
          exact h5_10.trans (Nat.pow_le_pow_left hΔ5 10)
        omega
      · rcases hAltMax Δ Hc T_std m φ x₀ (by omega) hHc_prim hTHc hTn_Hc hcentHc hm5 hm6 hx₀ with
            hGiant | ⟨k, hCam⟩ | ⟨a, b, e_eq, hm_eq, ha2, hb2, hA_eq, hG_eq⟩
        · apply hnotCam
          let eΔ := Fintype.equivFin Δ
          let mΔ := Fintype.card Δ
          let eK : Δ ≃ KSet mΔ 1 :=
            ⟨fun x => ⟨{eΔ x}, Finset.card_singleton _⟩,
             fun A => eΔ.symm (Finset.card_eq_one.1 A.2).choose,
             fun x => by
               have h1 := (Finset.card_eq_one.1 (Finset.card_singleton (eΔ x))).choose_spec
               have h2 : eΔ x = (Finset.card_eq_one.1 (Finset.card_singleton (eΔ x))).choose :=
                 Finset.singleton_injective h1
               dsimp only
               rw [← h2]
               exact eΔ.symm_apply_apply x,
             fun A => by
               apply Subtype.ext
               have h1 := (Finset.card_eq_one.1 A.2).choose_spec
               simpa using h1.symm⟩
          have hA_le_T : alternatingGroup Δ ≤ T_std := by
            have hAsimp : IsSimpleGroup (alternatingGroup Δ) :=
              alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card]; exact hΔ5)
            let inter : Subgroup (alternatingGroup Δ) :=
              (T_std ⊓ alternatingGroup Δ).subgroupOf (alternatingGroup Δ)
            have hinter : inter.Normal := ⟨fun ⟨n, _⟩ ⟨hnT, hnA⟩ ⟨a, ha⟩ => ⟨by
              have hc := hTn_Hc.conj_mem ⟨n, hTHc hnT⟩ hnT ⟨a, hGiant ha⟩
              simpa [Subgroup.mem_subgroupOf] using hc,
              (alternatingGroup.normal).conj_mem n hnA a⟩⟩
            rcases hAsimp.eq_bot_or_eq_top_of_normal inter with hbot | htop
            · exfalso
              have hdisj : T_std ⊓ alternatingGroup Δ = ⊥ := eq_bot_iff.2 fun x ⟨hxT, hxA⟩ => by
                have hxI : (⟨x, hxA⟩ : alternatingGroup Δ) ∈ inter := ⟨hxT, hxA⟩
                rw [hbot, Subgroup.mem_bot] at hxI
                exact congrArg Subtype.val hxI
              let sgnT : T_std →* ℤˣ := Equiv.Perm.sign.comp T_std.subtype
              have hsgn_inj : Function.Injective sgnT :=
                (injective_iff_map_eq_one sgnT).2 fun x hx => by
                  have hxA : x.1 ∈ alternatingGroup Δ := Equiv.Perm.mem_alternatingGroup.2 hx
                  have hxB : x.1 ∈ (⊥ : Subgroup (Perm Δ)) := hdisj ▸ ⟨x.2, hxA⟩
                  exact Subtype.ext (Subgroup.mem_bot.1 hxB)
              obtain ⟨x, y, hxy⟩ := hTnonab
              exact hxy (hsgn_inj (by rw [map_mul, map_mul, mul_comm]))
            · intro a ha
              have haI : (⟨a, ha⟩ : alternatingGroup Δ) ∈ inter := htop.symm ▸ Subgroup.mem_top _
              exact haI.1
          let ιc : Fin f.natDegree ≃ (Fin r → KSet mΔ 1) := ι.trans (Equiv.piCongrRight fun _ => eK)
          refine ⟨mΔ, 1, r, le_rfl, by omega, by omega, by intro h; exact absurd (Prod.ext_iff.1 h).2 (by omega),
            ιc, ?_, ?_⟩
          · intro g hg
            obtain ⟨fσ, hfσ, rfl⟩ := mem_baseGroup.1 hg
            have hf' : ∀ c : Fin r, ∃ a ∈ alternatingGroup Δ, (permCongrHom eK).toMonoidHom a = fσ c := by
              intro c
              obtain ⟨a0, ha0, ha0eq⟩ := hfσ c
              refine ⟨(permCongrHom eΔ.symm).toMonoidHom a0, ?_, ?_⟩
              · rw [Equiv.Perm.mem_alternatingGroup]
                have h0 : Equiv.Perm.sign a0 = 1 := Equiv.Perm.mem_alternatingGroup.1 ha0
                simpa [permCongrHom, Equiv.Perm.sign_permCongr] using h0
              · rw [← ha0eq]
                refine Equiv.ext fun S => Subtype.ext ?_
                have hS : S.1 = {(Finset.card_eq_one.1 S.2).choose} := (Finset.card_eq_one.1 S.2).choose_spec
                change ({eΔ (eΔ.symm (a0 (eΔ (eΔ.symm (Finset.card_eq_one.1 S.2).choose))))} : Finset (Fin mΔ)) =
                  S.1.map a0.toEmbedding
                rw [eΔ.apply_symm_apply, eΔ.apply_symm_apply]
                conv_rhs => rw [hS]
                simp [Finset.map_singleton]
            choose gA hgA hgAeq using hf'
            obtain ⟨y, hy, hyeq⟩ := hBase (mem_baseGroup.2 ⟨gA, fun c => hA_le_T (hgA c), rfl⟩)
            refine ⟨y, hy, ?_⟩
            have h0 : (permCongrHom ιc).toMonoidHom y =
                (permCongrHom (Equiv.piCongrRight fun _ => eK)).toMonoidHom ((permCongrHom ι).toMonoidHom y) := rfl
            rw [h0, hyeq]
            ext z c
            simp [permCongrHom, Equiv.permCongr_apply, baseHom_apply, ← hgAeq c]
          · rintro _ ⟨g, hg, rfl⟩
            have hgG' : (permCongrHom ι).toMonoidHom g ∈ productGroup H r := hTop ⟨g, hg, rfl⟩
            obtain ⟨τ, ρ, _, hform⟩ := hgG'
            refine ⟨τ, fun c => permCongrHom eK (ρ c),
              fun c => ksetHom_one_surjective mΔ (permCongrHom eK (ρ c)), ?_⟩
            intro z c
            change eK ((((permCongrHom ι).toMonoidHom g) (fun j => eK.symm (z j))) (τ c)) =
              permCongrHom eK (ρ c) (z c)
            rw [hform]
            simp [permCongrHom, Equiv.permCongr_apply]
        · apply hnotCam
          obtain ⟨hk1, h2km, -, -, e0, hCB, hCT⟩ := hCam
          let e1 : Δ ≃ KSet m k := e0.trans (Equiv.funUnique (Fin 1) (KSet m k))
          let Hc1 := Hc.map (permCongrHom e1).toMonoidHom
          let T1 := T_std.map (permCongrHom e1).toMonoidHom
          let H1 := H.map (permCongrHom e1).toMonoidHom
          have hkh_inj := ksetHom_injective (n := m) (k := k) hk1 (by omega)
          have hA_Hc1 : (alternatingGroup (Fin m)).map (ksetHom (Fin m) k) ≤ Hc1 := by
            rintro _ ⟨a, haA, rfl⟩
            have hm_base : baseHom (KSet m k) 1 (fun _ => ksetHom (Fin m) k a) ∈ cameronBase m k 1 :=
              mem_baseGroup.2 ⟨_, fun _ => ⟨a, haA, rfl⟩, rfl⟩
            obtain ⟨g, hgHc, hgEq⟩ := hCB hm_base
            refine ⟨g, hgHc, ?_⟩
            refine Equiv.ext fun x => ?_
            have hgx := congrFun
              (congrArg (fun p : Perm (Fin 1 → KSet m k) =>
                p ((Equiv.funUnique (Fin 1) (KSet m k)).symm x)) hgEq) 0
            simpa [e1, permCongrHom, Equiv.permCongr_apply, baseHom_apply] using hgx
          have hHc1_range : Hc1 ≤ (ksetHom (Fin m) k).range := by
            rintro _ ⟨g, hgHc, rfl⟩
            obtain ⟨τ, σ, hσ, hform⟩ := hCT ⟨g, hgHc, rfl⟩
            obtain ⟨π, hπ⟩ := hσ 0
            refine ⟨π, Equiv.ext fun x => ?_⟩
            have h0 := hform ((Equiv.funUnique (Fin 1) (KSet m k)).symm x) 0
            have hτ0 : τ 0 = 0 := Subsingleton.elim _ _
            rw [hτ0] at h0
            change ksetHom (Fin m) k π x =
              ((permCongrHom e0).toMonoidHom g) ((Equiv.funUnique (Fin 1) (KSet m k)).symm x) 0
            rw [h0, hπ]
            rfl
          have hT1_Hc1 : T1 ≤ Hc1 := Subgroup.map_mono hTHc
          have hT1n_Hc1 : (T1.subgroupOf Hc1).Normal := normal_map_permCongr e1 hTHc hTn_Hc
          have hT1_simp : IsSimpleGroup T1 :=
            MulEquiv.isSimpleGroup (Subgroup.equivMapOfInjective T_std (permCongrHom e1).toMonoidHom
              (permCongrHom e1).injective).symm
          have hT1_nonab : ∃ x y : T1, x * y ≠ y * x := nonab_map_permCongr e1 hTnonab
          have hT1_eq : T1 = (alternatingGroup (Fin m)).map (ksetHom (Fin m) k) :=
            eq_alt_map_of_normal_in_range hm5 (ksetHom (Fin m) k) hkh_inj hA_Hc1 hHc1_range
              hT1_Hc1 hT1n_Hc1 hT1_simp hT1_nonab
          have hH1_range : H1 ≤ (ksetHom (Fin m) k).range := by
            rintro _ ⟨h, hhH, rfl⟩
            refine perm_mem_range_of_normal_alt hAut hm5 hm6 (ksetHom (Fin m) k) hkh_inj
              (kset_eq_of_same_alt_stab hm5 hk1 (by omega)) fun a haA => ?_
            have haT1 : ksetHom (Fin m) k a ∈ T1 := hT1_eq ▸ ⟨a, haA, rfl⟩
            obtain ⟨t, htT, hteq⟩ := haT1
            have hc1 : h * t * h⁻¹ ∈ T_std := by
              simpa [Subgroup.mem_subgroupOf] using hSn.conj_mem ⟨t, hSH htT⟩ htT ⟨h, hhH⟩
            have hc2 : h⁻¹ * t * h ∈ T_std := by
              simpa [Subgroup.mem_subgroupOf] using hSn.conj_mem ⟨t, hSH htT⟩ htT ⟨h⁻¹, H.inv_mem hhH⟩
            have h1 : permCongrHom e1 h * ksetHom (Fin m) k a * (permCongrHom e1 h)⁻¹ ∈ T1 := by
              rw [← hteq]
              exact ⟨h * t * h⁻¹, hc1, by simp [map_mul, map_inv]⟩
            have h2 : (permCongrHom e1 h)⁻¹ * ksetHom (Fin m) k a * permCongrHom e1 h ∈ T1 := by
              rw [← hteq]
              exact ⟨h⁻¹ * t * h, hc2, by simp [map_mul, map_inv]⟩
            exact ⟨hT1_eq ▸ h1, hT1_eq ▸ h2⟩
          let ιc : Fin f.natDegree ≃ (Fin r → KSet m k) := ι.trans (Equiv.piCongrRight fun _ => e1)
          refine ⟨m, k, r, hk1, h2km, by omega, by intro h; exact absurd (Prod.ext_iff.1 h).2 (by omega),
            ιc, ?_, ?_⟩
          · intro g hg
            obtain ⟨σ, hσ, rfl⟩ := mem_baseGroup.1 hg
            have hbase' : baseHom Δ r (fun c => (permCongrHom e1.symm).toMonoidHom (σ c)) ∈ baseGroup T_std r := by
              refine mem_baseGroup.2 ⟨_, fun c => ?_, rfl⟩
              obtain ⟨a, haA, haeq⟩ := hσ c
              have haT1 : ksetHom (Fin m) k a ∈ T1 := hT1_eq ▸ ⟨a, haA, rfl⟩
              obtain ⟨t, htT, hteq⟩ := haT1
              have hte : (permCongrHom e1.symm).toMonoidHom (ksetHom (Fin m) k a) = t := by
                rw [← hteq]
                ext x; simp [permCongrHom, Equiv.permCongr_apply]
              rw [← haeq, hte]
              exact htT
            obtain ⟨g0, hg0, hg0eq⟩ := hBase hbase'
            refine ⟨g0, hg0, ?_⟩
            have h0 : (permCongrHom ιc).toMonoidHom g0 =
                (permCongrHom (Equiv.piCongrRight fun _ => e1)).toMonoidHom ((permCongrHom ι).toMonoidHom g0) := rfl
            rw [h0, hg0eq]
            ext z c
            simp [permCongrHom, Equiv.permCongr_apply, baseHom_apply]
          · rintro _ ⟨g, hg, rfl⟩
            obtain ⟨τ, ρ, hρH, hform⟩ := hTop ⟨g, hg, rfl⟩
            refine ⟨τ, fun c => permCongrHom e1 (ρ c),
              fun c => hH1_range ⟨ρ c, hρH c, rfl⟩, fun z c => ?_⟩
            change e1 ((((permCongrHom ι).toMonoidHom g) (fun j => e1.symm (z j))) (τ c)) =
              permCongrHom e1 (ρ c) (z c)
            rw [hform]
            simp [permCongrHom, Equiv.permCongr_apply]
        · by_cases ha3 : 3 ≤ a
          · apply hnotF1
            have hm_eq' : m = a * b := hm_eq
            subst hm_eq'
            have hab8 : 8 ≤ a * b := by
              by_contra hlt
              have hle7 : a * b ≤ 7 := by omega
              have hle2 : b ≤ 2 := by nlinarith
              have hb_eq2 : b = 2 := by omega
              have ha_eq3 : a = 3 := by nlinarith
              exact hm6 (by rw [ha_eq3, hb_eq2])
            have hph_inj := partActHom_injective ha3 hb2 rfl
            let Hc1 := Hc.map (permCongrHom e_eq).toMonoidHom
            let T1 := T_std.map (permCongrHom e_eq).toMonoidHom
            let H1 := H.map (permCongrHom e_eq).toMonoidHom
            have hT1_Hc1 : T1 ≤ Hc1 := Subgroup.map_mono hTHc
            have hT1n_Hc1 : (T1.subgroupOf Hc1).Normal := normal_map_permCongr e_eq hTHc hTn_Hc
            have hT1_simp : IsSimpleGroup T1 :=
              MulEquiv.isSimpleGroup (Subgroup.equivMapOfInjective T_std (permCongrHom e_eq).toMonoidHom
                (permCongrHom e_eq).injective).symm
            have hT1_nonab : ∃ x y : T1, x * y ≠ y * x := nonab_map_permCongr e_eq hTnonab
            have hT1_eq : T1 = (alternatingGroup (Fin (a * b))).map (partActHom a b (a * b)) :=
              eq_alt_map_of_normal_in_range hm5 (partActHom a b (a * b)) hph_inj
                hA_eq hG_eq hT1_Hc1 hT1n_Hc1 hT1_simp hT1_nonab
            have hH1_range : H1 ≤ (partActHom a b (a * b)).range := by
              rintro _ ⟨h, hhH, rfl⟩
              refine perm_mem_range_of_normal_alt hAut hm5 hm6 (partActHom a b (a * b)) hph_inj
                (equipartition_eq_of_same_alt_stab ha3 hb2) fun x hxA => ?_
              have hxT1 : partActHom a b (a * b) x ∈ T1 := hT1_eq ▸ ⟨x, hxA, rfl⟩
              obtain ⟨t, htT, hteq⟩ := hxT1
              have hc1 : h * t * h⁻¹ ∈ T_std := by
                simpa [Subgroup.mem_subgroupOf] using hSn.conj_mem ⟨t, hSH htT⟩ htT ⟨h, hhH⟩
              have hc2 : h⁻¹ * t * h ∈ T_std := by
                simpa [Subgroup.mem_subgroupOf] using hSn.conj_mem ⟨t, hSH htT⟩ htT ⟨h⁻¹, H.inv_mem hhH⟩
              have h1 : permCongrHom e_eq h * partActHom a b (a * b) x * (permCongrHom e_eq h)⁻¹ ∈ T1 := by
                rw [← hteq]
                exact ⟨h * t * h⁻¹, hc1, by simp [map_mul, map_inv]⟩
              have h2 : (permCongrHom e_eq h)⁻¹ * partActHom a b (a * b) x * permCongrHom e_eq h ∈ T1 := by
                rw [← hteq]
                exact ⟨h⁻¹ * t * h, hc2, by simp [map_mul, map_inv]⟩
              exact ⟨hT1_eq ▸ h1, hT1_eq ▸ h2⟩
            let eΔ := Fintype.equivFin Δ
            let mΔ := Fintype.card Δ
            let H_fin := H.map (permCongrHom eΔ).toMonoidHom
            let S_fin := T_std.map (permCongrHom eΔ).toMonoidHom
            let eEq : Fin mΔ ≃ Equipartition a b (a * b) := eΔ.symm.trans e_eq
            let ι_fin : Fin f.natDegree ≃ (Fin r → Fin mΔ) := ι.trans (Equiv.piCongrRight fun _ => eΔ)
            have hHfin_prim : IsPreprimitive H_fin (Fin mΔ) :=
              PhaseA_TW_HC_CD.isPreprimitive_map_permCongr eΔ hHprim
            have hSfin_le : S_fin ≤ H_fin := Subgroup.map_mono hSH
            have hSfin_n : (S_fin.subgroupOf H_fin).Normal := normal_map_permCongr eΔ hSH hSn
            have hSfin_simp : IsSimpleGroup S_fin :=
              MulEquiv.isSimpleGroup (Subgroup.equivMapOfInjective T_std (permCongrHom eΔ).toMonoidHom
                (permCongrHom eΔ).injective).symm
            have hSfin_nonab : ∃ x y : S_fin, x * y ≠ y * x := nonab_map_permCongr eΔ hTnonab
            have hcent_fin : Subgroup.centralizer (S_fin : Set (Perm (Fin mΔ))) ⊓ H_fin = ⊥ := by
              rw [eq_bot_iff]
              rintro g ⟨hgC, h, hhH, rfl⟩
              have hhC : h ∈ Subgroup.centralizer (T_std : Set (Perm Δ)) := by
                rw [Subgroup.mem_centralizer_iff]
                intro t ht
                have h1 := Subgroup.mem_centralizer_iff.1 hgC ((permCongrHom eΔ).toMonoidHom t) ⟨t, ht, rfl⟩
                rw [← map_mul, ← map_mul] at h1
                exact (permCongrHom eΔ).injective h1
              have hhBot : h ∈ (⊥ : Subgroup (Perm Δ)) := hcentH ▸ ⟨hhC, hhH⟩
              rw [Subgroup.mem_bot.1 hhBot, map_one]
              exact Subgroup.mem_bot.2 rfl
            have hHfin_AS : IsAlmostSimple H_fin :=
              ⟨S_fin, hSfin_le, hSfin_n, hSfin_simp,
                let ⟨x, y, hxy⟩ := hSfin_nonab; ⟨x.1, x.2, y.1, y.2, fun h => hxy (Subtype.ext h)⟩,
                hcent_fin⟩
            have hHfin_F1 : IsF1PartitionAS H_fin := by
              refine ⟨a, b, eEq, ha3, hb2, hab8, ?_, ?_⟩
              · have heqMap : H_fin.map (permCongrHom eEq).toMonoidHom = H1 := by
                  ext π
                  simp only [H_fin, H1, Subgroup.mem_map]
                  refine ⟨fun ⟨_, ⟨h, hh, rfl⟩, heq⟩ => ⟨h, hh, heq.symm ▸ by ext x; simp [eEq, permCongrHom, Equiv.permCongr_apply]⟩,
                    fun ⟨h, hh, heq⟩ => ⟨permCongrHom eΔ h, ⟨h, hh, rfl⟩, heq.symm ▸ by ext x; simp [eEq, permCongrHom, Equiv.permCongr_apply]⟩⟩
                rw [heqMap]
                exact hA_eq.trans (Subgroup.map_mono hHc_H)
              · have heqMap : H_fin.map (permCongrHom eEq).toMonoidHom = H1 := by
                  ext π
                  simp only [H_fin, H1, Subgroup.mem_map]
                  refine ⟨fun ⟨_, ⟨h, hh, rfl⟩, heq⟩ => ⟨h, hh, heq.symm ▸ by ext x; simp [eEq, permCongrHom, Equiv.permCongr_apply]⟩,
                    fun ⟨h, hh, heq⟩ => ⟨permCongrHom eΔ h, ⟨h, hh, rfl⟩, heq.symm ▸ by ext x; simp [eEq, permCongrHom, Equiv.permCongr_apply]⟩⟩
                rw [heqMap]
                exact hH1_range
            refine ⟨mΔ, r, H_fin, S_fin, hr2, hHfin_prim, hHfin_AS, hHfin_F1, hSfin_le, hSfin_n,
              hSfin_simp, hSfin_nonab, ι_fin, ?_, ?_, ?_⟩
            · intro g hg
              obtain ⟨σ, hσ, rfl⟩ := mem_baseGroup.1 hg
              have hσ' : ∀ c, (permCongrHom eΔ.symm).toMonoidHom (σ c) ∈ T_std := fun c => by
                obtain ⟨t, htT, hteq⟩ := hσ c
                have hte : (permCongrHom eΔ.symm).toMonoidHom (σ c) = t := by
                  rw [← hteq]
                  ext x; simp [permCongrHom, Equiv.permCongr_apply]
                rw [hte]
                exact htT
              obtain ⟨g0, hg0, hg0eq⟩ := hBase (mem_baseGroup.2 ⟨_, hσ', rfl⟩)
              refine ⟨g0, hg0, ?_⟩
              have h0 : (permCongrHom ι_fin).toMonoidHom g0 =
                  (permCongrHom (Equiv.piCongrRight fun _ => eΔ)).toMonoidHom ((permCongrHom ι).toMonoidHom g0) := rfl
              rw [h0, hg0eq]
              ext z c
              simp [permCongrHom, Equiv.permCongr_apply, baseHom_apply]
            · rintro _ ⟨g, hg, rfl⟩
              obtain ⟨τ, ρ, hρH, hform⟩ := hTop ⟨g, hg, rfl⟩
              refine ⟨τ, fun c => permCongrHom eΔ (ρ c),
                fun c => ⟨ρ c, hρH c, rfl⟩, fun z c => ?_⟩
              change eΔ ((((permCongrHom ι).toMonoidHom g) (fun j => eΔ.symm (z j))) (τ c)) =
                permCongrHom eΔ (ρ c) (z c)
              rw [hform]
              simp [permCongrHom, Equiv.permCongr_apply]
            · intro i j
              obtain ⟨g, hg, τ, σ, hform, hτ⟩ := hTrans i j
              exact ⟨permCongrHom (Equiv.piCongrRight fun _ => eΔ) g,
                (by obtain ⟨g0, hg0, rfl⟩ := hg; exact ⟨g0, hg0, rfl⟩),
                τ, fun c => permCongrHom eΔ (σ c),
                fun z c => by
                  change eΔ (g (fun k => eΔ.symm (z k)) (τ c)) = eΔ (σ c (eΔ.symm (z c)))
                  rw [hform], hτ⟩
          · have ha_eq2 : a = 2 := by omega
            subst ha_eq2
            have hb_ge3 : 3 ≤ b := by
              by_contra hlt
              have hb2 : b = 2 := by omega
              subst hb2
              have h4 : m = 4 := by omega
              omega
            have hm_eq_e : Fintype.card Δ = Nat.card (Equipartition 2 b (2 * b)) := by
              rw [← Nat.card_eq_fintype_card]
              exact Nat.card_congr e_eq
            have hHc_fac : Nat.card Hc ≤ Nat.factorial (2 * b) := by
              have hm_eq' : m = 2 * b := hm_eq
              subst hm_eq'
              exact card_le_factorial_of_iso_alt_pa Hc T_std hTHc hTn_Hc hcentHc hm5 hm6 φ hAut
            have hfac8 := (f1_a_eq_two_card_le_pow_eight (b := b) (by omega)).2
            rw [← hm_eq_e] at hfac8
            have h8_10 : Fintype.card Δ ^ 8 ≤ Fintype.card Δ ^ 10 :=
              Nat.pow_le_pow_right (by omega) (by omega)
            exact absurd (hHc_fac.trans (hfac8.trans h8_10)) (not_le.2 hHc_big)
    · have : Fact p.Prime := hp
      let eΔ := Fintype.equivFin Δ
      let mΔ := Fintype.card Δ
      let Hc' := Hc.map (permCongrHom eΔ).toMonoidHom
      let S' := T_std.map (permCongrHom eΔ).toMonoidHom
      have hHc'_prim : IsPreprimitive Hc' (Fin mΔ) :=
        PhaseA_TW_HC_CD.isPreprimitive_map_permCongr eΔ hHc_prim
      have hS'_Hc' : S' ≤ Hc' := Subgroup.map_mono hTHc
      have hS'n_Hc' : (S'.subgroupOf Hc').Normal := normal_map_permCongr eΔ hTHc hTn_Hc
      have hS'_simp : IsSimpleGroup S' :=
        MulEquiv.isSimpleGroup (Subgroup.equivMapOfInjective T_std (permCongrHom eΔ).toMonoidHom
          (permCongrHom eΔ).injective).symm
      have hS'_nonab : ∃ x y : S', x * y ≠ y * x := nonab_map_permCongr eΔ hTnonab
      have hcent' : Subgroup.centralizer (S' : Set (Perm (Fin mΔ))) ⊓ Hc' = ⊥ := by
        rw [eq_bot_iff]
        rintro g ⟨hgC, h, hhHc, rfl⟩
        have hhC : h ∈ Subgroup.centralizer (T_std : Set (Perm Δ)) := by
          rw [Subgroup.mem_centralizer_iff]
          intro t ht
          have h1 := Subgroup.mem_centralizer_iff.1 hgC ((permCongrHom eΔ).toMonoidHom t) ⟨t, ht, rfl⟩
          rw [← map_mul, ← map_mul] at h1
          exact (permCongrHom eΔ).injective h1
        have hhBot : h ∈ (⊥ : Subgroup (Perm Δ)) := hcentHc ▸ ⟨hhC, hhHc⟩
        rw [Subgroup.mem_bot.1 hhBot, map_one]
        exact Subgroup.mem_bot.2 rfl
      have hclass' : IsClassicalSubspaceAction S' p e d := isClassicalSubspaceAction_map eΔ hclass
      have hnotSmall : ¬ ClassicalSmallDimResidual S' p e d := fun hSm => by
        obtain ⟨T_mat, hTmat, ψ, hψ, -⟩ := hclass'
        have hOut : Nat.card (MulAut S' ⧸ innAut S') ≤ 24 * e * d :=
          hClAut (Fin mΔ) S' p e d T_mat he hd2 hS'_simp hS'_nonab hTmat ⟨ψ⟩ ⟨ψ, hψ⟩
        have hHc'_le : Nat.card Hc' ≤ Nat.card S' * (24 * e * d) := by
          have : Finite (MulAut S') :=
            Finite.of_injective (fun α : MulAut S' => (α : S' → S')) DFunLike.coe_injective
          let conjHc' : Hc' →* MulAut S' :=
            { toFun := fun g =>
                { toFun := fun t => ⟨g.1 * t.1 * g.1⁻¹,
                    by simpa [Subgroup.mem_subgroupOf] using hS'n_Hc'.conj_mem ⟨t.1, hS'_Hc' t.2⟩ t.2 g⟩
                  invFun := fun t => ⟨g.1⁻¹ * t.1 * g.1,
                    by simpa [Subgroup.mem_subgroupOf] using hS'n_Hc'.conj_mem ⟨t.1, hS'_Hc' t.2⟩ t.2 g⁻¹⟩
                  left_inv := fun _ => Subtype.ext (by group)
                  right_inv := fun _ => Subtype.ext (by group)
                  map_mul' := fun _ _ => Subtype.ext (by simp [mul_assoc]) }
              map_one' := MulEquiv.ext fun _ => Subtype.ext (by simp)
              map_mul' := fun _ _ => MulEquiv.ext fun _ => Subtype.ext (by simp [mul_assoc]) }
          have hconj'_inj : Function.Injective conjHc' := (injective_iff_map_eq_one conjHc').2 fun g hg => by
            have hg_c : g.1 ∈ Subgroup.centralizer (S' : Set (Perm (Fin mΔ))) := by
              rw [Subgroup.mem_centralizer_iff]
              intro t ht
              have h1 : g.1 * t * g.1⁻¹ = t :=
                congrArg (fun α : MulAut S' => (α ⟨t, ht⟩).1) hg
              calc t * g.1 = (g.1 * t * g.1⁻¹) * g.1 := by rw [h1]
                _ = g.1 * t := by group
            have hmem : g.1 ∈ Subgroup.centralizer (S' : Set (Perm (Fin mΔ))) ⊓ Hc' := ⟨hg_c, g.2⟩
            rw [hcent', Subgroup.mem_bot] at hmem
            exact Subtype.ext hmem
          have h1 : Nat.card Hc' ≤ Nat.card (MulAut S') :=
            Nat.card_le_card_of_injective conjHc' hconj'_inj
          have hinn : Nat.card (innAut S') ≤ Nat.card S' :=
            Nat.card_le_card_of_surjective (innAutHom S').rangeRestrict
              (innAutHom S').rangeRestrict_surjective
          have hAut_eq : Nat.card (MulAut S') =
              Nat.card (MulAut S' ⧸ innAut S') * Nat.card (innAut S') := by
            rw [← Subgroup.index_eq_card (innAut S')]
            exact (Subgroup.index_mul_card (innAut S')).symm
          calc Nat.card Hc' ≤ Nat.card (MulAut S') := h1
            _ = Nat.card (MulAut S' ⧸ innAut S') * Nat.card (innAut S') := hAut_eq
            _ ≤ (24 * e * d) * Nat.card S' := Nat.mul_le_mul hOut hinn
            _ = Nat.card S' * (24 * e * d) := mul_comm _ _
        have hcard_eq : Nat.card Hc = Nat.card Hc' :=
          Nat.card_congr (Subgroup.equivMapOfInjective Hc (permCongrHom eΔ).toMonoidHom
            (permCongrHom eΔ).injective).toEquiv
        have hle10 := card_le_pow10_of_smallDim he hΔ5 hHc'_le hSm
        rw [← hcard_eq] at hle10
        omega
      rcases hClSub mΔ Hc' S' p e d (by omega) hHc'_prim hS'_Hc' hS'n_Hc' hS'_simp hS'_nonab
          hcent' he hd2 hclass' with h2tr | hF2L | hG3 | hG4 | hG5 | hSmall
      · exact ⟨c₀, p, e, d, hp, he, hd2, hHc_big, hclass, hnotSmall, Or.inl h2tr⟩
      · exact ⟨c₀, p, e, d, hp, he, hd2, hHc_big, hclass, hnotSmall, Or.inr (Or.inl hF2L)⟩
      · exact ⟨c₀, p, e, d, hp, he, hd2, hHc_big, hclass, hnotSmall, Or.inr (Or.inr (Or.inl hG3))⟩
      · exact ⟨c₀, p, e, d, hp, he, hd2, hHc_big, hclass, hnotSmall, Or.inr (Or.inr (Or.inr (Or.inl hG4)))⟩
      · exact ⟨c₀, p, e, d, hp, he, hd2, hHc_big, hclass, hnotSmall, Or.inr (Or.inr (Or.inr (Or.inr hG5)))⟩
      · exact absurd hSmall hnotSmall
  · push Not at hprime
    exact Or.inl hprime

end GaloisGroups.E2E.Primitive.Main
