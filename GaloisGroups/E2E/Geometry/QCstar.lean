import GaloisGroups.E2E.Geometry.QWitt
import GaloisGroups.E2E.Geometry.Collinear

/-!
# Lemma 4.6, family (Q): `C_* = ∅`

For distinct `X, Y, Z ∈ Ω^ε` with coordinates `r_X, r_Y, r_Z`, put `u = r_Y + r_X`, `w = r_Z + r_X`,
`β = B(u, w)`. Every `a ∈ Z` with `B(u, a + r_X) = β`, `a ≠ r_X, r_Y` is the coordinate of a form in
the orbit of `Z` under the stabilizer of `X` and `Y`: Witt's theorem for `Q_X = Q₀ + λ_{r_X}` maps
`(u, w)` to `(u, a + r_X)` (`stab_orbit_Q`). The number of such `a` is at least
`4^{d-1} - 2^{d-1} - 2 ≥ 2^d` (`card_one_ge`, `d ≥ 3`), and `n = |Ω^ε| ≤ 4^d`. So every orbit on
`3`-sets has `s_O² ≥ n` (`cstar_empty_Q`). This is the paper's statement that both orbits on `3`-sets,
distinguished by `β`, have `s_O ≥ n/4`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d : ℕ}

/-- `4 · #{a : Q₀(a) = c, B(v, a) = κ} ≥ 4^d - 2 · 2^d` (`v ≠ 0`). -/
theorem card_one_ge {v : V2 d} (hv : v ≠ 0) (c κ : ZMod 2) :
    (4 : ℤ) ^ d - 2 * 2 ^ d ≤
      4 * ((Finset.univ.filter fun a : V2 d => Q0 d a = c ∧ stdSympF2 d v a = κ).card : ℤ) := by
  have hcard : 4 * ((Finset.univ.filter fun a : V2 d => Q0 d a = c ∧ stdSympF2 d v a = κ).card : ℤ) =
      ∑ a : V2 d, (if Q0 d a = c then (2 : ℤ) else 0) *
        (if stdSympF2 d v a = κ then (2 : ℤ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : Q0 d a = c <;> by_cases h2 : stdSympF2 d v a = κ <;> simp [h1, h2]
  rw [hcard]
  simp only [two_ind]
  have e : ∀ a : V2 d, (1 + chi (Q0 d a + c)) * (1 + chi (stdSympF2 d v a + κ)) =
      1 + chi (Q0 d a + c) + chi (stdSympF2 d v a + κ) +
        chi (c + κ) * chi (Q0 d a + stdSympF2 d v a) := fun a => by
    have x1 : chi (Q0 d a + c) * chi (stdSympF2 d v a + κ) =
        chi (c + κ) * chi (Q0 d a + stdSympF2 d v a) := by
      rw [← chi_add, ← chi_add]; congr 1; ring
    linear_combination x1
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [card_V2_int, sum_chi_const, sum_chi_const, sum_chi_Q0, sum_chi_B hv, sum_chi_Q0_B]
  have hb : ∀ x y : ZMod 2, chi x * chi y ≥ -1 := by decide
  have h1 := chi_ge c
  have h2 := hb (c + κ) (Q0 d v)
  have hp : (0 : ℤ) ≤ 2 ^ d := by positivity
  nlinarith

/-- The action of `g ∈ Sp(V, B)` fixing `Q_r` on the forms `Q_r + λ_v`. -/
theorem omegaAct_shift (hd : 1 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {g : sympPerms d}
    {r : V2 d} (hg : ∀ x, (formOf r).1 ((g : Perm (V2 d)) x) = (formOf r).1 x) {v : V2 d}
    (hv : Q0 d (r + v) = cEps ε) (hgv : Q0 d (r + (g : Perm (V2 d)) v) = cEps ε) :
    omegaAct d ε g ((omegaZ hd hε).symm ⟨r + v, hv⟩) =
      (omegaZ hd hε).symm ⟨r + (g : Perm (V2 d)) v, hgv⟩ := by
  apply Subtype.ext; apply Subtype.ext; funext x
  rw [omegaAct_apply, omegaZ_symm_apply, omegaZ_symm_apply]
  have hgi : (g : Perm (V2 d)) ((g : Perm (V2 d))⁻¹ x) = x := perm_apply_inv_self _ x
  have hq : (formOf r).1 ((g : Perm (V2 d))⁻¹ x) = (formOf r).1 x := by
    rw [← hg ((g : Perm (V2 d))⁻¹ x), hgi]
  have hB : stdSympF2 d v ((g : Perm (V2 d))⁻¹ x) = stdSympF2 d ((g : Perm (V2 d)) v) x := by
    rw [← g.2.2 v ((g : Perm (V2 d))⁻¹ x), hgi]
  rw [formOf_apply, formOf_apply] at hq
  rw [B_add_left, B_add_left, hB, ← add_assoc, hq, add_assoc]

instance finite_omega (d' : ℕ) (B : V2 d → V2 d → ZMod 2) (ε : ℤ) : Finite (OmegaEps B d' ε) :=
  Finite.of_injective (fun Q : OmegaEps B d' ε => Q.1.1) fun a b h => Subtype.ext (Subtype.ext h)

/-- **Stabilizer orbits in family (Q)**: `n ≤ (#{Z' ∉ {X, Y} in the orbit of Z under the stabilizer
of `X`, `Y`})²`. -/
theorem stab_orbit_Q (hW : WittQuadraticChar2) (hd : 3 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {X Y Zp : OmegaEps (stdSympF2 d) d ε} (hXY : X ≠ Y) (hXZ : X ≠ Zp) (hYZ : Y ≠ Zp) :
    Nat.card (OmegaEps (stdSympF2 d) d ε) ≤
      Nat.card {Z' // Z' ≠ X ∧ Z' ≠ Y ∧
        ∃ π ∈ Sp2dOmega d ε, π X = X ∧ π Y = Y ∧ π Zp = Z'} ^ 2 := by
  classical
  have hd1 : 1 ≤ d := by omega
  set e := omegaZ hd1 hε
  obtain ⟨rX, hrX⟩ : ∃ r, (e X : V2 d) = r := ⟨_, rfl⟩
  obtain ⟨rY, hrY0⟩ : ∃ r, (e Y : V2 d) = r := ⟨_, rfl⟩
  obtain ⟨rZ, hrZ0⟩ : ∃ r, (e Zp : V2 d) = r := ⟨_, rfl⟩
  have hX : ∀ {r} (h : Q0 d r = cEps ε), r = rX → e.symm ⟨r, h⟩ = X := fun {r} h hr => by
    apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext (show r = (e X : V2 d) by rw [hr, hrX])
  have hY : ∀ {r} (h : Q0 d r = cEps ε), r = rY → e.symm ⟨r, h⟩ = Y := fun {r} h hr => by
    apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext (show r = (e Y : V2 d) by rw [hr, hrY0])
  have hZ : ∀ {r} (h : Q0 d r = cEps ε), r = rZ → e.symm ⟨r, h⟩ = Zp := fun {r} h hr => by
    apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext (show r = (e Zp : V2 d) by rw [hr, hrZ0])
  have hXc : Q0 d rX = cEps ε := hrX ▸ (e X).2
  have hYc : Q0 d rY = cEps ε := hrY0 ▸ (e Y).2
  have hZc : Q0 d rZ = cEps ε := hrZ0 ▸ (e Zp).2
  have hne : ∀ {A B : OmegaEps (stdSympF2 d) d ε}, A ≠ B → (e A : V2 d) ≠ e B := fun h h' =>
    h (e.injective (Subtype.ext h'))
  set u := rY + rX with hu_def
  set w := rZ + rX with hw_def
  have hu : u ≠ 0 := fun h0 => hne hXY (by rw [hrX, hrY0]; exact (eq_of_add_eq_zero_V2 h0).symm)
  have hw : w ≠ 0 := fun h0 => hne hXZ (by rw [hrX, hrZ0]; exact (eq_of_add_eq_zero_V2 h0).symm)
  have huw : u ≠ w := fun h0 => hne hYZ (by
    rw [hrY0, hrZ0]
    have := congrArg (· + rX) h0
    simpa [u, w, add_add_V2] using this)
  set q := formOf rX
  have hq0 : ∀ {v : V2 d}, Q0 d (rX + v) = cEps ε → q.1 v = 0 := fun {v} hv => by
    have h := (mem_ZS_add_iff hXc v).1 hv
    rw [formOf_apply, B_comm, h]
    exact CharTwo.add_self_eq_zero _
  have hrY : rY = rX + u := by rw [hu_def, add_comm rY, ← add_assoc, add_self_V2, zero_add]
  have hrZ : rZ = rX + w := by rw [hw_def, add_comm rZ, ← add_assoc, add_self_V2, zero_add]
  have hYZS : Q0 d (rX + u) = cEps ε := hrY ▸ hYc
  have hZZS : Q0 d (rX + w) = cEps ε := hrZ ▸ hZc
  set κ := stdSympF2 d u w + stdSympF2 d u rX
  set S := Finset.univ.filter fun a : V2 d => Q0 d a = cEps ε ∧ stdSympF2 d u a = κ
  -- every `a ∈ S \ {r_X, r_Y}` is a coordinate of the stabilizer orbit
  have htarget : ∀ a (ha : Q0 d a = cEps ε), stdSympF2 d u a = κ → a ≠ rX → a ≠ rY →
      e.symm ⟨a, ha⟩ ≠ X ∧ e.symm ⟨a, ha⟩ ≠ Y ∧
        ∃ π ∈ Sp2dOmega d ε, π X = X ∧ π Y = Y ∧ π Zp = e.symm ⟨a, ha⟩ := by
    intro a ha hκ haX haY
    refine ⟨fun h => haX ?_, fun h => haY ?_, ?_⟩
    · have := congrArg (fun Q => (e Q : V2 d)) h; simpa [hrX] using this
    · have := congrArg (fun Q => (e Q : V2 d)) h; simpa [hrY0] using this
    set w' := a + rX
    have hw'a : rX + w' = a := by
      show rX + (a + rX) = a
      rw [add_comm a, ← add_assoc, add_self_V2, zero_add]
    have hw' : w' ≠ 0 := fun h0 => haX (eq_of_add_eq_zero_V2 h0)
    have huw' : u ≠ w' := fun h0 => haY (by
      calc a = rX + w' := hw'a.symm
        _ = rX + u := by rw [h0]
        _ = rY := hrY.symm)
    have hB : stdSympF2 d u w = stdSympF2 d u w' := by
      simp only [w', B_add_right, hκ, κ]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    obtain ⟨g, hg, hqg, hgu, hgw⟩ := witt_pair hW q hu hw huw hu hw' huw' rfl
      (by rw [hq0 hZZS, hq0 (hw'a ▸ ha)]) hB
    have hg' : (∀ x y, g (x + y) = g x + g y) ∧
        ∀ x y, stdSympF2 d (g x) (g y) = stdSympF2 d x y := hg
    have hg0 : g 0 = 0 := map_zero_of_add hg'.1
    let γ : sympPerms d := ⟨g, hg⟩
    have hγ : ∀ x, (γ : Perm (V2 d)) x = g x := fun _ => rfl
    have hqγ : ∀ x, (formOf rX).1 ((γ : Perm (V2 d)) x) = (formOf rX).1 x := hqg
    refine ⟨omegaAct d ε γ, by rw [← range_omegaAct]; exact ⟨γ, rfl⟩, ?_, ?_, ?_⟩
    · have h0 : Q0 d (rX + 0) = cEps ε := by rw [add_zero]; exact hXc
      have := omegaAct_shift hd1 hε hqγ h0 (by show Q0 d (rX + g 0) = _; rw [hg0, add_zero]; exact hXc)
      rw [hX h0 (add_zero _)] at this
      rw [this]
      exact hX _ (show rX + g 0 = rX by rw [hg0, add_zero])
    · have := omegaAct_shift hd1 hε hqγ hYZS (by show Q0 d (rX + g u) = _; rw [hgu]; exact hYZS)
      rw [hY hYZS hrY.symm] at this
      rw [this]
      exact hY _ (show rX + g u = rY by rw [hgu, hrY])
    · have := omegaAct_shift hd1 hε hqγ hZZS (by show Q0 d (rX + g w) = _; rw [hgw, hw'a]; exact ha)
      rw [hZ hZZS hrZ.symm] at this
      rw [this]
      congr 1
      exact Subtype.ext (show rX + g w = a by rw [hgw, hw'a])
  let F : {a // a ∈ S ∧ a ≠ rX ∧ a ≠ rY} → {Z' // Z' ≠ X ∧ Z' ≠ Y ∧
      ∃ π ∈ Sp2dOmega d ε, π X = X ∧ π Y = Y ∧ π Zp = Z'} := fun a =>
    ⟨e.symm ⟨a.1, (Finset.mem_filter.1 a.2.1).2.1⟩,
      htarget a.1 _ (Finset.mem_filter.1 a.2.1).2.2 a.2.2.1 a.2.2.2⟩
  have hF : Function.Injective F := fun a b h => by
    have := congrArg (fun Q => (e Q.1 : V2 d)) h
    exact Subtype.ext (by simpa [F] using this)
  have h1 := Nat.card_le_card_of_injective F hF
  have h2 : S.card ≤ Nat.card {a // a ∈ S ∧ a ≠ rX ∧ a ≠ rY} + 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : S ⊆ (Finset.univ.filter fun a => a ∈ S ∧ a ≠ rX ∧ a ≠ rY) ∪ {rX, rY} := by
      intro a ha
      by_cases h1 : a = rX
      · simp [h1]
      by_cases h2 : a = rY
      · simp [h2]
      simp [ha, h1, h2]
    calc S.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left (Finset.card_le_two) _
  have h3 := card_one_ge hu (cEps ε) κ
  have hn : Nat.card (OmegaEps (stdSympF2 d) d ε) ≤ 4 ^ d := by
    rw [← card_V2, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun Q => (e Q : V2 d)) fun A B h =>
      e.injective (Subtype.ext h)
  have h8 : (8 : ℤ) ≤ 2 ^ d := by
    calc (8 : ℤ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have h4 : (4 : ℤ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  set N := Nat.card {Z' // Z' ≠ X ∧ Z' ≠ Y ∧ ∃ π ∈ Sp2dOmega d ε, π X = X ∧ π Y = Y ∧ π Zp = Z'}
  have hN : (2 : ℤ) ^ d ≤ N := by
    have : (S.card : ℤ) ≤ N + 2 := by exact_mod_cast h2.trans (by omega)
    have h9 : (8 : ℤ) * 2 ^ d ≤ 2 ^ d * 2 ^ d := by nlinarith
    linarith
  have hN' : 2 ^ d ≤ N := by exact_mod_cast hN
  calc Nat.card (OmegaEps (stdSympF2 d) d ε) ≤ 4 ^ d := hn
    _ = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
    _ ≤ N * N := Nat.mul_le_mul hN' hN'
    _ = N ^ 2 := (sq N).symm
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- **Lemma 4.6, family (Q)**: `C_* = ∅`. -/
theorem cstar_empty_Q (hW : WittQuadraticChar2) {G : Subgroup (Perm Ω)} (hd : 3 ≤ d) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (ι : Ω ≃ OmegaEps (stdSympF2 d) d ε) (hG : tr ι G = Sp2dOmega d ε)
    (s : Finset Ω) : s ∉ Cstar G := by
  intro hs
  have hs0 := hs
  obtain ⟨h3, x, hx, y, hy, hxy, -⟩ := hs0
  obtain ⟨z, -, hzx, hzy, rfl⟩ := exists_third h3 hx hy hxy
  have hmany : ∀ x y z : Ω, x ≠ y → x ≠ z → y ≠ z → ¬ False →
      Fintype.card Ω ≤ Nat.card {z' // z' ≠ x ∧ z' ≠ y ∧ ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z'} ^ 2 := by
    intro x y z hxy hxz hyz _
    have hm := stab_orbit_Q hW hd hε (ι.injective.ne hxy) (ι.injective.ne hxz) (ι.injective.ne hyz)
    rw [← Nat.card_congr ι, Nat.card_eq_fintype_card] at hm
    have hmap : ∀ Z' : {Z' // Z' ≠ ι x ∧ Z' ≠ ι y ∧
        ∃ π ∈ Sp2dOmega d ε, π (ι x) = ι x ∧ π (ι y) = ι y ∧ π (ι z) = Z'},
        ι.symm Z'.1 ≠ x ∧ ι.symm Z'.1 ≠ y ∧ ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = ι.symm Z'.1 := by
      rintro ⟨Z', h1, h2, π, hπ, hπx, hπy, hπz⟩
      rw [← hG] at hπ
      obtain ⟨g, hg, hgπ⟩ := exists_of_mem_tr hπ
      refine ⟨fun h => h1 (by rw [← h]; simp), fun h => h2 (by rw [← h]; simp), g, hg,
        ι.injective ?_, ι.injective ?_, ι.injective ?_⟩
      · rw [← hgπ, hπx]
      · rw [← hgπ, hπy]
      · rw [← hgπ, Equiv.apply_symm_apply]; exact hπz
    refine hm.trans (Nat.pow_le_pow_left (Nat.card_le_card_of_injective
      (fun Z' => ⟨ι.symm Z'.1, hmap Z'⟩) fun a b h => ?_) 2)
    exact Subtype.ext (ι.symm.injective (congrArg Subtype.val h))
  have hfew : ∀ x y : Ω, x ≠ y →
      Nat.card {z // z ≠ x ∧ z ≠ y ∧ False} ^ 2 < Fintype.card Ω := fun x y _ => by
    have : Nat.card {z : Ω // z ≠ x ∧ z ≠ y ∧ False} = 0 := by simp
    rw [this, zero_pow two_ne_zero]
    exact Fintype.card_pos_iff.2 ⟨x⟩
  exact (cstar_iff_of (col := fun _ _ _ => False) G (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ _ h => h) hfew hmany hxy (Ne.symm hzx) (Ne.symm hzy)).1 hs
end GaloisGroups.E2E.Geometry
