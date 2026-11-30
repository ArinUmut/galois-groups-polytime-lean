import GaloisGroups.E2E.Geometry.QCompl

/-!
# Family (Q): completions are the zero-sum blocks (step 2)

`isComplG_iff_sum`: for distinct labels `x, y, z, w` of family (Q) (`d ≥ 4`),
`IsComplG G x y z w ↔ R w = R x + R y + R z`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d n : ℕ} {ε : ℤ}

theorem add_self_two' (s : V2 d) : s + s = 0 := add_self_V2 s

theorem isComplG_iff_sum (hd : 4 ≤ d) (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε) {G : Subgroup (Perm (Fin n))}
    (hG : tr ι G = Sp2dOmega d ε) {x y z w : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    IsComplG G x y z w ↔
      Rv hd1 hε ι w = Rv hd1 hε ι x + Rv hd1 hε ι y + Rv hd1 hε ι z := by
  set R := Rv hd1 hε ι with hR
  constructor
  · intro hc
    by_contra hne
    have hne' : ∀ {a b : Fin n}, a ≠ b → R a + R b ≠ 0 := fun hab h0 =>
      hab (Rv_inj hd1 hε ι (eq_of_add_eq_zero_V2 h0))
    have hxx : R x + R x = 0 := add_self_V2 _
    have u1 : R x + R y ≠ 0 := hne' hxy
    have u2 : R x + R z ≠ 0 := hne' hxz
    have u3 : R x + R w ≠ 0 := hne' hxw
    have u12 : (R x + R y) + (R x + R z) ≠ 0 := by
      have : (R x + R y) + (R x + R z) = R y + R z := by
        rw [add_add_add_comm, hxx, zero_add]
      rw [this]; exact hne' hyz
    have u13 : (R x + R y) + (R x + R w) ≠ 0 := by
      have : (R x + R y) + (R x + R w) = R y + R w := by
        rw [add_add_add_comm, hxx, zero_add]
      rw [this]; exact hne' hyw
    have u23 : (R x + R z) + (R x + R w) ≠ 0 := by
      have : (R x + R z) + (R x + R w) = R z + R w := by
        rw [add_add_add_comm, hxx, zero_add]
      rw [this]; exact hne' hzw
    have u123 : (R x + R y) + (R x + R z) + (R x + R w) ≠ 0 := by
      intro h0
      apply hne
      have : (R x + R y) + (R x + R z) + (R x + R w) = R x + R y + R z + R w := by
        have e : (R x + R y) + (R x + R z) + (R x + R w) =
            (R x + R x) + R x + R y + R z + R w := by abel
        rw [e, hxx, zero_add]
      rw [this] at h0
      have h1 := eq_of_add_eq_zero_V2 h0
      exact h1.symm
    obtain ⟨a, ha0, ha1, ha2, ha3⟩ := exists_three hd u1 u2 u3 u12 u13 u23 u123 (cEps ε + 1)
      (stdSympF2 d (R x + R y) (R x)) (stdSympF2 d (R x + R z) (R x))
      (stdSympF2 d (R x + R w) (R x) + 1)
    set v := a + R x with hv
    -- the values Q_t(v) = Q₀(v) + B(R t, v)
    have hQx : Q0 d v + stdSympF2 d (R x) v = 1 := by
      have h0c := Q0_Rv hd1 hε ι x
      rw [← hR] at h0c
      rw [hv, Q0_polar, B_add_right, B_self, add_zero, B_comm (R x) a, ha0, h0c]
      generalize cEps ε = c
      generalize stdSympF2 d a (R x) = b
      revert c b
      decide
    have hshift : ∀ t : Fin n, Q0 d v + stdSympF2 d (R t) v =
        (Q0 d v + stdSympF2 d (R x) v) + stdSympF2 d (R x + R t) v := by
      intro t
      rw [B_add_left]
      generalize Q0 d v = a1
      generalize stdSympF2 d (R x) v = a2
      generalize stdSympF2 d (R t) v = a3
      revert a1 a2 a3
      decide
    have hB1 : stdSympF2 d (R x + R y) v = 0 := by
      rw [hv, B_add_right, ha1]
      generalize stdSympF2 d (R x + R y) (R x) = b
      revert b; decide
    have hB2 : stdSympF2 d (R x + R z) v = 0 := by
      rw [hv, B_add_right, ha2]
      generalize stdSympF2 d (R x + R z) (R x) = b
      revert b; decide
    have hB3 : stdSympF2 d (R x + R w) v = 1 := by
      rw [hv, B_add_right, ha3]
      generalize stdSympF2 d (R x + R w) (R x) = b
      revert b; decide
    have hQy : Q0 d v + stdSympF2 d (R y) v = 1 := by rw [hshift y, hQx, hB1]; rfl
    have hQz : Q0 d v + stdSympF2 d (R z) v = 1 := by rw [hshift z, hQx, hB2]; rfl
    have hQw : Q0 d v + stdSympF2 d (R w) v = 0 := by rw [hshift w, hQx, hB3]; rfl
    have hfix : ∀ t : Fin n, Q0 d v + stdSympF2 d (R t) v = 1 → gv ι v t = t := by
      intro t ht
      apply Rv_inj hd1 hε ι
      rw [Rv_gv hd1 hε ι v t, ← hR, ht]
      have : (1 : ZMod 2) + 1 = 0 := rfl
      rw [this, zero_smul, add_zero]
    have hmove := hc (gv ι v) (gv_mem ι hG v) (hfix x hQx) (hfix y hQy) (hfix z hQz)
    have hRw := congrArg (Rv hd1 hε ι) hmove
    rw [Rv_gv hd1 hε ι v w, ← hR, hQw] at hRw
    have h1 : (1 : ZMod 2) • v = 0 := by
      have : (0 : ZMod 2) + 1 = 1 := rfl
      rw [this] at hRw
      exact add_eq_left.1 hRw
    rw [one_smul] at h1
    rw [h1, Q0_zero, B_zero_right] at hQx
    exact absurd hQx (by decide)
  · intro hsum g hg hgx hgy hgz
    obtain ⟨γ, s, hγs⟩ := R_affine hd1 hε ι hG hg
    have hs2 : s + s = 0 := add_self_V2 s
    have hγx : (γ : Perm (V2 d)) (R x) = R x + s := by
      have := hγs x
      rw [hgx] at this
      calc (γ : Perm (V2 d)) (R x) = ((γ : Perm (V2 d)) (R x) + s) + s := by rw [add_assoc, hs2, add_zero]
        _ = R x + s := by rw [← this]
    have hγy : (γ : Perm (V2 d)) (R y) = R y + s := by
      have := hγs y
      rw [hgy] at this
      calc (γ : Perm (V2 d)) (R y) = ((γ : Perm (V2 d)) (R y) + s) + s := by rw [add_assoc, hs2, add_zero]
        _ = R y + s := by rw [← this]
    have hγz : (γ : Perm (V2 d)) (R z) = R z + s := by
      have := hγs z
      rw [hgz] at this
      calc (γ : Perm (V2 d)) (R z) = ((γ : Perm (V2 d)) (R z) + s) + s := by rw [add_assoc, hs2, add_zero]
        _ = R z + s := by rw [← this]
    apply Rv_inj hd1 hε ι
    rw [hγs w]
    change (γ : Perm (V2 d)) (R w) + s = R w
    rw [hsum, γ.2.1, γ.2.1, hγx, hγy, hγz]
    have e : R x + s + (R y + s) + (R z + s) + s = R x + R y + R z + (s + s) + (s + s) := by abel
    rw [e, hs2, add_zero, add_zero]

end GaloisGroups.E2E.Geometry
