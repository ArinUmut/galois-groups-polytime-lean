import GaloisGroups.E2E.Geometry.QModel

/-!
# Permutations of `Ω^ε` preserving the blocks lie in `Sp_{2d}(2)` (Proposition 4.8, family (Q))

Write `Z = {r ∈ V : Q₀(r) = c}` for the coordinates of `Ω^ε` (`Q = Q₀ + λ_r`). The blocks are the
`4`-subsets of `Z` with sum `0`, i.e. the affine planes `{Q, Q + λ_v, Q + λ_w, Q + λ_{v+w}}` inside
`Ω^ε`.

This file is the union–find argument of the paper. For a permutation `h` of `Z` mapping blocks to
blocks, `h(a + v) + h(a)` depends only on `v` (`diff_eq`: two pairs with difference `v` form a block,
or one is the other reversed); this is the class of the pair, and `φ(v)` is its value. Composing
pairs makes `φ` additive (`phiQ_add`, using a base point `a` with `a, a + v, a + v + w ∈ Z` from
`exists_two`), and `h(r) = φ(r) + t` on `Z`. The affine map `x ↦ φ(x) + t` maps `Z` onto `Z`, hence
preserves `Q₀`, hence `φ` preserves `B` (second differences of `Q₀`) and `Q₀(t) = 0`
(`zeroSum_affine`). Transported to `Ω^ε`, `h` is the action of `φ ∈ Sp(V, B)` (`mem_Sp2dOmega_of_blocks`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d : ℕ} {c : ZMod 2}

/-- The coordinates `{r : Q₀(r) = c}` of `Ω^ε`. -/
abbrev ZS (d : ℕ) (c : ZMod 2) := {r : V2 d // Q0 d r = c}

/-- `h` maps `4`-subsets of `Z` with sum `0` to `4`-subsets with sum `0`. -/
def ZeroSumPres (h : Perm (ZS d c)) : Prop :=
  ∀ a b e f : ZS d c, a ≠ b → a ≠ e → a ≠ f → b ≠ e → b ≠ f → e ≠ f →
    (a : V2 d) + b + e + f = 0 → (h a : V2 d) + h b + h e + h f = 0

theorem mem_ZS_add_iff {a : V2 d} (ha : Q0 d a = c) (v : V2 d) :
    Q0 d (a + v) = c ↔ stdSympF2 d v a = Q0 d v := by
  rw [Q0_polar, ha, B_comm a v]
  clear ha
  generalize Q0 d v = x
  generalize stdSympF2 d v a = y
  revert x y
  generalize c = k
  revert k
  decide

theorem zmod2_eq_of_iff (y z k : ZMod 2) (h : y = k ↔ z = k) : y = z := by
  revert y z k; decide

theorem add_add_V2 (x y : V2 d) : x + y + y = x := by rw [add_assoc, add_self_V2, add_zero]

variable {h : Perm (ZS d c)}

/-- **The class of a pair is its difference vector**: `h(a + v) + h(a)` does not depend on `a`. -/
theorem diff_eq (hP : ZeroSumPres h) {v : V2 d} (a a' p p' : ZS d c) (hp : (p : V2 d) = a + v)
    (hp' : (p' : V2 d) = a' + v) : (h p : V2 d) + h a = h p' + h a' := by
  by_cases hv : v = 0
  · subst hv
    rw [add_zero] at hp hp'
    rw [Subtype.ext hp, Subtype.ext hp', add_self_V2, add_self_V2]
  by_cases h1 : a' = a
  · subst h1
    rw [Subtype.ext (hp.trans hp'.symm)]
  by_cases h2 : a' = p
  · subst h2
    have : p' = a := Subtype.ext (by rw [hp', hp, add_add_V2])
    rw [this, add_comm]
  have hne : ∀ {x y : ZS d c}, (x : V2 d) = y + v → x ≠ y := fun {x y} hx e => by
    apply hv
    rw [e] at hx
    exact (by simpa using congrArg (fun z => z - (y : V2 d)) hx : (0 : V2 d) = v).symm
  have ha_p' : a ≠ p' := by
    intro e; subst e; apply h2; apply Subtype.ext
    rw [hp, hp', add_add_V2]
  have hp_p' : p ≠ p' := by
    intro e; subst e; apply h1; apply Subtype.ext
    have := hp.symm.trans hp'
    have := congrArg (· + v) this
    simpa [add_add_V2] using this.symm
  have hs : (a : V2 d) + p + a' + p' = 0 := by
    rw [hp, hp']
    have : (a : V2 d) + (a + v) + a' + (a' + v) = (a + a) + (a' + a') + (v + v) := by abel
    rw [this]; simp [add_self_V2]
  have := hP a p a' p' (hne hp).symm (Ne.symm h1) ha_p' (Ne.symm h2) hp_p' (hne hp').symm hs
  apply eq_of_add_eq_zero_V2
  rw [← this]; abel

/-- `φ(v)`: the common value of `h(a + v) + h(a)`. -/
noncomputable def phiQ (h : Perm (ZS d c)) (v : V2 d) : V2 d :=
  if hex : ∃ a p : ZS d c, (p : V2 d) = a + v then
    (h hex.choose_spec.choose : V2 d) + h hex.choose else 0

theorem phiQ_spec (hP : ZeroSumPres h) {v : V2 d} (a p : ZS d c) (hp : (p : V2 d) = a + v) :
    phiQ h v = h p + h a := by
  have hex : ∃ a p : ZS d c, (p : V2 d) = a + v := ⟨a, p, hp⟩
  rw [phiQ, dif_pos hex]
  exact diff_eq hP _ _ _ _ hex.choose_spec.choose_spec hp

theorem exists_pair (hd : 2 ≤ d) (v : V2 d) (a₀ : ZS d c) :
    ∃ a p : ZS d c, (p : V2 d) = a + v := by
  by_cases hv : v = 0
  · exact ⟨a₀, a₀, by rw [hv, add_zero]⟩
  obtain ⟨a, ha, hav⟩ := exists_one hd hv c (Q0 d v)
  exact ⟨⟨a, ha⟩, ⟨a + v, (mem_ZS_add_iff ha v).2 hav⟩, rfl⟩

theorem phiQ_zero (hP : ZeroSumPres h) (a₀ : ZS d c) : phiQ h 0 = 0 := by
  rw [phiQ_spec hP a₀ a₀ (add_zero _).symm, add_self_V2]

theorem phiQ_add (hd : 3 ≤ d) (hP : ZeroSumPres h) (a₀ : ZS d c) (v w : V2 d) :
    phiQ h (v + w) = phiQ h v + phiQ h w := by
  by_cases hv : v = 0
  · rw [hv, zero_add, phiQ_zero hP a₀, zero_add]
  by_cases hw : w = 0
  · rw [hw, add_zero, phiQ_zero hP a₀, add_zero]
  by_cases hvw : v = w
  · rw [hvw, add_self_V2, add_self_V2, phiQ_zero hP a₀]
  have hvw' : v + w ≠ 0 := fun e => hvw (eq_of_add_eq_zero_V2 e)
  have hv' : v + (v + w) ≠ 0 := by rw [← add_assoc, add_self_V2, zero_add]; exact hw
  obtain ⟨a, ha, h1, h2⟩ := exists_two hd hv hvw' hv' c (Q0 d v) (Q0 d (v + w))
  let A : ZS d c := ⟨a, ha⟩
  let P : ZS d c := ⟨a + v, (mem_ZS_add_iff ha v).2 h1⟩
  let R : ZS d c := ⟨a + (v + w), (mem_ZS_add_iff ha (v + w)).2 h2⟩
  rw [phiQ_spec hP A R rfl, phiQ_spec hP A P rfl, phiQ_spec hP P R (by simp [P, R, add_assoc])]
  have : ((h P : V2 d) + h A) + ((h R : V2 d) + h P) = h R + h A + (h P + h P) := by abel
  rw [this, add_self_V2, add_zero]

/-- The affine description of `h`. -/
theorem zeroSum_affine (hd : 3 ≤ d) (hP : ZeroSumPres h) (a₀ : ZS d c) :
    ∃ g ∈ sympPerms d, ∃ t : V2 d, Q0 d t = 0 ∧ (∀ x, Q0 d (g x + t) = Q0 d x) ∧
      ∀ r : ZS d c, (h r : V2 d) = g r + t := by
  have hd2 : 2 ≤ d := by omega
  have hadd := phiQ_add hd hP a₀
  have hinj : Function.Injective (phiQ h) := by
    intro x y hxy
    have hz : phiQ h (x + y) = 0 := by rw [hadd, hxy, add_self_V2]
    by_contra hne
    obtain ⟨a, p, hp⟩ := exists_pair hd2 (x + y) a₀
    rw [phiQ_spec hP a p hp] at hz
    have := h.injective (Subtype.ext (eq_of_add_eq_zero_V2 hz))
    apply hne
    apply eq_of_add_eq_zero_V2
    have h2 := congrArg (· + (a : V2 d)) hp
    simp only [this, add_self_V2] at h2
    rw [add_comm (a : V2 d), add_assoc, add_self_V2, add_zero] at h2
    exact h2.symm
  obtain ⟨g, hgx⟩ : ∃ g : Perm (V2 d), ∀ x, g x = phiQ h x :=
    ⟨Equiv.ofBijective _ hinj.bijective_of_finite, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : V2 d, t = (h a₀ : V2 d) + phiQ h a₀ := ⟨_, rfl⟩
  have hrep : ∀ r : ZS d c, (h r : V2 d) = g r + t := fun r => by
    have e1 := phiQ_spec hP a₀ r (show (r : V2 d) = a₀ + (r + a₀) by
      rw [add_comm (r : V2 d), ← add_assoc, add_self_V2, zero_add])
    have e2 := hadd (r + a₀) a₀
    rw [add_add_V2] at e2
    rw [hgx, e2, e1, ht]
    rw [show (h r : V2 d) + h a₀ + phiQ h a₀ + (h a₀ + phiQ h a₀) =
      h r + (h a₀ + h a₀) + (phiQ h a₀ + phiQ h a₀) by abel, add_self_V2, add_self_V2, add_zero,
      add_zero]
  -- the affine map `x ↦ g x + t` maps `Z` onto `Z`, so it preserves `Q₀`
  have hQ : ∀ x, Q0 d (g x + t) = Q0 d x := fun x => by
    have hiff : Q0 d (g x + t) = c ↔ Q0 d x = c := by
      constructor
      · intro hx
        obtain ⟨z, hz⟩ := h.surjective ⟨g x + t, hx⟩
        have e := congrArg Subtype.val hz
        rw [hrep] at e
        have := g.injective (add_right_cancel e)
        rw [← this]; exact z.2
      · intro hx
        rw [← hrep ⟨x, hx⟩]; exact (h ⟨x, hx⟩).2
    exact zmod2_eq_of_iff _ _ _ hiff
  have ht0 : Q0 d t = 0 := by
    have := hQ 0
    rw [hgx, phiQ_zero hP a₀, zero_add, Q0_zero] at this
    exact this
  -- second differences: `B(p, q) = Q₀(X + p + q) + Q₀(X + p) + Q₀(X + q) + Q₀(X)`
  have hsd : ∀ X p q : V2 d,
      stdSympF2 d p q = Q0 d (X + p + q) + Q0 d (X + p) + Q0 d (X + q) + Q0 d X := by
    intro X p q
    rw [Q0_polar (X + p) q, Q0_polar X q, B_add_left]
    generalize Q0 d (X + p) = a
    generalize Q0 d q = b
    generalize stdSympF2 d X q = e
    generalize stdSympF2 d p q = f
    generalize Q0 d X = k
    revert a b e f k
    decide
  refine ⟨g, ⟨fun x y => by rw [hgx, hgx, hgx, hadd], fun v w => ?_⟩, t, ht0, hQ, hrep⟩
  rw [hsd t (g v) (g w), hsd 0 v w]
  have e1 : t + g v + g w = g (v + w) + t := by rw [hgx, hgx, hgx, hadd]; abel
  have e2 : t + g v = g v + t := add_comm _ _
  have e3 : t + g w = g w + t := add_comm _ _
  have e4 : t = g 0 + t := by rw [hgx, phiQ_zero hP a₀, zero_add]
  rw [e1, e2, e3, hQ, hQ, hQ]
  conv_lhs => rw [e4, hQ]
  simp only [zero_add]

/-! ### `Ω^ε` in coordinates -/

/-- `c_ε`: `0` for `Ω^+`, `1` for `Ω^-`. -/
def cEps (ε : ℤ) : ZMod 2 := if ε = 1 then 0 else 1

theorem mem_omega_iff (hd : 1 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (r : V2 d) :
    (zeroCount (formOf r).1 : ℤ) = 2 ^ (2 * d - 1) + ε * 2 ^ (d - 1) ↔ Q0 d r = cEps ε := by
  constructor
  · intro h
    rw [zeroCount_formOf_int hd] at h
    have hp := two_pow_pos_int (d - 1)
    rcases hε with rfl | rfl
    · rcases zmod2_cases (Q0 d r) with hr | hr
      · exact hr
      · rw [hr, if_neg (by decide)] at h; linarith
    · rcases zmod2_cases (Q0 d r) with hr | hr
      · rw [hr, if_pos rfl] at h; linarith
      · exact hr
  · intro h
    exact formOf_mem hd ε hε r h

/-- `Ω^ε ≃ {r : Q₀(r) = c_ε}`, `Q₀ + λ_r ↦ r`. -/
noncomputable def omegaZ (hd : 1 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    OmegaEps (stdSympF2 d) d ε ≃ ZS d (cEps ε) where
  toFun Q := ⟨(formEquiv d).symm Q.1, by
    have hQ : Q.1 = formOf ((formEquiv d).symm Q.1) := ((formEquiv d).apply_symm_apply Q.1).symm
    have h := Q.2
    rw [hQ] at h
    exact (mem_omega_iff hd hε _).1 h⟩
  invFun r := ⟨formOf r.1, (mem_omega_iff hd hε r.1).2 r.2⟩
  left_inv Q := Subtype.ext ((formEquiv d).apply_symm_apply Q.1)
  right_inv r := Subtype.ext ((formEquiv d).symm_apply_apply r.1)

theorem omegaZ_symm_apply (hd : 1 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (r : ZS d (cEps ε))
    (x : V2 d) : ((omegaZ hd hε).symm r).1.1 x = Q0 d x + stdSympF2 d r x := rfl

/-- The blocks of `Ω^ε`: `4`-subsets whose coordinates sum to `0`. -/
def QBlocks (hd : 1 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : Set (Finset (OmegaEps (stdSympF2 d) d ε)) :=
  {s | s.card = 4 ∧ ∑ Q ∈ s, ((omegaZ hd hε Q : ZS d (cEps ε)) : V2 d) = 0}

theorem sum_four {α M : Type*} [DecidableEq α] [AddCommMonoid M] {a b e f : α} (g : α → M)
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f) :
    ({a, b, e, f} : Finset α).card = 4 ∧ ∑ x ∈ ({a, b, e, f} : Finset α), g x = g a + g b + g e + g f := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab, hae, haf]),
      Finset.card_insert_of_notMem (by simp [hbe, hbf]),
      Finset.card_insert_of_notMem (by simp [hef]), Finset.card_singleton]
  · rw [Finset.sum_insert (by simp [hab, hae, haf]), Finset.sum_insert (by simp [hbe, hbf]),
      Finset.sum_insert (by simp [hef]), Finset.sum_singleton]
    abel

open Classical in
/-- **A permutation of `Ω^ε` mapping blocks to blocks lies in `Sp_{2d}(2)`** (`d ≥ 3`). -/
theorem mem_Sp2dOmega_of_blocks (hd : 3 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {π : Perm (OmegaEps (stdSympF2 d) d ε)}
    (hπ : ∀ s ∈ QBlocks (by omega) hε, s.map π.toEmbedding ∈ QBlocks (by omega) hε) :
    π ∈ Sp2dOmega d ε := by
  have hd1 : 1 ≤ d := by omega
  set e := omegaZ hd1 hε
  set h : Perm (ZS d (cEps ε)) := e.permCongr π with hh
  have hhe : ∀ r, h r = e (π (e.symm r)) := fun r => rfl
  have hP : ZeroSumPres h := by
    intro a b x y hab hax hay hbx hby hxy hs
    have hne : ∀ {u v : ZS d (cEps ε)}, u ≠ v → e.symm u ≠ e.symm v := fun huv => e.symm.injective.ne huv
    obtain ⟨hc, hsum⟩ := sum_four (fun Q => ((e Q : ZS d (cEps ε)) : V2 d)) (hne hab) (hne hax)
      (hne hay) (hne hbx) (hne hby) (hne hxy)
    have hmem : ({e.symm a, e.symm b, e.symm x, e.symm y} : Finset _) ∈ QBlocks hd1 hε := by
      refine ⟨hc, ?_⟩
      rw [hsum]; simpa using hs
    have := hπ _ hmem
    have hπne : ∀ {u v : ZS d (cEps ε)}, u ≠ v → π (e.symm u) ≠ π (e.symm v) := fun huv =>
      π.injective.ne (hne huv)
    obtain ⟨-, hsum'⟩ := sum_four (fun Q => ((e Q : ZS d (cEps ε)) : V2 d)) (hπne hab) (hπne hax)
      (hπne hay) (hπne hbx) (hπne hby) (hπne hxy)
    have h2 := this.2
    simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] at h2
    rw [hsum'] at h2
    simpa [hhe] using h2
  obtain ⟨a₀⟩ : Nonempty (ZS d (cEps ε)) := by
    obtain ⟨a, p, -⟩ := exists_pair (c := cEps ε) (by omega : 2 ≤ d) 0
      ⟨_, (exists_one (by omega : 2 ≤ d) (v := ((Pi.single ⟨0, by omega⟩ 1 : Fin d → ZMod 2), 0))
        (by intro h0; have := congrArg (fun z => z.1 ⟨0, by omega⟩) h0; simp at this)
        (cEps ε) 0).choose_spec.1⟩
    exact ⟨a⟩
  obtain ⟨g, hg, t, ht0, hQ, hrep⟩ := zeroSum_affine hd hP a₀
  rw [← range_omegaAct]
  refine ⟨⟨g, hg⟩, Equiv.ext fun Q => ?_⟩
  -- `Q = Q₀ + λ_r` is sent to `Q₀ + λ_{g r + t}`
  obtain ⟨r, rfl⟩ := e.symm.surjective Q
  have hπQ : π (e.symm r) = e.symm (h r) := by rw [hhe, Equiv.symm_apply_apply]
  rw [hπQ]
  apply Subtype.ext; apply Subtype.ext; funext x
  rw [omegaAct_apply]
  change Q0 d ((g : Perm (V2 d))⁻¹ x) + stdSympF2 d r ((g : Perm (V2 d))⁻¹ x) =
    Q0 d x + stdSympF2 d (h r) x
  have hgi : g ((g : Perm (V2 d))⁻¹ x) = x := perm_apply_inv_self g x
  have h1 : Q0 d ((g : Perm (V2 d))⁻¹ x) = Q0 d (x + t) := by
    rw [← hQ ((g : Perm (V2 d))⁻¹ x), hgi]
  have h2 : stdSympF2 d r ((g : Perm (V2 d))⁻¹ x) = stdSympF2 d (g r) x := by
    rw [← hg.2 r ((g : Perm (V2 d))⁻¹ x), hgi]
  rw [h1, h2, hrep, Q0_polar, ht0, B_add_left, B_comm x t]
  generalize Q0 d x = a
  generalize stdSympF2 d t x = b
  generalize stdSympF2 d (g r) x = k
  revert a b k
  decide

end GaloisGroups.E2E.Geometry
