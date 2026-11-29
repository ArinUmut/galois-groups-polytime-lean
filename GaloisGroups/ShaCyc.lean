import Mathlib

/-!
# Classes invisible to cyclic subgroups (Theorem 6.4 of the paper, partial)

For an abelian group `G` (written additively) and trivial coefficients `A`, a 2-cocycle is
`f : G × G → A` with `f (u + v, w) + f (u, v) = f (v, w) + f (u, v + w)`, and it is a coboundary if
`f (u, v) = x v - x (u + v) + x u` for some `x : G → A`. These are Mathlib's `IsCocycle₂` and
`IsCoboundary₂` for the trivial action, written additively. The class of `f` lies in
`Sha_cyc(G) = ker (H²(G, A) → ∏_{C cyclic} H²(C, A))` iff `f` is a coboundary on every cyclic
subgroup (`IsCycTrivial`).

* `shaCycVanishes_of_cyclic`: `Sha_cyc = 0` for cyclic groups.
* `shaCycVanishes_of_elementary`: `Sha_cyc(V, 𝔽₂) = 0` for every elementary abelian 2-group `V`
  (any `ZMod 2`-module). Proof: a cocycle that is trivial on cyclic subgroups is normalized and
  vanishes on the diagonal after subtracting a constant, hence symmetric; the extension group
  `TwistedExt V` it defines has exponent 2, so it is an `𝔽₂`-vector space and the projection to `V`
  splits linearly.
* `not_shaCycVanishes_prod`: `Sha_cyc(C_{2^a} × C_{2^b}, 𝔽₂) ≠ 0` for `a ≥ 2`, `b ≥ 1`, with the
  cocycle `f(u, v) = (u₁ mod 2)(v₂ mod 2)` (the cup product `y₁ y₂`). It is not symmetric, so it is
  not a coboundary; on a cyclic subgroup it is the coboundary of `k g ↦ ⌊k / 2⌋ mod 2`.
-/

namespace GaloisGroups

section Defs

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

/-- The 2-cocycle condition for trivial coefficients. -/
def IsCocycle2 (f : G × G → A) : Prop :=
  ∀ u v w : G, f (u + v, w) + f (u, v) = f (v, w) + f (u, v + w)

/-- The 2-coboundary condition for trivial coefficients. -/
def IsCoboundary2 (f : G × G → A) : Prop :=
  ∃ x : G → A, ∀ u v : G, f (u, v) = x v - x (u + v) + x u

/-- `f` restricted to the subgroup `C` is a coboundary. -/
def IsCoboundaryOn (C : AddSubgroup G) (f : G × G → A) : Prop :=
  ∃ x : G → A, ∀ u ∈ C, ∀ v ∈ C, f (u, v) = x v - x (u + v) + x u

/-- `f` is a coboundary on every cyclic subgroup: its class lies in `Sha_cyc`. -/
def IsCycTrivial (f : G × G → A) : Prop :=
  ∀ g : G, IsCoboundaryOn (AddSubgroup.zmultiples g) f

variable (G A) in
/-- `Sha_cyc(G, A) = 0`: every 2-cocycle that is trivial on all cyclic subgroups is a coboundary. -/
def ShaCycVanishes : Prop :=
  ∀ f : G × G → A, IsCocycle2 f → IsCycTrivial f → IsCoboundary2 f

theorem IsCoboundary2.isCocycle2 {f : G × G → A} (hf : IsCoboundary2 f) : IsCocycle2 f := by
  obtain ⟨x, hx⟩ := hf
  intro u v w
  simp only [hx]
  rw [add_assoc u v w]
  abel

/-- Coboundaries on an abelian group are symmetric. -/
theorem IsCoboundary2.symm {f : G × G → A} (hf : IsCoboundary2 f) (u v : G) :
    f (u, v) = f (v, u) := by
  obtain ⟨x, hx⟩ := hf
  rw [hx, hx, add_comm u v]
  abel

/-- **`Sha_cyc` vanishes for cyclic groups.** -/
theorem shaCycVanishes_of_cyclic (g₀ : G) (hg₀ : ∀ u : G, u ∈ AddSubgroup.zmultiples g₀) :
    ShaCycVanishes G A := by
  intro f _ hcyc
  obtain ⟨x, hx⟩ := hcyc g₀
  exact ⟨x, fun u v => hx u (hg₀ u) v (hg₀ v)⟩

theorem IsCocycle2.apply_zero_left {f : G × G → A} (hf : IsCocycle2 f) (w : G) :
    f (0, w) = f (0, 0) := by
  have h := hf 0 0 w
  rw [zero_add, zero_add] at h
  exact (add_left_cancel h).symm

theorem IsCocycle2.apply_zero_right {f : G × G → A} (hf : IsCocycle2 f) (u : G) :
    f (u, 0) = f (0, 0) := by
  have h := hf u 0 0
  rw [add_zero, add_zero] at h
  exact add_right_cancel h

end Defs

/-! ### Elementary abelian 2-groups -/

/-- The extension of `V` by `𝔽₂` defined by a 2-cocycle: pairs `(a, v)`. -/
@[ext]
structure TwistedExt (V : Type*) where
  /-- the `𝔽₂` coordinate -/
  a : ZMod 2
  /-- the `V` coordinate -/
  v : V

namespace TwistedExt

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The group law `(a, u) + (b, v) = (a + b + f(u, v), u + v)` for a normalized symmetric
2-cocycle `f` vanishing on the diagonal. -/
@[instance_reducible]
def addCommGroupOf (f : V × V → ZMod 2) (hf : IsCocycle2 f) (h0l : ∀ w, f (0, w) = 0)
    (hdiag : ∀ v, f (v, v) = 0) (hsymm : ∀ u v, f (u, v) = f (v, u)) :
    AddCommGroup (TwistedExt V) :=
  letI : Add (TwistedExt V) := ⟨fun p q => ⟨p.a + q.a + f (p.v, q.v), p.v + q.v⟩⟩
  letI : Zero (TwistedExt V) := ⟨⟨0, 0⟩⟩
  letI : Neg (TwistedExt V) := ⟨fun p => p⟩
  { AddGroup.ofLeftAxioms
      (fun p q r => by
        ext
        · show p.a + q.a + f (p.v, q.v) + r.a + f (p.v + q.v, r.v) =
            p.a + (q.a + r.a + f (q.v, r.v)) + f (p.v, q.v + r.v)
          linear_combination hf p.v q.v r.v
        · show p.v + q.v + r.v = p.v + (q.v + r.v)
          exact add_assoc _ _ _)
      (fun p => by
        ext
        · show 0 + p.a + f (0, p.v) = p.a
          rw [h0l, zero_add, add_zero]
        · show 0 + p.v = p.v
          exact zero_add _)
      (fun p => by
        ext
        · show p.a + p.a + f (p.v, p.v) = 0
          rw [hdiag, add_zero]
          exact CharTwo.add_self_eq_zero _
        · show p.v + p.v = 0
          exact ZModModule.add_self _) with
    add_comm := fun p q => by
      ext
      · show p.a + q.a + f (p.v, q.v) = q.a + p.a + f (q.v, p.v)
        rw [hsymm]
        ring
      · show p.v + q.v = q.v + p.v
        exact add_comm _ _ }

end TwistedExt

section Elementary

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- On the cyclic subgroup `⟨v⟩`, a coboundary takes the same value at `(v, v)` and `(0, 0)`. -/
theorem apply_self_eq_of_isCoboundaryOn {f : V × V → ZMod 2} {v : V}
    (h : IsCoboundaryOn (AddSubgroup.zmultiples v) f) : f (v, v) = f (0, 0) := by
  obtain ⟨x, hx⟩ := h
  have h1 := hx v (AddSubgroup.mem_zmultiples v) v (AddSubgroup.mem_zmultiples v)
  have h0 := hx 0 (AddSubgroup.zero_mem _) 0 (AddSubgroup.zero_mem _)
  rw [ZModModule.add_self] at h1
  rw [zero_add] at h0
  rw [h1, h0]
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination (x v - x 0) * two

/-- **`Sha_cyc` vanishes for elementary abelian 2-groups** (Theorem 6.4(1), elementary abelian
case). -/
theorem shaCycVanishes_of_elementary : ShaCycVanishes V (ZMod 2) := by
  intro f hf hcyc
  have two : (2 : ZMod 2) = 0 := rfl
  set c := f (0, 0) with hc
  set f' : V × V → ZMod 2 := fun q => f q - c with hf'
  have hf'c : IsCocycle2 f' := by
    intro u v w
    simp only [hf']
    linear_combination hf u v w
  have h0l : ∀ w, f' (0, w) = 0 := fun w => by
    simp only [hf', hf.apply_zero_left w, hc, sub_self]
  have h0r : ∀ u, f' (u, 0) = 0 := fun u => by
    simp only [hf', hf.apply_zero_right u, hc, sub_self]
  have hdiag : ∀ v, f' (v, v) = 0 := fun v => by
    simp only [hf', apply_self_eq_of_isCoboundaryOn (hcyc v), hc, sub_self]
  -- `f'` is symmetric
  have hsymm : ∀ u v, f' (u, v) = f' (v, u) := by
    intro u v
    have e1 := hf'c u v (u + v)
    have e2 := hf'c v v u
    rw [hdiag (u + v), show v + (u + v) = u by
      rw [add_comm u v, ← add_assoc, ZModModule.add_self, zero_add], hdiag u] at e1
    rw [ZModModule.add_self, h0l, hdiag v, add_comm v u] at e2
    linear_combination e1 + e2 + f' (v, u + v) * two
  let E := TwistedExt.addCommGroupOf f' hf'c h0l hdiag hsymm
  have h2 : ∀ q : TwistedExt V, (2 : ℕ) • q = 0 := by
    intro q
    rw [two_nsmul]
    exact neg_add_cancel q
  let : Module (ZMod 2) (TwistedExt V) := AddCommGroup.zmodModule h2
  let π : TwistedExt V →+ V :=
    { toFun := fun q => q.v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : LinearMap.range (π.toZModLinearMap 2) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    exact ⟨⟨0, w⟩, rfl⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (π.toZModLinearMap 2) hsurj
  have hsv : ∀ w, (s w).v = w := fun w => LinearMap.congr_fun hs w
  refine ⟨fun w => (s w).a + c, fun u v => ?_⟩
  have hadd := s.map_add u v
  have h1 : (s (u + v)).a = (s u).a + (s v).a + f' ((s u).v, (s v).v) :=
    congrArg TwistedExt.a hadd
  rw [hsv, hsv] at h1
  have hf_eq : f (u, v) = f' (u, v) + c := by simp only [hf', sub_add_cancel]
  rw [hf_eq]
  linear_combination h1 + f' (u, v) * two

end Elementary

/-! ### `C_{2^a} × C_{2^b}`: a nonzero class invisible to cyclic subgroups -/

section NonVanishing

/-- Reduction mod 2 on `ZMod (2 ^ n)`, `n ≠ 0`. -/
abbrev red2 {n : ℕ} (hn : n ≠ 0) : ZMod (2 ^ n) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 hn) (ZMod 2)

/-- The cocycle `y₁ ∪ y₂` on `C_{2^a} × C_{2^b}`: `f(u, v) = (u₁ mod 2)(v₂ mod 2)`. -/
def cupCocycle {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (q : (ZMod (2 ^ a) × ZMod (2 ^ b)) × (ZMod (2 ^ a) × ZMod (2 ^ b))) : ZMod 2 :=
  red2 ha q.1.1 * red2 hb q.2.2

/-- The "second binary digit" `t ↦ ⌊t / 2⌋ mod 2` on `ZMod 4`. -/
def bit1 (t : ZMod 4) : ZMod 2 := ((t.val / 2 % 2 : ℕ) : ZMod 2)

theorem bit1_add (s t : ZMod 4) :
    bit1 s + bit1 t + bit1 (s + t) = ((s.val : ℕ) : ZMod 2) * ((t.val : ℕ) : ZMod 2) := by
  revert s t
  decide

theorem natCast_val_intCast_four (k : ℤ) : (((k : ZMod 4).val : ℕ) : ZMod 2) = (k : ZMod 2) := by
  rw [ZMod.natCast_val, ZMod.cast_intCast (by norm_num : 2 ∣ 4)]

theorem cupCocycle_isCocycle2 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCocycle2 (cupCocycle ha hb) := by
  intro u v w
  simp only [cupCocycle, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem zmod_two_mul_eq_one {s t : ZMod 2} (h : s * t = 1) : s = 1 ∧ t = 1 := by
  revert s t
  decide

theorem cupCocycle_isCycTrivial {a b : ℕ} (ha : 2 ≤ a) (hb : b ≠ 0) :
    IsCycTrivial (cupCocycle (show a ≠ 0 by omega) hb) := by
  intro g
  have ha0 : a ≠ 0 := by omega
  have hval : ∀ k : ℤ, ∀ l : ℤ, cupCocycle ha0 hb (k • g, l • g) =
      (k : ZMod 2) * (l : ZMod 2) * (red2 ha0 g.1 * red2 hb g.2) := by
    intro k l
    show red2 ha0 (k • g).1 * red2 hb (l • g).2 = _
    rw [Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_mul, map_intCast,
      map_intCast]
    ring
  by_cases h0 : red2 ha0 g.1 * red2 hb g.2 = 0
  · refine ⟨fun _ => 0, fun u hu v hv => ?_⟩
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    rw [hval, h0, mul_zero]
    simp
  · have h1 : red2 ha0 g.1 * red2 hb g.2 = 1 := by
      have : ∀ s : ZMod 2, s ≠ 0 → s = 1 := by decide
      exact this _ h0
    obtain ⟨hg1, -⟩ := zmod_two_mul_eq_one h1
    -- `g.1` is a unit in `ZMod (2 ^ a)`
    have hunit : IsUnit g.1 := by
      rw [← ZMod.natCast_zmod_val g.1, ZMod.isUnit_iff_coprime]
      have hodd : ((g.1.val : ℕ) : ZMod 2) = 1 := by
        rw [ZMod.natCast_val]
        exact hg1
      exact Nat.Coprime.pow_right a (Nat.coprime_two_right.mpr (ZMod.natCast_eq_one_iff_odd.mp hodd))
    have h4 : 4 ∣ 2 ^ a := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
      rw [pow_add]
      exact Dvd.dvd.mul_right (by norm_num) _
    let r : ZMod (2 ^ a) × ZMod (2 ^ b) → ZMod 4 := fun u => ZMod.castHom h4 (ZMod 4) (u.1 * g.1⁻¹)
    have hr : ∀ k : ℤ, r (k • g) = (k : ZMod 4) := by
      intro k
      show ZMod.castHom h4 (ZMod 4) ((k • g).1 * g.1⁻¹) = _
      rw [Prod.smul_fst, zsmul_eq_mul, mul_assoc, ZMod.mul_inv_of_unit _ hunit, mul_one, map_intCast]
    refine ⟨fun u => bit1 (r u), fun u hu v hv => ?_⟩
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    dsimp only
    rw [hval, h1, mul_one, ← add_zsmul, hr, hr, hr, Int.cast_add]
    have key := bit1_add (k : ZMod 4) (l : ZMod 4)
    rw [natCast_val_intCast_four, natCast_val_intCast_four] at key
    have two : (2 : ZMod 2) = 0 := rfl
    linear_combination key + ((k : ZMod 2) * (l : ZMod 2) - bit1 (l : ZMod 4) - bit1 (k : ZMod 4)) * two

/-- **`Sha_cyc(C_{2^a} × C_{2^b}, 𝔽₂) ≠ 0`** for `a ≥ 2`, `b ≥ 1` (Theorem 6.4(2), first case):
the cup product `y₁ y₂` is trivial on every cyclic subgroup but is not a coboundary. -/
theorem not_shaCycVanishes_prod {a b : ℕ} (ha : 2 ≤ a) (hb : b ≠ 0) :
    ¬ ShaCycVanishes (ZMod (2 ^ a) × ZMod (2 ^ b)) (ZMod 2) := by
  intro h
  have ha0 : a ≠ 0 := by omega
  have hcob := h _ (cupCocycle_isCocycle2 ha0 hb) (cupCocycle_isCycTrivial ha hb)
  have hs := hcob.symm ((1 : ZMod (2 ^ a)), (0 : ZMod (2 ^ b))) ((0 : ZMod (2 ^ a)), (1 : ZMod (2 ^ b)))
  simp only [cupCocycle, map_one, map_zero, mul_one, mul_zero] at hs
  exact one_ne_zero hs

end NonVanishing

/-! ### Comparison with Mathlib's `groupCohomology` -/

section MathlibBridge

open groupCohomology

variable {V : Type} [AddCommGroup V]

/-- The 2-cochain on `Multiplicative V` attached to `f : V × V → ZMod 2`. -/
def toMulCochain (f : V × V → ZMod 2) : Multiplicative V × Multiplicative V → ZMod 2 :=
  fun q => f (q.1.toAdd, q.2.toAdd)

/-- `IsCocycle2` is membership in Mathlib's `cocycles₂` of the trivial representation. -/
theorem mem_cocycles₂_trivial_iff (f : V × V → ZMod 2) :
    toMulCochain f ∈ cocycles₂ (Rep.trivial (ZMod 2) (Multiplicative V) (ZMod 2)) ↔
      IsCocycle2 f := by
  rw [mem_cocycles₂_iff]
  constructor
  · intro h u v w
    exact h (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) (Multiplicative.ofAdd w)
  · intro h g g' g''
    exact h g.toAdd g'.toAdd g''.toAdd

/-- `IsCoboundary2` is membership in Mathlib's `coboundaries₂` of the trivial representation. -/
theorem mem_coboundaries₂_trivial_iff (f : V × V → ZMod 2) :
    toMulCochain f ∈ coboundaries₂ (Rep.trivial (ZMod 2) (Multiplicative V) (ZMod 2)) ↔
      IsCoboundary2 f := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun v => x (Multiplicative.ofAdd v), fun u v => ?_⟩
    have := congrFun hx (Multiplicative.ofAdd u, Multiplicative.ofAdd v)
    exact this.symm
  · rintro ⟨x, hx⟩
    refine ⟨fun g => x g.toAdd, funext fun q => ?_⟩
    exact (hx q.1.toAdd q.2.toAdd).symm

/-- For a cocycle `f`, its class in Mathlib's `H²(Multiplicative V, 𝔽₂)` vanishes iff `f` is a
coboundary. -/
theorem H2π_eq_zero_iff_isCoboundary2 (f : V × V → ZMod 2) (hf : IsCocycle2 f) :
    H2π (Rep.trivial (ZMod 2) (Multiplicative V) (ZMod 2))
        ⟨toMulCochain f, (mem_cocycles₂_trivial_iff f).mpr hf⟩ = 0 ↔ IsCoboundary2 f := by
  rw [H2π_eq_zero_iff]
  exact mem_coboundaries₂_trivial_iff f

end MathlibBridge

end GaloisGroups