import GaloisGroups.E2E.Towers.ShaGeneral
import GaloisGroups.LemmaU

/-!
# Theorem 6.4 (1): `Ш_cyc(G) = 0` for cyclic, elementary abelian and iterated wreath products

A family of homomorphisms `φ_i : E_i → G` from finite groups *detects* the cohomology of `G` in
degrees `≤ 2` with `𝔽₂` coefficients (`Detects`) if the family is nonempty (degree `0`) and the
restrictions `H^n(G, 𝔽₂) → ∏_i H^n(E_i, 𝔽₂)` are injective for `n = 1, 2`. In degree `1` this says
that a homomorphism `G → 𝔽₂` vanishing on every `φ_i(E_i)` is zero; in degree `2`, that a cocycle
whose pullbacks are coboundaries is a coboundary.

Literature, as hypotheses:

* `AdemMilgramDetection` [AM04, Cor. VI.1.4]: `H*(W_{r+1}; 𝔽₂)` is detected by an elementary abelian
  subgroup together with `W_r × W_r`.
* `KunnethDetection` (Künneth formula): if families detect the cohomology of finite groups `A` and
  `B`, the products of their members detect the cohomology of `A × B`.

Proved here:

* `detects_pair_comp`: detection is transitive (refine the second member of a detecting pair by a
  detecting family of its source).
* `detects_elementary_wreathW`: by induction on `r`, the cohomology of `W_r` is detected by
  elementary abelian groups.
* `shaCycZero_of_detects`: a group whose cohomology is detected by elementary abelian groups has
  `Ш_cyc = 0`, since `Ш_cyc(E) = 0` for elementary abelian `E` (`shaCycZero_of_elementary`).
* `sha_W`: `Ш_cyc(W_r) = 0`. With `shaCycZero_of_cyclic'` and `shaCycZero_of_elementary` this is
  Theorem 6.4 (1); `not_shaCycZero_prod` is the first case of Theorem 6.4 (2).
-/

namespace GaloisGroups

/-- A homomorphism from a finite group into `G`, used as a member of a detecting family. -/
structure TestHom (G : Type) [Group G] where
  /-- the source group -/
  E : Type
  [grp : Group E]
  [fin : Finite E]
  /-- the homomorphism -/
  φ : E →* G

attribute [instance] TestHom.grp TestHom.fin

/-- **Detection** of `H^n(G, 𝔽₂)`, `n ≤ 2`, by a family of homomorphisms. -/
structure Detects {G : Type} [Group G] {ι : Type} (S : ι → TestHom G) : Prop where
  /-- degree `0`: the family is nonempty -/
  nonempty : Nonempty ι
  /-- degree `1`: a homomorphism `G → 𝔽₂` trivial on every member is trivial -/
  deg1 : ∀ χ : G →* Multiplicative (ZMod 2), (∀ i, χ.comp (S i).φ = 1) → χ = 1
  /-- degree `2`: a cocycle whose pullbacks are coboundaries is a coboundary -/
  deg2 : ∀ f : G × G → ZMod 2, IsCocycleT f → (∀ i, IsCoboundaryT (pullback (S i).φ f)) →
    IsCoboundaryT f

/-- The family of products of members of two families. -/
def prodFamily {A B : Type} [Group A] [Group B] {ι κ : Type} (SA : ι → TestHom A)
    (SB : κ → TestHom B) : ι × κ → TestHom (A × B) :=
  fun p => ⟨(SA p.1).E × (SB p.2).E, (SA p.1).φ.prodMap (SB p.2).φ⟩

/-- A family with two members. -/
def pairFamily {G : Type} [Group G] (T U : TestHom G) : Bool → TestHom G := fun b => cond b T U

/-- **Künneth formula, detection form** (stated as a hypothesis; Künneth formula for group
cohomology with field coefficients, e.g. [AM04, Ch. II]): if nonempty families detect
`H^{≤2}(A, 𝔽₂)` and `H^{≤2}(B, 𝔽₂)` for finite groups `A`, `B`, then the products of their members
detect `H^{≤2}(A × B, 𝔽₂)`. This is the form used in the proof of Theorem 6.4 (1): "if families
`{A_i}` and `{B_j}` detect the cohomology of `A` and `B`, then `{A_i × B_j}` detects that of
`A × B`". -/
def KunnethDetection : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (ι κ : Type) (SA : ι → TestHom A)
    (SB : κ → TestHom B), Detects SA → Detects SB → Detects (prodFamily SA SB)

/-- **Adem–Milgram detection** [AM04, Cor. VI.1.4], as cited in the proof of Theorem 6.4 (1):
the cohomology `H*(W_{r+1}; 𝔽₂)` is detected by an elementary abelian subgroup together with
`W_r × W_r`. Stated in degrees `≤ 2`, with the subgroups given by homomorphisms into
`W_{r+1} = wreathW (r + 1)`. -/
def AdemMilgramDetection : Prop :=
  ∀ r : ℕ, ∃ (T : TestHom (wreathW (r + 1))) (ι : wreathW r × wreathW r →* wreathW (r + 1)),
    IsElementary T.E ∧ Detects (pairFamily T ⟨wreathW r × wreathW r, ι⟩)

section Detection

variable {G : Type} [Group G]

/-- **Transitivity of detection.** If `{T, U}` detects `G` and a family `R` detects the source of
`U`, then `T` together with the composites `U ∘ R_k` detects `G`. -/
theorem detects_pair_comp (T U : TestHom G) (hTU : Detects (pairFamily T U)) {κ : Type}
    (R : κ → TestHom U.E) (hR : Detects R) :
    Detects (fun o : Option κ => o.elim T fun k => ⟨(R k).E, U.φ.comp (R k).φ⟩) := by
  refine ⟨⟨none⟩, fun χ hχ => ?_, fun f hf hcob => ?_⟩
  · have hU : χ.comp U.φ = 1 := hR.deg1 _ fun k => by
      rw [MonoidHom.comp_assoc]
      exact hχ (some k)
    refine hTU.deg1 χ fun b => ?_
    cases b
    · exact hU
    · exact hχ none
  · have hU : IsCoboundaryT (pullback U.φ f) :=
      hR.deg2 _ (hf.pullback U.φ) fun k => by
        rw [pullback_comp]
        exact hcob (some k)
    refine hTU.deg2 f hf fun b => ?_
    cases b
    · exact hU
    · exact hcob none

/-- **A group whose cohomology is detected by elementary abelian groups has `Ш_cyc = 0`.** -/
theorem shaCycZero_of_detects {ι : Type} (S : ι → TestHom G) (hS : Detects S)
    (hE : ∀ i, IsElementary (S i).E) : ShaCycZero G := by
  intro f hf hcyc
  refine hS.deg2 f hf fun i => ?_
  exact shaCycZero_of_elementary (hE i) _ (hf.pullback _) fun e =>
    IsCoboundaryOnT.pullback_zpowers _ e (hcyc _)

/-- A trivial group is detected by any one-member family. -/
theorem detects_of_subsingleton [Subsingleton G] (T : TestHom G) : Detects (fun _ : Unit => T) := by
  refine ⟨⟨()⟩, fun χ _ => MonoidHom.ext fun g => ?_, fun f _ _ => ?_⟩
  · rw [Subsingleton.elim g 1, map_one, MonoidHom.one_apply]
  · refine ⟨fun _ => f (1, 1), fun g h => ?_⟩
    rw [Subsingleton.elim g 1, Subsingleton.elim h 1]
    ring

end Detection

instance subsingleton_wreathW_zero : Subsingleton (wreathW 0) := by
  constructor
  intro a b
  apply Subtype.ext
  ext x i
  exact i.elim0

theorem isElementary_unit : IsElementary Unit := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- **The cohomology of `W_r` is detected by elementary abelian groups**, under the Adem–Milgram
and Künneth hypotheses; induction on `r`. -/
theorem detects_elementary_wreathW (hAM : AdemMilgramDetection) (hK : KunnethDetection) :
    ∀ r : ℕ, ∃ (ι : Type) (S : ι → TestHom (wreathW r)),
      Detects S ∧ ∀ i, IsElementary (S i).E := by
  intro r
  induction r with
  | zero =>
    exact ⟨Unit, fun _ => ⟨Unit, 1⟩, detects_of_subsingleton _, fun _ => isElementary_unit⟩
  | succ r ih =>
    obtain ⟨ι, S, hS, hSE⟩ := ih
    obtain ⟨T, ι₀, hTE, hTU⟩ := hAM r
    have hprod := hK (wreathW r) (wreathW r) ι ι S S hS hS
    refine ⟨Option (ι × ι), _, detects_pair_comp T ⟨wreathW r × wreathW r, ι₀⟩ hTU
      (prodFamily S S) hprod, fun o => ?_⟩
    cases o with
    | none => exact hTE
    | some p => exact isElementary_prod (hSE p.1) (hSE p.2)

/-- **Theorem 6.4 (1) for `W_r`** (plan item G.24, `sha_W`): `Ш_cyc(W_r) = 0`, under the
Adem–Milgram detection theorem and the Künneth formula. -/
theorem sha_W (hAM : AdemMilgramDetection) (hK : KunnethDetection) (r : ℕ) :
    ShaCycZero (wreathW r) := by
  obtain ⟨ι, S, hS, hSE⟩ := detects_elementary_wreathW hAM hK r
  exact shaCycZero_of_detects S hS hSE

/-- **Theorem 6.4 (1), cyclic case**: `Ш_cyc(G) = 0` for cyclic `G`. -/
theorem shaCycZero_of_cyclic' {G : Type*} [Group G] (g₀ : G)
    (hg₀ : ∀ g : G, g ∈ Subgroup.zpowers g₀) : ShaCycZero G := by
  intro f _ hcyc
  obtain ⟨x, hx⟩ := hcyc g₀
  exact ⟨x, fun g h => hx g (hg₀ g) h (hg₀ h)⟩

/-- **Theorem 6.4 (2), first case**: `Ш_cyc(C_{2^a} × C_{2^b}) ≠ 0` for `a ≥ 2`, `b ≥ 1`. -/
theorem not_shaCycZero_prod {a b : ℕ} (ha : 2 ≤ a) (hb : b ≠ 0) :
    ¬ ShaCycZero (Multiplicative (ZMod (2 ^ a) × ZMod (2 ^ b))) := by
  rw [shaCycZero_multiplicative_iff]
  exact not_shaCycVanishes_prod ha hb

end GaloisGroups
