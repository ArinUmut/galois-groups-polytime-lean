import Mathlib
import GaloisGroups.E2E.Interface.Literature
import GaloisGroups.E2E.Interface.Cheb
import GaloisGroups.E2E.Cameron.JohnsonRec
import GaloisGroups.E2E.Classical.Orders

/-!
# Extended literature hypotheses for primitive Galois groups in polynomial time

Every published literature theorem beyond `E2E.Interface.Literature` and `E2E.Interface.Cheb`
used by `GaloisGroups/E2E/Primitive/` is recorded here as a `def … : Prop` with an exact
bibliographic citation in its docstring and bundled into `PrimitiveLiterature : Prop`. None of these
statements is an `axiom`.

Existing hypotheses from `E2E.Interface.Literature` (`Literature`, `AutAlternating`,
`SymplecticTransvectionsGenerate`) and `E2E.Interface.Cheb` (`AnalyticLiterature`, `QRH`) are
reused directly without duplication.

## Literature items bundled in `PrimitiveLiterature`

* `ONanScottLPS` (`onanScott`): Liebeck–Praeger–Saxl (1987, *J. Algebra* 111, Theorem 1) and
  Dixon–Mortimer (1996, §4.1 & Theorem 4.7B), classification of finite primitive permutation groups
  into the eight O'Nan–Scott types (`HA`, `HS`, `HC`, `SD`, `CD`, `TW`, `AS`, `PA`) together with
  the `Inn(T) ≤ φ(P_c)` property for `TW`.
* `KohlOutBound` (`kohl`): S. Kohl (2003), *"A bound on the order of the outer automorphism group
  of a finite simple group of given order"* (author preprint, `|Out(T)| < 2 log₂ |T|`, CFSG), plus
  CFSG and Dixon–Mortimer [DM96, §4.7 & ATLAS] for `|T| ≥ 60` and Schreier solvability of `Out(T)`.
* `PraegerSaxl1980` (`praegerSaxl`): Praeger–Saxl (1980, *Bull. London Math. Soc.* 12,
  Theorem 1), `|G| < 4^d` for non-giant primitive `G ≤ S_d` (`d ≥ 4`).
* `AschbacherGuralnick1984` (`aschbacherGuralnick`): Aschbacher–Guralnick (1984, *J. Algebra* 90,
  Theorem A), 2-generation of finite simple and quasisimple groups.
* `BurnessLiebeckShalev2009` (`burnessBase`): Burness–Liebeck–Shalev (2009, *Proc. London Math.
  Soc.* (3) 98, Theorem 1.1), base size `b(G) ≤ 7` for non-standard primitive almost simple
  groups.
* `LiebeckPraegerSaxl1990` (`lpsFactorization`): Liebeck–Praeger–Saxl (1990, *Mem. Amer. Math.
  Soc.* 432), no factorization `T = H_x · φ(H_x)` for classical subspace stabilizers of
  dimension `d ≥ 9`.
* `Aschbacher1984` (`aschbacher`): Aschbacher (1984, *Invent. Math.* 76, 469–514, Main Theorem;
  see also Kleidman–Liebeck 1990, Theorem 1.2.1), subgroup structure classification (`C₁`–`C₈ ∪ S`)
  for finite classical groups.
* `Liebeck1985ClassS` (`liebeckClassS`): Liebeck (1985, *Proc. London Math. Soc.* (3) 50,
  426–446, Theorem 4.2, CFSG), order bound `< q^{3d}` for class `S` subgroups outside alternating
  deleted-permutation modules (`A_c` on `𝔽_p^c`).
* `BaddeleyPraegerSchneider2004` (`bpsSocleInBase`): R. W. Baddeley, C. E. Praeger, and
  C. Schneider (2004), *"Transitive simple subgroups of wreath products in product action"*,
  *J. Austral. Math. Soc.* 77, 55–72, Proposition 2.1 (CFSG-free).
* `WittGeneral` (`wittGeneral`): E. Artin (1957, Chapter III), J. Dieudonné (1955), and
  D. E. Taylor (1992, *The Geometry of the Classical Groups*, Theorem 7.6), Witt's extension
  theorem for Hermitian, odd-characteristic orthogonal, and characteristic-2 nondegenerate
  quadratic forms.
* `ClassicalPolarGeneration` (`classicalPolarTrans`): Artin (1957), Dieudonné (1955), and Taylor
  (1992), transitivity of `SU` and `Ω` on singular/isotropic vectors and hyperbolic pairs,
  Siegel/Eichler and unitary transvection generation, simplicity of `PSp`, `PSU`, `PΩ`, and the
  Dickson / spinor-norm / outer-quotient structure.

`WhitneyLineGraph` (Whitney 1932, *Amer. J. Math.* 54, 150–168: `Aut(L(K_c)) ≅ S_c` for `c ≥ 5`)
is proved directly from `GaloisGroups.johnson_aut_induced` (`E2E/Cameron/JohnsonRec.lean`), and
`AschbacherClassical1984` (affine `F-HA'` and `PSL`/`PSp`/`PSU`/`PΩ` certifications) is proved from
`Aschbacher1984`, `Liebeck1985ClassS`, and `PraegerSaxl1980` in `Primitive/ClassicalCert.lean`.
-/

noncomputable section

namespace GaloisGroups.E2E

open Equiv MulAction GaloisGroups

open scoped LinearAlgebra.Projectivization commutatorElement

/-! ### Base size, normal structure, and O'Nan–Scott group actions -/

section GroupActions

/-- A subgroup `M ≤ G` is minimal normal if it is nontrivial, normal in `G`, and contains no
strictly smaller nontrivial normal subgroup of `G`. -/
def IsMinimalNormal {G : Type*} [Group G] (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊥ ∧ ∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ ∨ N = M

/-- `G ≤ Perm Ω` has a base of size at most `b`: some `b`-tuple of points has trivial pointwise
stabilizer in `G`. -/
def HasBaseSizeLE {Ω : Type*} (G : Subgroup (Perm Ω)) (b : ℕ) : Prop :=
  ∃ B : Fin b → Ω, ∀ g ∈ G, (∀ i, g (B i) = B i) → g = 1

/-- Left regular representation `t ↦ (x ↦ t * x)` of `T` on itself. -/
def leftMulHom (T : Type*) [Group T] : T →* Perm T where
  toFun t := Equiv.mulLeft t
  map_one' := Equiv.ext fun _ => one_mul _
  map_mul' t₁ t₂ := Equiv.ext fun x => mul_assoc t₁ t₂ x

/-- Right regular representation `t ↦ (x ↦ x * t⁻¹)` of `T` on itself. -/
def rightMulHom (T : Type*) [Group T] : T →* Perm T where
  toFun t := Equiv.mulRight t⁻¹
  map_one' := Equiv.ext fun x => by simp
  map_mul' t₁ t₂ := Equiv.ext fun x => by
    simp [Perm.mul_apply, mul_inv_rev, mul_assoc]

/-- The holomorph `T ⋊ Aut(T)` inside `Perm T`, generated by left translations and
automorphisms of `T`. -/
def holomorphPerm (T : Type*) [Group T] : Subgroup (Perm T) where
  carrier := {π | ∃ (t : T) (α : T ≃* T), ∀ x, π x = t * α x}
  one_mem' := ⟨1, MulEquiv.refl T, fun x => (one_mul x).symm⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨t₁, α₁, h₁⟩ ⟨t₂, α₂, h₂⟩
    refine ⟨t₁ * α₁ t₂, α₂.trans α₁, fun x => ?_⟩
    rw [Perm.mul_apply, h₂, h₁, map_mul, mul_assoc]
    rfl
  inv_mem' := by
    rintro π ⟨t, α, h⟩
    refine ⟨α.symm t⁻¹, α.symm, fun x => π.injective ?_⟩
    rw [perm_apply_inv_self, h, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      mul_inv_cancel_left]

/-- Diagonal subgroup `D = {(t, …, t) : t ∈ T}` inside `Fin k → T`. -/
def diagSub (T : Type*) [Group T] (k : ℕ) : Subgroup (Fin k → T) where
  carrier := {f | ∃ t : T, f = fun _ => t}
  one_mem' := ⟨1, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    exact ⟨t₁ * t₂, rfl⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t⁻¹, rfl⟩

/-- The diagonal coset space `(Fin k → T) ⧸ diagSub T k` (`SD` point set). -/
abbrev DiagSpace (T : Type*) [Group T] (k : ℕ) : Type _ :=
  (Fin k → T) ⧸ diagSub T k

/-- Left coset action of `(t, α, τ) ∈ (T^k . Aut(T)) : S_k` on `DiagSpace T k`. -/
def sdPerm {T : Type*} [Group T] {k : ℕ} (t : Fin k → T) (α : T ≃* T) (τ : Perm (Fin k)) :
    Perm (DiagSpace T k) where
  toFun := Quotient.map (fun x i => t i * α (x (τ⁻¹ i))) (by
    intro x y hxy
    change (QuotientGroup.leftRel (diagSub T k)) x y at hxy
    rw [QuotientGroup.leftRel_apply] at hxy
    obtain ⟨d, hd⟩ := hxy
    change QuotientGroup.leftRel (diagSub T k) _ _
    rw [QuotientGroup.leftRel_apply]
    refine ⟨α d, funext fun i => ?_⟩
    have hi := congrFun hd (τ⁻¹ i)
    simp only [Pi.mul_apply, Pi.inv_apply] at hi ⊢
    have hmul : y (τ⁻¹ i) = x (τ⁻¹ i) * d := by
      have := congrArg (x (τ⁻¹ i) * ·) hi
      simpa [mul_assoc] using this
    rw [hmul, map_mul]
    group)
  invFun := Quotient.map (fun y i => α.symm ((t (τ i))⁻¹ * y (τ i))) (by
    intro x y hxy
    change (QuotientGroup.leftRel (diagSub T k)) x y at hxy
    rw [QuotientGroup.leftRel_apply] at hxy
    obtain ⟨d, hd⟩ := hxy
    change QuotientGroup.leftRel (diagSub T k) _ _
    rw [QuotientGroup.leftRel_apply]
    refine ⟨α.symm d, funext fun i => ?_⟩
    have hi := congrFun hd (τ i)
    simp only [Pi.mul_apply, Pi.inv_apply] at hi ⊢
    have hmul : y (τ i) = x (τ i) * d := by
      have := congrArg (x (τ i) * ·) hi
      simpa [mul_assoc] using this
    rw [hmul]
    simp only [map_mul, MulEquiv.map_inv]
    group)
  left_inv q := Quotient.inductionOn q fun x => Quotient.sound (by
    change QuotientGroup.leftRel (diagSub T k) _ _
    rw [QuotientGroup.leftRel_apply]
    refine ⟨1, funext fun i => ?_⟩
    simp)
  right_inv q := Quotient.inductionOn q fun y => Quotient.sound (by
    change QuotientGroup.leftRel (diagSub T k) _ _
    rw [QuotientGroup.leftRel_apply]
    refine ⟨1, funext fun i => ?_⟩
    simp)

@[simp] theorem sdPerm_mk {T : Type*} [Group T] {k : ℕ} (t : Fin k → T) (α : T ≃* T)
    (τ : Perm (Fin k)) (x : Fin k → T) :
    sdPerm t α τ ⟦x⟧ = ⟦fun i => t i * α (x (τ⁻¹ i))⟧ := rfl

/-- The socle `T^k` acting on `DiagSpace T k` by left multiplication. -/
def sdSocle (T : Type*) [Group T] (k : ℕ) : Subgroup (Perm (DiagSpace T k)) where
  carrier := {π | ∃ t : Fin k → T, π = sdPerm t (MulEquiv.refl T) 1}
  one_mem' := ⟨1, Equiv.ext fun q => Quotient.inductionOn q fun x => congrArg Quotient.mk'' (by
    ext i; simp)⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    refine ⟨t₁ * t₂, Equiv.ext fun q => Quotient.inductionOn q fun x => ?_⟩
    simp only [Perm.mul_apply, sdPerm_mk, MulEquiv.refl_apply, _root_.inv_one, Perm.one_apply,
      Pi.mul_apply, mul_assoc]
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨t⁻¹, Equiv.ext fun q => Quotient.inductionOn q fun x => ?_⟩
    rw [Perm.inv_eq_iff_eq]
    simp only [sdPerm_mk, MulEquiv.refl_apply, _root_.inv_one, Perm.one_apply, Pi.inv_apply,
      mul_inv_cancel_left]

/-- The ambient normalizer `(T^k . Aut(T)) : S_k` inside `Perm (DiagSpace T k)`. -/
def sdTop (T : Type*) [Group T] (k : ℕ) : Subgroup (Perm (DiagSpace T k)) where
  carrier := {π | ∃ (t : Fin k → T) (α : T ≃* T) (τ : Perm (Fin k)), π = sdPerm t α τ}
  one_mem' := ⟨1, MulEquiv.refl T, 1, Equiv.ext fun q => Quotient.inductionOn q fun x =>
    congrArg Quotient.mk'' (by ext i; simp)⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, α₁, τ₁, rfl⟩ ⟨t₂, α₂, τ₂, rfl⟩
    refine ⟨fun i => t₁ i * α₁ (t₂ (τ₁⁻¹ i)), α₂.trans α₁, τ₁ * τ₂,
      Equiv.ext fun q => Quotient.inductionOn q fun x => ?_⟩
    simp only [Perm.mul_apply, sdPerm_mk, MulEquiv.trans_apply, mul_inv_rev, map_mul, mul_assoc]
  inv_mem' := by
    rintro _ ⟨t, α, τ, rfl⟩
    refine ⟨fun i => α.symm (t (τ i))⁻¹, α.symm, τ⁻¹,
      Equiv.ext fun q => Quotient.inductionOn q fun x => ?_⟩
    rw [Perm.inv_eq_iff_eq]
    simp only [sdPerm_mk, inv_inv, map_mul, MulEquiv.apply_symm_apply, perm_apply_inv_self,
      mul_inv_cancel_left]

/-- Type `HS` (Holomorph Simple): `|Ω| = |T|` for a finite nonabelian simple group `T`,
with `T_L × T_R ≤ G ≤ Hol(T)`. -/
def IsHSType {Ω : Type*} (G : Subgroup (Perm Ω)) : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T),
    IsSimpleGroup T ∧ (∃ x y : T, x * y ≠ y * x) ∧
    ∃ ι : Ω ≃ T,
      (leftMulHom T).range ≤ G.map (permCongrHom ι).toMonoidHom ∧
      (rightMulHom T).range ≤ G.map (permCongrHom ι).toMonoidHom ∧
      G.map (permCongrHom ι).toMonoidHom ≤ holomorphPerm T

/-- Type `SD` (Simple Diagonal): `Ω ≃ (Fin k → T) ⧸ D` (`k ≥ 2`), `T^k ≤ G ≤ (T^k . Aut(T)) : S_k`,
with the induced coordinate action of `G` on `Fin k` primitive. -/
def IsSDType {Ω : Type*} (G : Subgroup (Perm Ω)) : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T) (k : ℕ),
    IsSimpleGroup T ∧ (∃ x y : T, x * y ≠ y * x) ∧ 2 ≤ k ∧
    ∃ ι : Ω ≃ DiagSpace T k,
      let G' := G.map (permCongrHom ι).toMonoidHom
      sdSocle T k ≤ G' ∧ G' ≤ sdTop T k ∧
      ∃ P : Subgroup (Perm (Fin k)), IsPreprimitive P (Fin k) ∧
        (∀ g ∈ G', ∃ τ ∈ P, ∃ (t : Fin k → T) (α : T ≃* T), g = sdPerm t α τ) ∧
        (∀ τ ∈ P, ∃ g ∈ G', ∃ (t : Fin k → T) (α : T ≃* T), g = sdPerm t α τ)

/-- Type `HC` (Holomorph Compound): `G ≤ H ≀ S_r` in product action (`r ≥ 2`) where `H` is of
type `HS` on `T` and `G` contains the base `(T_L × T_R)^r` and acts transitively on `[r]`. -/
def IsHCType {Ω : Type*} (G : Subgroup (Perm Ω)) : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T) (r : ℕ),
    IsSimpleGroup T ∧ (∃ x y : T, x * y ≠ y * x) ∧ 2 ≤ r ∧
    ∃ ι : Ω ≃ (Fin r → T),
      let G' := G.map (permCongrHom ι).toMonoidHom
      baseGroup ((leftMulHom T).range ⊔ (rightMulHom T).range) r ≤ G' ∧
      G' ≤ productGroup (holomorphPerm T) r ∧
      (∀ i j : Fin r, ∃ g ∈ G', ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm T,
        (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j)

/-- Type `CD` (Compound Diagonal): `G ≤ H ≀ S_r` in product action (`r ≥ 2`) where `H` is of
type `SD` on `DiagSpace T k` (`k ≥ 2`), `G` contains `(T^k)^r`, and `G` acts transitively on `[r]`. -/
def IsCDType {Ω : Type*} (G : Subgroup (Perm Ω)) : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T) (k r : ℕ),
    IsSimpleGroup T ∧ (∃ x y : T, x * y ≠ y * x) ∧ 2 ≤ k ∧ 2 ≤ r ∧
    ∃ ι : Ω ≃ (Fin r → DiagSpace T k),
      let G' := G.map (permCongrHom ι).toMonoidHom
      baseGroup (sdSocle T k) r ≤ G' ∧
      G' ≤ productGroup (sdTop T k) r ∧
      (∀ i j : Fin r, ∃ g ∈ G', ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm (DiagSpace T k),
        (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j)

/-- Type `TW` (Twisted Wreath): `Ω ≃ Fin r → T` (`r ≥ 2`, `T` finite nonabelian simple),
`T^r` (left translations) is the unique minimal normal subgroup of `G`, `G ≤ Hol(T) ≀ S_r` acts
transitively on `[r]`, and for each coordinate `c` the point stabilizer `G_{1, c}` induces `Inn(T)`
on coordinate `c` (Dixon–Mortimer 1996, Theorem 4.7B). -/
def IsTWType {Ω : Type*} (G : Subgroup (Perm Ω)) : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T) (r : ℕ),
    IsSimpleGroup T ∧ (∃ x y : T, x * y ≠ y * x) ∧ 2 ≤ r ∧
    ∃ ι : Ω ≃ (Fin r → T),
      let G' := G.map (permCongrHom ι).toMonoidHom
      baseGroup (leftMulHom T).range r ≤ G' ∧
      G' ≤ productGroup (holomorphPerm T) r ∧
      IsMinimalNormal (baseGroup (leftMulHom T).range r |>.subgroupOf G') ∧
      (∀ N : Subgroup G', IsMinimalNormal N → N = (baseGroup (leftMulHom T).range r).subgroupOf G') ∧
      (∀ i j : Fin r, ∃ g ∈ G', ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm T,
        (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j) ∧
      (∀ c : Fin r, ∀ t : T, ∃ g ∈ G', g (fun _ => 1) = (fun _ => 1) ∧
        ∃ τ : Perm (Fin r), τ c = c ∧ ∃ σ : Fin r → Perm T,
          (∀ z l, g z (τ l) = σ l (z l)) ∧ ∀ x : T, σ c x = t * x * t⁻¹)

/-- Type `PA` (Product Action): `Ω ≃ Fin r → Δ` (`r ≥ 2`), `S^r ≤ G ≤ H ≀ S_r` in product action
where `H ≤ Perm Δ` is primitive almost simple with nonabelian simple socle `S`, and `G` acts
transitively on the `r` coordinates. -/
def IsPAType {Ω : Type*} (G : Subgroup (Perm Ω)) : Prop :=
  ∃ (Δ : Type) (_ : Fintype Δ) (_ : DecidableEq Δ) (r : ℕ) (H S : Subgroup (Perm Δ)),
    2 ≤ r ∧ IsPreprimitive H Δ ∧ IsAlmostSimple H ∧
    S ≤ H ∧ (S.subgroupOf H).Normal ∧ IsSimpleGroup S ∧ (∃ x y : S, x * y ≠ y * x) ∧
    ∃ ι : Ω ≃ (Fin r → Δ),
      let G' := G.map (permCongrHom ι).toMonoidHom
      baseGroup S r ≤ G' ∧ G' ≤ productGroup H r ∧
      (∀ i j : Fin r, ∃ g ∈ G', ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm Δ,
        (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j)

end GroupActions

/-! ### Classical groups (unitary and orthogonal) and subspace actions -/

section ClassicalActions

/-- A nondegenerate Hermitian form over `K` with respect to an involution `σ : K ≃+* K`. -/
def IsHermitianForm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : K ≃+* K) (B : V → V → K) : Prop :=
  (∀ x y z, B x (y + z) = B x y + B x z) ∧
  (∀ (c : K) x y, B x (c • y) = c * B x y) ∧
  (∀ x y, B x y = σ (B y x)) ∧
  (∀ x, (∀ y, B x y = 0) → x = 0)

/-- `GU(V, B)` as a permutation group of `V`. -/
def GUV (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (B : V → V → K) :
    Subgroup (Perm V) where
  carrier := {g | ∃ L : V ≃ₗ[K] V, g = L.toEquiv ∧ ∀ x y, B (L x) (L y) = B x y}
  one_mem' := ⟨LinearEquiv.refl K V, rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨L₁, rfl, h₁⟩ ⟨L₂, rfl, h₂⟩
    exact ⟨L₂.trans L₁, rfl, fun x y => by simp [h₁, h₂]⟩
  inv_mem' := by
    rintro _ ⟨L, rfl, h⟩
    refine ⟨L.symm, rfl, fun x y => ?_⟩
    have := h (L.symm x) (L.symm y)
    simpa using this.symm

/-- `SU(V, B) = GU(V, B) ∩ SL(V)`. -/
def SUV (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (B : V → V → K) :
    Subgroup (Perm V) :=
  GUV K V B ⊓ SLV K V

/-- `ΓU(V, B)`: semilinear similitudes of a Hermitian form `B`. -/
def GammaUV (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (B : V → V → K) : Subgroup (Perm V) where
  carrier := {g | g ∈ GammaL K V ∧ ∃ (τ : K ≃+* K) (c : K), c ≠ 0 ∧
    (∀ a x, g (a • x) = τ a • g x) ∧ ∀ x y, B (g x) (g y) = c * τ (B x y)}
  one_mem' := ⟨(GammaL K V).one_mem, RingEquiv.refl K, 1, one_ne_zero, fun _ _ => rfl,
    fun x y => (one_mul _).symm⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨hg₁, τ₁, c₁, hc₁, hs₁, hb₁⟩ ⟨hg₂, τ₂, c₂, hc₂, hs₂, hb₂⟩
    refine ⟨(GammaL K V).mul_mem hg₁ hg₂, τ₂.trans τ₁, c₁ * τ₁ c₂,
      mul_ne_zero hc₁ (by simpa using hc₂), fun a x => ?_, fun x y => ?_⟩
    · simp only [Perm.mul_apply, hs₂, hs₁, RingEquiv.trans_apply]
    · simp only [Perm.mul_apply, hb₁, hb₂, map_mul, RingEquiv.trans_apply, mul_assoc]
  inv_mem' := by
    rintro g ⟨hg, τ, c, hc, hs, hb⟩
    refine ⟨(GammaL K V).inv_mem hg, τ.symm, τ.symm c⁻¹, by simpa using hc,
      fun a x => g.injective ?_, fun x y => ?_⟩
    · simp only [hs, perm_apply_inv_self, RingEquiv.apply_symm_apply]
    · have h := hb (g⁻¹ x) (g⁻¹ y)
      simp only [perm_apply_inv_self] at h
      rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hc, map_one, one_mul]

/-- `GO(V, Q)` as a permutation group of `V`. -/
def GOV (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Subgroup (Perm V) where
  carrier := {g | ∃ L : V ≃ₗ[K] V, g = L.toEquiv ∧ ∀ x, Q (L x) = Q x}
  one_mem' := ⟨LinearEquiv.refl K V, rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨L₁, rfl, h₁⟩ ⟨L₂, rfl, h₂⟩
    exact ⟨L₂.trans L₁, rfl, fun x => by simp [h₁, h₂]⟩
  inv_mem' := by
    rintro _ ⟨L, rfl, h⟩
    refine ⟨L.symm, rfl, fun x => ?_⟩
    have := h (L.symm x)
    simpa using this.symm

/-- `SO(V, Q) = GO(V, Q) ∩ SL(V)`. -/
def SOV (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Subgroup (Perm V) :=
  GOV K V Q ⊓ SLV K V

/-- `Ω(V, Q) = [SO(V, Q), SO(V, Q)]` (valid as the derived subgroup for `dim V ≥ 5` or `q ≥ 4`). -/
def OmegaV (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Subgroup (Perm V) :=
  ⁅SOV K V Q, SOV K V Q⁆

/-- `ΓO(V, Q)`: semilinear similitudes of a quadratic form `Q`. -/
def GammaOV (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Subgroup (Perm V) where
  carrier := {g | g ∈ GammaL K V ∧ ∃ (τ : K ≃+* K) (c : K), c ≠ 0 ∧
    (∀ a x, g (a • x) = τ a • g x) ∧ ∀ x, Q (g x) = c * τ (Q x)}
  one_mem' := ⟨(GammaL K V).one_mem, RingEquiv.refl K, 1, one_ne_zero, fun _ _ => rfl,
    fun x => (one_mul _).symm⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨hg₁, τ₁, c₁, hc₁, hs₁, hq₁⟩ ⟨hg₂, τ₂, c₂, hc₂, hs₂, hq₂⟩
    refine ⟨(GammaL K V).mul_mem hg₁ hg₂, τ₂.trans τ₁, c₁ * τ₁ c₂,
      mul_ne_zero hc₁ (by simpa using hc₂), fun a x => ?_, fun x => ?_⟩
    · simp only [Perm.mul_apply, hs₂, hs₁, RingEquiv.trans_apply]
    · simp only [Perm.mul_apply, hq₁, hq₂, map_mul, RingEquiv.trans_apply, mul_assoc]
  inv_mem' := by
    rintro g ⟨hg, τ, c, hc, hs, hq⟩
    refine ⟨(GammaL K V).inv_mem hg, τ.symm, τ.symm c⁻¹, by simpa using hc,
      fun a x => g.injective ?_, fun x => ?_⟩
    · simp only [hs, perm_apply_inv_self, RingEquiv.apply_symm_apply]
    · have h := hq (g⁻¹ x)
      simp only [perm_apply_inv_self] at h
      rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hc, map_one, one_mul]

/-- Projective unitary groups `PSU`, `PGU`, `PΓU`. -/
def PSU (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (B : V → V → K) :
    Subgroup (Perm (ℙ K V)) :=
  projImage K V (SUV K V B) fun _ hg => GammaL_map_zero K V (GLV_le_GammaL K V (SLV_le_GLV K V hg.2))

def PGammaU (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (B : V → V → K) :
    Subgroup (Perm (ℙ K V)) :=
  projImage K V (GammaUV K V B) fun _ hg => GammaL_map_zero K V hg.1

/-- Projective symplectic groups `PSp`, `PΓSp`. -/
def PSp (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) :
    Subgroup (Perm (ℙ K V)) :=
  projImage K V (Sp K V B) fun _ hg => GammaL_map_zero K V (GLV_le_GammaL K V (Sp_le_GLV K V B hg))

def PGammaSp (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) :
    Subgroup (Perm (ℙ K V)) :=
  projImage K V (GammaSp K V B) fun _ hg => GammaL_map_zero K V (GammaSp_le_GammaL B hg)

/-- Projective orthogonal groups `PΩ`, `PGO`, `PΓO`. -/
theorem OmegaV_le_GLV (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : OmegaV K V Q ≤ GLV K V := by
  have hle : OmegaV K V Q ≤ SOV K V Q := by
    rw [OmegaV, Subgroup.commutator_le]
    intro a ha b hb
    rw [commutatorElement_def]
    exact (SOV K V Q).mul_mem ((SOV K V Q).mul_mem ((SOV K V Q).mul_mem ha hb)
      ((SOV K V Q).inv_mem ha)) ((SOV K V Q).inv_mem hb)
  exact hle.trans (inf_le_right.trans (SLV_le_GLV K V))

def POmega (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Subgroup (Perm (ℙ K V)) :=
  projImage K V (OmegaV K V Q) fun _ hg => GammaL_map_zero K V (GLV_le_GammaL K V (OmegaV_le_GLV K V Q hg))

def PGO (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Subgroup (Perm (ℙ K V)) :=
  projImage K V (GOV K V Q) fun _ hg => by
    obtain ⟨L, rfl, -⟩ := hg
    exact L.map_zero

def PGammaO (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Subgroup (Perm (ℙ K V)) :=
  projImage K V (GammaOV K V Q) fun _ hg => GammaL_map_zero K V hg.1

/-- `Aut(PSL_d(q))`: permutations of a classical subspace/flag/antiflag/quadratic-form set
induced by `PΓL` or `PΓL⟨γ⟩` (or `PΓU`, `PΓSp`, `PΓO`). Here we characterize a classical
subspace action of natural dimension `d` directly by the action of a linear/classical group `S_mat`
on an orbit of subspaces or pairs of subspaces of `V = Fin d → K`, or `Sp_{2m}(2^f)` on quadratic
forms polarizing to an alternating form `B`. -/
def SubspaceActionOrbit {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T_mat : Subgroup (Perm V)) (S : Subgroup (Perm (Submodule K V))) : Prop :=
  ∃ (f : T_mat →* Perm (Submodule K V)),
    (∀ (g : T_mat) (U : Submodule K V), ((f g U : Submodule K V) : Set V) = (g : Perm V) '' (U : Set V)) ∧
    S = f.range

/-- A classical simple group `T_mat ≤ GL(V)` (`SLV`, `Sp`, `SUV`, `OmegaV`) of natural dimension
`d = dim V`. -/
def IsClassicalMatrixGroup (p : ℕ) [Fact p.Prime] (e d : ℕ)
    (T_mat : Subgroup (Perm (Fin d → GaloisField p e))) : Prop :=
  T_mat = SLV (GaloisField p e) (Fin d → GaloisField p e) ∨
  (∃ B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e),
    B.IsAlt ∧ B.Nondegenerate ∧ T_mat = Sp (GaloisField p e) (Fin d → GaloisField p e) B) ∨
  (∃ (f : ℕ) (σ : GaloisField p e ≃+* GaloisField p e)
      (B : (Fin d → GaloisField p e) → (Fin d → GaloisField p e) → GaloisField p e),
    e = 2 * f ∧ σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧ IsHermitianForm σ B ∧
    T_mat = SUV (GaloisField p e) (Fin d → GaloisField p e) B) ∨
  (∃ Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e),
    (QuadraticMap.polarBilin Q).Nondegenerate ∧
    T_mat = OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q)

/-- Quadratic forms `Q : V → K` over `K = 𝔽_{2^f}` polarizing to an alternating form `B`
(`Q(x + y) = Q(x) + Q(y) + B x y`), with the action of `Sp(V, B)` by `Q ↦ Q ∘ g⁻¹`
(generalizing `QFormsOver` / `spOmega` of `ClassicalDefs.lean` to `𝔽_{2^f}`). -/
def QFormsOverF {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) :
    Type _ :=
  {Q : QuadraticForm K V // QuadraticMap.polarBilin Q = B}

def spQuadAction {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) : Subgroup (Perm (QFormsOverF B)) where
  carrier := {π | ∃ g ∈ Sp K V B, ∃ L : V ≃ₗ[K] V, g = L.toEquiv ∧
    ∀ Q x, (π Q).1 x = Q.1 (L.symm x)}
  one_mem' := ⟨1, (Sp K V B).one_mem, LinearEquiv.refl K V, rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, hg₁, L₁, rfl, h₁⟩ ⟨g₂, hg₂, L₂, rfl, h₂⟩
    refine ⟨_, (Sp K V B).mul_mem hg₁ hg₂, L₂.trans L₁, rfl, fun Q x => ?_⟩
    rw [Perm.mul_apply, h₁, h₂]
    rfl
  inv_mem' := by
    rintro π ⟨g, hg, L, rfl, h⟩
    refine ⟨_, (Sp K V B).inv_mem hg, L.symm, rfl, fun Q x => ?_⟩
    have := h (π⁻¹ Q) (L x)
    rw [perm_apply_inv_self] at this
    simpa [LinearEquiv.symm_symm] using this.symm

end ClassicalActions

/-! ### Standard almost simple primitive actions (Burness–Liebeck–Shalev 2009) -/

section CleanStandardAS

/-- Clean predicate for a classical group `T_mat ≤ GL_d(𝔽_{p^e})` acting via `ψ : T_mat →* T`
on `Ω` as a subspace, flag/antiflag, or characteristic-2 quadratic-form stabilizer. -/
def IsClassicalSubspaceAction {Ω : Type*} (T : Subgroup (Perm Ω))
    (p : ℕ) [Fact p.Prime] (e d : ℕ) : Prop :=
  ∃ T_mat : Subgroup (Perm (Fin d → GaloisField p e)),
    IsClassicalMatrixGroup p e d T_mat ∧
    ∃ (ψ : T_mat →* T), Function.Surjective ψ ∧ ∃ x₀ : Ω,
      (∃ U₀ : Submodule (GaloisField p e) (Fin d → GaloisField p e), U₀ ≠ ⊥ ∧ U₀ ≠ ⊤ ∧
        ∀ (g : T_mat), (ψ g : Perm Ω) x₀ = x₀ ↔
          (g : Perm _) '' (U₀ : Set (Fin d → GaloisField p e)) = (U₀ : Set (Fin d → GaloisField p e))) ∨
      (∃ U₁ U₂ : Submodule (GaloisField p e) (Fin d → GaloisField p e),
        U₁ ≠ ⊥ ∧ U₁ ≠ ⊤ ∧ U₂ ≠ ⊥ ∧ U₂ ≠ ⊤ ∧
        ∀ (g : T_mat), (ψ g : Perm Ω) x₀ = x₀ ↔
          (g : Perm _) '' (U₁ : Set (Fin d → GaloisField p e)) = (U₁ : Set (Fin d → GaloisField p e)) ∧
          (g : Perm _) '' (U₂ : Set (Fin d → GaloisField p e)) = (U₂ : Set (Fin d → GaloisField p e))) ∨
      (p = 2 ∧ ∃ Q₀ : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e),
        (QuadraticMap.polarBilin Q₀).Nondegenerate ∧
        ∀ (L : (Fin d → GaloisField p e) ≃ₗ[GaloisField p e] (Fin d → GaloisField p e))
          (hL : L.toEquiv ∈ T_mat),
          (ψ ⟨L.toEquiv, hL⟩ : Perm Ω) x₀ = x₀ ↔ ∀ v, Q₀ (L v) = Q₀ v)

/-- Standard almost simple primitive actions (Burness–Liebeck–Shalev 2009, Definition 1.1):
either `T ≅ A_m` (`m ≥ 5`) with point stabilizer in `T` not primitive on `[m]`, or `T` is a
classical simple group in a subspace, flag/antiflag, or char-2 quadratic-form action. -/
def IsStandardAS {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)) : Prop :=
  ∃ T : Subgroup (Perm Ω), T ≤ G ∧ (T.subgroupOf G).Normal ∧ IsSimpleGroup T ∧
    (∃ x y : T, x * y ≠ y * x) ∧ Subgroup.centralizer (T : Set (Perm Ω)) ⊓ G = ⊥ ∧
    ((∃ m : ℕ, 5 ≤ m ∧ ∃ φ : T ≃* alternatingGroup (Fin m), ∃ x₀ : Ω,
        ¬ IsPreprimitive ((MulAction.stabilizer T x₀).map φ.toMonoidHom) (Fin m)) ∨
     (∃ (p : ℕ) (_ : Fact p.Prime) (e d : ℕ), 1 ≤ e ∧ 2 ≤ d ∧
        IsClassicalSubspaceAction T p e d))

end CleanStandardAS

/-! ### Published literature theorems (`LiteratureExt`) -/

/-- **O'Nan–Scott theorem** [LPS87, Theorem 1; DM96, §4.1 & Theorem 4.7B] (CFSG): every finite
primitive permutation group of degree `≥ 2` belongs to one of the eight O'Nan–Scott types
`HA`, `HS`, `HC`, `SD`, `CD`, `TW`, `PA`, or `AS`. -/
def ONanScottLPS : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)),
    2 ≤ Fintype.card Ω → IsPreprimitive G Ω →
      IsAffineType G ∨ IsHSType G ∨ IsHCType G ∨ IsSDType G ∨ IsCDType G ∨
      IsTWType G ∨ IsPAType G ∨ IsAlmostSimple G

/-- Inner automorphism homomorphism `t ↦ (x ↦ t * x * t⁻¹)`. -/
def innAutHom (T : Type*) [Group T] : T →* MulAut T where
  toFun t :=
    { toFun := fun x => t * x * t⁻¹
      invFun := fun x => t⁻¹ * x * t
      left_inv := fun x => by group
      right_inv := fun x => by group
      map_mul' := fun x y => by group }
  map_one' := by ext x; simp
  map_mul' := fun t₁ t₂ => by
    ext x
    simp [mul_assoc]

/-- The inner automorphism group `Inn(T) ⊴ Aut(T)`. -/
def innAut (T : Type*) [Group T] : Subgroup (MulAut T) :=
  (innAutHom T).range

instance innAut_normal (T : Type*) [Group T] : (innAut T).Normal := by
  refine ⟨fun α hα β => ?_⟩
  obtain ⟨t, rfl⟩ := hα
  refine ⟨β t, ?_⟩
  ext x
  simp only [innAutHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    MulAut.mul_apply, MulAut.inv_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- **Kohl's outer automorphism bound & Schreier's conjecture** (S. Kohl 2003, *"A bound on the
order of the outer automorphism group of a finite simple group of given order"*, author preprint,
`|Out(T)| < 2 log₂ |T|`, CFSG; plus CFSG and Dixon–Mortimer [DM96, §4.7 & ATLAS] for `|T| ≥ 60`
and Schreier solvability of `Out(T)`): every finite nonabelian simple group `T` has `|T| ≥ 60`,
solvable outer automorphism group `Out(T) = Aut(T) / Inn(T)`, and `|Out(T)| < 2 log₂ |T|`. -/
def KohlOutBound : Prop :=
  ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ x y : T, x * y ≠ y * x) →
    60 ≤ Nat.card T ∧
    Group.IsSolvable (MulAut T ⧸ innAut T) ∧
    (Nat.card (MulAut T ⧸ innAut T) : ℝ) < 2 * Real.logb 2 (Nat.card T)

/-- **Praeger–Saxl theorem** [PS80, Theorem 1]: a primitive permutation group of degree `d` not
containing `A_d` has order strictly less than `4^d` (CFSG-free). -/
def PraegerSaxl1980 : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)),
    1 ≤ Fintype.card Ω → IsPreprimitive G Ω → ¬ IsGiant G →
      Nat.card G < 4 ^ Fintype.card Ω

/-- A finite group `S` is quasisimple if it is perfect and `S / Z(S)` is simple. -/
def IsQuasisimple (S : Type*) [Group S] : Prop :=
  ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ = ⊤ ∧ IsSimpleGroup (S ⧸ Subgroup.center S)

/-- **Aschbacher–Guralnick theorem** [AG84, Theorem A] (CFSG): every finite simple group and every
finite quasisimple group is generated by two elements. -/
def AschbacherGuralnick1984 : Prop :=
  ∀ (S : Type) [Group S] [Finite S], (IsSimpleGroup S ∨ IsQuasisimple S) →
    ∃ a b : S, Subgroup.closure ({a, b} : Set S) = ⊤

/-- **Burness–Liebeck–Shalev theorem** [BLS09, Theorem 1.1] (CFSG): every finite primitive almost
simple group that is non-standard has base size at most `7`. -/
def BurnessLiebeckShalev2009 : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)),
    IsPreprimitive G Ω → IsAlmostSimple G → ¬ IsStandardAS G → HasBaseSizeLE G 7

/-- **Liebeck–Praeger–Saxl maximal factorizations** [LPS90, Mem. AMS 432] (CFSG): for a finite
classical simple group `T` of natural dimension `d ≥ 9` in a primitive standard subspace action
on `Ω`, no `φ ∈ Aut(T)` satisfies `T = Stab_T(x₀) · φ(Stab_T(x₀))`. -/
def LiebeckPraegerSaxl1990 : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω))
    (T : Subgroup (Perm Ω)) (p : ℕ) [Fact p.Prime] (e d : ℕ),
    1 ≤ e → 9 ≤ d →
    IsPreprimitive G Ω → T ≤ G → (T.subgroupOf G).Normal → IsSimpleGroup T →
    (∃ x y : T, x * y ≠ y * x) → Subgroup.centralizer (T : Set (Perm Ω)) ⊓ G = ⊥ →
    IsClassicalSubspaceAction T p e d →
    ∀ (x₀ : Ω) (φ : T ≃* T),
      let H := (MulAction.stabilizer T x₀)
      ∃ t : T, ¬ ∃ h₁ ∈ H, ∃ h₂ ∈ H, t = h₁ * φ h₂

/-- A subgroup `G₀ ≤ GL(V)` is linearly imprimitive (`C₂`) if `V` splits as a nontrivial direct
sum of `l ≥ 2` subspaces permuted by `G₀`. -/
def IsLinearlyImprimitive {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (l : ℕ) (W : Fin l → Submodule K V), 2 ≤ l ∧ (∀ i, W i ≠ ⊥) ∧
    (iSup W = ⊤) ∧ (∀ i, Disjoint (W i) (⨆ j ≠ i, W j)) ∧
    ∀ g ∈ G₀, ∃ τ : Perm (Fin l), ∀ i, g '' ((W i : Submodule K V) : Set V) = (W (τ i) : Set V)

/-- Sum-zero (augmentation) submodule `{v : Fin c → K | ∑ i, v i = 0}` of `Fin c → K`. -/
def sumZeroSubmodule (K : Type*) [Field K] (c : ℕ) : Submodule K (Fin c → K) where
  carrier := {v | ∑ i : Fin c, v i = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change ∑ i : Fin c, u i = 0 at hu
    change ∑ i : Fin c, v i = 0 at hv
    change ∑ i : Fin c, (u i + v i) = 0
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  smul_mem' a {v} hv := by
    change ∑ i : Fin c, v i = 0 at hv
    change ∑ i : Fin c, a * v i = 0
    rw [← Finset.mul_sum, hv, mul_zero]

/-- Constant-vector submodule `{fun _ => r | r : K}` of `Fin c → K`. -/
def constVecSubmodule (K : Type*) [Field K] (c : ℕ) : Submodule K (Fin c → K) where
  carrier := {v | ∃ r : K, v = fun _ => r}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ + r₂, rfl⟩
  smul_mem' := by rintro a _ ⟨r, rfl⟩; exact ⟨a * r, rfl⟩

/-- The deleted permutation module (heart of `K^c` for `S_c` and `A_c`): `sumZeroSubmodule K c`
modulo `(constVecSubmodule K c).comap (sumZeroSubmodule K c).subtype`. When `¬ (char K ∣ c)`, the
constant line meets `sumZeroSubmodule` trivially (`dim = c - 1`); when `char K ∣ c`, the constant
line lies inside `sumZeroSubmodule` (`dim = c - 2`). -/
abbrev DeletedPermModule (K : Type*) [Field K] (c : ℕ) : Type _ :=
  sumZeroSubmodule K c ⧸ (constVecSubmodule K c).comap (sumZeroSubmodule K c).subtype

/-- Coordinate-permutation linear automorphism `v ↦ (i ↦ v (σ⁻¹ i))` on `sumZeroSubmodule K c`. -/
def sumZeroPermLinear (K : Type*) [Field K] (c : ℕ) (σ : Perm (Fin c)) :
    sumZeroSubmodule K c ≃ₗ[K] sumZeroSubmodule K c where
  toFun v := ⟨fun i => v.1 (σ⁻¹ i), by
    change ∑ i : Fin c, v.1 (σ.symm i) = 0
    rw [Equiv.sum_comp σ.symm v.1]
    exact v.2⟩
  invFun v := ⟨fun i => v.1 (σ i), by
    change ∑ i : Fin c, v.1 (σ i) = 0
    rw [Equiv.sum_comp σ v.1]
    exact v.2⟩
  left_inv v := Subtype.ext (funext fun i => by simp)
  right_inv v := Subtype.ext (funext fun i => by simp)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ => rfl)

/-- Action of `Perm (Fin c)` on `DeletedPermModule K c` by coordinate permutation. -/
def deletedPermLinear (K : Type*) [Field K] (c : ℕ) :
    Perm (Fin c) →* (DeletedPermModule K c ≃ₗ[K] DeletedPermModule K c) where
  toFun σ :=
    { toLinearMap :=
        Submodule.mapQ _ _ (sumZeroPermLinear K c σ).toLinearMap (by
          rintro ⟨v, hv⟩ ⟨r, hr⟩
          exact ⟨r, funext fun i => congrFun hr (σ⁻¹ i)⟩)
      invFun :=
        Submodule.mapQ _ _ (sumZeroPermLinear K c σ⁻¹).toLinearMap (by
          rintro ⟨v, hv⟩ ⟨r, hr⟩
          exact ⟨r, funext fun i => congrFun hr ((σ⁻¹)⁻¹ i)⟩)
      left_inv q := by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk (sumZeroPermLinear K c σ⁻¹ (sumZeroPermLinear K c σ v)) =
            Submodule.Quotient.mk v
          congr 1
          exact Subtype.ext (funext fun i => by simp [sumZeroPermLinear])
      right_inv q := by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk (sumZeroPermLinear K c σ (sumZeroPermLinear K c σ⁻¹ v)) =
            Submodule.Quotient.mk v
          congr 1
          exact Subtype.ext (funext fun i => by simp [sumZeroPermLinear]) }
  map_one' := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | H v => rfl
  map_mul' σ₁ σ₂ := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | H v => rfl

/-- A subgroup `G₀ ≤ GL_m(p)` lies in `F3` (`A ⊗_{𝔽_q} B` with `X ⊗ 1 ⊴ G₀` where `X` is a
classical group `F3.cl` or `A_c` on its deleted permutation module `F3.alt`). -/
def IsInF3 {p m : ℕ} [Fact p.Prime] (G₀ : Subgroup (Perm (Fin m → ZMod p))) : Prop :=
  ∃ (f a b : ℕ), 1 ≤ f ∧ 3 ≤ a ∧ 1 ≤ b ∧ f * (a * b) = m ∧
    ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module (GaloisField p f) A)
      (_ : AddCommGroup B) (_ : Module (GaloisField p f) B)
      (ι : (Fin m → ZMod p) ≃+ TensorProduct (GaloisField p f) A B),
      Module.finrank (GaloisField p f) A = a ∧ Module.finrank (GaloisField p f) B = b ∧
      -- `G₀` transported along `ι` lies in `ΓL_{a b}(𝔽_{p^f})` and normalizes `X ⊗ 1`
      let G' := G₀.map (permCongrHom ι.toEquiv).toMonoidHom
      G' ≤ GammaL (GaloisField p f) (TensorProduct (GaloisField p f) A B) ∧
      ∃ X : Subgroup (Perm A),
        (∃ Xtilde : Subgroup (Perm (TensorProduct (GaloisField p f) A B)),
          Xtilde ≤ G' ∧ (Xtilde.subgroupOf G').Normal ∧
          (∃ ψ : X →* Xtilde, Function.Bijective ψ ∧
            ∀ (g : X) (u : A) (w : B), (ψ g : Perm _) (u ⊗ₜ[GaloisField p f] w) =
              ((g : Perm A) u) ⊗ₜ[GaloisField p f] w)) ∧
        -- Either `F3.cl` (`X ∈ {SL, Sp, SU, Ω}` over `𝔽_{p^f}`) or `F3.alt` (`f = 1`, `X ≅ A_c`)
        ((∃ eA : A ≃ₗ[GaloisField p f] (Fin a → GaloisField p f),
            IsClassicalMatrixGroup p f a (X.map (permCongrHom eA.toEquiv).toMonoidHom)) ∨
         (f = 1 ∧ ∃ c : ℕ, 5 ≤ c ∧ ((¬ p ∣ c ∧ a = c - 1) ∨ (p ∣ c ∧ a = c - 2)) ∧
            ∃ (φ : X ≃* alternatingGroup (Fin c))
              (eA : A ≃ₗ[GaloisField p f] DeletedPermModule (GaloisField p f) c),
              ∀ (g : X) (u : A),
                eA ((g : Perm A) u) =
                  deletedPermLinear (GaloisField p f) c (φ g : Perm (Fin c)) (eA u)))

/-- A classical group `H ≤ PΓL(V)` preserves a field-extension `C₃` structure if `V` admits an
`𝔽_{q^r}`-vector space structure (`r ≥ 2`, `2 ≤ dim_{K'} V`, `r ∣ dim V`) normalized by `H` on
`ℙ(V)`. -/
def PreservesC3FieldExt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H : Subgroup (Perm (ℙ K V))) : Prop :=
  ∃ (K' : Type) (_ : Field K') (_ : Finite K') (_ : Algebra K K') (_ : Module K' V)
    (_ : IsScalarTower K K' V),
    2 ≤ Module.finrank K K' ∧ 2 ≤ Module.finrank K' V ∧
    ∀ π ∈ H, ∀ x y : ℙ K V,
      (∃ u ∈ x.submodule, ∃ v ∈ y.submodule, u ≠ 0 ∧ v ≠ 0 ∧ ∃ c : K', c • u = v) ↔
      (∃ u' ∈ (π x).submodule, ∃ v' ∈ (π y).submodule, u' ≠ 0 ∧ v' ≠ 0 ∧ ∃ c : K', c • u' = v')

/-- Non-vacuity of `PreservesC3FieldExt`: a subgroup `H ≤ Perm (ℙ K V)` preserving a nontrivial
field-extension `C₃` structure (`[K' : K] ≥ 2`, `dim_{K'} V ≥ 2`) preserves the nontrivial
block partition of `ℙ K V` into `K'`-lines, and therefore cannot act preprimitively on `ℙ K V`. -/
theorem not_isPreprimitive_of_preservesC3FieldExt {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (H : Subgroup (Perm (ℙ K V))) :
    PreservesC3FieldExt H → ¬ IsPreprimitive H (ℙ K V) := by
  classical
  rintro ⟨K', _, _, _, _, _, hr, hd', hpres⟩ hprim
  let R : ℙ K V → ℙ K V → Prop := fun x y =>
    ∃ u ∈ x.submodule, ∃ v ∈ y.submodule, u ≠ 0 ∧ v ≠ 0 ∧ ∃ c : K', c • u = v
  have hR_refl : ∀ x : ℙ K V, R x x := fun x => by
    refine ⟨x.rep, ?_, x.rep, ?_, x.rep_ne_zero, x.rep_ne_zero, 1, one_smul K' _⟩
    all_goals rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
  have hR_symm : ∀ {x y : ℙ K V}, R x y → R y x := by
    rintro x y ⟨u, hu, v, hv, hu0, hv0, c, hcu⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hcu
      exact hv0 hcu.symm
    refine ⟨v, hv, u, hu, hv0, hu0, c⁻¹, ?_⟩
    rw [← hcu, inv_smul_smul₀ hc0]
  have hR_trans : ∀ {x y z : ℙ K V}, R x y → R y z → R x z := by
    rintro x y z ⟨u₁, hu₁, v₁, hv₁, hu₁0, hv₁0, c₁, hc₁⟩
      ⟨u₂, hu₂, v₂, hv₂, hu₂0, hv₂0, c₂, hc₂⟩
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hv₁ hu₂
    obtain ⟨a, ha⟩ := hv₁
    obtain ⟨b, hb⟩ := hu₂
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact hv₁0 ha.symm
    have hvu : u₂ = (algebraMap K K' (b * a⁻¹)) • v₁ := by
      rw [algebraMap_smul, ← ha, ← hb, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
    refine ⟨u₁, hu₁, v₂, hv₂, hu₁0, hv₂0, c₂ * (algebraMap K K' (b * a⁻¹) * c₁), ?_⟩
    rw [mul_smul, mul_smul, hc₁, ← hvu, hc₂]
  have hV_nt : Nontrivial V := by
    by_contra hsub
    have : Subsingleton V := not_nontrivial_iff_subsingleton.1 hsub
    have h0 : Module.finrank K' V = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V)
  have hspan₁ : K' ∙ v₁ ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank K' (K' ∙ v₁) = 1 := finrank_span_singleton hv₁
    rw [htop, finrank_top] at h1
    omega
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : V, v₂ ∉ K' ∙ v₁ := by
    by_contra h
    push Not at h
    exact hspan₁ (eq_top_iff.2 fun v _ => h v)
  have hv₂0 : v₂ ≠ 0 := fun h0 => hv₂ (h0 ▸ Submodule.zero_mem _)
  have hspanK : K ∙ (1 : K') ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank K (K ∙ (1 : K')) = 1 := finrank_span_singleton (one_ne_zero : (1 : K') ≠ 0)
    rw [htop, finrank_top] at h1
    omega
  obtain ⟨α, hα⟩ : ∃ α : K', α ∉ K ∙ (1 : K') := by
    by_contra h
    push Not at h
    exact hspanK (eq_top_iff.2 fun k _ => h k)
  have hα0 : α ≠ 0 := fun h0 => hα (h0 ▸ Submodule.zero_mem _)
  have hαv₁ : α • v₁ ≠ 0 := smul_ne_zero hα0 hv₁
  let x₁ : ℙ K V := Projectivization.mk K v₁ hv₁
  let xα : ℙ K V := Projectivization.mk K (α • v₁) hαv₁
  let x₂ : ℙ K V := Projectivization.mk K v₂ hv₂0
  let B : Set (ℙ K V) := {y | R x₁ y}
  have hR_inv : ∀ π ∈ H, ∀ x y : ℙ K V, R x y ↔ R (π x) (π y) := hpres
  have hB_block : MulAction.IsBlock H B := by
    rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
    rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ ⟨z, hz₁, hz₂⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hz₁ hz₂
    have hinv₁ : R x₁ (π₁⁻¹ z) := hz₁
    have hinv₂ : R x₁ (π₂⁻¹ z) := hz₂
    have hR₁ : R (π₁ x₁) z := by
      have h := (hR_inv π₁ hπ₁ x₁ (π₁⁻¹ z)).1 hinv₁
      rwa [perm_apply_inv_self] at h
    have hR₂ : R (π₂ x₁) z := by
      have h := (hR_inv π₂ hπ₂ x₁ (π₂⁻¹ z)).1 hinv₂
      rwa [perm_apply_inv_self] at h
    have hR₁₂ : R (π₁ x₁) (π₂ x₁) := hR_trans hR₁ (hR_symm hR₂)
    ext w
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
    change R x₁ (π₁⁻¹ w) ↔ R x₁ (π₂⁻¹ w)
    constructor
    · intro hw
      have hw' : R (π₁ x₁) w := by
        have h := (hR_inv π₁ hπ₁ x₁ (π₁⁻¹ w)).1 hw
        rwa [perm_apply_inv_self] at h
      have hw'' : R (π₂ x₁) w := hR_trans (hR_symm hR₁₂) hw'
      have h := (hR_inv π₂ hπ₂ x₁ (π₂⁻¹ w)).2
      rw [perm_apply_inv_self] at h
      exact h hw''
    · intro hw
      have hw' : R (π₂ x₁) w := by
        have h := (hR_inv π₂ hπ₂ x₁ (π₂⁻¹ w)).1 hw
        rwa [perm_apply_inv_self] at h
      have hw'' : R (π₁ x₁) w := hR_trans hR₁₂ hw'
      have h := (hR_inv π₁ hπ₁ x₁ (π₁⁻¹ w)).2
      rw [perm_apply_inv_self] at h
      exact h hw''
  have hx₁_mem : x₁ ∈ B := hR_refl x₁
  have hxα_mem : xα ∈ B := by
    refine ⟨v₁, ?_, α • v₁, ?_, hv₁, hαv₁, α, rfl⟩
    · rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
    · rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hx₁_ne_xα : x₁ ≠ xα := by
    intro heq
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' K v₁ (α • v₁) hv₁ hαv₁).1 heq
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hk
      exact hv₁ hk.symm
    have hk' : (k⁻¹ • (1 : K')) • v₁ = α • v₁ := by
      calc (k⁻¹ • (1 : K')) • v₁ = k⁻¹ • ((1 : K') • v₁) := smul_assoc k⁻¹ (1 : K') v₁
        _ = k⁻¹ • v₁ := by rw [one_smul]
        _ = k⁻¹ • (k • (α • v₁)) := by rw [hk]
        _ = α • v₁ := by rw [smul_smul, inv_mul_cancel₀ hk0, one_smul]
    have hsub : (k⁻¹ • (1 : K') - α) • v₁ = 0 := by
      rw [sub_smul, hk', sub_self]
    rcases smul_eq_zero.1 hsub with h0 | h0
    · exact hα (Submodule.mem_span_singleton.2 ⟨k⁻¹, sub_eq_zero.1 h0⟩)
    · exact hv₁ h0
  have hx₂_not_mem : x₂ ∉ B := by
    rintro ⟨u, hu, v, hv, -, hv0, c, hcu⟩
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hu hv
    obtain ⟨k₁, rfl⟩ := hu
    obtain ⟨k₂, rfl⟩ := hv
    have hk₂0 : k₂ ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hv0
      exact hv0 rfl
    have hv₂_eq : v₂ = (algebraMap K K' k₂⁻¹ * c * algebraMap K K' k₁) • v₁ := by
      calc v₂ = k₂⁻¹ • (k₂ • v₂) := by rw [smul_smul, inv_mul_cancel₀ hk₂0, one_smul]
        _ = k₂⁻¹ • (c • (k₁ • v₁)) := by rw [hcu]
        _ = (algebraMap K K' k₂⁻¹ * c * algebraMap K K' k₁) • v₁ := by
          simp only [algebraMap_smul, mul_smul]
    exact hv₂ (Submodule.mem_span_singleton.2 ⟨_, hv₂_eq.symm⟩)
  rcases hprim.isTrivialBlock_of_isBlock hB_block with hsub | huniv
  · exact hx₁_ne_xα (hsub hx₁_mem hxα_mem)
  · exact hx₂_not_mem (huniv ▸ Set.mem_univ x₂)

/-- Aschbacher class `C₁` (reducible): `G₀` stabilizes a proper nonzero `K`-subspace of `V`. -/
def IsAschbacherC1 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ W : Submodule K V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g ∈ G₀, g '' (W : Set V) = (W : Set V)

/-- Aschbacher class `C₂` in `ΓL(V)` (imprimitive): `V` decomposes as a direct sum of `l ≥ 2`
equidimensional nonzero subspaces permuted by `G₀`. -/
def IsAschbacherC2 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (l : ℕ) (W : Fin l → Submodule K V), 2 ≤ l ∧ (∀ i, W i ≠ ⊥) ∧
    (∀ i j, Module.finrank K (W i) = Module.finrank K (W j)) ∧
    (iSup W = ⊤) ∧ (∀ i, Disjoint (W i) (⨆ j ≠ i, W j)) ∧
    ∀ g ∈ G₀, ∃ τ : Perm (Fin l), ∀ i, g '' ((W i : Submodule K V) : Set V) = (W (τ i) : Set V)

/-- Aschbacher class `C₂` in `ΓSp`/`ΓU`/`ΓO`: `C₂` decomposition where the summands are either
pairwise orthogonal or form a pair (`l = 2`) of totally isotropic subspaces. -/
def IsAschbacherC2Form {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V → V → K) (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (l : ℕ) (W : Fin l → Submodule K V), 2 ≤ l ∧ (∀ i, W i ≠ ⊥) ∧
    (∀ i j, Module.finrank K (W i) = Module.finrank K (W j)) ∧
    (iSup W = ⊤) ∧ (∀ i, Disjoint (W i) (⨆ j ≠ i, W j)) ∧
    ((∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, B u v = 0) ∨
     (l = 2 ∧ ∀ i, ∀ u ∈ W i, ∀ v ∈ W i, B u v = 0)) ∧
    ∀ g ∈ G₀, ∃ τ : Perm (Fin l), ∀ i, g '' ((W i : Submodule K V) : Set V) = (W (τ i) : Set V)

/-- Aschbacher class `C₃` in `ΓL(V)`: `G₀` preserves a field extension `K'/K` of prime degree `r`. -/
def IsAschbacherC3GL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (K' : Type) (_ : Field K') (_ : Finite K') (_ : Algebra K K') (_ : Module K' V)
    (_ : IsScalarTower K K' V) (r : ℕ),
    r.Prime ∧ Module.finrank K K' = r ∧ G₀ ≤ GammaL K' V

/-- Aschbacher class `C₃` in `ΓSp(V, B)`: symplectic or unitary over an extension `K'/K` of
prime degree `r` (`r = 2` for unitary). -/
def IsAschbacherC3Sp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (K' : Type) (_ : Field K') (_ : Finite K') (_ : Algebra K K') (_ : Module K' V)
    (_ : IsScalarTower K K' V) (r : ℕ),
    r.Prime ∧ Module.finrank K K' = r ∧ G₀ ≤ GammaL K' V ∧
    ((∃ B' : LinearMap.BilinForm K' V, B'.IsAlt ∧ B'.Nondegenerate ∧
        (∀ x y : V, B x y = Algebra.trace K K' (B' x y)) ∧ G₀ ≤ GammaSp K' V B') ∨
     (r = 2 ∧ ∃ (σ' : K' ≃+* K') (B' : V → V → K') (α : K'),
       σ'.symm = σ' ∧ σ' ≠ RingEquiv.refl K' ∧ IsHermitianForm σ' B' ∧
       α ≠ 0 ∧ σ' α = -α ∧ (∀ x y : V, B x y = Algebra.trace K K' (α * B' x y)) ∧
       G₀ ≤ GammaUV K' V B'))

/-- Aschbacher class `C₃` in `ΓU(V, B)`: unitary over an extension `K'/K` of odd prime degree `r`
with `B = Tr_{K'/K} ∘ B'`. -/
def IsAschbacherC3U {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : K ≃+* K) (B : V → V → K) (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (K' : Type) (_ : Field K') (_ : Finite K') (_ : Algebra K K') (_ : Module K' V)
    (_ : IsScalarTower K K' V) (r : ℕ),
    r.Prime ∧ Odd r ∧ Module.finrank K K' = r ∧
    ∃ (σ' : K' ≃+* K') (B' : V → V → K'),
      σ'.symm = σ' ∧ σ' ≠ RingEquiv.refl K' ∧
      (∀ x : K, σ' (algebraMap K K' x) = algebraMap K K' (σ x)) ∧
      IsHermitianForm σ' B' ∧ (∀ x y : V, B x y = Algebra.trace K K' (B' x y)) ∧
      G₀ ≤ GammaUV K' V B'

/-- Aschbacher class `C₃` in `ΓO(V, Q)`: either orthogonal over `K'/K` of prime degree `r`
(`Q = Tr_{K'/K} ∘ Q'`) or `r = 2` unitary (`Q(v) = B'(v, v)`). -/
def IsAschbacherC3O {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (G₀ : Subgroup (Perm V)) : Prop :=
  (∃ (K' : Type) (_ : Field K') (_ : Finite K') (_ : Algebra K K') (_ : Module K' V)
    (_ : IsScalarTower K K' V) (r : ℕ),
    r.Prime ∧ Module.finrank K K' = r ∧
    ∃ Q' : QuadraticForm K' V, (QuadraticMap.polarBilin Q').Nondegenerate ∧
      (∀ v : V, Q v = Algebra.trace K K' (Q' v)) ∧ G₀ ≤ GammaOV K' V Q') ∨
  (∃ (K' : Type) (_ : Field K') (_ : Finite K') (_ : Algebra K K') (_ : Module K' V)
    (_ : IsScalarTower K K' V),
    Module.finrank K K' = 2 ∧
    ∃ (σ' : K' ≃+* K') (B' : V → V → K'),
      σ'.symm = σ' ∧ σ' ≠ RingEquiv.refl K' ∧ IsHermitianForm σ' B' ∧
      (∀ v : V, algebraMap K K' (Q v) = B' v v) ∧ G₀ ≤ GammaUV K' V B')

/-- Aschbacher class `C₄` in `ΓL`/`ΓSp`: `G₀` preserves a tensor decomposition `A ⊗_K B`
(`dim A, dim B ≥ 2`). -/
def IsAschbacherC4 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module K A) (_ : AddCommGroup B) (_ : Module K B)
    (ι : V ≃ₗ[K] TensorProduct K A B),
    2 ≤ Module.finrank K A ∧ 2 ≤ Module.finrank K B ∧
    ∀ g ∈ G₀, ∃ (σ : K ≃+* K) (gA : Perm A) (gB : Perm B),
      (∀ x y, gA (x + y) = gA x + gA y) ∧ (∀ (c : K) x, gA (c • x) = σ c • gA x) ∧
      (∀ x y, gB (x + y) = gB x + gB y) ∧ (∀ (c : K) x, gB (c • x) = σ c • gB x) ∧
      ∀ u w, ι (g (ι.symm (u ⊗ₜ[K] w))) = (gA u) ⊗ₜ[K] (gB w)

/-- Aschbacher class `C₄` in `ΓU(V, B)`: `C₄` tensor decomposition with `B = B_A ⊗ B_B`. -/
def IsAschbacherC4U {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : K ≃+* K) (B : V → V → K) (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (A B₀ : Type) (_ : AddCommGroup A) (_ : Module K A) (_ : AddCommGroup B₀) (_ : Module K B₀)
    (ι : V ≃ₗ[K] TensorProduct K A B₀),
    2 ≤ Module.finrank K A ∧ 2 ≤ Module.finrank K B₀ ∧
    (∃ (BA : A → A → K) (BB : B₀ → B₀ → K),
      IsHermitianForm σ BA ∧ IsHermitianForm σ BB ∧
      ∀ a₁ a₂ b₁ b₂, B (ι.symm (a₁ ⊗ₜ[K] b₁)) (ι.symm (a₂ ⊗ₜ[K] b₂)) = BA a₁ a₂ * BB b₁ b₂) ∧
    ∀ g ∈ G₀, ∃ (τ : K ≃+* K) (gA : Perm A) (gB : Perm B₀),
      (∀ x y, gA (x + y) = gA x + gA y) ∧ (∀ (c : K) x, gA (c • x) = τ c • gA x) ∧
      (∀ x y, gB (x + y) = gB x + gB y) ∧ (∀ (c : K) x, gB (c • x) = τ c • gB x) ∧
      ∀ u w, ι (g (ι.symm (u ⊗ₜ[K] w))) = (gA u) ⊗ₜ[K] (gB w)

/-- Aschbacher class `C₄` in `ΓO(V, Q)`: `C₄` tensor decomposition with `Sp ⊗ Sp` or `O ⊗ O`. -/
def IsAschbacherC4O {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (A B₀ : Type) (_ : AddCommGroup A) (_ : Module K A) (_ : AddCommGroup B₀) (_ : Module K B₀)
    (ι : V ≃ₗ[K] TensorProduct K A B₀),
    2 ≤ Module.finrank K A ∧ 2 ≤ Module.finrank K B₀ ∧
    (∃ (BA : LinearMap.BilinForm K A) (BB : LinearMap.BilinForm K B₀),
      BA.Nondegenerate ∧ BB.Nondegenerate ∧
      ((BA.IsAlt ∧ BB.IsAlt ∧ (∀ a b, Q (ι.symm (a ⊗ₜ[K] b)) = 0) ∧
        ∀ a₁ a₂ b₁ b₂, QuadraticMap.polarBilin Q (ι.symm (a₁ ⊗ₜ[K] b₁)) (ι.symm (a₂ ⊗ₜ[K] b₂)) =
          BA a₁ a₂ * BB b₁ b₂) ∨
       (BA.IsSymm ∧ BB.IsSymm ∧ (∀ a b, Q (ι.symm (a ⊗ₜ[K] b)) = BA a a * BB b b) ∧
        ∀ a₁ a₂ b₁ b₂, QuadraticMap.polarBilin Q (ι.symm (a₁ ⊗ₜ[K] b₁)) (ι.symm (a₂ ⊗ₜ[K] b₂)) =
          2 * BA a₁ a₂ * BB b₁ b₂))) ∧
    ∀ g ∈ G₀, ∃ (τ : K ≃+* K) (gA : Perm A) (gB : Perm B₀),
      (∀ x y, gA (x + y) = gA x + gA y) ∧ (∀ (c : K) x, gA (c • x) = τ c • gA x) ∧
      (∀ x y, gB (x + y) = gB x + gB y) ∧ (∀ (c : K) x, gB (c • x) = τ c • gB x) ∧
      ∀ u w, ι (g (ι.symm (u ⊗ₜ[K] w))) = (gA u) ⊗ₜ[K] (gB w)

/-- Aschbacher class `C₅` (subfield): `G₀` stabilizes a `K₀`-structure `V₀ ⊆ V` modulo `Kˣ`
for a proper subfield `K₀ ⊊ K`. -/
def IsAschbacherC5 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (K₀ : Subfield K) (V₀ : Submodule K₀ V),
    K₀ ≠ ⊤ ∧ Submodule.span K (V₀ : Set V) = ⊤ ∧
    Module.finrank K₀ V₀ = Module.finrank K V ∧
    ∀ g ∈ G₀, ∃ c : Kˣ, g '' (V₀ : Set V) = (fun v => (c : K) • v) '' (V₀ : Set V)

/-- Aschbacher class `C₅` in `ΓU(V, B)` (`c₀ B(V₀, V₀) ⊆ K₀`). -/
def IsAschbacherC5U {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V → V → K) (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (K₀ : Subfield K) (V₀ : Submodule K₀ V),
    K₀ ≠ ⊤ ∧ Submodule.span K (V₀ : Set V) = ⊤ ∧
    Module.finrank K₀ V₀ = Module.finrank K V ∧
    (∃ c₀ : Kˣ, ∀ u ∈ V₀, ∀ v ∈ V₀, (c₀ : K) * B u v ∈ K₀) ∧
    ∀ g ∈ G₀, ∃ c : Kˣ, g '' (V₀ : Set V) = (fun v => (c : K) • v) '' (V₀ : Set V)

/-- Aschbacher class `C₅` in `ΓO(V, Q)` (`c₀ Q(V₀) ⊆ K₀`). -/
def IsAschbacherC5O {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (K₀ : Subfield K) (V₀ : Submodule K₀ V),
    K₀ ≠ ⊤ ∧ Submodule.span K (V₀ : Set V) = ⊤ ∧
    Module.finrank K₀ V₀ = Module.finrank K V ∧
    (∃ c₀ : Kˣ, ∀ u ∈ V₀, (c₀ : K) * Q u ∈ K₀) ∧
    ∀ g ∈ G₀, ∃ c : Kˣ, g '' (V₀ : Set V) = (fun v => (c : K) • v) '' (V₀ : Set V)

/-- Aschbacher class `C₆` (symplectic-type normalizer): `d = r^k` (`r ≠ p` prime), `G₀` normalizes
an absolutely irreducible `r`-group `R ≤ GL(V)` with `R / (R ∩ Kˣ)` elementary abelian of
order `r^(2k)`. -/
def IsAschbacherC6 (p : ℕ) [Fact p.Prime] {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (d : ℕ) (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (r k : ℕ), r.Prime ∧ r ≠ p ∧ 1 ≤ k ∧ d = r ^ k ∧
    ∃ R : Subgroup (Perm V), R ≤ GLV K V ∧
      (∀ g ∈ G₀, ∀ x ∈ R, g * x * g⁻¹ ∈ R) ∧
      Subgroup.centralizer (R : Set (Perm V)) ⊓ GLV K V =
        (scalarHom K V).range.map (GammaL K V).subtype ∧
      let Z := ((scalarHom K V).range.map (GammaL K V).subtype).subgroupOf R
      ∃ hZ : Z.Normal,
        let _ := hZ
        (∀ a b : R ⧸ Z, a * b = b * a) ∧ Nat.card (R ⧸ Z) = r ^ (2 * k) ∧
        ∀ q : R ⧸ Z, q ^ r = 1

/-- Aschbacher class `C₇` (tensor-induced): `V ≃ ⨂_{Fin t} K^{a₀}` (`t ≥ 2, a₀ ≥ 2, a₀^t = d`)
with `G₀` permuting the `t` tensor factors semilinearly. -/
def IsAschbacherC7 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (d : ℕ) (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ (t a₀ : ℕ), 2 ≤ t ∧ 2 ≤ a₀ ∧ a₀ ^ t = d ∧
    ∃ ι : V ≃ₗ[K] PiTensorProduct K (fun _ : Fin t => (Fin a₀ → K)),
      ∀ g ∈ G₀, ∃ (σ : K ≃+* K) (τ : Perm (Fin t))
        (g_fac : Fin t → Perm (Fin a₀ → K)),
        (∀ j x y, g_fac j (x + y) = g_fac j x + g_fac j y) ∧
        (∀ j (c : K) x, g_fac j (c • x) = σ c • g_fac j x) ∧
        ∀ v : Fin t → (Fin a₀ → K),
          ι (g (ι.symm (PiTensorProduct.tprod K v))) =
            PiTensorProduct.tprod K (fun j => g_fac (τ⁻¹ j) (v (τ⁻¹ j)))

/-- Aschbacher class `C₈` in `ΓL(V)`: `G₀` preserves a classical form up to semilinear similitude. -/
def IsAschbacherC8GL (p e d : ℕ) [Fact p.Prime]
    (G₀ : Subgroup (Perm (Fin d → GaloisField p e))) : Prop :=
  (Even d ∧ ∃ B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e),
    B.IsAlt ∧ B.Nondegenerate ∧ G₀ ≤ GammaSp (GaloisField p e) (Fin d → GaloisField p e) B) ∨
  (∃ (f : ℕ) (σ : GaloisField p e ≃+* GaloisField p e)
      (B : (Fin d → GaloisField p e) → (Fin d → GaloisField p e) → GaloisField p e),
    e = 2 * f ∧ σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧ IsHermitianForm σ B ∧
    G₀ ≤ GammaUV (GaloisField p e) (Fin d → GaloisField p e) B) ∨
  (∃ Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e),
    (QuadraticMap.polarBilin Q).Nondegenerate ∧
    G₀ ≤ GammaOV (GaloisField p e) (Fin d → GaloisField p e) Q)

/-- Aschbacher class `C₈` in `ΓSp(V, B)` (`p = 2` only): `G₀ ≤ ΓO(V, Q)` for `polarBilin Q = B`. -/
def IsAschbacherC8Sp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (G₀ : Subgroup (Perm V)) : Prop :=
  ∃ Q : QuadraticForm K V, QuadraticMap.polarBilin Q = B ∧ G₀ ≤ GammaOV K V Q

/-- Aschbacher class `S`: `M ≤ ΓL_d(𝔽_{p^e})` outside `C₁`–`C₇`, almost simple modulo scalars,
with absolutely irreducible quasisimple normal subgroup `S_mat` not in `IsClassicalMatrixGroup`. -/
def IsAschbacherClassS (p e d : ℕ) [Fact p.Prime]
    (M : Subgroup (Perm (Fin d → GaloisField p e))) : Prop :=
  let K := GaloisField p e
  let V := Fin d → K
  2 ≤ d ∧ ∃ hnt : Nontrivial V,
  let _ := hnt
  M ≤ GammaL K V ∧
  ¬ IsAschbacherC1 (K := K) M ∧ ¬ IsAschbacherC2 (K := K) M ∧ ¬ IsAschbacherC3GL (K := K) M ∧
  ¬ IsAschbacherC4 (K := K) M ∧ ¬ IsAschbacherC5 (K := K) M ∧ ¬ IsAschbacherC6 p (K := K) d M ∧
  ¬ IsAschbacherC7 (K := K) d M ∧
  ∃ S_mat : Subgroup (Perm V),
    S_mat ≤ M ⊓ SLV K V ∧ (S_mat.subgroupOf M).Normal ∧ IsQuasisimple S_mat ∧
    Subgroup.centralizer (S_mat : Set (Perm V)) ⊓ GLV K V =
      (scalarHom K V).range.map (GammaL K V).subtype ∧
    IsAlmostSimple ((M.subgroupOf (GammaL K V)).map (projHom K V)) ∧
    ¬ IsClassicalMatrixGroup p e d S_mat

/-- **Aschbacher's subgroup structure theorem for finite classical groups** [Asc84, Main Theorem;
KL90, Theorem 1.2.1]: every subgroup `G₀` of `ΓL_d(q)` (`d ≥ 2`), `ΓSp_d(q)` (`d ≥ 4` even),
`ΓU_d(q₀)` (`d ≥ 3`), or `ΓO_d(q)` (`d ≥ 5`) not containing the corresponding classical group
`SL`, `Sp`, `SU`, or `Ω` either belongs to one of the geometric classes `C₁`–`C₈` or is contained
in a subgroup `M` of the ambient semilinear group belonging to class `S`. -/
def Aschbacher1984 : Prop :=
  -- (L) `G₀ ≤ ΓL_d(q)`, `SL_d(q) ≰ G₀` (`d ≥ 2`)
  (∀ (p : ℕ) [Fact p.Prime] (e d : ℕ)
      (G₀ : Subgroup (Perm (Fin d → GaloisField p e))),
    1 ≤ e → 2 ≤ d →
    G₀ ≤ GammaL (GaloisField p e) (Fin d → GaloisField p e) →
    ¬ SLV (GaloisField p e) (Fin d → GaloisField p e) ≤ G₀ →
    IsAschbacherC1 (K := GaloisField p e) G₀ ∨ IsAschbacherC2 (K := GaloisField p e) G₀ ∨
    IsAschbacherC3GL (K := GaloisField p e) G₀ ∨ IsAschbacherC4 (K := GaloisField p e) G₀ ∨
    IsAschbacherC5 (K := GaloisField p e) G₀ ∨ IsAschbacherC6 p (K := GaloisField p e) d G₀ ∨
    IsAschbacherC7 (K := GaloisField p e) d G₀ ∨ IsAschbacherC8GL p e d G₀ ∨
    (∃ M : Subgroup (Perm (Fin d → GaloisField p e)),
      G₀ ≤ M ∧ IsAschbacherClassS p e d M)) ∧
  -- (Sp) `G₀ ≤ ΓSp_d(q)`, `Sp_d(q) ≰ G₀` (`d ≥ 4` even)
  (∀ (p : ℕ) [Fact p.Prime] (e d : ℕ)
      (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
      (G₀ : Subgroup (Perm (Fin d → GaloisField p e))),
    1 ≤ e → 4 ≤ d → B.IsAlt → B.Nondegenerate →
    G₀ ≤ GammaSp (GaloisField p e) (Fin d → GaloisField p e) B →
    ¬ Sp (GaloisField p e) (Fin d → GaloisField p e) B ≤ G₀ →
    IsAschbacherC1 (K := GaloisField p e) G₀ ∨
    IsAschbacherC2Form (K := GaloisField p e) (fun x y => B x y) G₀ ∨
    IsAschbacherC3Sp (K := GaloisField p e) B G₀ ∨ IsAschbacherC4 (K := GaloisField p e) G₀ ∨
    IsAschbacherC5 (K := GaloisField p e) G₀ ∨ IsAschbacherC6 p (K := GaloisField p e) d G₀ ∨
    IsAschbacherC7 (K := GaloisField p e) d G₀ ∨
    (p = 2 ∧ IsAschbacherC8Sp (K := GaloisField p e) B G₀) ∨
    (∃ M : Subgroup (Perm (Fin d → GaloisField p e)),
      G₀ ≤ M ∧ M ≤ GammaSp (GaloisField p e) (Fin d → GaloisField p e) B ∧
      IsAschbacherClassS p e d M)) ∧
  -- (U) `G₀ ≤ ΓU_d(q₀)`, `SU_d(q₀) ≰ G₀` (`d ≥ 3`)
  (∀ (p : ℕ) [Fact p.Prime] (f d : ℕ)
      (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
      (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) →
        GaloisField p (2 * f))
      (G₀ : Subgroup (Perm (Fin d → GaloisField p (2 * f)))),
    1 ≤ f → 3 ≤ d → σ.symm = σ → σ ≠ RingEquiv.refl _ → IsHermitianForm σ B →
    G₀ ≤ GammaUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B →
    ¬ SUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ≤ G₀ →
    IsAschbacherC1 (K := GaloisField p (2 * f)) G₀ ∨
    IsAschbacherC2Form (K := GaloisField p (2 * f)) B G₀ ∨
    IsAschbacherC3U (K := GaloisField p (2 * f)) σ B G₀ ∨
    IsAschbacherC4U (K := GaloisField p (2 * f)) σ B G₀ ∨
    IsAschbacherC5U (K := GaloisField p (2 * f)) B G₀ ∨
    IsAschbacherC6 p (K := GaloisField p (2 * f)) d G₀ ∨
    IsAschbacherC7 (K := GaloisField p (2 * f)) d G₀ ∨
    (∃ M : Subgroup (Perm (Fin d → GaloisField p (2 * f))),
      G₀ ≤ M ∧ M ≤ GammaUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ∧
      IsAschbacherClassS p (2 * f) d M)) ∧
  -- (O) `G₀ ≤ ΓO_d(q)`, `Ω_d(q) ≰ G₀` (`d ≥ 5`)
  (∀ (p : ℕ) [Fact p.Prime] (e d : ℕ)
      (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
      (G₀ : Subgroup (Perm (Fin d → GaloisField p e))),
    1 ≤ e → 5 ≤ d → (QuadraticMap.polarBilin Q).Nondegenerate →
    G₀ ≤ GammaOV (GaloisField p e) (Fin d → GaloisField p e) Q →
    ¬ OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q ≤ G₀ →
    IsAschbacherC1 (K := GaloisField p e) G₀ ∨
    IsAschbacherC2Form (K := GaloisField p e) (fun x y => QuadraticMap.polarBilin Q x y) G₀ ∨
    IsAschbacherC3O (K := GaloisField p e) Q G₀ ∨
    IsAschbacherC4O (K := GaloisField p e) Q G₀ ∨
    IsAschbacherC5O (K := GaloisField p e) Q G₀ ∨
    IsAschbacherC6 p (K := GaloisField p e) d G₀ ∨
    IsAschbacherC7 (K := GaloisField p e) d G₀ ∨
    (∃ M : Subgroup (Perm (Fin d → GaloisField p e)),
      G₀ ≤ M ∧ M ≤ GammaOV (GaloisField p e) (Fin d → GaloisField p e) Q ∧
      IsAschbacherClassS p e d M))

/-- **Liebeck's order bound for Aschbacher class `S`** [Lie85, Theorem 4.2] (CFSG): every
subgroup `M ≤ ΓL_d(𝔽_q)` (`q = p^e`, `d ≥ 2`) in Aschbacher class `S` either satisfies
`|proj(M)| < q^{3d}`, or has `q = p` (`e = 1`) and socle `A_c` (`c ≥ 5`) acting on the
deleted permutation module (`d = c - 1` if `p ∤ c`, `d = c - 2` if `p ∣ c`). -/
def Liebeck1985ClassS : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e d : ℕ)
      (M : Subgroup (Perm (Fin d → GaloisField p e))),
    1 ≤ e → ∀ hd : 2 ≤ d, IsAschbacherClassS p e d M →
      let _ : Nontrivial (Fin d → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      Nat.card ((M.subgroupOf (GammaL (GaloisField p e) (Fin d → GaloisField p e))).map
        (projHom (GaloisField p e) (Fin d → GaloisField p e))) < (p ^ e) ^ (3 * d) ∨
      (e = 1 ∧ ∃ c : ℕ, 5 ≤ c ∧ ((¬ p ∣ c ∧ d = c - 1) ∨ (p ∣ c ∧ d = c - 2)) ∧
        ∃ S_mat : Subgroup (Perm (Fin d → GaloisField p e)),
          S_mat ≤ M ⊓ SLV (GaloisField p e) (Fin d → GaloisField p e) ∧
          (S_mat.subgroupOf M).Normal ∧
          ∃ (φ : S_mat ≃* alternatingGroup (Fin c))
            (eV : (Fin d → GaloisField p e) ≃ₗ[GaloisField p e]
              DeletedPermModule (GaloisField p e) c),
            ∀ (g : S_mat) (u : Fin d → GaloisField p e),
              eV ((g : Perm _) u) =
                deletedPermLinear (GaloisField p e) c (φ g : Perm (Fin c)) (eV u))

/-- Derived subgroup-classification statement (`F-HA'` and `PSL`/`PSp`/`PSU`/`PΩ` certifications),
proved in `GaloisGroups/E2E/Primitive/ClassicalCert.lean` from `Aschbacher1984`, `Liebeck1985ClassS`,
and `PraegerSaxl1980`:
1. (*Affine `F-HA'`*) Every irreducible `G₀ ≤ GL_m(p)` either has `|G₀| ≤ (p^m)^8`, is linearly
   imprimitive (`C₂`), or lies in `F3` (`F3.cl` or `F3.alt`).
2. (*Projective `PSL` certification*) If `H ≤ PΓL_d(q)` (`d ≥ 9`) acts primitively on `ℙ(𝔽_q^d)`
   with `|H| > [d]_q^8`, then `PSL_d(q) ≤ H`, `H` preserves a `C₃` field extension, or `d` is even
   and `PSp_d(q) ≤ H ≤ PΓSp_d(q)` (`C₈`).
3. (*Polar singular-point certification*) If `H` is a subgroup of `PΓSp(V, B)` (`d ≥ 9`),
   `PΓU(V, B)` (`d ≥ 9`), or `PΓO(V, Q)` (`d ≥ 9`) acting primitively on its orbit `S` of
   isotropic/singular projective points with `|H| > |S|^8`, then `H` contains `PSp`, `PSU`, or
   `PΩ` respectively. -/
def AschbacherClassical1984 : Prop :=
  -- (1) Affine `F-HA'`
  (∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (G₀ : Subgroup (Perm (Fin m → ZMod p))),
    1 ≤ m → G₀ ≤ GLV (ZMod p) (Fin m → ZMod p) →
    (∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤) →
    Nat.card G₀ ≤ (p ^ m) ^ 8 ∨ IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀) ∧
  -- (2) Projective `PSL` certification on `PG(d-1, q)`
  (∀ (p : ℕ) [Fact p.Prime] (e d : ℕ), 1 ≤ e → 9 ≤ d →
    ∀ H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))),
      H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e) →
      IsPreprimitive H (ℙ (GaloisField p e) (Fin d → GaloisField p e)) →
      Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 8 < Nat.card H →
      PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ H ∨
      PreservesC3FieldExt H ∨
      (Even d ∧ ∃ B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e),
        B.IsAlt ∧ B.Nondegenerate ∧
        PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H ∧
        H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)) ∧
  -- (3a) Symplectic `PSp` certification on `PG(d-1, q)`
  (∀ (p : ℕ) [Fact p.Prime] (e d : ℕ)
      (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e)),
    1 ≤ e → 9 ≤ d → B.IsAlt → B.Nondegenerate →
    ∀ H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))),
      H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B →
      IsPreprimitive H (ℙ (GaloisField p e) (Fin d → GaloisField p e)) →
      Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 8 < Nat.card H →
      PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H ∨ PreservesC3FieldExt H) ∧
  -- (3b) Unitary `PSU` certification on isotropic points `S`
  (∀ (p : ℕ) [Fact p.Prime] (f d : ℕ)
      (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
      (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f)),
    1 ≤ f → 9 ≤ d → σ.symm = σ → σ ≠ RingEquiv.refl _ → IsHermitianForm σ B →
    let S_pts := {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0}
    ∀ H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))),
      H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B →
      (∀ π ∈ H, ∀ P : S_pts, B (π P.1).rep (π P.1).rep = 0) →
      (∃ H_S : Subgroup (Perm S_pts),
        (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P : S_pts, (πs P).1 = π P.1) ∧
        (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P : S_pts, (πs P).1 = π P.1) ∧
        IsPreprimitive H_S S_pts) →
      Nat.card S_pts ^ 8 < Nat.card H →
      PSU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ≤ H) ∧
  -- (3c) Orthogonal `PΩ` certification on singular points `S`
  (∀ (p : ℕ) [Fact p.Prime] (e d : ℕ)
      (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e)),
    1 ≤ e → 9 ≤ d → (QuadraticMap.polarBilin Q).Nondegenerate →
    let S_pts := {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0}
    ∀ H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))),
      H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q →
      (∀ π ∈ H, ∀ P : S_pts, Q (π P.1).rep = 0) →
      (∃ H_S : Subgroup (Perm S_pts),
        (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P : S_pts, (πs P).1 = π P.1) ∧
        (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P : S_pts, (πs P).1 = π P.1) ∧
        IsPreprimitive H_S S_pts) →
      Nat.card S_pts ^ 8 < Nat.card H →
      POmega (GaloisField p e) (Fin d → GaloisField p e) Q ≤ H)

/-- **Baddeley–Praeger–Schneider socle-in-base lemma** (R. W. Baddeley, C. E. Praeger, and
C. Schneider 2004, *"Transitive simple subgroups of wreath products in product action"*,
*J. Austral. Math. Soc.* 77, 55–72, Proposition 2.1, CFSG-free): if `G ≤ H ≀ S_m` (`m ≥ 2`,
`|Δ| ≥ 2`) in product action on `Δ^m`, and `M` is a minimal normal subgroup of `G` that acts
transitively on `Δ^m` (equivalently `|Δ|^m ∣ |M|`), then `M ≤ H^m`. -/
def BaddeleyPraegerSchneider2004 : Prop :=
  ∀ (Δ : Type) [Fintype Δ] [DecidableEq Δ] (H : Subgroup (Perm Δ)) (m : ℕ)
    (G : Subgroup (Perm (Fin m → Δ))),
    2 ≤ Fintype.card Δ → 2 ≤ m → G ≤ productGroup H m →
    ∀ M : Subgroup G, IsMinimalNormal M →
      MulAction.IsPretransitive (M.map G.subtype) (Fin m → Δ) →
      M.map G.subtype ≤ baseGroup H m

/-- **Witt's extension theorem (general classical forms)** (E. Artin 1957, Chapter III;
J. Dieudonné 1955; D. E. Taylor 1992, *The Geometry of the Classical Groups*, Theorem 7.6):
1. For a nondegenerate Hermitian form `B` over a finite field, any isometry between subspaces
   extends to an isometry of the whole space.
2. For a quadratic form `Q` over a finite field whose polar form is nondegenerate (covering odd-`q`
   symmetric bilinear/quadratic forms and char-2 quadratic forms over `𝔽_{2^f}`), any `Q`-isometry
   between subspaces extends to a `Q`-isometry of the whole space. -/
def WittGeneral : Prop :=
  (∀ (K : Type) [Field K] [Fintype K] (σ : K ≃+* K) (a : ℕ)
      (B : (Fin a → K) → (Fin a → K) → K),
    σ.symm = σ → σ ≠ RingEquiv.refl K → IsHermitianForm σ B →
    ∀ (U W : Submodule K (Fin a → K)) (φ : U ≃ₗ[K] W),
      (∀ u u' : U, B (φ u) (φ u') = B u u') →
      ∃ g : (Fin a → K) ≃ₗ[K] (Fin a → K), (∀ x y, B (g x) (g y) = B x y) ∧ ∀ u : U, g u = φ u) ∧
  (∀ (K : Type) [Field K] [Fintype K] (a : ℕ) (Q : QuadraticForm K (Fin a → K)),
    (QuadraticMap.polarBilin Q).Nondegenerate →
    ∀ (U W : Submodule K (Fin a → K)) (φ : U ≃ₗ[K] W),
      (∀ u : U, Q (φ u) = Q u) →
      ∃ g : (Fin a → K) ≃ₗ[K] (Fin a → K), (∀ x, Q (g x) = Q x) ∧ ∀ u : U, g u = φ u)

/-- **Transitivity, generation, and quotient structure of classical polar groups** [Art57; Die55;
Tay92]:
1. For `d ≥ 4` and a nondegenerate Hermitian form `B`, `SU(V, B)` acts transitively on nonzero
   isotropic vectors, `SU(V, B)` is generated by unitary transvections, and `PSU(V, B)` is simple
   with `[PΓU : PSU] ≤ 2 * gcd(d, q₀ + 1) * 2e`.
2. For `d ≥ 5` and a quadratic form `Q` with nondegenerate polar form, `Ω(V, Q)` acts
   transitively on nonzero singular vectors and on hyperbolic pairs, `PΩ(V, Q)` is simple, and:
   - in characteristic `2` (`d = 2m₀` even), `[O(Q) : Ω(Q)] = 2` (Dickson invariant) with every
     orthogonal transvection `t_v` (`Q(v) ≠ 0`) lying in `O(Q) \ Ω(Q)`;
   - in odd characteristic, `[GO(Q) : SO(Q)] = 2`, `[SO(Q) : Ω(Q)] = 2`, and `r_v r_w ∈ SO(Q) \ Ω(Q)`
     iff `Q(v) / Q(w)` is a non-square in `K^×`. -/
def ClassicalPolarGeneration : Prop :=
  -- (1) Unitary transitivity and transvection generation
  (∀ (p : ℕ) [Fact p.Prime] (f d : ℕ) (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
      (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f)),
    1 ≤ f → 4 ≤ d → σ.symm = σ → σ ≠ RingEquiv.refl _ → IsHermitianForm σ B →
    (∀ u v : Fin d → GaloisField p (2 * f), u ≠ 0 → v ≠ 0 → B u u = 0 → B v v = 0 →
      ∃ g ∈ SUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B, g u = v) ∧
    SUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B = Subgroup.closure
      {g | ∃ (s : Fin d → GaloisField p (2 * f)) (c : GaloisField p (2 * f)),
        s ≠ 0 ∧ B s s = 0 ∧ σ c + c = 0 ∧ ∀ x, g x = x + (c * B s x) • s} ∧
    IsSimpleGroup (PSU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B) ∧
    ((PSU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B).subgroupOf
      (PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)).index ≤
      2 * Nat.gcd d (p ^ f + 1) * (2 * f)) ∧
  -- (2) Orthogonal transitivity, simplicity, Dickson invariant (char 2), and spinor norm (odd char)
  (∀ (p : ℕ) [Fact p.Prime] (e d : ℕ)
      (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e)),
    1 ≤ e → 5 ≤ d → (QuadraticMap.polarBilin Q).Nondegenerate →
    (∀ u v : Fin d → GaloisField p e, u ≠ 0 → v ≠ 0 → Q u = 0 → Q v = 0 →
      ∃ g ∈ OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q, g u = v) ∧
    (∀ u₁ v₁ u₂ v₂ : Fin d → GaloisField p e,
      Q u₁ = 0 → Q v₁ = 0 → QuadraticMap.polarBilin Q u₁ v₁ = 1 →
      Q u₂ = 0 → Q v₂ = 0 → QuadraticMap.polarBilin Q u₂ v₂ = 1 →
      ∃ g ∈ OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q, g u₁ = u₂ ∧ g v₁ = v₂) ∧
    IsSimpleGroup (POmega (GaloisField p e) (Fin d → GaloisField p e) Q) ∧
    ((OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q).subgroupOf
      (GOV (GaloisField p e) (Fin d → GaloisField p e) Q)).Normal ∧
    (p = 2 →
      ((OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q).subgroupOf
        (GOV (GaloisField p e) (Fin d → GaloisField p e) Q)).index = 2 ∧
      ∀ v : Fin d → GaloisField p e, Q v ≠ 0 →
        ∃ t ∈ GOV (GaloisField p e) (Fin d → GaloisField p e) Q,
          t ∉ OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q ∧
          ∀ x, t x = x + (QuadraticMap.polarBilin Q x v / Q v) • v) ∧
    (p ≠ 2 →
      ((SOV (GaloisField p e) (Fin d → GaloisField p e) Q).subgroupOf
        (GOV (GaloisField p e) (Fin d → GaloisField p e) Q)).index = 2 ∧
      ((OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q).subgroupOf
        (SOV (GaloisField p e) (Fin d → GaloisField p e) Q)).index = 2 ∧
      ∀ v w : Fin d → GaloisField p e, Q v ≠ 0 → Q w ≠ 0 →
        ∃ r_vw ∈ SOV (GaloisField p e) (Fin d → GaloisField p e) Q,
          (∀ x, r_vw x =
            (x - (QuadraticMap.polarBilin Q x w / Q w) • w) -
              (QuadraticMap.polarBilin Q (x - (QuadraticMap.polarBilin Q x w / Q w) • w) v / Q v) • v) ∧
          (r_vw ∈ OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q ↔
            IsSquare (Q v / Q w))))

/-- **Whitney's line-graph theorem** [Whi32]: for `c ≥ 5`, every graph automorphism of the
line graph `L(K_c) = J(c, 2)` is induced by a permutation of `[c]`. Proved directly below from
`GaloisGroups.johnson_aut_induced`. -/
def WhitneyLineGraph : Prop :=
  ∀ c : ℕ, 5 ≤ c → ∀ φ : johnsonGraph (Fin c) 2 ≃g johnsonGraph (Fin c) 2,
    ∃ σ : Perm (Fin c), ∀ S, (φ S).1 = S.1.map σ.toEmbedding

/-- Direct proof of `WhitneyLineGraph` from `GaloisGroups.johnson_aut_induced` (no extra
literature hypothesis needed). -/
theorem whitneyLineGraph_proved : WhitneyLineGraph := by
  intro c hc φ
  exact GaloisGroups.johnson_aut_induced (by norm_num) (by rw [Fintype.card_fin]; omega) φ

/-- **Additional published literature for primitive Galois groups in `poly(n, s)`**:
collects only published theorems beyond `Literature`, `AnalyticLiterature`, `QRH`,
`AutAlternating`, and `SymplecticTransvectionsGenerate`. -/
structure PrimitiveLiterature : Prop where
  onanScott : ONanScottLPS
  kohl : KohlOutBound
  praegerSaxl : PraegerSaxl1980
  aschbacherGuralnick : AschbacherGuralnick1984
  burnessBase : BurnessLiebeckShalev2009
  lpsFactorization : LiebeckPraegerSaxl1990
  aschbacher : Aschbacher1984
  liebeckClassS : Liebeck1985ClassS
  bpsSocleInBase : BaddeleyPraegerSchneider2004
  wittGeneral : WittGeneral
  classicalPolarTrans : ClassicalPolarGeneration

end GaloisGroups.E2E

end
