import Mathlib
import GaloisGroups.E2E.Cameron.TopQuotient
import GaloisGroups.E2E.Galois.Resolvent
import GaloisGroups.E2E.CameronGalois.CertifyGalois

/-!
# Lemma 3.6 on the field side (inventory C.15, C.16)

In the setting `CoordSetting` (`L/K` Galois, `ρ : Gal(L/K) →* S_m ≀ S_r`, `θ`, `η`), put
`√D_c = ∏_{x<y} (θ_{c,y} - θ_{c,x})` (`sqrtDc`).

* `sigma_sqrtDc`: `σ(√D_c) = sgn(σ_{τ c}) √D_{τ c}` for `ρ(σ) = (σ_•; τ)`.
* `exists_lambda_inj`: an integer `λ` makes the `2r` numbers `u_{c,±} = η_c ± λ √D_c` distinct;
  `u_smul`: `σ(u_p) = u_{π(ρ σ) p}` for `π = signHom : S_m ≀ S_r → C₂ ≀ S_r` acting on the `2r`
  symbols by `symAct`.
* `exists_U`, `U`, `map_U`: `U = ∏_p (X - u_p)` has coefficients in `K`.
* `mem_galPermGroup_U`, `galPermGroup_U`: the Galois group of `U` on the labels `p ↦ u_p` is
  `π(G) ≤ C₂ ≀ S_r`, acting through `symAct`; its kernel on `G` is `A_m^r` (`Wr.symAct_trivial_iff`).
* `mem_G_iff_galU`: if `A_m^r ≤ G`, then `w ∈ G` iff `π(w)` lies in `Gal(U)` (`G = π⁻¹(Ḡ)`);
  `G_eq_closure`: generators of `G` are lifts of generators of `Ḡ` together with the 3-cycles in
  each coordinate.
-/

namespace GaloisGroups

open Polynomial Equiv Finset

namespace SWr

variable {r : ℕ}

/-- `C₂ ≀ S_r` as permutations of the `2r` symbols `[r] × {±1}`. -/
def symHom (r : ℕ) : SWr r →* Perm (Fin r × ℤˣ) where
  toFun s :=
    { toFun := symAct s
      invFun := symAct s⁻¹
      left_inv := fun p => by rw [← symAct_mul, inv_mul_cancel, symAct_one]
      right_inv := fun p => by rw [← symAct_mul, mul_inv_cancel, symAct_one] }
  map_one' := Equiv.ext fun p => symAct_one p
  map_mul' a b := Equiv.ext fun p => symAct_mul a b p

theorem symHom_apply (s : SWr r) (p : Fin r × ℤˣ) : symHom r s p = symAct s p := rfl

theorem symHom_injective : Function.Injective (symHom r) := fun _ _ h =>
  symAct_injective fun p => congrArg (fun g : Perm (Fin r × ℤˣ) => g p) h

end SWr

/-- A polynomial whose image is `∏_i (X - v_i)` with `v` injective: its roots, labelled by `v`. -/
noncomputable def prodLabel {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*} [Fintype ι]
    (P : F[X]) (v : ι → L) (hv : Function.Injective v)
    (hP : P.map (algebraMap F L) = ∏ i, (X - C (v i))) : ι ≃ P.rootSet L := by
  have hmem : ∀ a : L, a ∈ P.rootSet L ↔ ∃ i, a = v i := by
    intro a
    have hne : P ≠ 0 := by
      intro h0
      have := congrArg natDegree hP
      rw [h0, Polynomial.map_zero, natDegree_zero, natDegree_prod_of_monic _ _
        fun _ _ => monic_X_sub_C _] at this
      have hmon : (∏ i, (X - C (v i))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
      rw [← hP, h0, Polynomial.map_zero] at hmon
      exact zero_ne_one hmon.leadingCoeff.symm.symm
    rw [mem_rootSet, aeval_def, eval₂_eq_eval_map, hP, eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
    exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
  exact Equiv.ofBijective (fun i => ⟨v i, (hmem _).2 ⟨i, rfl⟩⟩)
    ⟨fun i j h => hv (congrArg Subtype.val h), fun a => by
      obtain ⟨i, hi⟩ := (hmem a).1 a.2
      exact ⟨i, Subtype.ext hi.symm⟩⟩

theorem prodLabel_val {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*} [Fintype ι]
    (P : F[X]) (v : ι → L) (hv : Function.Injective v)
    (hP : P.map (algebraMap F L) = ∏ i, (X - C (v i))) (i : ι) :
    (prodLabel P v hv hP i : L) = v i := rfl

theorem prodSplits {L : Type*} [Field L] {ι : Type*} [Fintype ι] (v : ι → L) :
    (∏ i, (X - C (v i))).Splits :=
  Splits.prod fun _ _ => Splits.X_sub_C _

namespace CoordSetting

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m r : ℕ} (D : CoordSetting K L m r)

/-- `√D_c = ∏_{x<y} (θ_{c,y} - θ_{c,x})`. -/
def sqrtDc (c : Fin r) : L := sqrtD fun x => D.θ (c, x)

theorem sqrtDc_ne_zero (c : Fin r) : D.sqrtDc c ≠ 0 := by
  unfold sqrtDc sqrtD
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  refine sub_ne_zero.2 fun h => (Finset.mem_Ioi.1 hj).ne' ?_
  exact (Prod.ext_iff.1 (D.θ_inj h)).2

/-- **`√D_c ↦ sgn(σ_{τ c}) √D_{τ c}`** (proof of Lemma 3.6 (a)). -/
theorem sigma_sqrtDc (σ : Gal(L/K)) (c : Fin r) :
    σ (D.sqrtDc c) = ((Perm.sign ((D.ρ σ).left ((D.ρ σ).right c)) : ℤ) : L) *
      D.sqrtDc ((D.ρ σ).right c) :=
  ringHom_sqrtD (σ : L →+* L) (fun x => D.θ (c, x)) (fun x => D.θ ((D.ρ σ).right c, x))
    ((D.ρ σ).left ((D.ρ σ).right c)) fun x => (D.θ_eq σ (c, x)).symm

/-- The `2r` numbers `u_{c,ε} = η_c + ε λ √D_c`. -/
def u (l : ℤ) (p : Fin r × ℤˣ) : L := D.η p.1 + ((p.2 : ℤ) : L) * (l : L) * D.sqrtDc p.1

/-- **The choice of `λ`.** -/
theorem exists_lambda_inj [CharZero L] : ∃ l : ℤ, Function.Injective (D.u l) :=
  exists_lambda D.η D.η_inj D.sqrtDc D.sqrtDc_ne_zero

/-- `G` permutes the `u_p` through `π = signHom`, acting on the symbols by `symAct`. -/
theorem u_smul (l : ℤ) (σ : Gal(L/K)) (p : Fin r × ℤˣ) :
    σ (D.u l p) = D.u l (SWr.symAct (Wr.signHom m r (D.ρ σ)) p) := by
  obtain ⟨c, ε⟩ := p
  rw [Wr.symAct_signHom]
  simp only [u]
  rw [map_add, map_mul, map_mul, map_intCast, map_intCast, ← D.η_eq, D.sigma_sqrtDc]
  push_cast
  ring

variable [FiniteDimensional K L] [IsGalois K L]

/-- **`U ∈ K[X]`.** -/
theorem exists_U (l : ℤ) : ∃ U : K[X], U.map (algebraMap K L) = ∏ p, (X - C (D.u l p)) :=
  exists_map_eq_of_forall_map_eq _ fun σ => by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
    exact Fintype.prod_equiv (SWr.symHom r (Wr.signHom m r (D.ρ σ))) _ _ fun p => by
      rw [D.u_smul]
      rfl

/-- `U = ∏_{c,±} (X - u_{c,±})`. -/
noncomputable def U (l : ℤ) : K[X] := (D.exists_U l).choose

theorem map_U (l : ℤ) : (D.U l).map (algebraMap K L) = ∏ p, (X - C (D.u l p)) :=
  (D.exists_U l).choose_spec

instance U_fact (l : ℤ) : Fact (((D.U l).map (algebraMap K L)).Splits) :=
  ⟨by rw [map_U]; exact prodSplits _⟩

/-- The roots of `U` labelled by the symbols `[r] × {±1}`. -/
noncomputable def eU (l : ℤ) (hl : Function.Injective (D.u l)) : Fin r × ℤˣ ≃ (D.U l).rootSet L :=
  prodLabel (D.U l) (D.u l) hl (D.map_U l)

/-- **`Gal(U)` is the image of `G` in `C₂ ≀ S_r`** (Lemma 3.6 (a)), on the labels `p ↦ u_p`. -/
theorem mem_galPermGroup_U (l : ℤ) (hl : Function.Injective (D.u l)) (π : Perm (Fin r × ℤˣ)) :
    π ∈ galPermGroup (D.U l) L (D.eU l hl) ↔
      ∃ w ∈ D.G, SWr.symHom r (Wr.signHom m r w) = π := by
  rw [mem_galPermGroup_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨φ, rfl⟩ := Gal.restrict_surjective (D.U l) L τ
    refine ⟨D.ρ φ, ⟨φ, rfl⟩, Equiv.ext fun p => hl ?_⟩
    have h := congrArg Subtype.val (hτ p)
    rw [Gal.restrict_smul] at h
    change φ (D.u l p) = D.u l (π p) at h
    rw [D.u_smul] at h
    exact h
  · rintro ⟨_, ⟨σ, rfl⟩, hπ⟩
    refine ⟨Gal.restrict (D.U l) L σ, fun p => Subtype.ext ?_⟩
    rw [Gal.restrict_smul]
    change σ (D.u l p) = D.u l (π p)
    rw [D.u_smul, ← hπ]
    rfl

theorem galPermGroup_U (l : ℤ) (hl : Function.Injective (D.u l)) :
    galPermGroup (D.U l) L (D.eU l hl) = (D.G.map (Wr.signHom m r)).map (SWr.symHom r) := by
  ext π
  rw [D.mem_galPermGroup_U l hl]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

/-- **`G = π⁻¹(Ḡ)`** (Lemma 3.6 (b)): if `A_m^r ≤ G`, an element of `S_m ≀ S_r` lies in `G` iff its
image in `C₂ ≀ S_r` lies in `Gal(U)`. -/
theorem mem_G_iff_galU (hbase : Wr.altBase m r ≤ D.G) (l : ℤ) (hl : Function.Injective (D.u l))
    (w : Wr m r) :
    w ∈ D.G ↔ SWr.symHom r (Wr.signHom m r w) ∈ galPermGroup (D.U l) L (D.eU l hl) := by
  rw [D.mem_galPermGroup_U l hl]
  refine ⟨fun hw => ⟨w, hw, rfl⟩, fun ⟨w', hw', h⟩ => ?_⟩
  have h1 : Wr.signHom m r w' = Wr.signHom m r w := SWr.symHom_injective h
  have h2 : w'⁻¹ * w ∈ Wr.altBase m r := by
    rw [← Wr.ker_signHom, MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
  have h3 := D.G.mul_mem hw' (hbase h2)
  rwa [mul_inv_cancel_left] at h3

omit [FiniteDimensional K L] [IsGalois K L] in
/-- **Generators of `G`** (Lemma 3.6 (b)): lifts `S ⊆ G` of generators of `Ḡ`, together with the
3-cycles in each coordinate. -/
theorem G_eq_closure (hbase : Wr.altBase m r ≤ D.G) {S : Set (Wr m r)} (hS : S ⊆ D.G)
    (hgen : Subgroup.closure (Wr.signHom m r '' S) = D.G.map (Wr.signHom m r)) :
    D.G = Subgroup.closure (S ∪ {w | ∃ c : Fin r, ∃ t : Perm (Fin m), t.IsThreeCycle ∧
      w = SemidirectProduct.inl (Pi.mulSingle c t)}) := by
  rw [Subgroup.closure_union, ← Wr.altBase_eq_closure, ← Wr.ker_signHom]
  exact Wr.eq_closure_sup_ker _ (Wr.ker_signHom ▸ hbase) hS hgen

end CoordSetting

end GaloisGroups
