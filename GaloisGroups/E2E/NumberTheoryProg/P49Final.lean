import GaloisGroups.E2E.NumberTheoryProg.P49Correct
import GaloisGroups.E2E.Core.LabApprox

/-!
# Proposition 4.9: the run of `outerProg`

* `readingP_isSome`: at every prime `p ∤ disc f` the reading exists: `f mod p` splits over
  `𝔽_{p^κ}` with `κ` the order of a Frobenius element, `κ ≤ n²` since `A` has exponent bounded by
  `n²`, and the coordinatization succeeds on residue roots;
* `reading_frob`: a reading at `p` is an `A`-conjugate of `ι₀ π ι₀⁻¹` for every Frobenius `π` at `p`;
* **`outerProg_correct`**: under `ModelOK` and the Chebotarev scan `Cheb49 c`, the program returns
  an output whose generators generate `GalLab f ℓ'` for every `ℓ'` compatible with its residue
  labels.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

variable {O : GOracle}

theorem conjSub_mul {n : ℕ} (a b : Perm (Fin n)) (H : Subgroup (Perm (Fin n))) :
    conjSub a (conjSub b H) = conjSub (a * b) H := by
  ext x
  rw [mem_conjSub, mem_conjSub, mem_conjSub]
  constructor <;> intro h <;> simpa [mul_assoc, mul_inv_rev] using h

theorem conj_mem_conjSub {n : ℕ} {ι g : Perm (Fin n)} {H : Subgroup (Perm (Fin n))} (hg : g ∈ H) :
    ι * g * ι⁻¹ ∈ conjSub ι H :=
  mem_conjSub.2 (by simpa [mul_assoc] using hg)

/-- The Chebotarev scan of Proposition 4.9 with constant `K` (the conclusion of `cheb49`). -/
def Cheb49 (K : ℕ) : Prop :=
  ∀ (f : ℤ[X]) (ℓ : Labelling f), f.Monic → Irreducible f → (fQ f).Separable →
    2 ≤ f.natDegree →
    ∀ (S A : Subgroup (Perm (Fin f.natDegree))) (ι₀ : Perm (Fin f.natDegree)),
      S ≤ conjSub ι₀ (GalLab f ℓ) → conjSub ι₀ (GalLab f ℓ) ≤ A →
      (∀ g ∈ A, ∀ s ∈ S, g * s * g⁻¹ ∈ S) → S.relIndex A ≤ f.natDegree →
      ∀ x ∈ GalLab f ℓ, ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ f.discr ∧
        p ≤ K * (2 * f.natDegree + polySize f + 2) ^ K ∧
        ∃ π ∈ GalLab f ℓ, IsFrobLab ℓ p π ∧
          ∃ h ∈ GalLab f ℓ, ι₀ * (x * (h * π * h⁻¹)⁻¹) * ι₀⁻¹ ∈ S

theorem exists_cheb49 {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) : ∃ K, Cheb49 K :=
  cheb49 hδ hδ2 hQRH hlit

section Run

variable {coord : CoordProg} {f : ℤ[X]} {a : List (ℚ × ℚ)} {M : OuterModel f.natDegree}
  {ℓ : Labelling f} {A : Subgroup (Perm (Fin f.natDegree))} {ι₀ : Perm (Fin f.natDegree)}

/-- **The reading at a prime `p ∤ disc f` exists.** -/
theorem readingP_isSome (hO : Level0Spec O) (hf : f.Monic)
    (hord : ∀ x ∈ A, orderOf x ≤ f.natDegree ^ 2) (hGA : conjSub ι₀ (GalLab f ℓ) ≤ A)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coord f a M p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * ι₀⁻¹ ∈ A)
    {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ f.discr) :
    ∃ r, (readingP coord f a M p).run O = some r := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨π, hπG, 𝔓, h𝔓, hp𝔓, hcong⟩ := exists_frobLab hf ℓ hd
  haveI := h𝔓
  haveI := isMaximal_quot hf 𝔓 hp𝔓
  haveI : CharP (rootRing f ⧸ 𝔓) p := charP_quot 𝔓 hp𝔓
  letI : Algebra (ZMod p) (rootRing f ⧸ 𝔓) := (ZMod.castHom (dvd_refl p) _).toAlgebra
  obtain ⟨κ, hκ1, hκo, hsplit⟩ := exists_split hf ℓ hd 𝔓 hp𝔓 hcong
  have hπA : ι₀ * π * ι₀⁻¹ ∈ A := hGA (conj_mem_conjSub hπG)
  have hπo : orderOf π ≤ f.natDegree ^ 2 := by
    have := hord _ hπA
    rwa [← MulAut.conj_apply, MulEquiv.orderOf_eq] at this
  have hne := resRoots_ne_none hO hf hd hκ1 (hκo.trans hπo) hsplit
  obtain ⟨⟨m, R⟩, hres⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨ι, hι, -⟩ := hco p hd m R (resRoots_ok hO hf hres)
  exact ⟨_, readingP_eq coord f a M hres hι⟩

/-- **A reading is an `A`-conjugate of every Frobenius element at its prime (D.22).** -/
theorem reading_frob (hO : Level0Spec O) (hf : f.Monic)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coord f a M p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * ι₀⁻¹ ∈ A)
    {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ f.discr) {r : Reading f.natDegree}
    (hr : (readingP coord f a M p).run O = some r) {π : Perm (Fin f.natDegree)}
    (hπ : π ∈ GalLab f ℓ) (hfr : IsFrobLab ℓ p π) :
    ∃ c ∈ A, r.F = c * (ι₀ * π * ι₀⁻¹) * c⁻¹ := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨-, hres, hι, hF⟩ := readingP_some coord f a M hr
  obtain ⟨σ, 𝔓, h𝔓, hp𝔓, hσπ, hcong⟩ := frob_of_frobLab ℓ hπ hfr
  haveI := h𝔓
  obtain ⟨c, hc, heq⟩ := reading_conj (co := fun p m R => (coord f a M p m R).run O) hf hco hd
    (resRoots_ok hO hf hres) hι 𝔓 hp𝔓 σ hcong
  rw [hσπ] at heq
  exact ⟨c, hc, hF.trans heq⟩

theorem mem_readings {B : ℕ} {r : Reading f.natDegree} :
    r ∈ ((scanPrimes f B).map fun p => (readingP coord f a M p).run O).filterMap id ↔
      ∃ p ∈ scanPrimes f B, (readingP coord f a M p).run O = some r := by
  constructor
  · intro h
    obtain ⟨o, ho, hor⟩ := List.mem_filterMap.1 h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
    exact ⟨p, hp, hor⟩
  · rintro ⟨p, hp, hr⟩
    exact List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, hr⟩

end Run

/-- Moving an `A`-conjugate of an element of `G₀` to `t G₀ t⁻¹` with `t ∈ A`. -/
theorem conj_transfer {n : ℕ} {A G₀ : Subgroup (Perm (Fin n))} {t c y : Perm (Fin n)}
    (ht : t ∈ A) (hc : c ∈ A) (hy : y ∈ G₀) :
    ∃ γ ∈ A, ∃ g ∈ conjSub t G₀, c * y * c⁻¹ = γ * g * γ⁻¹ :=
  ⟨c * t⁻¹, A.mul_mem hc (A.inv_mem ht), t * y * t⁻¹, conj_mem_conjSub hy, by group⟩

set_option maxHeartbeats 1600000 in
/-- **Correctness of the program of Proposition 4.9.** -/
theorem outerProg_correct (hO : Level0Spec O) {model : ModelProg} {coord : CoordProg}
    (hspec : OuterSubsSpec model coord) (hLit : Literature) {c : ℕ} (hK : Cheb49 c)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (h45 : Prop45Hyp f ℓ) :
    ∃ out, (outerProg model coord c f a).run O = some out ∧
      ∀ ℓ' : Labelling f, out.LabelsOK ℓ' → genGroup out.gens = GalLab f ℓ' := by
  classical
  have hsep : (fQ f).Separable := (Core.GoodInput.sepInput hg).2.1
  obtain ⟨hf, hirr, hlab⟩ := hg
  have hn2 : 2 ≤ f.natDegree := by have := h45.2.2.1; omega
  obtain ⟨M, hM, hMOK⟩ := (hspec O hO).1 hLit f a ℓ ⟨hf, hirr, hlab⟩ h45
  obtain ⟨A, ι₀, he1, hSA, hnorm, hψ, hψS, hcyc, hord, hidx, hSG0, hG0A, hco⟩ := hMOK
  haveI : NeZero M.e := ⟨by omega⟩
  haveI hN : ((genGroup M.sGens).subgroupOf A).Normal :=
    ⟨fun x hx g => by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      simpa using hnorm g g.2 x hx⟩
  have hG0mem : ∀ g ∈ GalLab f ℓ, ι₀ * g * ι₀⁻¹ ∈ A := fun g hg => hG0A (conj_mem_conjSub hg)
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = ((scanPrimes f (bound49 c f)).map
      fun p => (readingP coord f a M p).run O).filterMap id := ⟨_, rfl⟩
  -- facts on the readings
  have hrd : ∀ r ∈ rs, ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ f.discr ∧
      (readingP coord f a M p).run O = some r := by
    intro r hr
    rw [hrs] at hr
    obtain ⟨p, hp, hpr⟩ := mem_readings.1 hr
    obtain ⟨-, hpp, hd⟩ := (mem_scanPrimes hf (by omega) _ p).1 hp
    exact ⟨p, hpp, hd, hpr⟩
  have hrs_conj : ∀ r ∈ rs, ∃ c' ∈ A, ∃ y ∈ conjSub ι₀ (GalLab f ℓ), r.F = c' * y * c'⁻¹ := by
    intro r hr
    obtain ⟨p, hp, hd, hpr⟩ := hrd r hr
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨π, hπ, hfr⟩ := exists_frobLab hf ℓ hd
    obtain ⟨c', hc', hF⟩ := reading_frob hO hf hco hp hd hpr hπ hfr
    exact ⟨c', hc', _, conj_mem_conjSub hπ, hF⟩
  have hcheb : ∀ x' ∈ GalLab f ℓ, ∃ r ∈ rs, ∃ c' ∈ A, ∃ π ∈ GalLab f ℓ, ∃ h ∈ GalLab f ℓ,
      r.F = c' * (ι₀ * π * ι₀⁻¹) * c'⁻¹ ∧
        ι₀ * (x' * (h * π * h⁻¹)⁻¹) * ι₀⁻¹ ∈ genGroup M.sGens := by
    intro x' hx'
    obtain ⟨p, hp, hd, hpB, π, hπ, hfr, h, hh, hs⟩ :=
      hK f ℓ hf hirr hsep hn2 _ A ι₀ hSG0 hG0A hnorm hidx x' hx'
    have hpS : p ∈ scanPrimes f (bound49 c f) :=
      (mem_scanPrimes hf (by omega) _ p).2 ⟨hpB, hp, hd⟩
    obtain ⟨r, hr⟩ := readingP_isSome hO hf hord hG0A hco hp hd (coord := coord) (a := a) (M := M)
    obtain ⟨c', hc', hF⟩ := reading_frob hO hf hco hp hd hr hπ hfr
    have hrm : r ∈ rs := by rw [hrs]; exact mem_readings.2 ⟨p, hpS, hr⟩
    exact ⟨r, hrm, c', hc', π, hπ, h, hh, hF, hs⟩
  -- the chosen reading exists
  have hex : ∃ r ∈ rs, (rs.all fun r' => genTest M r.F r'.F) = true := by
    obtain ⟨x, hxG, hxgen⟩ := exists_psi_gen hψ hG0A
    obtain ⟨r, hr, c', hc', π, hπ, h, hh, hF, hs⟩ := hcheb _ (mem_conjSub.1 hxG)
    have hxA := hG0A hxG
    have hy := hG0mem π hπ
    have hk := hG0mem h hh
    have hψr : M.psi r.F = M.psi x := by
      rw [hF, psi_conj hψ hc' hy]
      have hsA : ι₀ * (ι₀⁻¹ * x * ι₀ * (h * π * h⁻¹)⁻¹) * ι₀⁻¹ ∈ A := hSA hs
      have hxs : x = (ι₀ * (ι₀⁻¹ * x * ι₀ * (h * π * h⁻¹)⁻¹) * ι₀⁻¹) *
          ((ι₀ * h * ι₀⁻¹) * (ι₀ * π * ι₀⁻¹) * (ι₀ * h * ι₀⁻¹)⁻¹) := by group
      rw [hxs, hψ _ hsA _ (A.mul_mem (A.mul_mem hk hy) (A.inv_mem hk)), psi_conj hψ hk hy,
        hψS _ hs, zero_add]
    refine ⟨r, hr, List.all_eq_true.2 fun r' hr' => genTest_true M ?_⟩
    obtain ⟨c'', hc'', y', hy', hF'⟩ := hrs_conj r' hr'
    obtain ⟨j, hj, hjx⟩ := hxgen y' hy'
    refine ⟨j, hj, ?_⟩
    rw [hψr, hjx, hF', psi_conj hψ hc'' (hG0A hy')]
  obtain ⟨r₀, hfind⟩ : ∃ r₀, rs.find? (fun r => rs.all fun r' => genTest M r.F r'.F) = some r₀ := by
    cases hfd : rs.find? (fun r => rs.all fun r' => genTest M r.F r'.F) with
    | none =>
      obtain ⟨r, hr, hall⟩ := hex
      exact absurd hall (List.find?_eq_none.1 hfd r hr)
    | some r₀ => exact ⟨r₀, rfl⟩
  have hr₀ : r₀ ∈ rs := List.mem_of_find?_eq_some hfind
  have hr₀all : (rs.all fun r' => genTest M r₀.F r'.F) = true := by
    have h := List.find?_some hfind
    exact h
  have hrun : (outerProg model coord c f a).run O = some (outerOut M rs r₀) := by
    simp only [outerProg, Prog.run_bind, hM, Prog.run_mapM, ← hrs, hfind, Prog.run_pure']
  refine ⟨_, hrun, fun ℓ' hlab' => ?_⟩
  obtain ⟨hfact, φ, hcomp⟩ := hlab'
  obtain ⟨p, hp, hd, hpr⟩ := hrd r₀ hr₀
  obtain ⟨hpe, hres, hι, hF⟩ := readingP_some coord f a M hpr
  subst hpe
  haveI : Fact r₀.p.Prime := ⟨hp⟩
  obtain ⟨ht, hF₀⟩ := twist_mem (co := fun p m R => (coord f a M p m R).run O) hf hco hd
    (resRoots_ok hO hf hres) hι φ ℓ' hcomp
  rw [← hF] at hF₀
  set t := r₀.ι * relab ℓ ℓ' * ι₀⁻¹ with htdef
  have hG1 : conjSub r₀.ι (GalLab f ℓ') = conjSub t (conjSub ι₀ (GalLab f ℓ)) := by
    rw [galLab_eq_conjSub ℓ ℓ', conjSub_mul, conjSub_mul]
    congr 1
    rw [htdef]; group
  have hSG1 : genGroup M.sGens ≤ conjSub r₀.ι (GalLab f ℓ') := by
    rw [hG1]
    intro s hs
    rw [mem_conjSub]
    have := hnorm t⁻¹ (A.inv_mem ht) s hs
    rw [inv_inv] at this
    exact hSG0 this
  have hG1A : conjSub r₀.ι (GalLab f ℓ') ≤ A := by
    rw [hG1]
    intro x hx
    have h1 := hG0A (mem_conjSub.1 hx)
    have hx' : x = t * (t⁻¹ * x * t) * t⁻¹ := by group
    rw [hx']
    exact A.mul_mem (A.mul_mem ht h1) (A.inv_mem ht)
  have hrs' : ∀ F ∈ rs.map Reading.F, ∃ γ ∈ A, ∃ g ∈ conjSub r₀.ι (GalLab f ℓ'),
      F = γ * g * γ⁻¹ := by
    intro F hFm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hFm
    obtain ⟨c', hc', y, hy, hrF⟩ := hrs_conj r hr
    rw [hG1, hrF]
    exact conj_transfer ht hc' hy
  have hcheb' : ∀ x ∈ conjSub r₀.ι (GalLab f ℓ'), ∃ F ∈ rs.map Reading.F, ∃ γ ∈ A,
      ∃ g ∈ conjSub r₀.ι (GalLab f ℓ'), ∃ h ∈ conjSub r₀.ι (GalLab f ℓ'),
        F = γ * g * γ⁻¹ ∧ x * (h * g * h⁻¹)⁻¹ ∈ genGroup M.sGens := by
    intro x hx
    rw [hG1] at hx ⊢
    have hx0 := mem_conjSub.1 (mem_conjSub.1 hx)
    obtain ⟨r, hr, c', hc', π, hπ, h, hh, hF, hs⟩ := hcheb _ hx0
    refine ⟨r.F, List.mem_map.2 ⟨r, hr, rfl⟩, c' * t⁻¹, A.mul_mem hc' (A.inv_mem ht),
      t * (ι₀ * π * ι₀⁻¹) * t⁻¹, conj_mem_conjSub (conj_mem_conjSub hπ),
      t * (ι₀ * h * ι₀⁻¹) * t⁻¹, conj_mem_conjSub (conj_mem_conjSub hh), ?_, ?_⟩
    · rw [hF]; group
    · have := hnorm t ht _ hs
      have e : x * (t * (ι₀ * h * ι₀⁻¹) * t⁻¹ * (t * (ι₀ * π * ι₀⁻¹) * t⁻¹) *
          (t * (ι₀ * h * ι₀⁻¹) * t⁻¹)⁻¹)⁻¹ =
          t * (ι₀ * (ι₀⁻¹ * (t⁻¹ * x * t) * ι₀ * (h * π * h⁻¹)⁻¹) * ι₀⁻¹) * t⁻¹ := by group
      rw [e]
      exact this
  have hgen : ∀ F ∈ rs.map Reading.F, ∃ j : ℕ, (j : ZMod M.e) * M.psi r₀.F = M.psi F := by
    intro F hFm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hFm
    exact genTest_spec M (List.all_eq_true.1 hr₀all r hr)
  have hmain := outer_gen hSA hψ hcyc hψS hSG1 hG1A M.sGens rfl (rs.map Reading.F) hrs' hcheb'
    hF₀ hgen
  have hlist : (rs.filter fun r => decide (M.psi r.F = 0)).map Reading.F =
      (rs.map Reading.F).filter fun F => decide (M.psi F = 0) := by
    rw [List.filter_map]; rfl
  show genGroup ((M.sGens ++ ((rs.filter fun r => decide (M.psi r.F = 0)).map Reading.F) ++
    [r₀.F]).map fun g => r₀.ι⁻¹ * g * r₀.ι) = GalLab f ℓ'
  rw [genGroup_map_conj, hlist, hmain, conjSub_inv_conjSub]

end GaloisGroups.E2E.NumberTheoryProg
