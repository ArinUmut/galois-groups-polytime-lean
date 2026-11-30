import Mathlib
import GaloisGroups.E2E.Core.LandauProg
import GaloisGroups.E2E.Core.TransCost
import GaloisGroups.E2E.Core.SymSLP

/-!
# Cost of Landau's algorithm on labelled roots; the contracts `IsLandauLabSepAlg`, `IsLandauLabAlg`

* `norm_hornerR_le`, `approxSize_hornerR_le`: the rounded Horner value has norm at most
  `(Σ|c_k| + len c)(|z| + 1)^{len c}` and bit size polynomial in `listSize c`, `approxSize z`, `p`;
* `landauLab_cost`: under `AnsSizeBound`, output length and cost of `landauLabP g a b` are polynomial
  in `b + inSize g a`;
* `landauLabP_isLandauLabSepAlg`, `landauLabP_isLandauLabAlg`: the contracts of `Contracts2`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

section Sizes

theorem norm_hornerR_le (p : ℕ) (c : List ℚ) (z : ℚ × ℚ) :
    ‖toC (hornerR p c z)‖ ≤ (absSum c + c.length) * (‖toC z‖ + 1) ^ c.length := by
  induction c with
  | nil => simp [hornerR, toC_zero, absSum]
  | cons q c ih =>
    rw [toC_hornerR_cons, absSum_cons, List.length_cons]
    set w := caddQ ((q : ℚ), 0) (cmulQ z (hornerR p c z))
    have hr := norm_toC_roundC_sub p w
    have hr1 : (2 : ℝ) ^ (-(p : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hw : ‖toC w‖ ≤ |(q : ℝ)| + ‖toC z‖ * ‖toC (hornerR p c z)‖ := by
      simp only [w, toC_caddQ, toC_cmulQ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have : toC ((q : ℚ), (0 : ℚ)) = (q : ℂ) := by apply Complex.ext <;> simp [toC]
      rw [this, norm_ratCast_le]
    have htot : ‖toC (GaloisGroups.E2E.roundC p w)‖ ≤ ‖toC w‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (toC (GaloisGroups.E2E.roundC p w)) (toC w)
      linarith
    have hz0 := norm_nonneg (toC z)
    have hS := absSum_nonneg c
    have hq := abs_nonneg (q : ℝ)
    have hpow : (1 : ℝ) ≤ (‖toC z‖ + 1) ^ c.length := one_le_pow₀ (by linarith)
    have hb : ‖toC z‖ * ‖toC (hornerR p c z)‖ ≤
        (‖toC z‖ + 1) * ((absSum c + c.length) * (‖toC z‖ + 1) ^ c.length) :=
      mul_le_mul (by linarith) ih (norm_nonneg _) (by positivity)
    calc ‖toC (GaloisGroups.E2E.roundC p w)‖
        ≤ |(q : ℝ)| + (‖toC z‖ + 1) * ((absSum c + c.length) * (‖toC z‖ + 1) ^ c.length) + 1 := by
          linarith
      _ ≤ (|(q : ℝ)| + absSum c + ((c.length + 1 : ℕ) : ℝ)) * (‖toC z‖ + 1) ^ (c.length + 1) := by
          push_cast
          rw [pow_succ]
          have h4 : |(q : ℝ)| + 1 ≤ (|(q : ℝ)| + 1) * ((‖toC z‖ + 1) ^ c.length * (‖toC z‖ + 1)) := by
            have : (1 : ℝ) ≤ (‖toC z‖ + 1) ^ c.length * (‖toC z‖ + 1) :=
              one_le_mul_of_one_le_of_one_le hpow (by linarith)
            nlinarith
          nlinarith

theorem norm_hornerR_le_two_pow (p : ℕ) (c : List ℚ) (z : ℚ × ℚ) :
    ‖toC (hornerR p c z)‖ ≤ 2 ^ (listSize c + 1 + (approxSize z + 1) * listSize c) := by
  refine (norm_hornerR_le p c z).trans ?_
  have hA := absSum_le_two_pow c
  have hlen := length_le_listSize c
  have hl : (c.length : ℝ) ≤ 2 ^ listSize c := by
    have : (c.length : ℝ) ≤ 2 ^ c.length := by exact_mod_cast Nat.lt_two_pow_self.le
    exact this.trans (pow_le_pow_right₀ (by norm_num) hlen)
  have hz := norm_toC_le_two_pow' z
  have hz1 : ‖toC z‖ + 1 ≤ 2 ^ (approxSize z + 1) := by
    have : (1 : ℝ) ≤ 2 ^ approxSize z := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  have h1 : absSum c + c.length ≤ 2 ^ (listSize c + 1) := by rw [pow_succ]; linarith
  have h2 : (‖toC z‖ + 1) ^ c.length ≤ 2 ^ ((approxSize z + 1) * listSize c) := by
    calc (‖toC z‖ + 1) ^ c.length ≤ (2 ^ (approxSize z + 1)) ^ c.length :=
          pow_le_pow_left₀ (by positivity) hz1 _
      _ ≤ (2 ^ (approxSize z + 1)) ^ listSize c :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hlen
      _ = _ := by rw [← pow_mul]
  calc (absSum c + c.length) * (‖toC z‖ + 1) ^ c.length
      ≤ 2 ^ (listSize c + 1) * 2 ^ ((approxSize z + 1) * listSize c) := by
        have := absSum_nonneg c
        gcongr
    _ = _ := by rw [← pow_add]

theorem hornerR_dyadic (p : ℕ) (c : List ℚ) (z : ℚ × ℚ) :
    (∃ k : ℤ, (hornerR p c z).1 = k / 2 ^ p) ∧ ∃ k : ℤ, (hornerR p c z).2 = k / 2 ^ p := by
  cases c with
  | nil => exact ⟨⟨0, by simp [hornerR]⟩, ⟨0, by simp [hornerR]⟩⟩
  | cons q c =>
    rw [toC_hornerR_cons]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem approxSize_hornerR_le (p : ℕ) (c : List ℚ) (z : ℚ × ℚ) :
    approxSize (hornerR p c z) ≤
      2 * (listSize c + 1 + (approxSize z + 1) * listSize c + 2 * p + 4) := by
  set m := listSize c + 1 + (approxSize z + 1) * listSize c
  have hn := norm_hornerR_le_two_pow p c z
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hornerR_dyadic p c z
  have hre : |((hornerR p c z).1 : ℚ)| ≤ 2 ^ m := by
    have : |((hornerR p c z).1 : ℝ)| ≤ 2 ^ m := by
      refine le_trans ?_ hn
      have := Complex.abs_re_le_norm (toC (hornerR p c z))
      simpa [toC] using this
    exact_mod_cast this
  have him : |((hornerR p c z).2 : ℚ)| ≤ 2 ^ m := by
    have : |((hornerR p c z).2 : ℝ)| ≤ 2 ^ m := by
      refine le_trans ?_ hn
      have := Complex.abs_im_le_norm (toC (hornerR p c z))
      simpa [toC] using this
    exact_mod_cast this
  have e1 := ratSize_le_of_dyadic _ p m ⟨k₁, hk₁⟩ hre
  have e2 := ratSize_le_of_dyadic _ p m ⟨k₂, hk₂⟩ him
  unfold approxSize
  omega

theorem sum_map_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem ratSize_intCast (k : ℤ) : ratSize (k : ℚ) = bitLen k + 2 := by
  simp [ratSize, bitLen]

theorem fNF_size_le (g : ℤ[X]) : (fNF g).size ≤ 4 * polySize g + 4 := by
  have hn := natDegree_le_polySize g
  have h : ((fNF g).map listSize).sum = polySize g + 3 * (g.natDegree + 1) := by
    rw [fNF, List.map_map]
    have : (listSize ∘ fun k => [((g.coeff k : ℤ) : ℚ)]) = fun k => bitLen (g.coeff k) + 3 := by
      funext k
      simp [listSize, ratSize_intCast]
    rw [this, sum_map_range, Finset.sum_add_distrib, polySize]
    simp
    ring
  unfold NFPoly.size
  omega

theorem approxSize_headD_le (l : List (ℚ × ℚ)) : approxSize (l.headD (0, 0)) ≤ approxListSize l + 6 := by
  cases l with
  | nil => simp [approxSize_zero]
  | cons w ws =>
    have := approxSize_le_of_mem (List.mem_cons_self (a := w) (l := ws))
    simp only [List.headD_cons]
    omega

theorem length_roots_le (out : LandauOut) : out.roots.length ≤ landauOutSize out := by
  have h : out.roots.length ≤ (out.roots.map listSize).sum := by
    have := List.length_le_sum_of_one_le (out.roots.map listSize)
      (fun i hi => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hi; unfold listSize; omega)
    rwa [List.length_map] at this
  unfold landauOutSize; omega

theorem assemble_length {n : ℕ} (out : LandauOut) (perms : List (Equiv.Perm (Fin out.roots.length)))
    (labs : List (Option (Fin n))) {els : List (Equiv.Perm (Fin n))}
    (h : assemble n out perms labs = some els) : els.length = perms.length := by
  unfold assemble at h
  split_ifs at h with h1 h2
  · rw [← Option.some.inj h, List.length_map]

end Sizes

/-! ### Cost -/

section Cost

variable {O : GOracle}

theorem landauLab_length {g : ℤ[X]} {a : List (ℚ × ℚ)} {b : ℕ} {els : List (Equiv.Perm (Fin g.natDegree))}
    (h : (landauLabP g a b).run O = some els) : els.length ≤ b := by
  cases hL : ansLandau O ratNF (fNF g) b with
  | none => rw [run_landauLabP_none hL] at h; exact absurd h (by simp)
  | some out =>
    rw [run_landauLabP_some hL] at h
    rw [assemble_length out _ _ h]
    exact List.length_take_le _ _

/-- **Cost of Landau's algorithm on labelled roots.** -/
theorem landauLab_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ g a b, (landauLabP g a b).cost O ≤ K * (b + inSize g a + 2) ^ K := by
  obtain ⟨Km, hKm⟩ := matchLabel_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let QL : ℕ → ℕ := fun Y => ratNF.size + 4 * Y + 4 + Y
  let LB : ℕ → ℕ := fun Y => KA * (QL Y + 2) ^ KA
  let PB : ℕ → ℕ := fun Y => LB Y * LB Y + 3 * LB Y + 1 + (Y + 1) * Y ^ 2 + 3
  let QA : ℕ → ℕ := fun Y => LB Y + PB Y
  let AB : ℕ → ℕ := fun Y => KA * (QA Y + 2) ^ KA + 6
  let HB : ℕ → ℕ := fun Y => 2 * (LB Y + 1 + (AB Y + 1) * LB Y + 2 * PB Y + 4)
  let MC : ℕ → ℕ := fun Y => Km * (Y + Y + HB Y + 2) ^ Km
  let G : ℕ → ℕ := fun Y => K₀ * (QL Y + 2) ^ K₀ + (K₀ * (QA Y + 2) ^ K₀ + (LB Y * MC Y +
    (Y * Y + Y ^ 2) * (K₀ * 3 ^ K₀)))
  have hQL : PolyB QL := polyB_add (polyB_add (polyB_add (polyB_const _) (polyB_mul (polyB_const 4)
    polyB_id)) (polyB_const 4)) polyB_id
  have hLB : PolyB LB := polyB_mul (polyB_const KA) (polyB_pow (polyB_add hQL (polyB_const 2)) KA)
  have hPB : PolyB PB := polyB_add (polyB_add (polyB_add (polyB_add (polyB_mul hLB hLB)
    (polyB_mul (polyB_const 3) hLB)) (polyB_const 1)) (polyB_mul (polyB_add polyB_id
      (polyB_const 1)) (polyB_pow polyB_id 2))) (polyB_const 3)
  have hQA : PolyB QA := polyB_add hLB hPB
  have hAB : PolyB AB := polyB_add (polyB_mul (polyB_const KA) (polyB_pow (polyB_add hQA
    (polyB_const 2)) KA)) (polyB_const 6)
  have hHB : PolyB HB := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add (polyB_add hLB
    (polyB_const 1)) (polyB_mul (polyB_add hAB (polyB_const 1)) hLB)) (polyB_mul (polyB_const 2)
      hPB)) (polyB_const 4))
  have hMC : PolyB MC := polyB_mul (polyB_const Km) (polyB_pow (polyB_add (polyB_add (polyB_add
    polyB_id polyB_id) hHB) (polyB_const 2)) Km)
  have hG : PolyB G := polyB_add (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hQL
    (polyB_const 2)) K₀)) (polyB_add (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hQA
      (polyB_const 2)) K₀)) (polyB_add (polyB_mul hLB hMC) (polyB_mul (polyB_add (polyB_mul
        polyB_id polyB_id) (polyB_pow polyB_id 2)) (polyB_const _))))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun g a b => le_trans ?_ (hK (b + inSize g a))⟩
  set Y := b + inSize g a
  have hn : g.natDegree ≤ Y := by
    have := natDegree_le_polySize g; simp only [Y, inSize]; omega
  have hps : polySize g ≤ Y := by simp only [Y, inSize]; omega
  have hqL : (Query.landau ratNF (fNF g) b).size ≤ QL Y := by
    have := fNF_size_le g
    simp only [Query.size, QL]
    omega
  have hc1 : (landauQ ratNF (fNF g) b).cost O ≤ K₀ * (QL Y + 2) ^ K₀ := by
    change O.cost (.landau ratNF (fNF g) b) + 0 ≤ _
    rw [add_zero]
    exact (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  unfold landauLabP
  rw [Prog.cost_bind]
  change (landauQ ratNF (fNF g) b).cost O + (match ansLandau O ratNF (fNF g) b with
    | none => pure none
    | some out => _ : GProg (Option (List (Equiv.Perm (Fin g.natDegree))))).cost O ≤ G Y
  cases hL : ansLandau O ratNF (fNF g) b with
  | none =>
    simp only [Prog.cost_pure', add_zero]
    simp only [G]
    omega
  | some out =>
    simp only
    set P := lanPrec g out
    set lsz := landauOutSize out
    have hlsz : lsz ≤ LB Y := by
      have h := hKA (.landau ratNF (fNF g) b)
      have hans : ansSize (.landau ratNF (fNF g) b) (O.ans (.landau ratNF (fNF g) b)) = lsz := by
        change ansSize (.landau ratNF (fNF g) b) (ansLandau O ratNF (fNF g) b) = lsz
        rw [hL]; rfl
      rw [hans] at h
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hμ : polySize out.μM ≤ lsz := polySize_μM_le out
    have hP : P ≤ PB Y := by
      simp only [P, lanPrec, PB]
      have e1 : landauOutSize out * landauOutSize out ≤ LB Y * LB Y := Nat.mul_le_mul hlsz hlsz
      have e2 : (polySize g + 1) * g.natDegree ^ 2 ≤ (Y + 1) * Y ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hn 2)
      omega
    have hqA : (Query.approxRoots out.μM P).size ≤ QA Y := by
      simp only [Query.size, QA]; omega
    set rs := ansRoots O out.μM P
    have hrs : approxListSize rs ≤ KA * (QA Y + 2) ^ KA := by
      have h := hKA (.approxRoots out.μM P)
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    set z := rs.headD (0, 0)
    have hz : approxSize z ≤ AB Y := by
      have h0 : approxSize z ≤ approxListSize rs + 6 := approxSize_headD_le rs
      simp only [AB]; omega
    have hc2 : (approxP out.μM P).cost O ≤ K₀ * (QA Y + 2) ^ K₀ := by
      change O.cost (.approxRoots out.μM P) + 0 ≤ _
      rw [add_zero]
      exact (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc3 : (out.roots.mapM fun c => matchLabelP g a (hornerR P c z)).cost O ≤ LB Y * MC Y := by
      refine (Prog.cost_mapM_le O _ _ (c := MC Y) fun c hc => ?_).trans
        (Nat.mul_le_mul_right _ ((length_roots_le out).trans hlsz))
      refine (hKm g a _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      have hsz := approxSize_hornerR_le P c z
      obtain ⟨r, rfl⟩ := List.get_of_mem hc
      have hlc := listSize_root_le out r
      have e1 : (approxSize z + 1) * listSize (out.roots.get r) ≤ (AB Y + 1) * LB Y :=
        Nat.mul_le_mul (by omega) (by omega)
      have hinS : inSize g a ≤ Y := by simp only [Y]; omega
      simp only [HB]
      omega
    have hc4 : (stepsP ((out.perms.take b).length * g.natDegree + g.natDegree ^ 2)).cost O ≤
        (Y * Y + Y ^ 2) * (K₀ * 3 ^ K₀) := by
      refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
      have e1 : (out.perms.take b).length ≤ Y := (List.length_take_le _ _).trans (by omega)
      have e2 := Nat.mul_le_mul e1 hn
      have e3 := Nat.pow_le_pow_left hn 2
      omega
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    change (landauQ ratNF (fNF g) b).cost O + ((approxP out.μM P).cost O +
      ((out.roots.mapM fun c => matchLabelP g a (hornerR P c z)).cost O +
        (stepsP ((out.perms.take b).length * g.natDegree + g.natDegree ^ 2)).cost O)) ≤ G Y
    simp only [G]
    omega

end Cost

/-! ### The contracts -/

/-- **Contract `IsLandauLabSepAlg`** (Theorem 2.1 with B.12, separable `g`). -/
theorem landauLabP_isLandauLabSepAlg : IsLandauLabSepAlg landauLabP := by
  intro O hO
  refine ⟨fun g a ℓ b hm hsep hl hb => landauLab_spec hO ⟨hm, hsep, hl⟩ hb, fun hA => ?_⟩
  obtain ⟨K, hK⟩ := landauLab_cost hO hA
  refine ⟨K + 1, fun g a b els h => ?_, fun g a b => (hK g a b).trans ?_⟩
  · refine (landauLab_length h).trans ?_
    calc b ≤ b + inSize g a + 2 := by omega
      _ ≤ (b + inSize g a + 2) ^ (K + 1) := Nat.le_self_pow (by omega) _
      _ ≤ (K + 1) * (b + inSize g a + 2) ^ (K + 1) := Nat.le_mul_of_pos_left _ (by omega)
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Contract `IsLandauLabAlg`** (Theorem 2.1 with B.12): the returned elements generate `G`. -/
theorem landauLabP_isLandauLabAlg : IsLandauLabAlg landauLabP := by
  intro O hO
  refine ⟨fun f a ℓ b hg hb => ?_, fun hA => landauLab_cost hO hA⟩
  obtain ⟨h1, h2⟩ := landauLab_spec hO (GoodInput.sepInput hg) hb
  refine ⟨fun hle => ?_, h2⟩
  obtain ⟨els, hrun, hnd, hmem⟩ := h1 hle
  exact ⟨els, hrun, (genGroup_eq_and_card_of_elements hnd hmem).1⟩

end GaloisGroups.E2E.Core
