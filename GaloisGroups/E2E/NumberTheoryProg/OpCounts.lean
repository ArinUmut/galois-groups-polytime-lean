import GaloisGroups.E2E.NumberTheoryProg.NormPoly

/-!
# Operation counts of the modular arithmetic, of CRT and of the norm polynomial

Each count is defined by the recursion of the function it counts (integer additions,
multiplications and reductions modulo `p`, one unit per list cell visited), and bounded in closed
form. These are the counts of the uncharged local steps that the programs of Propositions 1.2 and
4.9 list in their docstrings.

* `invPOps_eq`: the Fermat inverse modulo `p` costs `2(p - 2)` operations.
* `length_remBE_le`, `remBEOps_le`: division with remainder with fuel `n` costs at most
  `n (2p + 3 |b| + |a| + 2)`.
* `euclidOps_le`: the Euclidean algorithm with fuel `n` on lists of length `≤ M` costs at most
  `n (M (2p + 4M + 2) + 2M + 1)`.
* `crtOps_le`: CRT over `(r, ℓ)` pairs costs at most `Σ (2ℓ + 6)`.
* `homogOps_le`, `normPolyOps_le`: the norm polynomial costs `O(k^3 (|U| + |V|)^2)` operations.
-/

namespace GaloisGroups.E2E.NumberTheoryProg

/-- Operations of `invP p x` (one multiplication and one reduction per step). -/
def invPOps (p : ℕ) : ℕ := 2 * (p - 2)

theorem invPOps_eq (p : ℕ) : invPOps p = 2 * (List.range (p - 2)).length := by
  simp [invPOps]

theorem length_zipSub_le (p : ℕ) (q : ℤ) : ∀ (xs bs : List ℤ), (zipSub p q xs bs).length ≤ xs.length
  | xs, [] => by simp [zipSub]
  | [], _ :: _ => by simp [zipSub]
  | x :: xs, y :: ys => by
    have := length_zipSub_le p q xs ys
    simp only [zipSub, List.length_cons]
    omega

theorem length_remBE_le (p : ℕ) (b : List ℤ) : ∀ (n : ℕ) (a : List ℤ),
    (remBE p b n a).length ≤ a.length
  | 0, a => le_rfl
  | n + 1, a => by
    rw [remBE]
    split_ifs with h
    · exact le_rfl
    · refine (length_remBE_le p b n _).trans ?_
      refine (length_dropLead_le _).trans ?_
      have := length_zipSub_le p (a.headD 0 * invP p (b.headD 0)) a b
      simp only [List.length_tail]
      omega

/-- Operations of `remBE p b n a`: per step the inverse of the leading coefficient, `2|b|` for the
elimination and `|a|` for dropping leading zeros. -/
def remBEOps (p : ℕ) (b : List ℤ) : ℕ → List ℤ → ℕ
  | 0, _ => 0
  | n + 1, a =>
    if a.length < b.length then 1
    else invPOps p + 2 * b.length + a.length + 2 +
      remBEOps p b n (dropLead ((zipSub p (a.headD 0 * invP p (b.headD 0)) a b).tail))

theorem remBEOps_le (p : ℕ) (b : List ℤ) : ∀ (n : ℕ) (a : List ℤ),
    remBEOps p b n a ≤ n * (2 * p + 3 * b.length + a.length + 2)
  | 0, a => by simp [remBEOps]
  | n + 1, a => by
    rw [remBEOps]
    split_ifs with h
    · nlinarith
    · set a' := dropLead ((zipSub p (a.headD 0 * invP p (b.headD 0)) a b).tail)
      have hl : a'.length ≤ a.length := by
        refine (length_dropLead_le _).trans ?_
        have := length_zipSub_le p (a.headD 0 * invP p (b.headD 0)) a b
        simp only [List.length_tail]
        omega
      have ih := remBEOps_le p b n a'
      have h2 : n * (2 * p + 3 * b.length + a'.length + 2) ≤
          n * (2 * p + 3 * b.length + a.length + 2) := Nat.mul_le_mul_left _ (by omega)
      unfold invPOps
      have : 2 * (p - 2) ≤ 2 * p := by omega
      nlinarith

/-- Operations of `euclidBE p n a b`. -/
def euclidOps (p : ℕ) : ℕ → List ℤ → List ℤ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b =>
    b.length + 1 +
    match normBE p b with
    | [] => 0
    | y :: ys => remBEOps p (y :: ys) a.length a + (remBE p (y :: ys) a.length a).length +
        euclidOps p n (y :: ys) (normBE p (remBE p (y :: ys) a.length a))

theorem euclidOps_le (p : ℕ) (M : ℕ) : ∀ (n : ℕ) (a b : List ℤ), a.length ≤ M → b.length ≤ M →
    euclidOps p n a b ≤ n * (M * (2 * p + 4 * M + 2) + 2 * M + 1)
  | 0, a, b, _, _ => by simp [euclidOps]
  | n + 1, a, b, ha, hb => by
    rw [euclidOps]
    have hX : b.length + 1 ≤ M * (2 * p + 4 * M + 2) + 2 * M + 1 := by nlinarith
    have hX' : M * (2 * p + 4 * M + 2) + 2 * M + 1 ≤
        (n + 1) * (M * (2 * p + 4 * M + 2) + 2 * M + 1) := Nat.le_mul_of_pos_left _ (by omega)
    split
    · omega
    · next y ys hyb =>
      have hy : (y :: ys).length ≤ M := by
        rw [← hyb]; exact (length_normBE_le (p := p) b).trans hb
      have hr := length_remBE_le p (y :: ys) a.length a
      have hn := length_normBE_le (p := p) (remBE p (y :: ys) a.length a)
      have ih := euclidOps_le p M n (y :: ys) (normBE p (remBE p (y :: ys) a.length a)) hy
        (by omega)
      have h1 := remBEOps_le p (y :: ys) a.length a
      have h2 : a.length * (2 * p + 3 * (y :: ys).length + a.length + 2) ≤
          M * (2 * p + 4 * M + 2) := Nat.mul_le_mul ha (by omega)
      nlinarith

/-- Operations of `crt rs`: per pair the inverse modulo `ℓ` and six integer operations. -/
def crtOps (rs : List (ℤ × ℕ)) : ℕ := (rs.map fun rl => invPOps rl.2 + 6).sum

theorem crtOps_le (rs : List (ℤ × ℕ)) : crtOps rs ≤ (rs.map fun rl => 2 * rl.2 + 6).sum := by
  unfold crtOps
  apply List.sum_le_sum
  intro rl _
  unfold invPOps
  omega

theorem homogOps_le (U V : List ℤ) : ∀ l : List ℤ,
    homogOps U V l ≤ l.length * (6 * (l.length * (U.length + V.length) + 2) ^ 2)
  | [] => by simp [homogOps]
  | a :: l => by
    set W := (l.length + 1) * (U.length + V.length) + 2 with hW
    have ih := homogOps_le U V l
    have h1 := ppowOps_le V l.length
    have h2 := length_ppow_le V l.length
    have h3 := paddOps_le (pscale a (ppow V l.length)) (pmul U (homog U V l))
    have h4 := pmulOps_le U (homog U V l)
    have h5 := length_homog_le U V l
    have hV : l.length * V.length + 2 ≤ W := by rw [hW]; nlinarith
    have hU : U.length ≤ W := by rw [hW]; nlinarith
    have hH : (homog U V l).length + 1 ≤ W := by rw [hW]; nlinarith
    have hlW : l.length * (U.length + V.length) + 2 ≤ W := by rw [hW]; nlinarith
    rw [length_pscale] at h3
    simp only [homogOps, List.length_cons]
    have e1 : ppowOps V l.length ≤ 2 * W * W := by
      have : l.length * V.length ≤ W := by omega
      nlinarith
    have e2 : pmulOps U (homog U V l) ≤ 2 * W * W := by nlinarith
    have e3 : (6 * (l.length * (U.length + V.length) + 2) ^ 2) ≤ 6 * W ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlW 2)
    have e4 : l.length * (6 * (l.length * (U.length + V.length) + 2) ^ 2) ≤ l.length * (6 * W ^ 2) :=
      Nat.mul_le_mul_left _ e3
    have hmin : min (ppow V l.length).length (pmul U (homog U V l)).length ≤ W := by
      have := min_le_left (ppow V l.length).length (pmul U (homog U V l)).length
      omega
    nlinarith

/-- Operations of `normPoly hc A y`. -/
def normPolyOps (hc A : List ℤ) (y : ℤ) : ℕ :=
  A.length + homogOps (pneg A) [0, y] hc + (homog (pneg A) [0, y] hc).length

theorem normPolyOps_le (hc A : List ℤ) (y : ℤ) :
    normPolyOps hc A y ≤ A.length + hc.length * (6 * (hc.length * (A.length + 2) + 2) ^ 2) +
      (hc.length * (A.length + 2) + 1) := by
  have h1 := homogOps_le (pneg A) [0, y] hc
  have h2 := length_homog_le (pneg A) [0, y] hc
  simp only [length_pneg, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at h1 h2
  unfold normPolyOps
  omega

end GaloisGroups.E2E.NumberTheoryProg
