import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBase
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingJoin
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingMulSize
import GaloisGroups.E2E.Primitive.WreathLift.LinearAndPolyHelpers
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Main.GiantRelProg
import GaloisGroups.E2E.Main.GroupOrderBasic
import GaloisGroups.E2E.Core.LabApprox
import GaloisGroups.E2E.Core.MatchLabel
import GaloisGroups.E2E.Core.CostLib

/-!
# Polynomial cost of the giant-linking pairwise test (`testPairLinkP`)

Polynomial cost bounds for the building blocks of `giantLinkingP`:

* `landauLabRelP_length_le`: a successful `landauLabRelP K g a b` returns at most `b` permutations.
* `nearestIdxP_cost_le` (and the uniform form `nearestIdxP_cost_le_uniform`): the nearest-index
  search costs `poly(approxSize z, W, |l|)` when the list entries have size at most `W`.
* `nfPolyMul_size_uniform`: the bound `160 · X ^ 160` of `nfPolyMul_size_le` with its constant.
* `cost_findSomeM?_le`: a `findSomeM?` loop costs at most `|l|` times the largest body cost.
* `linkBody`/`linkBody_cost`: the per-coordinate loop body of `testPairLinkP` and its cost.
* `testPairLinkP_cost`: `testPairLinkP` runs in
  `poly(r, m, Σ_c (|baseNF c| + |relPolys c| + |relApprox c|))`.

The bound functions `jB, pB, …` are top-level `def`s (`LCost` bundles their constants), so no tactic
zeta-expands the chain `jB → pB → … → tB`; the loop body is an extracted `def` so that the outer
case analysis works on a small term.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option maxErrors 500

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section LinkingCostHelpers

/-- A successful run of `landauLabRelP` returns at most `b` permutations. -/
theorem landauLabRelP_length_le {O : GOracle} {K : NFData} {g : NFPoly}
    {a : List (ℚ × ℚ)} {b : ℕ} {gens : List (Perm (Fin a.length))}
    (h : (landauLabRelP K g a b).run O = some gens) : gens.length ≤ b := by
  unfold landauLabRelP at h
  simp only [Prog.run_bind] at h
  cases hr : (landauQ K g b).run O with
  | none => rw [hr] at h; cases h
  | some out =>
    rw [hr] at h
    simp only [Prog.run_bind, Prog.run_pure'] at h
    unfold assembleRel at h
    split_ifs at h with h1 h2
    obtain rfl := Option.some.inj h
    simp

/-- **Uniform cost of `nearestIdxP`.** -/
theorem nearestIdxP_cost_le_uniform {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (z : ℚ × ℚ) (l : List (ℚ × ℚ)) (W : ℕ), (∀ w ∈ l, approxSize w ≤ W) →
      (nearestIdxP z l).cost O ≤ K * (approxSize z + W + l.length + 2) ^ K := by
  obtain ⟨Kq, hKq⟩ := hO.cost
  refine ⟨11 * Kq * 50 ^ Kq + Kq + 1, fun z l W hW => ?_⟩
  have hq := queries_nearestIdxP (O := O) z l
  have hall := allQ_nearestIdxP (O := O) hO z l hW
  have hcost := cost_le_of_allQ_size O hKq (nearestIdxP z l) hall
  set A := approxSize z + W + l.length + 2 with hA
  have hS : 16 * (approxSize z + (W + 6)) + 2 ≤ 50 * A := by omega
  have h1 : Kq * (16 * (approxSize z + (W + 6)) + 2) ^ Kq ≤ Kq * (50 * A) ^ Kq :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _)
  have h2 : Kq * (50 * A) ^ Kq = Kq * 50 ^ Kq * A ^ Kq := by rw [mul_pow]; ring
  have h3 : (11 * Kq * 50 ^ Kq) * A ^ (Kq + 1) ≤
      (11 * Kq * 50 ^ Kq + Kq + 1) * A ^ (11 * Kq * 50 ^ Kq + Kq + 1) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  calc (nearestIdxP z l).cost O
      ≤ (nearestIdxP z l).queries O *
          (Kq * (16 * (approxSize z + (W + 6)) + 2) ^ Kq) := hcost
    _ ≤ (5 + 6 * l.length) * (Kq * (50 * A) ^ Kq) := Nat.mul_le_mul hq h1
    _ = (5 + 6 * l.length) * (Kq * 50 ^ Kq * A ^ Kq) := by rw [h2]
    _ ≤ (11 * A) * (Kq * 50 ^ Kq * A ^ Kq) := by
        refine Nat.mul_le_mul_right _ ?_
        omega
    _ = (11 * Kq * 50 ^ Kq) * A ^ (Kq + 1) := by rw [pow_succ]; ring
    _ ≤ _ := h3

/-- Cost of `nearestIdxP` in polynomial form, at fixed inputs. -/
theorem nearestIdxP_cost_le {O : GOracle} (hO : Level0Spec O) (z : ℚ × ℚ) (l : List (ℚ × ℚ))
    (W : ℕ) (hW : ∀ w ∈ l, approxSize w ≤ W) :
    ∃ K : ℕ, (nearestIdxP z l).cost O ≤ K * (approxSize z + W + l.length + 2) ^ K := by
  obtain ⟨K, hK⟩ := nearestIdxP_cost_le_uniform hO
  exact ⟨K, hK z l W hW⟩

/-- `listSize` is invariant under coefficient negation. -/
lemma listSize_qpolyNeg (p : List ℚ) : listSize (qpolyNeg p) = listSize p := by
  simp only [qpolyNeg, listSize, List.map_map]
  congr 1
  congr 1
  exact List.map_congr_left fun q _ => ratSize_neg q

/-- Size of the zeroth coefficient of a polynomial is bounded by the polynomial size. -/
lemma listSize_getD_zero_le (g : NFPoly) : listSize (g.getD 0 ([] : List ℚ)) ≤ g.size := by
  cases g with
  | nil => simp [NFPoly.size, listSize]
  | cons c cs =>
    simp only [List.getD_cons_zero, NFPoly.size, List.map_cons, List.sum_cons]
    omega

private lemma nfPolyLift_size_le (coord : List ℚ) (g : NFPoly) {Wc Wg : ℕ}
    (hco : listSize coord ≤ Wc) (hg : g.size ≤ Wg) :
    (nfPolyLift coord g).size ≤
      Wg * (256 * (Wg + 1) ^ 2 * (Wc + 1) * (Wg + Wc + 4) ^ 2) + 1 := by
  have h2 : ∀ c ∈ g, listSize (qpolyHorner c coord) ≤
      256 * (Wg + 1) ^ 2 * (Wc + 1) * (Wg + Wc + 4) ^ 2 := fun c hc => by
    have hcsz : listSize c ≤ g.size :=
      (List.le_sum_of_mem (List.mem_map_of_mem hc : listSize c ∈ g.map listSize)).trans
        (by unfold NFPoly.size; omega)
    have hclen : c.length ≤ Wg := (listSize_ge_length c).trans (hcsz.trans hg)
    have hcolen : coord.length ≤ Wc := (listSize_ge_length coord).trans hco
    refine (listSize_qpolyHorner_le c coord).trans ?_
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (Nat.add_le_add_right hclen 1) 2))
        (Nat.add_le_add_right hcolen 1))
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (hcsz.trans hg) hco) 4) 2)
  have hlen : g.length ≤ Wg := (nfPoly_len_le_size g).trans hg
  have hsum : (g.map fun c => listSize (qpolyHorner c coord)).sum ≤
      g.length * (256 * (Wg + 1) ^ 2 * (Wc + 1) * (Wg + Wc + 4) ^ 2) := by
    clear hlen hg
    induction g with
    | nil => simp
    | cons c cs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (cs.length * _)]
      exact Nat.add_le_add (h2 c List.mem_cons_self) (ih fun x hx => h2 x (List.mem_cons_of_mem _ hx))
  have hsz_eq : (nfPolyLift coord g).size = (g.map fun c => listSize (qpolyHorner c coord)).sum + 1 := by
    rw [nfPolyLift, NFPoly.size, List.map_map]; rfl
  rw [hsz_eq]
  exact Nat.add_le_add_right (hsum.trans (Nat.mul_le_mul_right _ hlen)) 1

/-- Approximation-list sizes are subadditive under append. -/
lemma approxListSize_append_le (l₁ l₂ : List (ℚ × ℚ)) :
    approxListSize (l₁ ++ l₂) ≤ approxListSize l₁ + approxListSize l₂ := by
  simp only [approxListSize, List.map_append, List.sum_append]
  omega

/-- The bound of `nfPolyMul_size_le` with its constant `160` exposed. -/
lemma nfPolyMul_size_uniform (g₁ g₂ : NFPoly) :
    (nfPolyMul g₁ g₂).size ≤ 160 * (g₁.size + g₂.size + 2) ^ 160 := by
  set X := g₁.size + g₂.size + 2 with hX
  have hX2 : 2 ≤ X := by omega
  have h1 := nfPolyMul_size_auxX X g₁ g₂ hX
  have h2 := final_bound X (160 * X ^ 2) le_rfl hX2
  have h3 : 160 * X ^ 8 ≤ 160 * X ^ 160 :=
    Nat.mul_le_mul_left 160 (Nat.pow_le_pow_right (by omega) (by omega))
  exact h1.trans (h2.trans h3)

/-- A `findSomeM?` loop costs at most `|l|` times the largest body cost. -/
theorem cost_findSomeM?_le {α β : Type} (O : GOracle) (f : α → GProg (Option β)) (l : List α)
    {c : ℕ} (h : ∀ x ∈ l, (f x).cost O ≤ c) : (l.findSomeM? f).cost O ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.findSomeM?_cons]
    simp only [Prog.cost_bind, List.length_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases hfa : (f a).run O with
    | none =>
      simp only
      omega
    | some b =>
      simp only [Prog.cost_pure', add_zero]
      omega

/-- A `mapM` over `Fin m` costs at most `m` times the per-item bound.  Local, explicit-argument
version (no metavariable to solve against the goal's function). -/
private lemma cost_mapM_finRange_le {O : GOracle} (m B : ℕ)
    {β : Type} (f : Fin m → GProg (Option β))
    (hstep : ∀ x, (f x).cost O ≤ B) :
    ((List.finRange m).mapM f).cost O ≤ m * B := by
  have h := Prog.cost_mapM_le O f (List.finRange m) (fun x _ => hstep x)
  rwa [List.length_finRange] at h

end LinkingCostHelpers

/-! ## The bound functions (top-level, so that no tactic unfolds the chain) -/

/-- The constants of the `testPairLinkP` cost bound. -/
private structure LCost where
  Kj : ℕ
  Kp : ℕ
  Kl : ℕ
  Kd : ℕ
  Ki : ℕ
  Ke : ℕ
  Kn : ℕ
  Kas : ℕ
  Kq : ℕ
  KA : ℕ

private def jB (C : LCost) : ℕ → ℕ := fun X => C.Kj * (4 * X + 2) ^ C.Kj
private def pB (C : LCost) : ℕ → ℕ := fun X => C.Kp * (2 * jB C X + X + 8) ^ C.Kp
private def liftB (C : LCost) : ℕ → ℕ :=
  fun X => jB C X * (256 * (jB C X + 1) ^ 2 * (pB C X + 1) * (jB C X + pB C X + 4) ^ 2) + 1
private def l1B (C : LCost) : ℕ → ℕ :=
  fun X => C.Kl * (120 + pB C X + liftB C X + X + 2) ^ C.Kl
private def mB (C : LCost) : ℕ → ℕ := fun X => 160 * (2 * jB C X + 2) ^ 160
private def l2B (C : LCost) : ℕ → ℕ :=
  fun X => C.Kl * (720 + jB C X + mB C X + 2 * X + 2) ^ C.Kl
private def dB (C : LCost) : ℕ → ℕ := fun X => C.Kd * (2 * X + 720 + 2) ^ C.Kd
private def sB (C : LCost) : ℕ → ℕ := fun _ => 720 * (C.Kq * 3 ^ C.Kq)
private def iB (C : LCost) : ℕ → ℕ := fun X => C.Ki * (pB C X + liftB C X + 2) ^ C.Ki
private def linB (C : LCost) : ℕ → ℕ := fun X => C.KA * (pB C X + liftB C X + 2) ^ C.KA
private def askB (C : LCost) : ℕ → ℕ := fun X => C.Kq * (pB C X + liftB C X + 2) ^ C.Kq
private def prB (C : LCost) : ℕ → ℕ := fun X => (pB C X + linB C X + X + 8) ^ 2 + 16
private def thB (C : LCost) : ℕ → ℕ := fun X => C.Kas * (pB C X + prB C X + 2) ^ C.Kas
private def evB (C : LCost) : ℕ → ℕ :=
  fun X => C.Ke * (pB C X + (linB C X + 1) + 6 + prB C X + 2) ^ C.Ke
private def vB (C : LCost) : ℕ → ℕ :=
  fun X => 128 * (linB C X + 2) ^ 2 * (6 + thB C X + (linB C X + 1) + 4) ^ 2 + 16
private def nB (C : LCost) : ℕ → ℕ := fun X => C.Kn * (vB C X + X + X + 2) ^ C.Kn
private def bB (C : LCost) : ℕ → ℕ := fun X => pB C X + askB C X + evB C X + nB C X
private def tB (C : LCost) : ℕ → ℕ :=
  fun X => jB C X + pB C X + l1B C X + l2B C X + dB C X + sB C X + iB C X + X * bB C X

/-! ## Per-step `PolyB` lemmas (stated on the explicit function shapes) -/

private lemma polyB_jB (Kj : ℕ) : PolyB (fun X => Kj * (4 * X + 2) ^ Kj) :=
  polyB_cbd (polyB_mul (polyB_const 4) polyB_id) Kj

private lemma polyB_pB (f : ℕ → ℕ) (hf : PolyB f) (Kp : ℕ) :
    PolyB (fun X => Kp * (2 * f X + X + 8) ^ Kp) :=
  polyB_cbd (polyB_add (polyB_add (polyB_mul (polyB_const 2) hf) polyB_id) (polyB_const 6)) Kp

private lemma polyB_liftB (j p : ℕ → ℕ) (hj : PolyB j) (hp : PolyB p) :
    PolyB (fun X => j X * (256 * (j X + 1) ^ 2 * (p X + 1) * (j X + p X + 4) ^ 2) + 1) :=
  polyB_add (polyB_mul hj (polyB_mul (polyB_mul (polyB_mul (polyB_const 256)
    (polyB_pow (polyB_add hj (polyB_const 1)) 2))
    (polyB_add hp (polyB_const 1)))
    (polyB_pow (polyB_add (polyB_add hj hp) (polyB_const 4)) 2))) (polyB_const 1)

private lemma polyB_l1B (f g : ℕ → ℕ) (hf : PolyB f) (hg : PolyB g) (Kl : ℕ) :
    PolyB (fun X => Kl * (120 + f X + g X + X + 2) ^ Kl) :=
  polyB_cbd (polyB_add (polyB_add (polyB_add (polyB_const 120) hf) hg) polyB_id) Kl

private lemma polyB_mB (f : ℕ → ℕ) (hf : PolyB f) :
    PolyB (fun X => 160 * (2 * f X + 2) ^ 160) :=
  polyB_cbd (polyB_mul (polyB_const 2) hf) 160

private lemma polyB_l2B (f g : ℕ → ℕ) (hf : PolyB f) (hg : PolyB g) (Kl : ℕ) :
    PolyB (fun X => Kl * (720 + f X + g X + 2 * X + 2) ^ Kl) :=
  polyB_cbd (polyB_add (polyB_add (polyB_add (polyB_const 720) hf) hg)
    (polyB_mul (polyB_const 2) polyB_id)) Kl

private lemma polyB_dB (Kd : ℕ) : PolyB (fun X => Kd * (2 * X + 720 + 2) ^ Kd) :=
  polyB_cbd (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 720)) Kd

private lemma polyB_iB (f g : ℕ → ℕ) (hf : PolyB f) (hg : PolyB g) (Ki : ℕ) :
    PolyB (fun X => Ki * (f X + g X + 2) ^ Ki) := polyB_cbd (polyB_add hf hg) Ki

private lemma polyB_askB (f g : ℕ → ℕ) (hf : PolyB f) (hg : PolyB g) (Kq : ℕ) :
    PolyB (fun X => Kq * (f X + g X + 2) ^ Kq) := polyB_cbd (polyB_add hf hg) Kq

private lemma polyB_prB (f g : ℕ → ℕ) (hf : PolyB f) (hg : PolyB g) :
    PolyB (fun X => (f X + g X + X + 8) ^ 2 + 16) :=
  polyB_add (polyB_pow (polyB_add (polyB_add (polyB_add hf hg) polyB_id) (polyB_const 8)) 2)
    (polyB_const 16)

private lemma polyB_thB (f g : ℕ → ℕ) (hf : PolyB f) (hg : PolyB g) (Kas : ℕ) :
    PolyB (fun X => Kas * (f X + g X + 2) ^ Kas) := polyB_cbd (polyB_add hf hg) Kas

private lemma polyB_evB (f g h : ℕ → ℕ) (hf : PolyB f) (hg : PolyB g) (hh : PolyB h) (Ke : ℕ) :
    PolyB (fun X => Ke * (f X + (g X + 1) + 6 + h X + 2) ^ Ke) :=
  polyB_cbd (polyB_add (polyB_add (polyB_add hf (polyB_add hg (polyB_const 1)))
    (polyB_const 6)) hh) Ke

private lemma polyB_vB (g t : ℕ → ℕ) (hg : PolyB g) (ht : PolyB t) :
    PolyB (fun X => 128 * (g X + 2) ^ 2 * (6 + t X + (g X + 1) + 4) ^ 2 + 16) :=
  polyB_add
    (polyB_mul (polyB_mul (polyB_const 128) (polyB_pow (polyB_add hg (polyB_const 2)) 2))
      (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_const 6) ht)
        (polyB_add hg (polyB_const 1))) (polyB_const 4)) 2))
    (polyB_const 16)

private lemma polyB_nB (f : ℕ → ℕ) (hf : PolyB f) (Kn : ℕ) :
    PolyB (fun X => Kn * (f X + X + X + 2) ^ Kn) :=
  polyB_cbd (polyB_add (polyB_add hf polyB_id) polyB_id) Kn

private lemma polyB_bB (p a e n : ℕ → ℕ) (hp : PolyB p) (ha : PolyB a) (he : PolyB e)
    (hn : PolyB n) : PolyB (fun X => p X + a X + e X + n X) :=
  polyB_add (polyB_add (polyB_add hp ha) he) hn

private lemma polyB_tB (j p l1 l2 d s i b : ℕ → ℕ) (hj : PolyB j) (hp : PolyB p)
    (hl1 : PolyB l1) (hl2 : PolyB l2) (hd : PolyB d) (hs : PolyB s) (hi : PolyB i)
    (hb : PolyB b) :
    PolyB (fun X => j X + p X + l1 X + l2 X + d X + s X + i X + X * b X) :=
  polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add hj hp) hl1) hl2)
    hd) hs) hi) (polyB_mul polyB_id hb)

/-! ## The per-coordinate loop body of `testPairLinkP` and its cost

The body is `GiantLinkingBase.linkBody`, so the `mapM` in `testPairLinkP` and the one bounded here are
the same term. -/

set_option maxHeartbeats 1000000 in
/-- **Cost of one coordinate of the linking loop.** -/
private lemma linkBody_cost {O : GOracle} (hO : Level0Spec O) (C : LCost) (X m : ℕ)
    {nf : NFSubProg}
    {F₁₂ : NFData} {h₁' h₂' : NFPoly} {a₁ a₂ : List (ℚ × ℚ)}
    (hF : F₁₂.size ≤ jB C X) (hh1 : h₁'.size ≤ jB C X) (hh2 : h₂'.size ≤ jB C X)
    (ha₂ : approxListSize a₂ ≤ X) (hz₁ : ∀ w ∈ a₁, approxSize w ≤ X)
    (hz₂ : ∀ w ∈ a₂, approxSize w ≤ X) (hl₂ : a₂.length ≤ X)
    (hKp : ∀ (K : NFData) (h : NFPoly) (z : ℚ × ℚ),
      (nf.primElt K h z).cost O ≤ C.Kp * (K.size + h.size + approxSize z + 2) ^ C.Kp ∧
      ((nf.primElt K h z).run O).1.size + listSize ((nf.primElt K h z).run O).2.1 +
        listSize ((nf.primElt K h z).run O).2.2 ≤
        C.Kp * (K.size + h.size + approxSize z + 2) ^ C.Kp)
    (hKq : ∀ q : Query, O.cost q ≤ C.Kq * (q.size + 2) ^ C.Kq)
    (hKA : ∀ q : Query, ansSize q (O.ans q) ≤ C.KA * (q.size + 2) ^ C.KA)
    (hKas : ∀ (K : NFData) (P : ℕ), approxSize ((approxNFGenP K P).run O) ≤
      C.Kas * (K.size + P + 2) ^ C.Kas)
    (hKe : ∀ (K : NFData) (P : NFPoly) (z : ℚ × ℚ) (prec : ℕ),
      (nfPolyEvalAtP K P z prec).cost O ≤
        C.Ke * (K.size + P.size + approxSize z + prec + 2) ^ C.Ke)
    (hKn : ∀ (z : ℚ × ℚ) (l : List (ℚ × ℚ)) (W : ℕ), (∀ w ∈ l, approxSize w ≤ W) →
      (nearestIdxP z l).cost O ≤ C.Kn * (approxSize z + W + l.length + 2) ^ C.Kn)
    (x : Fin m) :
    (linkBody nf m F₁₂ h₁' h₂' a₁ a₂ x).cost O ≤ bB C X := by
  dsimp only [linkBody]
  simp only [Prog.cost_bind]
  cases hX : (nf.primElt F₁₂ h₁' (a₁.getD x.1 (0, 0))).run O with
  | mk Kx pX =>
    obtain ⟨w₁, w₂⟩ := pX
    dsimp only
    have hXc : (nf.primElt F₁₂ h₁' (a₁.getD x.1 (0, 0))).cost O ≤ pB C X := by
      refine (hKp F₁₂ h₁' (a₁.getD x.1 (0, 0))).1.trans ?_
      have hz : approxSize (a₁.getD x.1 (0, 0)) ≤ X + 6 := approxSize_getD_le hz₁ x.1
      have harg : F₁₂.size + h₁'.size + approxSize (a₁.getD x.1 (0, 0)) + 2 ≤
          2 * jB C X + X + 8 := by
        have h1 := hF; have h2 := hh1; omega
      dsimp only [pB]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
    have hXs_all : Kx.size + listSize w₁ + listSize w₂ ≤ pB C X := by
      have h' := (hKp F₁₂ h₁' (a₁.getD x.1 (0, 0))).2
      rw [hX] at h'
      simp only at h'
      have hz : approxSize (a₁.getD x.1 (0, 0)) ≤ X + 6 := approxSize_getD_le hz₁ x.1
      have harg : F₁₂.size + h₁'.size + approxSize (a₁.getD x.1 (0, 0)) + 2 ≤
          2 * jB C X + X + 8 := by
        have h1 := hF; have h2 := hh1; omega
      have hmono : C.Kp * (F₁₂.size + h₁'.size + approxSize (a₁.getD x.1 (0, 0)) + 2) ^ C.Kp ≤
          pB C X := by
        dsimp only [pB]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      exact h'.trans hmono
    have hXs : Kx.size ≤ pB C X := by omega
    have hw1 : listSize w₁ ≤ pB C X := by omega
    have h₂x_sz : (nfPolyLift w₁ h₂').size ≤ liftB C X := by
      dsimp only [liftB]
      exact nfPolyLift_size_le w₁ h₂' hw1 hh2
    simp only [Prog.cost_bind, cost_askFactorNF]
    have hqsz : (Query.factorNF Kx (nfPolyLift w₁ h₂')).size + 2 ≤ pB C X + liftB C X + 2 := by
      simp only [Query.size]
      have h1 := hXs; have h2 := h₂x_sz; omega
    have hask : O.cost (.factorNF Kx (nfPolyLift w₁ h₂')) ≤ askB C X := by
      refine (hKq (.factorNF Kx (nfPolyLift w₁ h₂'))).trans ?_
      dsimp only [askB]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqsz _)
    have hfsA : (((askFactorNF Kx (nfPolyLift w₁ h₂')).run O).map NFPoly.size).sum + 1 ≤ linB C X := by
      refine (hKA (.factorNF Kx (nfPolyLift w₁ h₂'))).trans ?_
      dsimp only [linB]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqsz _)
    have hlinBsz : ∀ lin ∈ (askFactorNF Kx (nfPolyLift w₁ h₂')).run O, lin.size ≤ linB C X := by
      intro lin hlin
      have h1 : lin.size ≤ (((askFactorNF Kx (nfPolyLift w₁ h₂')).run O).map NFPoly.size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (f := NFPoly.size) hlin)
      omega
    cases hfind : ((askFactorNF Kx (nfPolyLift w₁ h₂')).run O).find? (nfIsDegOne Kx) with
    | none =>
      simp only [hfind, Prog.cost_pure', add_zero]
      dsimp only [bB]
      omega
    | some lin =>
      have hlin : lin ∈ (askFactorNF Kx (nfPolyLift w₁ h₂')).run O := List.mem_of_find?_eq_some hfind
      dsimp only
      simp only [Prog.cost_bind]
      have hlinP : NFPoly.size [qpolyNeg (lin.getD 0 [])] ≤ linB C X + 1 := by
        simp only [NFPoly.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [listSize_qpolyNeg]
        have h2 := listSize_getD_zero_le lin
        have h3 := hlinBsz lin hlin
        omega
      have hprec : (Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16 ≤ prB C X := by
        have h1 := hXs; have h2 := hlinBsz lin hlin; have h3 := ha₂
        dsimp only [prB]
        exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) 16
      have hev : (nfPolyEvalAtP Kx [qpolyNeg (lin.getD 0 [])] (0, 0)
          ((Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16)).cost O ≤ evB C X := by
        refine (hKe Kx [qpolyNeg (lin.getD 0 [])] (0, 0)
          ((Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16)).trans ?_
        have harg : Kx.size + NFPoly.size [qpolyNeg (lin.getD 0 [])] +
            approxSize ((0, 0) : ℚ × ℚ) +
            ((Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16) + 2 ≤
            pB C X + (linB C X + 1) + 6 + prB C X + 2 := by
          have h1 := hXs; have h2 := hlinP; have h3 := hprec
          rw [approxSize_zero]
          omega
        dsimp only [evB]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      try simp only [Prog.cost_bind]
      have hVs : approxSize ((nfPolyEvalAtP Kx [qpolyNeg (lin.getD 0 [])] (0, 0)
          ((Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16)).run O) ≤ vB C X := by
        have h := approxSize_nfPolyEvalAtP_le hO Kx [qpolyNeg (lin.getD 0 [])] (0, 0)
          ((Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16)
        refine h.trans ?_
        have hth : approxSize ((approxNFGenP Kx
            ((Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16)).run O) ≤ thB C X := by
          refine (hKas Kx _).trans ?_
          have harg : Kx.size + ((Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16) + 2 ≤
              pB C X + prB C X + 2 := by
            have h1 := hXs; have h2 := hprec; omega
          dsimp only [thB]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
        have h3 : NFPoly.size [qpolyNeg (lin.getD 0 [])] + 1 ≤ linB C X + 2 := by
          have := hlinP; omega
        rw [approxSize_zero]
        dsimp only [vB]
        refine Nat.add_le_add_right (Nat.mul_le_mul
          (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h3 2))
          (Nat.pow_le_pow_left (by omega) 2)) 16
      have hnear : (nearestIdxP ((nfPolyEvalAtP Kx [qpolyNeg (lin.getD 0 [])] (0, 0)
          ((Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16)).run O) a₂).cost O ≤ nB C X := by
        refine (hKn _ a₂ X hz₂).trans ?_
        dsimp only [nB]
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ C.Kn)
        have h1 := hVs; have h2 := hl₂; omega
      split_ifs <;> simp only [Prog.cost_pure', add_zero] <;> dsimp only [bB] <;> omega

/-! ## Cost of `testPairLinkP` -/

section TestPairLinkPCost

set_option maxHeartbeats 1000000 in
/-- The constants of the `testPairLinkP` cost estimate and the polynomial bound they give. -/
private lemma linkConsts {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ (C : LCost) (K : ℕ),
      (∀ Z, tB C Z ≤ K * (Z + 2) ^ K) ∧
      (∀ (K₁ K₂ : NFData) (g₁ g₂ : NFPoly),
        let out := (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).run O
        (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).cost O ≤
            C.Kj * (K₁.size + K₂.size + g₁.size + g₂.size + 2) ^ C.Kj ∧
          out.1.size + out.2.1.size + out.2.2.size ≤
            C.Kj * (K₁.size + K₂.size + g₁.size + g₂.size + 2) ^ C.Kj) ∧
      (∀ (K : NFData) (h : NFPoly) (z : ℚ × ℚ),
        let out := (nf.primElt K h z).run O
        (nf.primElt K h z).cost O ≤ C.Kp * (K.size + h.size + approxSize z + 2) ^ C.Kp ∧
          out.1.size + listSize out.2.1 + listSize out.2.2 ≤
            C.Kp * (K.size + h.size + approxSize z + 2) ^ C.Kp) ∧
      (∀ (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (b : ℕ),
        (landauLabRelP K g a b).cost O ≤
          C.Kl * (b + K.size + g.size + approxListSize a + 2) ^ C.Kl) ∧
      (∀ (n : ℕ) (gens : List (Perm (Fin n))),
        (derivedSubgroupP n gens).cost O ≤ C.Kd * (n + gens.length + 2) ^ C.Kd) ∧
      (∀ (K : NFData) (g : NFPoly),
        (isIrredNFP K g).cost O ≤ C.Ki * (K.size + g.size + 2) ^ C.Ki) ∧
      (∀ (K : NFData) (P : NFPoly) (z : ℚ × ℚ) (prec : ℕ),
        (nfPolyEvalAtP K P z prec).cost O ≤
          C.Ke * (K.size + P.size + approxSize z + prec + 2) ^ C.Ke) ∧
      (∀ (z : ℚ × ℚ) (l : List (ℚ × ℚ)) (W : ℕ), (∀ w ∈ l, approxSize w ≤ W) →
        (nearestIdxP z l).cost O ≤ C.Kn * (approxSize z + W + l.length + 2) ^ C.Kn) ∧
      (∀ (K : NFData) (P : ℕ),
        approxSize ((approxNFGenP K P).run O) ≤ C.Kas * (K.size + P + 2) ^ C.Kas) ∧
      (∀ q : Query, O.cost q ≤ C.Kq * (q.size + 2) ^ C.Kq) ∧
      (∀ q : Query, ansSize q (O.ans q) ≤ C.KA * (q.size + 2) ^ C.KA) := by
  obtain ⟨Kj, hKj⟩ := joinBaseFieldsRefP_cost hO hA hnf
  obtain ⟨Kp, hKp, -, -⟩ := (hnf O hO).2.2.2 hA
  obtain ⟨Kl, hKl⟩ := landauLabRel_cost hO hA
  obtain ⟨Kd, hKd⟩ := cost_derivedSubgroupP hO
  obtain ⟨Ki, hKi⟩ := isIrredNFP_cost hO
  obtain ⟨Ke, hKe⟩ := cost_nfPolyEvalAtP hO hA
  obtain ⟨Kn, hKn⟩ := nearestIdxP_cost_le_uniform hO
  obtain ⟨Kas, hKas⟩ := approxNFGen_size_cost hO hA
  obtain ⟨Kq, hKq⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let C : LCost := ⟨Kj, Kp, Kl, Kd, Ki, Ke, Kn, Kas, Kq, KA⟩
  have hjB : PolyB (jB C) := polyB_jB C.Kj
  have hpB : PolyB (pB C) := polyB_pB (jB C) hjB C.Kp
  have hliftB : PolyB (liftB C) := polyB_liftB (jB C) (pB C) hjB hpB
  have hlinB : PolyB (linB C) := polyB_iB (pB C) (liftB C) hpB hliftB C.KA
  have haskB : PolyB (askB C) := polyB_askB (pB C) (liftB C) hpB hliftB C.Kq
  have hprB : PolyB (prB C) := polyB_prB (pB C) (linB C) hpB hlinB
  have hthB : PolyB (thB C) := polyB_thB (pB C) (prB C) hpB hprB C.Kas
  have hevB : PolyB (evB C) := polyB_evB (pB C) (linB C) (prB C) hpB hlinB hprB C.Ke
  have hvB : PolyB (vB C) := polyB_vB (linB C) (thB C) hlinB hthB
  have hnB : PolyB (nB C) := polyB_nB (vB C) hvB C.Kn
  have hbB : PolyB (bB C) := polyB_bB (pB C) (askB C) (evB C) (nB C) hpB haskB hevB hnB
  have hl1B : PolyB (l1B C) := polyB_l1B (pB C) (liftB C) hpB hliftB C.Kl
  have hmB : PolyB (mB C) := polyB_mB (jB C) hjB
  have hl2B : PolyB (l2B C) := polyB_l2B (jB C) (mB C) hjB hmB C.Kl
  have hdB : PolyB (dB C) := polyB_dB C.Kd
  have hsB : PolyB (sB C) := polyB_const (720 * (C.Kq * 3 ^ C.Kq))
  have hiB : PolyB (iB C) := polyB_iB (pB C) (liftB C) hpB hliftB C.Ki
  obtain ⟨K, hK⟩ := polyB_tB (jB C) (pB C) (l1B C) (l2B C) (dB C) (sB C) (iB C) (bB C)
    hjB hpB hl1B hl2B hdB hsB hiB hbB
  exact ⟨C, K, hK, hKj, hKp, hKl, hKd, hKi, hKe, hKn, fun K P => (hKas K P).1, hKq, hKA⟩

set_option maxHeartbeats 1000000 in
/-- **Cost of `testPairLinkP`** with the constant bounds fixed by `linkConsts`. -/
private lemma testPairLink_body_hm6 {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {nf : NFSubProg} (hnf : CitedNFSubAlg nf) (C : LCost) (K : ℕ)
    (hCX : ∀ Z, tB C Z ≤ K * (Z + 2) ^ K)
    (hKj : ∀ (K₁ K₂ : NFData) (g₁ g₂ : NFPoly),
      let out := (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).run O
      (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).cost O ≤
          C.Kj * (K₁.size + K₂.size + g₁.size + g₂.size + 2) ^ C.Kj ∧
        out.1.size + out.2.1.size + out.2.2.size ≤
          C.Kj * (K₁.size + K₂.size + g₁.size + g₂.size + 2) ^ C.Kj)
    (hKp : ∀ (K : NFData) (h : NFPoly) (z : ℚ × ℚ),
      let out := (nf.primElt K h z).run O
      (nf.primElt K h z).cost O ≤ C.Kp * (K.size + h.size + approxSize z + 2) ^ C.Kp ∧
        out.1.size + listSize out.2.1 + listSize out.2.2 ≤
          C.Kp * (K.size + h.size + approxSize z + 2) ^ C.Kp)
    (hKl : ∀ (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (b : ℕ),
      (landauLabRelP K g a b).cost O ≤
        C.Kl * (b + K.size + g.size + approxListSize a + 2) ^ C.Kl)
    (hKd : ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (derivedSubgroupP n gens).cost O ≤ C.Kd * (n + gens.length + 2) ^ C.Kd)
    (hKi : ∀ (K : NFData) (g : NFPoly),
      (isIrredNFP K g).cost O ≤ C.Ki * (K.size + g.size + 2) ^ C.Ki)
    (hKe : ∀ (K : NFData) (P : NFPoly) (z : ℚ × ℚ) (prec : ℕ),
      (nfPolyEvalAtP K P z prec).cost O ≤
        C.Ke * (K.size + P.size + approxSize z + prec + 2) ^ C.Ke)
    (hKn : ∀ (z : ℚ × ℚ) (l : List (ℚ × ℚ)) (W : ℕ), (∀ w ∈ l, approxSize w ≤ W) →
      (nearestIdxP z l).cost O ≤ C.Kn * (approxSize z + W + l.length + 2) ^ C.Kn)
    (hKas : ∀ (K : NFData) (P : ℕ),
      approxSize ((approxNFGenP K P).run O) ≤ C.Kas * (K.size + P + 2) ^ C.Kas)
    (hKq : ∀ q : Query, O.cost q ≤ C.Kq * (q.size + 2) ^ C.Kq)
    (hKA : ∀ q : Query, ansSize q (O.ans q) ≤ C.KA * (q.size + 2) ^ C.KA)
    (m r : ℕ) (baseNF : Fin r → NFData) (relPolys : Fin r → NFPoly)
    (relApprox : Fin r → List (ℚ × ℚ)) (c₁ c₂ : Fin r) (X : ℕ)
    (hX : X = r + m + Finset.univ.sum
      (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)))
    (hm6 : m = 6) :
    (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).cost O ≤ K * (X + 2) ^ K := by
  set S : ℕ := Finset.univ.sum
    (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) with hS
  have hX' : X = r + m + S := by rw [hX, hS]
  have hCX' : tB C X ≤ K * (X + 2) ^ K := hCX X
  dsimp only [tB] at hCX'
  have hbase : ∀ c : Fin r, (baseNF c).size ≤ X := fun c => by
    have h1 : (baseNF c).size + (relPolys c).size + approxListSize (relApprox c) ≤
        Finset.univ.sum
          (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) :=
      Finset.single_le_sum
        (f := fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have hrel : ∀ c : Fin r, (relPolys c).size ≤ X := fun c => by
    have h1 : (baseNF c).size + (relPolys c).size + approxListSize (relApprox c) ≤
        Finset.univ.sum
          (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) :=
      Finset.single_le_sum
        (f := fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have happrox : ∀ c : Fin r, approxListSize (relApprox c) ≤ X := fun c => by
    have h1 : (baseNF c).size + (relPolys c).size + approxListSize (relApprox c) ≤
        Finset.univ.sum
          (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) :=
      Finset.single_le_sum
        (f := fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have hlenA : ∀ c : Fin r, (relApprox c).length ≤ X := fun c =>
    (length_le_approxListSize _).trans (happrox c)
  have hrX : r ≤ X := by omega
  have hmX : m ≤ X := by omega
  have hzW : ∀ c : Fin r, ∀ w ∈ relApprox c, approxSize w ≤ X := fun c w hw =>
    (approxSize_le_of_mem hw).trans (happrox c)
  have hJsz : ((joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O).1.size +
      ((joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O).2.1.size +
      ((joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O).2.2.size ≤
      jB C X := by
    have h := (hKj (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).2
    refine h.trans ?_
    have harg : (baseNF c₁).size + (baseNF c₂).size + (relPolys c₁).size + (relPolys c₂).size + 2 ≤
        4 * X + 2 := by
      have h1 := hbase c₁; have h2 := hbase c₂; have h3 := hrel c₁; have h4 := hrel c₂
      omega
    dsimp only [jB]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
  have hJcost : (joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).cost O ≤
      jB C X := by
    have h := (hKj (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).1
    refine h.trans ?_
    have harg : (baseNF c₁).size + (baseNF c₂).size + (relPolys c₁).size + (relPolys c₂).size + 2 ≤
        4 * X + 2 := by
      have h1 := hbase c₁; have h2 := hbase c₂; have h3 := hrel c₁; have h4 := hrel c₂
      omega
    dsimp only [jB]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
  unfold testPairLinkP
  by_cases h11 : c₁ = c₂
  · rw [if_pos h11]
    simp only [Prog.cost_pure']
    omega
  · rw [if_neg h11]
    by_cases hm5 : 5 ≤ m
    · rw [dif_pos hm5]
      by_cases hmm : (relApprox c₁).length = m ∧ (relApprox c₂).length = m
      · rw [dif_pos hmm]
        try simp only [Prog.cost_bind]
        cases hJ : (joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁)
            (relPolys c₂)).run O with
        | mk F₁₂ pJ =>
          obtain ⟨h₁', h₂'⟩ := pJ
          dsimp only
          have hJ1 : F₁₂.size ≤ jB C X := by
            have h := hJsz
            rw [hJ] at h
            simp only at h
            omega
          have hJ21 : h₁'.size ≤ jB C X := by
            have h := hJsz
            rw [hJ] at h
            simp only at h
            omega
          have hJ22 : h₂'.size ≤ jB C X := by
            have h := hJsz
            rw [hJ] at h
            simp only at h
            omega
          have hPcost :
              (nf.primElt F₁₂ h₁' ((relApprox c₁).getD 0 (0, 0))).cost O ≤ pB C X := by
            refine (hKp F₁₂ h₁' ((relApprox c₁).getD 0 (0, 0))).1.trans ?_
            have hz : approxSize ((relApprox c₁).getD 0 (0, 0)) ≤ X + 6 :=
              approxSize_getD_le (hzW c₁) 0
            have harg : F₁₂.size + h₁'.size +
                approxSize ((relApprox c₁).getD 0 (0, 0)) + 2 ≤ 2 * jB C X + X + 8 := by
              have h1 := hJ1; have h2 := hJ21; omega
            dsimp only [pB]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
          try simp only [Prog.cost_bind]
          cases hP : (nf.primElt F₁₂ h₁' ((relApprox c₁).getD 0 (0, 0))).run O with
          | mk K₀ pK =>
            obtain ⟨u₁, u₂⟩ := pK
            try dsimp only
            have hPK_all : K₀.size + listSize u₁ + listSize u₂ ≤ pB C X := by
              have h := (hKp F₁₂ h₁' ((relApprox c₁).getD 0 (0, 0))).2
              rw [hP] at h
              simp only at h
              have hz : approxSize ((relApprox c₁).getD 0 (0, 0)) ≤ X + 6 :=
                approxSize_getD_le (hzW c₁) 0
              have harg : F₁₂.size + h₁'.size +
                  approxSize ((relApprox c₁).getD 0 (0, 0)) + 2 ≤ 2 * jB C X + X + 8 := by
                have h1 := hJ1; have h2 := hJ21; omega
              have hmono : C.Kp * (F₁₂.size + h₁'.size +
                  approxSize ((relApprox c₁).getD 0 (0, 0)) + 2) ^ C.Kp ≤ pB C X := by
                dsimp only [pB]
                exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
              exact h.trans hmono
            have hPK : K₀.size ≤ pB C X := by omega
            have hPu1 : listSize u₁ ≤ pB C X := by omega
            have h₂₀_sz : (nfPolyLift u₁ h₂').size ≤ liftB C X := by
              dsimp only [liftB]
              exact nfPolyLift_size_le u₁ h₂' hPu1 hJ22
            rw [dif_pos hm6]
            ·
              try simp only [Prog.cost_bind]
              have hL1cost : (landauLabRelP K₀ (nfPolyLift u₁ h₂') (relApprox c₂) 120).cost O ≤ l1B C X := by
                refine (hKl K₀ (nfPolyLift u₁ h₂') (relApprox c₂) 120).trans ?_
                have harg : 120 + K₀.size + (nfPolyLift u₁ h₂').size + approxListSize (relApprox c₂) + 2 ≤
                    120 + pB C X + liftB C X + X + 2 := by
                  have h1 := hPK; have h2 := h₂₀_sz; have h3 := happrox c₂; omega
                dsimp only [l1B]
                exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
              cases hlan1 : (landauLabRelP K₀ (nfPolyLift u₁ h₂') (relApprox c₂) 120).run O with
              | none =>
                simp only [hlan1, Prog.cost_pure', add_zero]
                omega
              | some z =>
                dsimp only
                try simp only [Prog.cost_bind]
                have hmul : (nfPolyMul h₁' h₂').size ≤ mB C X := by
                  refine (nfPolyMul_size_uniform h₁' h₂').trans ?_
                  have h : h₁'.size + h₂'.size + 2 ≤ 2 * jB C X + 2 := by
                    have h1 := hJ21; have h2 := hJ22; omega
                  dsimp only [mB]
                  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 160)
                have hA12 : approxListSize ((relApprox c₁) ++ (relApprox c₂)) ≤ 2 * X := by
                  refine (approxListSize_append_le _ _).trans ?_
                  have h1 := happrox c₁; have h2 := happrox c₂; omega
                by_cases hlen12 : ((relApprox c₁) ++ (relApprox c₂)).length = 12
                · rw [dif_pos hlen12]
                  try simp only [Prog.cost_bind]
                  have hL2cost : (landauLabRelP F₁₂ (nfPolyMul h₁' h₂')
                      ((relApprox c₁) ++ (relApprox c₂)) 720).cost O ≤ l2B C X := by
                    refine (hKl F₁₂ (nfPolyMul h₁' h₂')
                      ((relApprox c₁) ++ (relApprox c₂)) 720).trans ?_
                    have harg : 720 + F₁₂.size + (nfPolyMul h₁' h₂').size +
                        approxListSize ((relApprox c₁) ++ (relApprox c₂)) + 2 ≤
                        720 + jB C X + mB C X + 2 * X + 2 := by
                      have h1 := hJ1; have h2 := hmul; have h3 := hA12; omega
                    dsimp only [l2B]
                    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                  cases hlan2 : (landauLabRelP F₁₂ (nfPolyMul h₁' h₂')
                      ((relApprox c₁) ++ (relApprox c₂)) 720).run O with
                  | none =>
                    simp only [hlan2, Prog.cost_pure', add_zero]
                    omega
                  | some g₁₂ =>
                    have hgl : g₁₂.length ≤ 720 := landauLabRelP_length_le hlan2
                    dsimp only
                    try simp only [Prog.cost_bind]
                    have hDcost :
                        (derivedSubgroupP ((relApprox c₁) ++ (relApprox c₂)).length g₁₂).cost O ≤
                          dB C X := by
                      refine (hKd _ g₁₂).trans ?_
                      have hn : ((relApprox c₁) ++ (relApprox c₂)).length ≤ 2 * X :=
                        (length_le_approxListSize _).trans hA12
                      have harg : ((relApprox c₁) ++ (relApprox c₂)).length + g₁₂.length + 2 ≤
                          2 * X + 720 + 2 := by omega
                      dsimp only [dB]
                      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                    have hs720 : (stepsLinP 720).cost O ≤ sB C X := by
                      dsimp only [sB]
                      exact cost_stepsLinP hKq 720
                    try simp only [Prog.cost_bind]
                    split_ifs <;> simp only [Prog.cost_pure', add_zero] <;> omega
                · rw [dif_neg hlen12]
                  simp only [Prog.cost_pure', add_zero]
                  omega
      · rw [dif_neg hmm]
        simp only [Prog.cost_pure', add_zero]
        omega
    · rw [dif_neg hm5]
      simp only [Prog.cost_pure', add_zero]
      omega

set_option maxHeartbeats 1000000 in
/-- **Cost of `testPairLinkP`** in the `m ≠ 6` case (`linkConsts` bounds fixed). -/
private lemma testPairLink_body_not_hm6 {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {nf : NFSubProg} (hnf : CitedNFSubAlg nf) (C : LCost) (K : ℕ)
    (hCX : ∀ Z, tB C Z ≤ K * (Z + 2) ^ K)
    (hKj : ∀ (K₁ K₂ : NFData) (g₁ g₂ : NFPoly),
      let out := (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).run O
      (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).cost O ≤
          C.Kj * (K₁.size + K₂.size + g₁.size + g₂.size + 2) ^ C.Kj ∧
        out.1.size + out.2.1.size + out.2.2.size ≤
          C.Kj * (K₁.size + K₂.size + g₁.size + g₂.size + 2) ^ C.Kj)
    (hKp : ∀ (K : NFData) (h : NFPoly) (z : ℚ × ℚ),
      let out := (nf.primElt K h z).run O
      (nf.primElt K h z).cost O ≤ C.Kp * (K.size + h.size + approxSize z + 2) ^ C.Kp ∧
        out.1.size + listSize out.2.1 + listSize out.2.2 ≤
          C.Kp * (K.size + h.size + approxSize z + 2) ^ C.Kp)
    (hKl : ∀ (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (b : ℕ),
      (landauLabRelP K g a b).cost O ≤
        C.Kl * (b + K.size + g.size + approxListSize a + 2) ^ C.Kl)
    (hKd : ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (derivedSubgroupP n gens).cost O ≤ C.Kd * (n + gens.length + 2) ^ C.Kd)
    (hKi : ∀ (K : NFData) (g : NFPoly),
      (isIrredNFP K g).cost O ≤ C.Ki * (K.size + g.size + 2) ^ C.Ki)
    (hKe : ∀ (K : NFData) (P : NFPoly) (z : ℚ × ℚ) (prec : ℕ),
      (nfPolyEvalAtP K P z prec).cost O ≤
        C.Ke * (K.size + P.size + approxSize z + prec + 2) ^ C.Ke)
    (hKn : ∀ (z : ℚ × ℚ) (l : List (ℚ × ℚ)) (W : ℕ), (∀ w ∈ l, approxSize w ≤ W) →
      (nearestIdxP z l).cost O ≤ C.Kn * (approxSize z + W + l.length + 2) ^ C.Kn)
    (hKas : ∀ (K : NFData) (P : ℕ),
      approxSize ((approxNFGenP K P).run O) ≤ C.Kas * (K.size + P + 2) ^ C.Kas)
    (hKq : ∀ q : Query, O.cost q ≤ C.Kq * (q.size + 2) ^ C.Kq)
    (hKA : ∀ q : Query, ansSize q (O.ans q) ≤ C.KA * (q.size + 2) ^ C.KA)
    (m r : ℕ) (baseNF : Fin r → NFData) (relPolys : Fin r → NFPoly)
    (relApprox : Fin r → List (ℚ × ℚ)) (c₁ c₂ : Fin r) (X : ℕ)
    (hX : X = r + m + Finset.univ.sum
      (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)))
    (hm6 : ¬ m = 6) :
    (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).cost O ≤ K * (X + 2) ^ K := by
  set S : ℕ := Finset.univ.sum
    (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) with hS
  have hX' : X = r + m + S := by rw [hX, hS]
  have hCX' : tB C X ≤ K * (X + 2) ^ K := hCX X
  dsimp only [tB] at hCX'
  have hbase : ∀ c : Fin r, (baseNF c).size ≤ X := fun c => by
    have h1 : (baseNF c).size + (relPolys c).size + approxListSize (relApprox c) ≤
        Finset.univ.sum
          (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) :=
      Finset.single_le_sum
        (f := fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have hrel : ∀ c : Fin r, (relPolys c).size ≤ X := fun c => by
    have h1 : (baseNF c).size + (relPolys c).size + approxListSize (relApprox c) ≤
        Finset.univ.sum
          (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) :=
      Finset.single_le_sum
        (f := fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have happrox : ∀ c : Fin r, approxListSize (relApprox c) ≤ X := fun c => by
    have h1 : (baseNF c).size + (relPolys c).size + approxListSize (relApprox c) ≤
        Finset.univ.sum
          (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) :=
      Finset.single_le_sum
        (f := fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have hlenA : ∀ c : Fin r, (relApprox c).length ≤ X := fun c =>
    (length_le_approxListSize _).trans (happrox c)
  have hmX : m ≤ X := by omega
  have hzW : ∀ c : Fin r, ∀ w ∈ relApprox c, approxSize w ≤ X := fun c w hw =>
    (approxSize_le_of_mem hw).trans (happrox c)
  have hJsz : ((joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O).1.size +
      ((joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O).2.1.size +
      ((joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O).2.2.size ≤
      jB C X := by
    have h := (hKj (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).2
    refine h.trans ?_
    have harg : (baseNF c₁).size + (baseNF c₂).size + (relPolys c₁).size + (relPolys c₂).size + 2 ≤
        4 * X + 2 := by
      have h1 := hbase c₁; have h2 := hbase c₂; have h3 := hrel c₁; have h4 := hrel c₂
      omega
    dsimp only [jB]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
  have hJcost : (joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).cost O ≤
      jB C X := by
    have h := (hKj (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).1
    refine h.trans ?_
    have harg : (baseNF c₁).size + (baseNF c₂).size + (relPolys c₁).size + (relPolys c₂).size + 2 ≤
        4 * X + 2 := by
      have h1 := hbase c₁; have h2 := hbase c₂; have h3 := hrel c₁; have h4 := hrel c₂
      omega
    dsimp only [jB]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
  unfold testPairLinkP
  by_cases h11 : c₁ = c₂
  · rw [if_pos h11]
    simp only [Prog.cost_pure']
    omega
  · rw [if_neg h11]
    by_cases hm5 : 5 ≤ m
    · rw [dif_pos hm5]
      by_cases hmm : (relApprox c₁).length = m ∧ (relApprox c₂).length = m
      · rw [dif_pos hmm]
        try simp only [Prog.cost_bind]
        cases hJ : (joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁)
            (relPolys c₂)).run O with
        | mk F₁₂ pJ =>
          obtain ⟨h₁', h₂'⟩ := pJ
          try dsimp only
          have hJ1 : F₁₂.size ≤ jB C X := by
            have h := hJsz
            rw [hJ] at h
            simp only at h
            omega
          have hJ21 : h₁'.size ≤ jB C X := by
            have h := hJsz
            rw [hJ] at h
            simp only at h
            omega
          have hJ22 : h₂'.size ≤ jB C X := by
            have h := hJsz
            rw [hJ] at h
            simp only at h
            omega
          have hPcost :
              (nf.primElt F₁₂ h₁' ((relApprox c₁).getD 0 (0, 0))).cost O ≤ pB C X := by
            refine (hKp F₁₂ h₁' ((relApprox c₁).getD 0 (0, 0))).1.trans ?_
            have hz : approxSize ((relApprox c₁).getD 0 (0, 0)) ≤ X + 6 :=
              approxSize_getD_le (hzW c₁) 0
            have harg : F₁₂.size + h₁'.size +
                approxSize ((relApprox c₁).getD 0 (0, 0)) + 2 ≤ 2 * jB C X + X + 8 := by
              have h1 := hJ1; have h2 := hJ21; omega
            dsimp only [pB]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
          try simp only [Prog.cost_bind]
          cases hP : (nf.primElt F₁₂ h₁' ((relApprox c₁).getD 0 (0, 0))).run O with
          | mk K₀ pK =>
            obtain ⟨u₁, u₂⟩ := pK
            try dsimp only
            have hPK_all : K₀.size + listSize u₁ + listSize u₂ ≤ pB C X := by
              have h := (hKp F₁₂ h₁' ((relApprox c₁).getD 0 (0, 0))).2
              rw [hP] at h
              simp only at h
              have hz : approxSize ((relApprox c₁).getD 0 (0, 0)) ≤ X + 6 :=
                approxSize_getD_le (hzW c₁) 0
              have harg : F₁₂.size + h₁'.size +
                  approxSize ((relApprox c₁).getD 0 (0, 0)) + 2 ≤ 2 * jB C X + X + 8 := by
                have h1 := hJ1; have h2 := hJ21; omega
              have hmono : C.Kp * (F₁₂.size + h₁'.size +
                  approxSize ((relApprox c₁).getD 0 (0, 0)) + 2) ^ C.Kp ≤ pB C X := by
                dsimp only [pB]
                exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
              exact h.trans hmono
            have hPK : K₀.size ≤ pB C X := by omega
            have hPu1 : listSize u₁ ≤ pB C X := by omega
            have h₂₀_sz : (nfPolyLift u₁ h₂').size ≤ liftB C X := by
              dsimp only [liftB]
              exact nfPolyLift_size_le u₁ h₂' hPu1 hJ22
            rw [dif_neg hm6]
            have hirr : (isIrredNFP K₀ (nfPolyLift u₁ h₂')).cost O ≤ iB C X := by
              refine (hKi K₀ (nfPolyLift u₁ h₂')).trans ?_
              have harg : K₀.size + (nfPolyLift u₁ h₂').size + 2 ≤ pB C X + liftB C X + 2 := by
                have h1 := hPK; have h2 := h₂₀_sz; omega
              dsimp only [iB]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
            have hstep : ∀ x : Fin m,
                (linkBody nf m F₁₂ h₁' h₂' (relApprox c₁) (relApprox c₂) x).cost O ≤ bB C X :=
              fun x => linkBody_cost hO C X m hJ1 hJ21 hJ22 (happrox c₂) (hzW c₁) (hzW c₂)
                (hlenA c₂) hKp hKq hKA hKas hKe hKn x
            try simp only [Prog.cost_bind]
            by_cases hib : (isIrredNFP K₀ (nfPolyLift u₁ h₂')).run O = true
            · rw [if_pos hib]
              simp only [Prog.cost_bind, Prog.cost_pure', add_zero, zero_add]
              omega
            · rw [if_neg hib]
              try simp only [Prog.cost_bind]
              have hmB := cost_mapM_finRange_le (O := O) m (bB C X)
                (linkBody nf m F₁₂ h₁' h₂' (relApprox c₁) (relApprox c₂)) hstep
              have hmB' :
                  ((List.finRange m).mapM
                    (linkBody nf m F₁₂ h₁' h₂' (relApprox c₁) (relApprox c₂))).cost O ≤
                    X * bB C X :=
                hmB.trans (Nat.mul_le_mul_right _ hmX)
              split_ifs <;> simp only [Prog.cost_bind, Prog.cost_pure', add_zero, zero_add] <;> omega
      · rw [dif_neg hmm]
        simp only [Prog.cost_pure', add_zero]
        omega
    · rw [dif_neg hm5]
      simp only [Prog.cost_pure', add_zero]
      omega

set_option maxHeartbeats 1000000 in
/-- **Cost of `testPairLinkP`** with the constant bounds fixed by `linkConsts`. -/
private lemma testPairLink_body {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {nf : NFSubProg} (hnf : CitedNFSubAlg nf) (C : LCost) (K : ℕ)
    (hCX : ∀ Z, tB C Z ≤ K * (Z + 2) ^ K)
    (hKj : ∀ (K₁ K₂ : NFData) (g₁ g₂ : NFPoly),
      let out := (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).run O
      (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).cost O ≤
          C.Kj * (K₁.size + K₂.size + g₁.size + g₂.size + 2) ^ C.Kj ∧
        out.1.size + out.2.1.size + out.2.2.size ≤
          C.Kj * (K₁.size + K₂.size + g₁.size + g₂.size + 2) ^ C.Kj)
    (hKp : ∀ (K : NFData) (h : NFPoly) (z : ℚ × ℚ),
      let out := (nf.primElt K h z).run O
      (nf.primElt K h z).cost O ≤ C.Kp * (K.size + h.size + approxSize z + 2) ^ C.Kp ∧
        out.1.size + listSize out.2.1 + listSize out.2.2 ≤
          C.Kp * (K.size + h.size + approxSize z + 2) ^ C.Kp)
    (hKl : ∀ (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (b : ℕ),
      (landauLabRelP K g a b).cost O ≤
        C.Kl * (b + K.size + g.size + approxListSize a + 2) ^ C.Kl)
    (hKd : ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (derivedSubgroupP n gens).cost O ≤ C.Kd * (n + gens.length + 2) ^ C.Kd)
    (hKi : ∀ (K : NFData) (g : NFPoly),
      (isIrredNFP K g).cost O ≤ C.Ki * (K.size + g.size + 2) ^ C.Ki)
    (hKe : ∀ (K : NFData) (P : NFPoly) (z : ℚ × ℚ) (prec : ℕ),
      (nfPolyEvalAtP K P z prec).cost O ≤
        C.Ke * (K.size + P.size + approxSize z + prec + 2) ^ C.Ke)
    (hKn : ∀ (z : ℚ × ℚ) (l : List (ℚ × ℚ)) (W : ℕ), (∀ w ∈ l, approxSize w ≤ W) →
      (nearestIdxP z l).cost O ≤ C.Kn * (approxSize z + W + l.length + 2) ^ C.Kn)
    (hKas : ∀ (K : NFData) (P : ℕ),
      approxSize ((approxNFGenP K P).run O) ≤ C.Kas * (K.size + P + 2) ^ C.Kas)
    (hKq : ∀ q : Query, O.cost q ≤ C.Kq * (q.size + 2) ^ C.Kq)
    (hKA : ∀ q : Query, ansSize q (O.ans q) ≤ C.KA * (q.size + 2) ^ C.KA)
    (m r : ℕ) (baseNF : Fin r → NFData) (relPolys : Fin r → NFPoly)
    (relApprox : Fin r → List (ℚ × ℚ)) (c₁ c₂ : Fin r) (X : ℕ)
    (hX : X = r + m + Finset.univ.sum
      (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c))) :
    (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).cost O ≤ K * (X + 2) ^ K := by
  by_cases hm6 : m = 6
  · exact testPairLink_body_hm6 hO hA hnf C K hCX hKj hKp hKl hKd hKi hKe hKn hKas hKq hKA
      m r baseNF relPolys relApprox c₁ c₂ X hX hm6
  · exact testPairLink_body_not_hm6 hO hA hnf C K hCX hKj hKp hKl hKd hKi hKe hKn hKas hKq hKA
      m r baseNF relPolys relApprox c₁ c₂ X hX hm6

set_option maxHeartbeats 1000000 in
theorem testPairLinkP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ (m r : ℕ) (baseNF : Fin r → NFData) (relPolys : Fin r → NFPoly)
      (relApprox : Fin r → List (ℚ × ℚ)) (c₁ c₂ : Fin r),
      (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).cost O ≤
        K * (r + m + (Finset.univ.sum fun c : Fin r =>
          (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) + 2) ^ K := by
  obtain ⟨C, K, hCX, hKj, hKp, hKl, hKd, hKi, hKe, hKn, hKas, hKq, hKA⟩ := linkConsts hO hA hnf
  refine ⟨K, fun m r baseNF relPolys relApprox c₁ c₂ => ?_⟩
  exact testPairLink_body hO hA hnf C K hCX hKj hKp hKl hKd hKi hKe hKn hKas hKq hKA
    m r baseNF relPolys relApprox c₁ c₂
    (r + m + Finset.univ.sum (fun c : Fin r => (baseNF c).size + (relPolys c).size +
      approxListSize (relApprox c))) rfl

end TestPairLinkPCost

end GaloisGroups.E2E.Primitive
