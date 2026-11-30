import GaloisGroups.E2E.NumberTheoryProg.ModP

/-!
# Integer Chinese remaindering with prime moduli

`crt rs` folds `crtStep` over a list of pairs `(residue, prime)`. For pairwise distinct primes the
result `(x, M)` satisfies `M = ∏ ℓ`, `0 ≤ x < M` and `x ≡ r (mod ℓ)` for every pair `(r, ℓ)`
(`crt_spec`). Each step uses `O(ℓ)` multiplications modulo `ℓ` for the Fermat inverse, plus a
constant number of operations on integers of bit length `≤ log M`; these are uncharged local steps
of the programs using `crt`.
-/

namespace GaloisGroups.E2E.NumberTheoryProg

/-- One CRT step: combine `x (mod M)` with `r (mod ℓ)`. -/
def crtStep (st : ℤ × ℤ) (rl : ℤ × ℕ) : ℤ × ℤ :=
  (st.1 + st.2 * (((rl.1 - st.1) * invP rl.2 st.2) % (rl.2 : ℤ)), st.2 * rl.2)

theorem crtStep_spec (l : ℕ) [Fact l.Prime] (x M r : ℤ) (hM : 0 < M) (hl : ¬ (l : ℤ) ∣ M)
    (hx : 0 ≤ x) (hxM : x < M) :
    (crtStep (x, M) (r, l)).1 ≡ x [ZMOD M] ∧ (crtStep (x, M) (r, l)).1 ≡ r [ZMOD l] ∧
      0 ≤ (crtStep (x, M) (r, l)).1 ∧ (crtStep (x, M) (r, l)).1 < M * l ∧
      (crtStep (x, M) (r, l)).2 = M * l := by
  have hlpos : (0 : ℤ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  simp only [crtStep]
  set t : ℤ := ((r - x) * invP l M) % (l : ℤ) with ht
  have ht0 : 0 ≤ t := Int.emod_nonneg _ hlpos.ne'
  have ht1 : t < l := Int.emod_lt_of_pos _ hlpos
  refine ⟨?_, ?_, ?_, ?_, by first | rfl | trivial⟩
  · unfold Int.ModEq
    exact Int.add_mul_emod_self_left _ _ _
  · rw [← ZMod.intCast_eq_intCast_iff]
    have hM0 : (M : ZMod l) ≠ 0 := fun h =>
      hl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    have hinv := mul_invP (p := l) hM0
    push_cast [ht, ZMod.intCast_mod]
    calc (x : ZMod l) + M * ((r - x) * (invP l M : ZMod l))
        = x + (r - x) * ((M : ZMod l) * (invP l M : ZMod l)) := by ring
      _ = r := by rw [hinv]; ring
  · have := mul_nonneg hM.le ht0
    omega
  · nlinarith

/-- Chinese remaindering over a list of `(residue, prime)` pairs. -/
def crt (rs : List (ℤ × ℕ)) : ℤ × ℤ := rs.foldl crtStep (0, 1)

theorem crt_fold_spec : ∀ (rs : List (ℤ × ℕ)) (x M : ℤ), 0 < M → 0 ≤ x → x < M →
    (∀ rl ∈ rs, rl.2.Prime) → (rs.map Prod.snd).Nodup →
    (∀ rl ∈ rs, ¬ (rl.2 : ℤ) ∣ M) →
    (rs.foldl crtStep (x, M)).2 = M * ((rs.map fun rl => (rl.2 : ℤ)).prod) ∧
      0 ≤ (rs.foldl crtStep (x, M)).1 ∧ (rs.foldl crtStep (x, M)).1 < (rs.foldl crtStep (x, M)).2 ∧
      (rs.foldl crtStep (x, M)).1 ≡ x [ZMOD M] ∧
      ∀ rl ∈ rs, (rs.foldl crtStep (x, M)).1 ≡ rl.1 [ZMOD rl.2]
  | [], x, M, hM, hx, hxM, _, _, _ => by simp [hM, hx, hxM, Int.ModEq.refl]
  | (r, l) :: rs, x, M, hM, hx, hxM, hpr, hnd, hdiv => by
    have hlp : l.Prime := hpr (r, l) (by simp)
    haveI : Fact l.Prime := ⟨hlp⟩
    obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := crtStep_spec l x M r hM (hdiv (r, l) (by simp)) hx hxM
    have hlpos : (0 : ℤ) < l := by exact_mod_cast hlp.pos
    have hnd' : (rs.map Prod.snd).Nodup := (List.nodup_cons.1 (by simpa using hnd)).2
    have hnl : l ∉ rs.map Prod.snd := (List.nodup_cons.1 (by simpa using hnd)).1
    have hdiv' : ∀ rl ∈ rs, ¬ (rl.2 : ℤ) ∣ M * l := by
      intro rl hrl hd
      have hq : (rl.2).Prime := hpr rl (List.mem_cons_of_mem _ hrl)
      have hd' : rl.2 ∣ M.natAbs * l := by
        have := Int.natAbs_dvd_natAbs.2 hd
        simpa [Int.natAbs_mul] using this
      rcases (Nat.Prime.dvd_mul hq).1 hd' with h | h
      · exact hdiv rl (List.mem_cons_of_mem _ hrl) (Int.natCast_dvd.2 h)
      · have := (Nat.prime_dvd_prime_iff_eq hq hlp).1 h
        exact hnl (List.mem_map.2 ⟨rl, hrl, this⟩)
    obtain ⟨x', hx'⟩ : ∃ x', crtStep (x, M) (r, l) = (x', M * l) := ⟨_, Prod.ext rfl hc5⟩
    rw [hx'] at hc1 hc2 hc3 hc4
    obtain ⟨h1, h2, h3, h4, h5⟩ := crt_fold_spec rs x' (M * l) (by positivity) hc3 hc4
      (fun rl hrl => hpr rl (List.mem_cons_of_mem _ hrl)) hnd' hdiv'
    have hfold : ((r, l) :: rs).foldl crtStep (x, M) = rs.foldl crtStep (crtStep (x, M) (r, l)) := rfl
    rw [hfold, hx']
    refine ⟨?_, h2, h3, (h4.of_mul_right _).trans hc1, ?_⟩
    · rw [h1]; simp only [List.map_cons, List.prod_cons]; ring
    · intro rl hrl
      rcases List.mem_cons.1 hrl with rfl | hrl
      · exact (h4.of_mul_left _).trans hc2
      · exact h5 rl hrl

/-- Specification of `crt`. -/
theorem crt_spec (rs : List (ℤ × ℕ)) (hpr : ∀ rl ∈ rs, rl.2.Prime) (hnd : (rs.map Prod.snd).Nodup) :
    (crt rs).2 = (rs.map fun rl => (rl.2 : ℤ)).prod ∧ 0 ≤ (crt rs).1 ∧ (crt rs).1 < (crt rs).2 ∧
      ∀ rl ∈ rs, (crt rs).1 ≡ rl.1 [ZMOD rl.2] := by
  obtain ⟨h1, h2, h3, -, h5⟩ := crt_fold_spec rs 0 1 one_pos le_rfl one_pos hpr hnd
    (fun rl hrl hd => (hpr rl hrl).one_lt.ne' (by
      have := Int.eq_one_of_dvd_one (by positivity) hd
      exact_mod_cast this))
  rw [crt]
  exact ⟨by simpa using h1, h2, h3, h5⟩

end GaloisGroups.E2E.NumberTheoryProg