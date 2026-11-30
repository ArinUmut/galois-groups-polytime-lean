import GaloisGroups.E2E.NumberTheoryProg.P49Spec

/-!
# Proposition 4.9: runs of the residue-root search and of the readings

* `resRoots_ok`: every result `(m, R)` of `resRoots f p` lists the `n` roots of `f` in
  `𝔽_p[x]/(m)` (`ResRootsOK`), by Shoup's and Berlekamp's specifications;
* `resRoots_ne_none`: if `f mod p` splits in every `𝔽_p[x]/(m)` with `m mod p` monic irreducible of
  some degree `κ ∈ [1, n²]`, the search succeeds;
* `readingP_eq`: the reading at `p` from the residue roots and the coordinatization.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

variable {O : GOracle}

theorem foldl_resStep_some (f : ℤ[X]) (p : ℕ) (r : ℤ[X] × List ℤ[X]) :
    ∀ l : List ℕ, (l.foldlM (resStep f p) (some r)).run O = some r
  | [] => rfl
  | _ :: l => by
    rw [List.foldlM_cons, Prog.run_bind]
    exact foldl_resStep_some f p r l

theorem run_resStep_none (f : ℤ[X]) (p κ : ℕ) :
    (resStep f p none κ).run O =
      if (O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) : List ℤ[X]).length = f.natDegree
      then some (O.ans (.finiteField p (κ + 1)), O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f))
      else none := rfl

theorem foldl_resStep_none (f : ℤ[X]) (p : ℕ) : ∀ l : List ℕ,
    (∀ r, (l.foldlM (resStep f p) none).run O = some r →
      ∃ κ ∈ l, r = (O.ans (.finiteField p (κ + 1)),
          O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f)) ∧
        (O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) : List ℤ[X]).length = f.natDegree) ∧
    ((∃ κ ∈ l, (O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) : List ℤ[X]).length =
        f.natDegree) → (l.foldlM (resStep f p) none).run O ≠ none)
  | [] => ⟨fun r h => by simp at h, fun ⟨_, h, _⟩ => by simp at h⟩
  | κ :: l => by
    simp only [List.foldlM_cons, Prog.run_bind]
    by_cases hlen : (O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) : List ℤ[X]).length =
        f.natDegree
    · have hs : (resStep f p none κ).run O = some (O.ans (.finiteField p (κ + 1)),
          O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f)) := by
        rw [run_resStep_none, if_pos hlen]
      rw [hs]
      have h2 := foldl_resStep_some (O := O) f p
        ((O.ans (.finiteField p (κ + 1)), O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f)) :
          ℤ[X] × List ℤ[X]) l
      exact ⟨fun r hr => ⟨κ, List.mem_cons_self, (Option.some.inj (h2.symm.trans hr)).symm, hlen⟩,
        fun _ hn => Option.some_ne_none _ (h2.symm.trans hn)⟩
    · have hs : (resStep f p none κ).run O = none := by
        rw [run_resStep_none, if_neg hlen]; rfl
      rw [hs]
      obtain ⟨ih1, ih2⟩ := foldl_resStep_none f p l
      refine ⟨fun r hr => ?_, fun ⟨κ', hκ', hne⟩ => ?_⟩
      · obtain ⟨κ', hκ', h'⟩ := ih1 r hr
        exact ⟨κ', List.mem_cons_of_mem _ hκ', h'⟩
      · rcases List.mem_cons.1 hκ' with rfl | hκ'
        · exact absurd hne hlen
        · exact ih2 ⟨κ', hκ', hne⟩

theorem fP_map_eq (f : ℤ[X]) (p : ℕ) (K : Type*) [CommRing K] [Algebra (ZMod p) K] :
    f.map (Int.castRingHom K) = (fP f p).map (algebraMap (ZMod p) K) := by
  rw [fP, Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- **Results of the residue-root search.** -/
theorem resRoots_ok (hO : Level0Spec O) {f : ℤ[X]} (hf : f.Monic) {p : ℕ} [hp : Fact p.Prime]
    {m : ℤ[X]} {R : List ℤ[X]} (h : (resRoots f p).run O = some (m, R)) : ResRootsOK f p m R := by
  obtain ⟨κ, -, hr, hlen⟩ := (foldl_resStep_none (O := O) f p _).1 _ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
  obtain ⟨hm, hirr, -⟩ := hO.shoup p (κ + 1) hp.out (by omega)
  haveI : Fact (Irreducible (mP p (ansField O p (κ + 1)))) := ⟨hirr⟩
  obtain ⟨hnd, hiff⟩ := hO.berlekamp p (ansField O p (κ + 1)) f hm hirr (hf.map _).ne_zero
  refine ⟨hm, hirr, hlen, hnd, fun r hr => ?_⟩
  have := (hiff _).1 (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [fP_map_eq f p (AdjoinRoot (mP p (ansField O p (κ + 1))))] at this
  exact this

/-- **The residue-root search succeeds** when `f mod p` splits at some degree `κ ∈ [1, n²]`. -/
theorem resRoots_ne_none (hO : Level0Spec O) {f : ℤ[X]} (hf : f.Monic) {p : ℕ} [hp : Fact p.Prime]
    (hd : ¬ (p : ℤ) ∣ f.discr) {κ : ℕ} (hκ1 : 1 ≤ κ) (hκn : κ ≤ f.natDegree ^ 2)
    (hsplit : ∀ m : ℤ[X], (mP p m).Monic → Irreducible (mP p m) → (mP p m).natDegree = κ →
      Splits ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m))))) :
    (resRoots f p).run O ≠ none := by
  classical
  refine (foldl_resStep_none (O := O) f p _).2 ⟨κ - 1, List.mem_range.2 (by omega), ?_⟩
  rw [show κ - 1 + 1 = κ by omega]
  set m := ansField O p κ
  obtain ⟨hm, hirr, hdeg⟩ : (mP p m).Monic ∧ Irreducible (mP p m) ∧ (mP p m).natDegree = κ :=
    hO.shoup p κ hp.out hκ1
  haveI : Fact (Irreducible (mP p m)) := ⟨hirr⟩
  obtain ⟨hnd, hiff⟩ := hO.berlekamp p m f hm hirr (hf.map _).ne_zero
  have hs : Splits ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m)))) := hsplit m hm hirr hdeg
  have hsepP : (fP f p).Separable := separable_map_of_discr hf _ (by
    rwa [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])
  have hsepg : ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m)))).Separable := hsepP.map
  have hg0 : (fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m))) ≠ 0 :=
    ((hf.map _).map _).ne_zero
  have hcard : ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m)))).roots.toFinset.card =
      f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsepg), splits_iff_card_roots.1 hs,
      (hf.map (Int.castRingHom (ZMod p))).natDegree_map, hf.natDegree_map]
  have key : ((ansFFRoots O p m f).map fun r =>
      AdjoinRoot.mk (mP p m) (r.map (Int.castRingHom (ZMod p)))).toFinset =
      ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m)))).roots.toFinset := by
    ext z
    rw [List.mem_toFinset, Multiset.mem_toFinset, mem_roots hg0]
    have := hiff z
    rw [fP_map_eq f p (AdjoinRoot (mP p m))] at this
    exact this
  have hnd2 : ((ansFFRoots O p m f).map fun r =>
      AdjoinRoot.mk (mP p m) (r.map (Int.castRingHom (ZMod p)))).Nodup := hnd
  have h1 := List.toFinset_card_of_nodup hnd2
  rw [key, hcard, List.length_map] at h1
  exact h1.symm
/-- **The reading at `p`.** -/
theorem readingP_eq (coord : CoordProg) (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : OuterModel f.natDegree)
    {p : ℕ} {m : ℤ[X]} {R : List ℤ[X]} {ι : Perm (Fin f.natDegree)}
    (hres : (resRoots f p).run O = some (m, R)) (hco : (coord f a M p m R).run O = some ι) :
    (readingP coord f a M p).run O = some ⟨p, m, R, ι, ι * frobPerm p m R * ι⁻¹⟩ := by
  simp only [readingP, Prog.run_bind, hres, hco, Prog.run_pure']

/-- What a reading consists of. -/
theorem readingP_some (coord : CoordProg) (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : OuterModel f.natDegree)
    {p : ℕ} {r : Reading f.natDegree} (h : (readingP coord f a M p).run O = some r) :
    r.p = p ∧ (resRoots f p).run O = some (r.m, r.R) ∧ (coord f a M p r.m r.R).run O = some r.ι ∧
      r.F = r.ι * frobPerm p r.m r.R * r.ι⁻¹ := by
  simp only [readingP, Prog.run_bind] at h
  rcases hres : (resRoots f p).run O with _ | ⟨m, R⟩
  · rw [hres] at h; simp at h
  · rw [hres] at h
    simp only [Prog.run_bind] at h
    rcases hco : (coord f a M p m R).run O with _ | ι
    · rw [hco] at h; simp at h
    · rw [hco] at h
      simp only [Prog.run_pure', Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, hco, rfl⟩

end GaloisGroups.E2E.NumberTheoryProg
