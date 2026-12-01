import GaloisGroups.E2E.OuterSubs.CoordBridge
import GaloisGroups.E2E.OuterSubs.SetBlocksDef
import GaloisGroups.E2E.Core.TupleOrb
import GaloisGroups.E2E.Geometry.CompLine
import Mathlib.Data.Finset.Sort

/-!
# Orbits on 3-subsets from orbits on ordered 3-tuples

`setBlocks3` forgets the order of an ordered triple, turning a partition of the injective
3-tuples into one of the 3-subsets. `setBlocks3_spec` shows that the `G`-orbit partition of the
tuples (`TupOK`) becomes the `G`-orbit partition of the subsets (`OrbitOK`), which is the input of
the line relation `lineB` of the public coordinatization.

Uncharged local steps of `setBlocks3`: one map over the `n (n-1) (n-2)` tuples and one dedup per
block; `O(n^3)` in time and memory.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

/-- The underlying set of an injective 3-tuple has three elements. -/
theorem tripleSet_card {n : ℕ} (x : Fin 3 ↪ Fin n) : (tripleSet x).card = 3 := by
  have h01 : x 0 ≠ x 1 := fun h => by simpa using x.injective h
  have h02 : x 0 ≠ x 2 := fun h => by simpa using x.injective h
  have h12 : x 1 ≠ x 2 := fun h => by simpa using x.injective h
  rw [tripleSet, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [h12]
  · simp [h01, h02]

/-- An ordering of a 3-subset. -/
noncomputable def tripleOfFinset {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 3) :
    Fin 3 ↪ Fin n where
  toFun i := (S.orderIsoOfFin hS i : Fin n)
  inj' i j h := by
    have h' : (S.orderIsoOfFin hS i : S) = (S.orderIsoOfFin hS j : S) := Subtype.ext h
    exact (S.orderIsoOfFin hS).injective h'

/-- The ordering of a 3-subset has that subset as its underlying set. -/
theorem tripleSet_tripleOfFinset {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 3) :
    tripleSet (tripleOfFinset S hS) = S := by
  ext a
  constructor
  · intro ha
    simp only [tripleSet, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact (S.orderIsoOfFin hS 0).2
    · exact (S.orderIsoOfFin hS 1).2
    · exact (S.orderIsoOfFin hS 2).2
  · intro ha
    obtain ⟨i, hi⟩ := (S.orderIsoOfFin hS).surjective ⟨a, ha⟩
    fin_cases i
    · have : a = (tripleOfFinset S hS) 0 := by
        simpa [tripleOfFinset] using (congrArg Subtype.val hi).symm
      rw [this]
      simp [tripleSet]
    · have : a = (tripleOfFinset S hS) 1 := by
        simpa [tripleOfFinset] using (congrArg Subtype.val hi).symm
      rw [this]
      simp [tripleSet]
    · have : a = (tripleOfFinset S hS) 2 := by
        simpa [tripleOfFinset] using (congrArg Subtype.val hi).symm
      rw [this]
      simp [tripleSet]

theorem setBlocks3_spec {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {out : List (List (Fin 3 ↪ Fin n))} (hout : TupOK 3 G out) :
    OrbitOK G (setBlocks3 out) := by
  constructor
  · intro B hB S hS
    obtain ⟨B0, -, rfl⟩ := List.mem_map.1 hB
    rw [setBlock3, List.mem_dedup] at hS
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hS
    exact tripleSet_card x
  · intro S T hS hT
    constructor
    · rintro ⟨B, hB, hSB, hTB⟩
      obtain ⟨B0, hB0, rfl⟩ := List.mem_map.1 hB
      rw [setBlock3, List.mem_dedup] at hSB hTB
      obtain ⟨x, hx, hxS⟩ := List.mem_map.1 hSB
      obtain ⟨y, hy, hyT⟩ := List.mem_map.1 hTB
      obtain ⟨π, hπG, hπxy⟩ := (hout.2 x y).1 ⟨B0, hB0, hx, hy⟩
      refine ⟨π, hπG, ?_⟩
      rw [← hxS, ← hyT, ← hπxy]
      exact map_tripleSet x π
    · rintro ⟨π, hπG, hST⟩
      set x := tripleOfFinset S hS with hxdef
      have hxS : tripleSet x = S := tripleSet_tripleOfFinset S hS
      set y := x.trans π.toEmbedding with hydef
      have hyT : tripleSet y = T := by
        have h2 : (tripleSet x).map π.toEmbedding = T := by rw [hxS, hST]
        rw [hydef]
        exact (map_tripleSet x π).symm.trans h2
      obtain ⟨B0, hB0, hxB, hyB⟩ := (hout.2 x y).2 ⟨π, hπG, rfl⟩
      refine ⟨setBlock3 B0, List.mem_map_of_mem hB0, ?_, ?_⟩
      · rw [← hxS]
        exact List.mem_dedup.2 (List.mem_map_of_mem (f := tripleSet) hxB)
      · rw [← hyT]
        exact List.mem_dedup.2 (List.mem_map_of_mem (f := tripleSet) hyB)

/-- **The line relation read from the tuple orbits is `lineRel`.** -/
theorem lineB_setBlocks3_iff {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {out : List (List (Fin 3 ↪ Fin n))} (hout : TupOK 3 G out) (x y z : Fin n) :
    lineB (setBlocks3 out) x y z = true ↔ lineRel G x y z :=
  lineB_iff (setBlocks3_spec hout) x y z

/-- **The computed line relation on the labelled roots is `lineRel (GalLab f ℓ)`.** -/
theorem lineB_tupleOrbP_iff {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (x y z : Fin f.natDegree) :
    lineB (setBlocks3 ((tupleOrbP f a 3).run O)) x y z = true ↔
      lineRel (GalLab f ℓ) x y z :=
  lineB_setBlocks3_iff (tupleOrb_spec hO hg 3) x y z

/-- **The residue 3-set partition is the `ρ`-preimage of the complex one.** If `ρ` carries every
residue tuple block into a complex one (`structureOKT`), then two 3-subsets lie in a common residue
block iff their images under `ρ` lie in a common complex block. -/
theorem setBlocks3_transport {n : ℕ} {out res : List (List (Fin 3 ↪ Fin n))} {ρ : Perm (Fin n)}
    (hρ : structureOKT 3 n out res ρ = true)
    (hres_cover : ∀ x : Fin 3 ↪ Fin n, ∃ B ∈ res, x ∈ B)
    (hout_ne : ∀ B ∈ out, B ≠ []) (hout_disj : BlocksDisjoint out) (hout_nodup : out.Nodup)
    (hlen : res.length = out.length) {S T : Finset (Fin n)} :
    ((∃ B ∈ setBlocks3 res, S ∈ B ∧ T ∈ B) ↔
      ∃ B ∈ setBlocks3 out, S.map ρ.toEmbedding ∈ B ∧ T.map ρ.toEmbedding ∈ B) := by
  classical
  obtain ⟨k, hk⟩ := exists_blkMap hρ
  have hk_bij := blkMap_bijective hk hres_cover hout_ne hout_disj hout_nodup hlen
  constructor
  · rintro ⟨B, hB, hSB, hTB⟩
    obtain ⟨B0, hB0, rfl⟩ := List.mem_map.1 hB
    rw [setBlock3, List.mem_dedup] at hSB hTB
    obtain ⟨x, hx, hxS⟩ := List.mem_map.1 hSB
    obtain ⟨y, hy, hyT⟩ := List.mem_map.1 hTB
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hB0
    have hx' : x ∈ res.get ⟨i, hi⟩ := by rw [List.get_eq_getElem, hie]; exact hx
    have hy' : y ∈ res.get ⟨i, hi⟩ := by rw [List.get_eq_getElem, hie]; exact hy
    refine ⟨setBlock3 (out.get (k ⟨i, hi⟩)),
      List.mem_map_of_mem (f := setBlock3) (List.get_mem ..), ?_, ?_⟩
    · rw [setBlock3, List.mem_dedup]
      exact List.mem_map.2
        ⟨x.trans ρ.toEmbedding, hk ⟨i, hi⟩ x hx', by rw [← map_tripleSet, hxS]⟩
    · rw [setBlock3, List.mem_dedup]
      exact List.mem_map.2
        ⟨y.trans ρ.toEmbedding, hk ⟨i, hi⟩ y hy', by rw [← map_tripleSet, hyT]⟩
  · rintro ⟨B, hB, hSB, hTB⟩
    obtain ⟨B0, hB0, rfl⟩ := List.mem_map.1 hB
    rw [setBlock3, List.mem_dedup] at hSB hTB
    obtain ⟨zS, hzS, hzSset⟩ := List.mem_map.1 hSB
    obtain ⟨zT, hzT, hzTset⟩ := List.mem_map.1 hTB
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hB0
    have hie' : out.get ⟨i, hi⟩ = B0 := by rw [List.get_eq_getElem]; exact hie
    have hzSi : zS ∈ out.get ⟨i, hi⟩ := by rw [hie']; exact hzS
    have hzTi : zT ∈ out.get ⟨i, hi⟩ := by rw [hie']; exact hzT
    obtain ⟨j, hj⟩ := hk_bij.2 ⟨i, hi⟩
    have key : ∀ z : Fin 3 ↪ Fin n, z ∈ out.get ⟨i, hi⟩ → z.trans ρ.symm ∈ res.get j := by
      intro z hz
      obtain ⟨B1, hB1, hu1⟩ := hres_cover (z.trans ρ.symm)
      obtain ⟨j1, hj1, hj1e⟩ := List.mem_iff_getElem.1 hB1
      have hu1' : z.trans ρ.symm ∈ res.get ⟨j1, hj1⟩ := by
        rw [List.get_eq_getElem, hj1e]; exact hu1
      have hk1 := hk ⟨j1, hj1⟩ _ hu1'
      have hcomp : (z.trans ρ.symm.toEmbedding).trans ρ.toEmbedding = z := by ext i; simp
      have hz1 : z ∈ out.get (k ⟨j1, hj1⟩) := by simpa [hcomp] using hk1
      have heq : out.get (k ⟨j1, hj1⟩) = out.get ⟨i, hi⟩ :=
        hout_disj _ (List.get_mem ..) _ (List.get_mem ..) z hz1 hz
      have hki : k ⟨j1, hj1⟩ = ⟨i, hi⟩ := hout_nodup.get_inj_iff.1 heq
      have hjj : (⟨j1, hj1⟩ : Fin res.length) = j := hk_bij.1 (by rw [hki, hj])
      rwa [hjj] at hu1'
    refine ⟨setBlock3 (res.get j), List.mem_map_of_mem (f := setBlock3) (List.get_mem ..),
      ?_, ?_⟩
    · rw [setBlock3, List.mem_dedup]
      exact List.mem_map.2
        ⟨zS.trans ρ.symm, key zS hzSi, by rw [← map_tripleSet, hzSset]; ext a; simp⟩
    · rw [setBlock3, List.mem_dedup]
      exact List.mem_map.2
        ⟨zT.trans ρ.symm, key zT hzTi, by rw [← map_tripleSet, hzTset]; ext a; simp⟩

end GaloisGroups.E2E.OuterSubs
