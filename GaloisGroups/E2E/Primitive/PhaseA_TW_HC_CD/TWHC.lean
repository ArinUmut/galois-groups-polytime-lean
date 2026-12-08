import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.PolySliceLift

/-!
# Twisted Wreath (`TW`) and Holomorph Compound (`HC`) Branches (`TWHC`)

Provides:
1. `iso_piBox_of_prime`: coordinate-wise decomposition of any graph isomorphism between two finite
   connected nontrivial prime Cartesian products `piBox F₁ ≃g piBox F₂`;
2. `findCartCandsP_complete_of_product_iso`: product-action completeness of `coarsenCartCandsP`
   (= `findCartCandsP`) preserving the coordinate bijection `(τ, ψ)` from `ι` to `cand.coord`;
3. `coordCompGroup_card_le_of_product_iso`: `|coordCompGroup cand (GalLab f ℓ) c₀| ≤ |prodCompGroup G' (τ c₀)|`;
4. `phaseATWHCProgWith`, `phaseATWHCProgWith_isTWBranchAlg`, `phaseATWHCProgWith_isHCBranchAlg`:
   unified `expC = 3, mMin = 2` wreath-lift branch covering all `TW` and `HC` primitive Galois groups
   (without QRH, using `cartPrime_of_tw_hc` and `card_holomorphPerm_lt_cube`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

open Equiv Polynomial GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

section PiBoxIso

theorem isPrimeGraph_of_iso {V W : Type} {F : SimpleGraph V} {G : SimpleGraph W}
    (hF : GaloisGroups.IsPrimeGraph F) (e : F ≃g G) : GaloisGroups.IsPrimeGraph G := by
  obtain ⟨hconn, hnt, hprim⟩ := hF
  refine ⟨?_, ?_, fun A B G₁ G₂ hA hB => ?_⟩
  · obtain ⟨v₀⟩ := hconn.nonempty
    have : Nonempty W := ⟨e v₀⟩
    refine ⟨fun w₁ w₂ => ?_⟩
    obtain ⟨wk⟩ := hconn.preconnected (e.symm w₁) (e.symm w₂)
    have wk' := wk.map ⟨e, fun {a b} hab => (e.map_adj_iff).2 hab⟩
    simpa using wk'.reachable
  · obtain ⟨v₁, v₂, hne⟩ := hnt.exists_pair_ne
    exact ⟨⟨e v₁, e v₂, fun h => hne (e.injective h)⟩⟩
  · exact ⟨fun iso => (hprim A B G₁ G₂ hA hB).false (e.trans iso)⟩

private theorem piBox_card_ne_one_of_pos {s : ℕ} (hs : 0 < s)
    {V : Fin s → Type} [∀ i, Fintype (V i)] (hnt : ∀ i, Nontrivial (V i)) :
    1 < Fintype.card (∀ i, V i) := by
  let i₀ : Fin s := ⟨0, hs⟩
  obtain ⟨a, b, hab⟩ := (hnt i₀).exists_pair_ne
  classical
  let f₀ : ∀ i, V i := fun i => if h : i = i₀ then h ▸ a else (hnt i).to_nonempty.some
  let f₁ : ∀ i, V i := fun i => if h : i = i₀ then h ▸ b else (hnt i).to_nonempty.some
  have hne : f₀ ≠ f₁ := fun h => by
    have h0 := congrFun h i₀
    simp [f₀, f₁] at h0
    exact hab h0
  exact Fintype.one_lt_card_iff.2 ⟨f₀, f₁, hne⟩

/-- Any graph isomorphism `φ : piBox F₁ ≃g piBox F₂` between two finite connected nontrivial prime
Cartesian product graphs decomposes into a coordinate bijection `τ : Fin s₁ ≃ Fin s₂` and
factor graph isomorphisms `ψ c : F₁ c ≃g F₂ (τ c)` satisfying `φ z (τ c) = ψ c (z c)`. -/
theorem iso_piBox_of_prime {s₁ s₂ : ℕ}
    {V₁ : Fin s₁ → Type} [∀ i, Fintype (V₁ i)] [∀ i, DecidableEq (V₁ i)]
    {V₂ : Fin s₂ → Type} [∀ j, Fintype (V₂ j)] [∀ j, DecidableEq (V₂ j)]
    (F₁ : ∀ i, SimpleGraph (V₁ i)) (F₂ : ∀ j, SimpleGraph (V₂ j))
    (hprime₁ : ∀ i, GaloisGroups.IsPrimeGraph (F₁ i))
    (hprime₂ : ∀ j, GaloisGroups.IsPrimeGraph (F₂ j))
    (φ : piBox F₁ ≃g piBox F₂) :
    ∃ (τ : Fin s₁ ≃ Fin s₂) (ψ : ∀ c : Fin s₁, F₁ c ≃g F₂ (τ c)),
      ∀ z c, φ z (τ c) = ψ c (z c) := by
  classical
  have hnt₁ : ∀ i, Nontrivial (V₁ i) := fun i => (hprime₁ i).2.1
  have hnt₂ : ∀ j, Nontrivial (V₂ j) := fun j => (hprime₂ j).2.1
  by_cases hs1 : s₁ = 0
  · subst hs1
    have hs2 : s₂ = 0 := by
      by_contra h2
      have hcard := Fintype.card_congr φ.toEquiv
      have hc1 : Fintype.card (∀ i : Fin 0, V₁ i) = 1 := by simp
      have hc2 := piBox_card_ne_one_of_pos (Nat.pos_of_ne_zero h2) hnt₂
      omega
    subst hs2
    exact ⟨Equiv.equivOfIsEmpty _ _, fun c => Fin.elim0 c, fun _ c => Fin.elim0 c⟩
  · have hpos1 : 0 < s₁ := Nat.pos_of_ne_zero hs1
    have hpos2 : 0 < s₂ := by
      by_contra h2
      have hs2 : s₂ = 0 := by omega
      subst hs2
      have hcard := Fintype.card_congr φ.toEquiv
      have hc2 : Fintype.card (∀ j : Fin 0, V₂ j) = 1 := by simp
      have hc1 := piBox_card_ne_one_of_pos hpos1 hnt₁
      omega
    have hconn₁ : ∀ i, (F₁ i).Connected := fun i => (hprime₁ i).1
    have hconn₂ : ∀ j, (F₂ j).Connected := fun j => (hprime₂ j).1
    have hpi₁ : (piBox F₁).Connected := piBox_connected F₁ hconn₁
    have hpi₂ : (piBox F₂).Connected := piBox_connected F₂ hconn₂
    have hex_nbr₁ : ∀ (c : Fin s₁) (u : V₁ c), ∃ v : V₁ c, (F₁ c).Adj u v := by
      intro c u
      have : Nontrivial (V₁ c) := hnt₁ c
      obtain ⟨w, hw⟩ := exists_ne u
      obtain ⟨p⟩ := (hconn₁ c).preconnected u w
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ v _ huv _ => exact ⟨v, huv⟩
    have hex_nbr₂ : ∀ (d : Fin s₂) (u : V₂ d), ∃ v : V₂ d, (F₂ d).Adj u v := by
      intro d u
      have : Nontrivial (V₂ d) := hnt₂ d
      obtain ⟨w, hw⟩ := exists_ne u
      obtain ⟨p⟩ := (hconn₂ d).preconnected u w
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ v _ huv _ => exact ⟨v, huv⟩
    obtain ⟨x₀⟩ := hpi₁.nonempty
    let adjAt₁ : (∀ i, V₁ i) → Fin s₁ → ∀ i, V₁ i := fun x c =>
      Function.update x c (hex_nbr₁ c (x c)).choose
    have hadjAt₁ : ∀ x c, (piBox F₁).Adj x (adjAt₁ x c) := fun x c => by
      simpa [adjAt₁] using piBox_update_adj F₁ x c (hex_nbr₁ c (x c)).choose_spec
    have hadjAt₁_coord : ∀ x c, edgeCoord F₁ (hadjAt₁ x c) = c := fun x c =>
      edgeCoord_eq_of F₁ (hadjAt₁ x c) (by simpa [adjAt₁] using (hex_nbr₁ c (x c)).choose_spec)
    let adjAt₂ : (∀ j, V₂ j) → Fin s₂ → ∀ j, V₂ j := fun y d =>
      Function.update y d (hex_nbr₂ d (y d)).choose
    have hadjAt₂ : ∀ y d, (piBox F₂).Adj y (adjAt₂ y d) := fun y d => by
      simpa [adjAt₂] using piBox_update_adj F₂ y d (hex_nbr₂ d (y d)).choose_spec
    have hadjAt₂_coord : ∀ y d, edgeCoord F₂ (hadjAt₂ y d) = d := fun y d =>
      edgeCoord_eq_of F₂ (hadjAt₂ y d) (by simpa [adjAt₂] using (hex_nbr₂ d (y d)).choose_spec)
    have hphi_adj : ∀ {x y}, (piBox F₁).Adj x y → (piBox F₂).Adj (φ x) (φ y) :=
      fun h => (φ.map_adj_iff).2 h
    have hphiInv_adj : ∀ {x y}, (piBox F₂).Adj x y → (piBox F₁).Adj (φ.symm x) (φ.symm y) :=
      fun h => (φ.symm.map_adj_iff).2 h
    let τAt : (∀ i, V₁ i) → Fin s₁ → Fin s₂ := fun x c =>
      edgeCoord F₂ (hphi_adj (hadjAt₁ x c))
    have htau_edge : ∀ x y (hxy : (piBox F₁).Adj x y),
        edgeCoord F₂ (hphi_adj hxy) = τAt x (edgeCoord F₁ hxy) := by
      intro x y hxy
      set c := edgeCoord F₁ hxy
      have hrel : ProdRel (piBox F₁) (x, y) (x, adjAt₁ x c) :=
        (prodRel_piBox_iff F₁ hprime₁ hxy (hadjAt₁ x c)).2 (hadjAt₁_coord x c).symm
      exact prodRel_piBox_coord_eq F₂ hprime₂ (iso_prodRel_map φ hrel) (hphi_adj hxy)
        (hphi_adj (hadjAt₁ x c))
    have htau_adj : ∀ {x y : ∀ i, V₁ i}, (piBox F₁).Adj x y → ∀ c, τAt x c = τAt y c := by
      intro x y hxy c
      set d := edgeCoord F₁ hxy
      by_cases hcd : c = d
      · have hrel1 : ProdRel (piBox F₁) (x, adjAt₁ x c) (x, y) :=
          (prodRel_piBox_iff F₁ hprime₁ (hadjAt₁ x c) hxy).2 ((hadjAt₁_coord x c).trans hcd)
        have hrel2 : ProdRel (piBox F₁) (x, y) (y, x) :=
          Relation.EqvGen.rel _ _ (Or.inl ⟨hxy, rfl⟩)
        have hrel3 : ProdRel (piBox F₁) (y, x) (y, adjAt₁ y c) :=
          (prodRel_piBox_iff F₁ hprime₁ hxy.symm (hadjAt₁ y c)).2
            ((edgeCoord_symm F₁ hxy).trans (hcd.symm.trans (hadjAt₁_coord y c).symm))
        have hrel := Relation.EqvGen.trans _ _ _ hrel1 (Relation.EqvGen.trans _ _ _ hrel2 hrel3)
        exact prodRel_piBox_coord_eq F₂ hprime₂ (iso_prodRel_map φ hrel)
          (hphi_adj (hadjAt₁ x c)) (hphi_adj (hadjAt₁ y c))
      · have hrel1 : ProdRel (piBox F₁) (x, adjAt₁ x c) (y, adjAt₁ y c) :=
          (prodRel_piBox_iff F₁ hprime₁ (hadjAt₁ x c) (hadjAt₁ y c)).2
            ((hadjAt₁_coord x c).trans (hadjAt₁_coord y c).symm)
        exact prodRel_piBox_coord_eq F₂ hprime₂ (iso_prodRel_map φ hrel1)
          (hphi_adj (hadjAt₁ x c)) (hphi_adj (hadjAt₁ y c))
    have htau_const : ∀ x c, τAt x c = τAt x₀ c := by
      intro x c
      obtain ⟨w⟩ := hpi₁.preconnected x x₀
      induction w with
      | nil => rfl
      | @cons a b _ hab _ ih => exact (htau_adj hab c).trans ih
    let τFun : Fin s₁ → Fin s₂ := fun c => τAt x₀ c
    have hphi_coord : ∀ {x y} (hxy : (piBox F₁).Adj x y),
        edgeCoord F₂ (hphi_adj hxy) = τFun (edgeCoord F₁ hxy) := by
      intro x y hxy
      rw [htau_edge x y hxy, htau_const]
    let τAtInv : (∀ j, V₂ j) → Fin s₂ → Fin s₁ := fun y d =>
      edgeCoord F₁ (hphiInv_adj (hadjAt₂ y d))
    have htauInv_edge : ∀ x y (hxy : (piBox F₂).Adj x y),
        edgeCoord F₁ (hphiInv_adj hxy) = τAtInv x (edgeCoord F₂ hxy) := by
      intro x y hxy
      set d := edgeCoord F₂ hxy
      have hrel : ProdRel (piBox F₂) (x, y) (x, adjAt₂ x d) :=
        (prodRel_piBox_iff F₂ hprime₂ hxy (hadjAt₂ x d)).2 (hadjAt₂_coord x d).symm
      exact prodRel_piBox_coord_eq F₁ hprime₁ (iso_prodRel_map φ.symm hrel)
        (hphiInv_adj hxy) (hphiInv_adj (hadjAt₂ x d))
    have htauInv_adj : ∀ {x y : ∀ j, V₂ j}, (piBox F₂).Adj x y → ∀ d, τAtInv x d = τAtInv y d := by
      intro x y hxy d
      set e := edgeCoord F₂ hxy
      by_cases hde : d = e
      · have hrel1 : ProdRel (piBox F₂) (x, adjAt₂ x d) (x, y) :=
          (prodRel_piBox_iff F₂ hprime₂ (hadjAt₂ x d) hxy).2 ((hadjAt₂_coord x d).trans hde)
        have hrel2 : ProdRel (piBox F₂) (x, y) (y, x) :=
          Relation.EqvGen.rel _ _ (Or.inl ⟨hxy, rfl⟩)
        have hrel3 : ProdRel (piBox F₂) (y, x) (y, adjAt₂ y d) :=
          (prodRel_piBox_iff F₂ hprime₂ hxy.symm (hadjAt₂ y d)).2
            ((edgeCoord_symm F₂ hxy).trans (hde.symm.trans (hadjAt₂_coord y d).symm))
        have hrel := Relation.EqvGen.trans _ _ _ hrel1 (Relation.EqvGen.trans _ _ _ hrel2 hrel3)
        exact prodRel_piBox_coord_eq F₁ hprime₁ (iso_prodRel_map φ.symm hrel)
          (hphiInv_adj (hadjAt₂ x d)) (hphiInv_adj (hadjAt₂ y d))
      · have hrel1 : ProdRel (piBox F₂) (x, adjAt₂ x d) (y, adjAt₂ y d) :=
          (prodRel_piBox_iff F₂ hprime₂ (hadjAt₂ x d) (hadjAt₂ y d)).2
            ((hadjAt₂_coord x d).trans (hadjAt₂_coord y d).symm)
        exact prodRel_piBox_coord_eq F₁ hprime₁ (iso_prodRel_map φ.symm hrel1)
          (hphiInv_adj (hadjAt₂ x d)) (hphiInv_adj (hadjAt₂ y d))
    have htauInv_const : ∀ y d, τAtInv y d = τAtInv (φ x₀) d := by
      have key : ∀ {x y : ∀ j, V₂ j}, (piBox F₂).Reachable x y → ∀ d, τAtInv x d = τAtInv y d := by
        intro x y ⟨w⟩ d
        induction w with
        | nil => rfl
        | @cons a b _ hab _ ih => exact (htauInv_adj hab d).trans ih
      intro y d
      exact key (hpi₂.preconnected y (φ x₀)) d
    let τInvFun : Fin s₂ → Fin s₁ := fun d => τAtInv (φ x₀) d
    have hleft_inv : ∀ c : Fin s₁, τInvFun (τFun c) = c := by
      intro c
      have h1 := htauInv_edge (φ x₀) (φ (adjAt₁ x₀ c)) (hphi_adj (hadjAt₁ x₀ c))
      have h2 := hphi_coord (hadjAt₁ x₀ c)
      rw [hadjAt₁_coord x₀ c] at h2
      rw [h2] at h1
      have h3 : edgeCoord F₁ (hphiInv_adj (hphi_adj (hadjAt₁ x₀ c))) = c := by
        apply edgeCoord_eq_of F₁
        have h4 := edgeCoord_adj F₁ (hadjAt₁ x₀ c)
        rw [hadjAt₁_coord x₀ c] at h4
        simpa only [φ.symm_apply_apply] using h4
      rw [h3] at h1
      exact h1.symm
    have hright_inv : ∀ d : Fin s₂, τFun (τInvFun d) = d := by
      intro d
      have hadj_sym : (piBox F₁).Adj (φ.symm (φ x₀)) (φ.symm (adjAt₂ (φ x₀) d)) :=
        hphiInv_adj (hadjAt₂ (φ x₀) d)
      have h1 := hphi_coord hadj_sym
      have h2 := htauInv_edge (φ x₀) (adjAt₂ (φ x₀) d) (hadjAt₂ (φ x₀) d)
      rw [hadjAt₂_coord (φ x₀) d] at h2
      rw [h2] at h1
      have h3 : edgeCoord F₂ (hphi_adj hadj_sym) = d := by
        apply edgeCoord_eq_of F₂
        have h4 := edgeCoord_adj F₂ (hadjAt₂ (φ x₀) d)
        rw [hadjAt₂_coord (φ x₀) d] at h4
        simpa only [φ.apply_symm_apply] using h4
      rw [h3] at h1
      exact h1.symm
    let τ : Fin s₁ ≃ Fin s₂ := ⟨τFun, τInvFun, hleft_inv, hright_inv⟩
    have hcoord_dep : ∀ (x y : ∀ i, V₁ i) (c : Fin s₁), x c = y c → φ x (τ c) = φ y (τ c) := by
      intro x y c hxyc
      suffices key : ∀ S : Finset (Fin s₁), c ∉ S →
          φ x (τ c) = φ (fun k => if k ∈ S then y k else x k) (τ c) by
        have hfin := key (Finset.univ \ {c}) (by simp)
        convert hfin using 2
        funext k
        by_cases hkc : k = c
        · subst hkc; simp [hxyc]
        · simp [hkc]
      intro S hcS
      induction S using Finset.induction_on with
      | empty => rfl
      | insert d S hdS ih =>
        have hcd : d ≠ c := fun e => hcS (e ▸ Finset.mem_insert_self d S)
        have hcS' : c ∉ S := fun h => hcS (Finset.mem_insert_of_mem h)
        rw [ih hcS']
        let xS : ∀ k, V₁ k := fun k => if k ∈ S then y k else x k
        obtain ⟨p⟩ := (hconn₁ d).preconnected (xS d) (y d)
        have hwalk : ∀ {u v : V₁ d}, (F₁ d).Walk u v →
            φ (Function.update xS d u) (τ c) = φ (Function.update xS d v) (τ c) := by
          intro u v q
          induction q with
          | nil => rfl
          | @cons u w v huw _ ihq =>
            have hstep : (piBox F₁).Adj (Function.update xS d u) (Function.update xS d w) :=
              piBox_update_adj F₁ xS d huw
            have hco : edgeCoord F₁ hstep = d :=
              edgeCoord_eq_of F₁ hstep (by simpa using huw)
            have hco_phi : edgeCoord F₂ (hphi_adj hstep) = τ d := by
              rw [hphi_coord hstep, hco]; rfl
            have htau_ne : τ c ≠ τ d := τ.injective.ne hcd.symm
            have heq := edgeCoord_eq F₂ (hphi_adj hstep) (by rw [hco_phi]; exact htau_ne)
            exact heq.trans ihq
        have h_u : Function.update xS d (xS d) = xS := Function.update_eq_self d xS
        have h_v : Function.update xS d (y d) = fun k => if k ∈ insert d S then y k else x k := by
          funext k
          by_cases hkd : k = d
          · subst hkd; simp
          · simp [hkd, xS]
        have hw := hwalk p
        rw [h_u, h_v] at hw
        exact hw
    have hcoord_dep_inv : ∀ (x y : ∀ j, V₂ j) (c : Fin s₁),
        x (τ c) = y (τ c) → φ.symm x c = φ.symm y c := by
      intro x y c hxyc
      suffices key : ∀ S : Finset (Fin s₂), (τ c) ∉ S →
          φ.symm x c = φ.symm (fun k => if k ∈ S then y k else x k) c by
        have hfin := key (Finset.univ \ {τ c}) (by simp)
        convert hfin using 2
        funext k
        by_cases hkc : k = τ c
        · subst hkc; simp [hxyc]
        · simp [hkc]
      intro S hcS
      induction S using Finset.induction_on with
      | empty => rfl
      | insert d S hdS ih =>
        have hcd : d ≠ τ c := fun e => hcS (e ▸ Finset.mem_insert_self d S)
        have hcS' : (τ c) ∉ S := fun h => hcS (Finset.mem_insert_of_mem h)
        rw [ih hcS']
        let xS : ∀ k, V₂ k := fun k => if k ∈ S then y k else x k
        obtain ⟨p⟩ := (hconn₂ d).preconnected (xS d) (y d)
        have hwalk : ∀ {u v : V₂ d}, (F₂ d).Walk u v →
            φ.symm (Function.update xS d u) c = φ.symm (Function.update xS d v) c := by
          intro u v q
          induction q with
          | nil => rfl
          | @cons u w v huw _ ihq =>
            have hstep : (piBox F₂).Adj (Function.update xS d u) (Function.update xS d w) :=
              piBox_update_adj F₂ xS d huw
            have hco : edgeCoord F₂ hstep = d :=
              edgeCoord_eq_of F₂ hstep (by simpa using huw)
            have hco_phi : edgeCoord F₁ (hphiInv_adj hstep) = τ.symm d := by
              rw [htauInv_edge _ _ hstep, htauInv_const, hco]; rfl
            have htau_ne : c ≠ τ.symm d := fun e => hcd (by rw [e, τ.apply_symm_apply])
            have heq := edgeCoord_eq F₁ (hphiInv_adj hstep)
              (by rw [hco_phi]; exact htau_ne)
            exact heq.trans ihq
        have h_u : Function.update xS d (xS d) = xS := Function.update_eq_self d xS
        have h_v : Function.update xS d (y d) = fun k => if k ∈ insert d S then y k else x k := by
          funext k
          by_cases hkd : k = d
          · subst hkd; simp
          · simp [hkd, xS]
        have hw := hwalk p
        rw [h_u, h_v] at hw
        exact hw
    let ψ : ∀ c : Fin s₁, F₁ c ≃g F₂ (τ c) := fun c =>
      { toFun := fun u => φ (Function.update x₀ c u) (τ c)
        invFun := fun v => φ.symm (Function.update (φ x₀) (τ c) v) c
        left_inv := fun u => by
          dsimp only
          have h := hcoord_dep_inv
            (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c u) (τ c)))
            (φ (Function.update x₀ c u)) c (by simp)
          rw [h, φ.symm_apply_apply, Function.update_self]
        right_inv := fun v => by
          dsimp only
          have h := hcoord_dep
            (Function.update x₀ c (φ.symm (Function.update (φ x₀) (τ c) v) c))
            (φ.symm (Function.update (φ x₀) (τ c) v)) c (by simp)
          rw [h, φ.apply_symm_apply, Function.update_self]
        map_rel_iff' := fun {u v} => by
          constructor
          · intro hadj
            have hstep : (piBox F₂).Adj
                (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c u) (τ c)))
                (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c v) (τ c))) :=
              piBox_update_adj F₂ (φ x₀) (τ c) hadj
            have hco : edgeCoord F₂ hstep = τ c := edgeCoord_eq_of F₂ hstep (by simpa using hadj)
            have hco_inv : edgeCoord F₁ (hphiInv_adj hstep) = c := by
              rw [htauInv_edge _ _ hstep, htauInv_const, hco]
              exact τ.left_inv c
            have hadj_c := edgeCoord_adj F₁ (hphiInv_adj hstep)
            rw [hco_inv] at hadj_c
            have hu1 := hcoord_dep_inv
              (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c u) (τ c)))
              (φ (Function.update x₀ c u)) c (by simp)
            have hv1 := hcoord_dep_inv
              (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c v) (τ c)))
              (φ (Function.update x₀ c v)) c (by simp)
            rw [hu1, hv1, φ.symm_apply_apply, φ.symm_apply_apply,
              Function.update_self, Function.update_self] at hadj_c
            exact hadj_c
          · intro hadj
            have hstep : (piBox F₁).Adj (Function.update x₀ c u) (Function.update x₀ c v) :=
              piBox_update_adj F₁ x₀ c hadj
            have hco : edgeCoord F₁ hstep = c := edgeCoord_eq_of F₁ hstep (by simpa using hadj)
            have hco_phi : edgeCoord F₂ (hphi_adj hstep) = τ c := by
              rw [hphi_coord hstep, hco]; rfl
            have hadj_tc := edgeCoord_adj F₂ (hphi_adj hstep)
            rw [hco_phi] at hadj_tc
            exact hadj_tc }
    refine ⟨τ, ψ, fun z c => ?_⟩
    exact hcoord_dep z (Function.update x₀ c (z c)) c (by simp)

end PiBoxIso

section ProductCandIso

private theorem isPretransitive_prodComp_of_base {Δ : Type} [Fintype Δ] {l : ℕ}
    {G' : Subgroup (Perm (Fin l → Δ))} {K : Subgroup (Perm Δ)}
    (hK : MulAction.IsPretransitive K Δ) (hbase : baseGroup K l ≤ G') (c : Fin l)
    (a b : Δ) : ∃ h ∈ prodCompGroup G' c, h a = b := by
  classical
  obtain ⟨k, hk⟩ := hK.exists_smul_eq a b
  let f : Fin l → Perm Δ := Function.update 1 c k.1
  have hf_mem : f ∈ Subgroup.pi Set.univ fun _ => K := fun i _ => by
    by_cases hi : i = c
    · subst hi; simp [f]
    · simp [f, hi]
  have hg_mem : baseHom Δ l f ∈ G' := hbase (Subgroup.mem_map.2 ⟨f, hf_mem, rfl⟩)
  refine ⟨k.1, ⟨baseHom Δ l f, hg_mem, 1, f, fun z i => ?_, rfl, by simp [f]⟩, hk⟩
  simp [baseHom]

/-- Complete `coarsenCartCandsP` (= `findCartCandsP`) with an explicit coordinate-matching
bijection `(τ, ψ)` between `cand.coord` and `ι`. -/
theorem findCartCandsP_complete_of_product_iso {O : GOracle} (hO : Level0Spec O)
    (hfhs : FHSSpec O) (hSab : SabidussiUnique)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {mMin l : ℕ} (hl : 2 ≤ l)
    {Δ : Type} [Fintype Δ] [DecidableEq Δ] (hm : max mMin 2 ≤ Fintype.card Δ)
    (ι : Fin f.natDegree ≃ (Fin l → Δ)) {K : Subgroup (Perm Δ)}
    (hK : MulAction.IsPretransitive K Δ)
    (hbase : baseGroup K l ≤ Subgroup.map ι.permCongrHom.toMonoidHom (GalLab f ℓ))
    (hle : Subgroup.map ι.permCongrHom.toMonoidHom (GalLab f ℓ) ≤ wreathProd Δ l)
    (htop : ∀ i j : Fin l, ∃ g ∈ Subgroup.map ι.permCongrHom.toMonoidHom (GalLab f ℓ),
      ∃ (τ : Perm (Fin l)) (σ : Fin l → Perm Δ), (∀ z k, g z (τ k) = σ k (z k)) ∧ τ i = j)
    (hprime : ∀ (c : Fin l) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
      GaloisGroups.E2E.IsPrimeGraph
        (symOrbGraph (prodCompGroup (Subgroup.map ι.permCongrHom.toMonoidHom (GalLab f ℓ)) c) x₀ y₀ hne)) :
    ∃ cand ∈ (coarsenCartCandsP f a mMin).run O,
      cand.l = l ∧ cand.m = Fintype.card Δ ∧
      ∃ (τ : Fin cand.l ≃ Fin l) (ψ : ∀ c : Fin cand.l, Fin cand.m ≃ Δ),
        ∀ (u : Fin f.natDegree) (c : Fin cand.l), ι u (τ c) = ψ c (cand.coord u c) := by
  classical
  let G' := Subgroup.map ι.permCongrHom.toMonoidHom (GalLab f ℓ)
  have hntΔ : Nontrivial Δ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨δ₀, δ₁, hδ⟩ := hntΔ.exists_pair_ne
  let c₀ : Fin l := ⟨0, by omega⟩
  let z₀ : Fin l → Δ := fun _ => δ₀
  let z₁ : Fin l → Δ := Function.update z₀ c₀ δ₁
  have hz_ne : z₀ ≠ z₁ := fun h => hδ (by simpa [z₀, z₁] using congrFun h c₀)
  let x₀ : Fin 2 ↪ Fin f.natDegree :=
    ⟨fun i => if i = 0 then ι.symm z₀ else ι.symm z₁, fun i j hij => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (ι.symm.injective hij) hz_ne
      · exact absurd (ι.symm.injective hij.symm) hz_ne
      · rfl⟩
  have hgc : ∀ c : Fin l, ∃ g ∈ G', ∃ (τ : Perm (Fin l)) (σ : Fin l → Perm Δ),
      (∀ z k, g z (τ k) = σ k (z k)) ∧ τ c₀ = c := fun c => htop c₀ c
  choose gc hgc_mem τc σc hgc_eq hτc using hgc
  let a_c : Fin l → Δ := fun c => gc c z₀ c
  let b_c : Fin l → Δ := fun c => gc c z₁ c
  have hab_ne : ∀ c : Fin l, a_c c ≠ b_c c := fun c h => by
    rw [show a_c c = gc c z₀ (τc c c₀) by rw [hτc c], show b_c c = gc c z₁ (τc c c₀) by rw [hτc c]] at h
    rw [hgc_eq c z₀ c₀, hgc_eq c z₁ c₀] at h
    exact hδ (by simpa [z₀, z₁] using (σc c c₀).injective h)
  let FΔ : Fin l → SimpleGraph Δ := fun c => symOrbGraph (prodCompGroup G' c) (a_c c) (b_c c) (hab_ne c)
  have hinv_gc : ∀ (c : Fin l) (w : Fin l → Δ) (j : Fin l),
      (gc c)⁻¹ w j = (σc c j)⁻¹ (w (τc c j)) := by
    intro c w j
    apply (σc c j).injective
    rw [← hgc_eq c ((gc c)⁻¹ w) j]
    simp
  have eOrb_adj : ∀ u v : Fin f.natDegree,
      (orbGraph (GalLab f ℓ) x₀).Adj u v ↔ (piBox FΔ).Adj (ι u) (ι v) := by
    intro u v
    constructor
    · suffices key : ∀ u v : Fin f.natDegree,
          (∃ π ∈ GalLab f ℓ, π (x₀ 0) = u ∧ π (x₀ 1) = v) → (piBox FΔ).Adj (ι u) (ι v) by
        rintro (h | h)
        · exact key u v h
        · exact (key v u h).symm
      intro u v ⟨π, hπG, hu, hv⟩
      rw [← hu, ← hv]
      let g : Perm (Fin l → Δ) := ι.permCongr π
      have hgG : g ∈ G' := ⟨π, hπG, rfl⟩
      obtain ⟨τ, σ, -, hgf⟩ := hle hgG
      have hgu0 : ι (π (x₀ 0)) = g z₀ := by
        change ι (π (ι.symm z₀)) = ι.permCongr π z₀; simp [Equiv.permCongr_apply]
      have hgu1 : ι (π (x₀ 1)) = g z₁ := by
        change ι (π (ι.symm z₁)) = ι.permCongr π z₁; simp [Equiv.permCongr_apply]
      rw [hgu0, hgu1]
      let c := τ c₀
      let g₁ : Perm (Fin l → Δ) := g * (gc c)⁻¹
      let τ₁ : Perm (Fin l) := τ * (τc c)⁻¹
      let σ₁ : Fin l → Perm Δ := fun k => σ ((τc c)⁻¹ k) * (σc c ((τc c)⁻¹ k))⁻¹
      have hg₁_mem : g₁ ∈ G' := G'.mul_mem hgG (G'.inv_mem (hgc_mem c))
      have hg₁_eq : ∀ z k, g₁ z (τ₁ k) = σ₁ k (z k) := by
        intro z k
        change g ((gc c)⁻¹ z) (τ ((τc c)⁻¹ k)) = σ ((τc c)⁻¹ k) ((σc c ((τc c)⁻¹ k))⁻¹ (z k))
        rw [hgf ((gc c)⁻¹ z) ((τc c)⁻¹ k), hinv_gc c z ((τc c)⁻¹ k)]
        simp
      have hτ₁c : τ₁ c = c := by
        change τ ((τc c)⁻¹ c) = c
        have hτc_inv : (τc c)⁻¹ c = c₀ := (τc c).symm_apply_eq.2 (hτc c).symm
        rw [hτc_inv]
      have hσ₁_mem : σ₁ c ∈ prodCompGroup G' c := ⟨g₁, hg₁_mem, τ₁, σ₁, hg₁_eq, hτ₁c, rfl⟩
      have ha_eval : σ₁ c (a_c c) = g z₀ c := by
        have h1 := hg₁_eq (gc c z₀) c
        rw [hτ₁c] at h1
        rw [← h1]
        simp [g₁, Perm.mul_apply]
      have hb_eval : σ₁ c (b_c c) = g z₁ c := by
        have h1 := hg₁_eq (gc c z₁) c
        rw [hτ₁c] at h1
        rw [← h1]
        simp [g₁, Perm.mul_apply]
      refine ⟨c, Or.inl ⟨σ₁ c, hσ₁_mem, ha_eval, hb_eval⟩, fun d hdc => ?_⟩
      have htd : τ.symm d ≠ c₀ := fun h => hdc (by rw [← τ.apply_symm_apply d, h])
      have h0 := hgf z₀ (τ.symm d)
      have h1 := hgf z₁ (τ.symm d)
      rw [Equiv.apply_symm_apply] at h0 h1
      rw [h0, h1]
      congr 1
      simp [z₀, z₁, Function.update_of_ne htd]
    · have edge_bwd : ∀ {x y : Fin l → Δ} {c : Fin l},
          (∃ h ∈ prodCompGroup G' c, h (a_c c) = x c ∧ h (b_c c) = y c) →
          (∀ d, d ≠ c → x d = y d) →
          ∃ π ∈ GalLab f ℓ, π (x₀ 0) = ι.symm x ∧ π (x₀ 1) = ι.symm y := by
        intro x y c ⟨h, ⟨gh, hgh_mem, τh, σh, hgh_eq, hτhc, hσhc⟩, ha_eq, hb_eq⟩ hrest
        rw [← hσhc] at ha_eq hb_eq
        let g₁ : Perm (Fin l → Δ) := gh * gc c
        have hg₁_mem : g₁ ∈ G' := G'.mul_mem hgh_mem (hgc_mem c)
        let τ₁ : Perm (Fin l) := τh * τc c
        let σ₁ : Fin l → Perm Δ := fun k => σh (τc c k) * σc c k
        have hg₁_eq : ∀ z k, g₁ z (τ₁ k) = σ₁ k (z k) := productForm_mul hgh_eq (hgc_eq c)
        have hτ₁c0 : τ₁ c₀ = c := by
          change τh (τc c c₀) = c; rw [hτc c, hτhc]
        have hg₁_z0c : g₁ z₀ c = x c := by
          have h1 := hgh_eq (gc c z₀) c
          rw [hτhc] at h1
          exact h1.trans ha_eq
        have hg₁_z1c : g₁ z₁ c = y c := by
          have h1 := hgh_eq (gc c z₁) c
          rw [hτhc] at h1
          exact h1.trans hb_eq
        have hg₁_off : ∀ d, d ≠ c → g₁ z₀ d = g₁ z₁ d := by
          intro d hdc
          have htd : τ₁.symm d ≠ c₀ := fun h => hdc (by rw [← hτ₁c0, ← h, Equiv.apply_symm_apply])
          have h0 := hg₁_eq z₀ (τ₁.symm d)
          have h1 := hg₁_eq z₁ (τ₁.symm d)
          rw [Equiv.apply_symm_apply] at h0 h1
          rw [h0, h1]
          congr 1
          simp [z₀, z₁, Function.update_of_ne htd]
        let chooseK : Fin l → K := fun d =>
          if d = c then 1 else (hK.exists_smul_eq (g₁ z₀ d) (x d)).choose
        let fK : Fin l → Perm Δ := fun d => (chooseK d : Perm Δ)
        let b : Perm (Fin l → Δ) := baseHom Δ l fK
        have hb_mem : b ∈ G' := hbase (Subgroup.mem_map.2 ⟨fK, fun d _ => (chooseK d).2, rfl⟩)
        let g : Perm (Fin l → Δ) := b * g₁
        have hg_mem : g ∈ G' := G'.mul_mem hb_mem hg₁_mem
        have hg_z0 : g z₀ = x := by
          funext d
          change baseHom Δ l fK (g₁ z₀) d = x d
          simp only [baseHom]
          by_cases hdc : d = c
          · subst hdc; simp [fK, chooseK, hg₁_z0c]
          · have hspec := (hK.exists_smul_eq (g₁ z₀ d) (x d)).choose_spec
            change (chooseK d : Perm Δ) (g₁ z₀ d) = x d
            dsimp only [chooseK]
            rw [ite_eq_right_iff.2 (fun h => absurd h hdc)]
            exact hspec
        have hg_z1 : g z₁ = y := by
          funext d
          change baseHom Δ l fK (g₁ z₁) d = y d
          simp only [baseHom]
          by_cases hdc : d = c
          · subst hdc; simp [fK, chooseK, hg₁_z1c]
          · have hspec := (hK.exists_smul_eq (g₁ z₀ d) (x d)).choose_spec
            change (chooseK d : Perm Δ) (g₁ z₁ d) = y d
            rw [← hg₁_off d hdc, ← hrest d hdc]
            dsimp only [chooseK]
            rw [ite_eq_right_iff.2 (fun h => absurd h hdc)]
            exact hspec
        obtain ⟨π, hπG, hπ_eq⟩ := hg_mem
        refine ⟨π, hπG, ?_, ?_⟩
        · have h0 : ι (π (x₀ 0)) = x := by
            change ι (π (ι.symm z₀)) = x
            have hact : ι.permCongr π z₀ = g z₀ := congrFun (congrArg DFunLike.coe hπ_eq) z₀
            rw [← hg_z0, ← hact]; simp [Equiv.permCongr_apply]
          exact ι.eq_symm_apply.2 h0
        · have h1 : ι (π (x₀ 1)) = y := by
            change ι (π (ι.symm z₁)) = y
            have hact : ι.permCongr π z₁ = g z₁ := congrFun (congrArg DFunLike.coe hπ_eq) z₁
            rw [← hg_z1, ← hact]; simp [Equiv.permCongr_apply]
          exact ι.eq_symm_apply.2 h1
      rintro ⟨c, hfc | hfc, hrest⟩
      · obtain ⟨π, hπG, h0, h1⟩ := edge_bwd hfc hrest
        exact Or.inl ⟨π, hπG, by simpa using h0, by simpa using h1⟩
      · obtain ⟨π, hπG, h0, h1⟩ := edge_bwd hfc (fun d hdc => (hrest d hdc).symm)
        exact Or.inr ⟨π, hπG, by simpa using h0, by simpa using h1⟩
  let eOrb0 : orbGraph (GalLab f ℓ) x₀ ≃g piBox FΔ :=
    ⟨ι, fun {u v} => (eOrb_adj u v).symm⟩
  obtain ⟨Γ, hΓmem, hN, -, -, hadjΓ⟩ := (symOrbitalGraphsP_spec hO hg).2 x₀
  let eΓ0 : Γ.toGraph ≃g orbGraph (GalLab f ℓ) x₀ :=
    ⟨finCongr hN, fun {u v} => by
      have h1 := hadjΓ (finCongr hN u) (finCongr hN v)
      have hu : finCongr hN.symm (finCongr hN u) = u := by apply Fin.ext; rfl
      have hv : finCongr hN.symm (finCongr hN v) = v := by apply Fin.ext; rfl
      rw [hu, hv] at h1
      exact h1.symm⟩
  let eΓ : Γ.toGraph ≃g piBox FΔ := eΓ0.trans eOrb0
  have hFΔ_prime : ∀ c : Fin l, GaloisGroups.IsPrimeGraph (FΔ c) := fun c => hprime c (a_c c) (b_c c) (hab_ne c)
  have hpi_conn : (piBox FΔ).Connected := piBox_connected FΔ fun c => (hFΔ_prime c).1
  have hconn : Γ.toGraph.Connected := by
    obtain ⟨v₀⟩ := hpi_conn.nonempty
    have : Nonempty (Fin Γ.N) := ⟨eΓ.symm v₀⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hpi_conn.preconnected (eΓ u) (eΓ v)
    have w' := w.map ⟨eΓ.symm, fun {a b} hab => (eΓ.symm.map_adj_iff).2 hab⟩
    simpa using w'.reachable
  set out := ansFHS O Γ
  obtain ⟨hFHS_prime, eOut, heOut⟩ := hfhs Γ hconn
  let eProd : piBox out.factorGraph ≃g piBox FΔ := eOut.symm.trans eΓ
  obtain ⟨τ0, ψ0, hψ0⟩ := iso_piBox_of_prime out.factorGraph FΔ hFHS_prime hFΔ_prime eProd
  have hs_eq : out.s = l := by simpa using Fintype.card_congr τ0
  have hsizes : ∀ i : Fin out.s, out.sizes i = Fintype.card Δ := fun i => by
    simpa using Fintype.card_congr (ψ0 i).toEquiv
  have hcoord : CoordOK Γ out := coordOK_of_valid heOut
  have hpow : f.natDegree = out.sizes ⟨0, by omega⟩ ^ out.s := by
    have hc := Fintype.card_congr eΓ.toEquiv
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ] at hc
    rw [hN, ← hs_eq, ← hsizes ⟨0, by omega⟩] at hc
    exact hc
  have hm0 : max mMin 2 ≤ out.sizes ⟨0, by omega⟩ := by
    rw [hsizes ⟨0, by omega⟩]; exact hm
  have hs2 : 2 ≤ out.s := by omega
  have hsizes' : ∀ i : Fin out.s, out.sizes i = out.sizes ⟨0, by omega⟩ := fun i =>
    (hsizes i).trans (hsizes ⟨0, by omega⟩).symm
  let cand : CartProdCand f.natDegree :=
    ⟨out.s, out.sizes ⟨0, by omega⟩, hs2, by omega, hpow, Γ, hN, out, rfl, hsizes', hcoord⟩
  have hcand_some : candOfFHS f.natDegree mMin Γ out = some cand := by
    unfold candOfFHS; dsimp only; split_ifs; rfl
  have hmem_conn : Γ ∈ (filterConnectedGraphsP ((symOrbitalGraphsP f a).run O)).run O :=
    (mem_filterConnectedGraphsP_iff O _ Γ).2 ⟨hΓmem, hconn⟩
  have hmem_cand : cand ∈ (coarsenCartCandsP f a mMin).run O := by
    change cand ∈ (findCartCandsP f a mMin).run O
    simp only [findCartCandsP, Prog.run_bind, Prog.run_pure', List.mem_filterMap, id_eq,
      Prog.run_mapM, List.mem_map]
    refine ⟨some cand, ⟨Γ, hmem_conn, ?_⟩, rfl⟩
    simp only [run_cartesianFactorP]
    exact hcand_some
  let τ : Fin cand.l ≃ Fin l := (finCongr cand.hs.symm).trans τ0
  let ψ : ∀ c : Fin cand.l, Fin cand.m ≃ Δ := fun c =>
    (finCongr (cand.hsizes (finCongr cand.hs.symm c)).symm).trans (ψ0 (finCongr cand.hs.symm c)).toEquiv
  refine ⟨cand, hmem_cand, hs_eq, hsizes ⟨0, by omega⟩, τ, ψ, fun u c => ?_⟩
  have h_eprod := hψ0 (eOut (finCongr hN.symm u)) (finCongr cand.hs.symm c)
  have h_lhs : eProd (eOut (finCongr hN.symm u)) = ι u := by
    change eOrb0 (eΓ0 (eOut.symm (eOut (finCongr hN.symm u)))) = ι u
    rw [eOut.symm_apply_apply]
    change ι (finCongr hN (finCongr hN.symm u)) = ι u
    have hfin : finCongr hN (finCongr hN.symm u) = u := by apply Fin.ext; rfl
    rw [hfin]
  have h_eOut_val : eOut (finCongr hN.symm u) (finCongr cand.hs.symm c) =
      out.coord (finCongr hN.symm u) (finCongr cand.hs.symm c) := by
    change eOut (finCongr hN.symm u) (finCongr cand.hs.symm c) =
      (ansFHS O Γ).coord (finCongr hN.symm u) (finCongr cand.hs.symm c)
    rw [heOut]
  rw [h_lhs, h_eOut_val] at h_eprod
  change ι u (τ0 (finCongr cand.hs.symm c)) = _
  rw [h_eprod]
  dsimp [ψ, CartProdCand.coord]
  have hfin2 : finCongr (cand.hsizes (finCongr cand.hs.symm c)).symm
      (finCongr (cand.hsizes (finCongr cand.hs.symm c))
        (out.coord (finCongr cand.hN.symm u) (finCongr cand.hs.symm c))) =
      out.coord (finCongr hN.symm u) (finCongr cand.hs.symm c) := by
    apply Fin.ext; rfl
  rw [hfin2]

/-- Component-group cardinality bound transferred across a coordinate-matching product isomorphism. -/
theorem coordCompGroup_card_le_of_product_iso {n l : ℕ} {G : Subgroup (Perm (Fin n))}
    {cand : CartProdCand n} {Δ : Type} [Fintype Δ] (ι : Fin n ≃ (Fin l → Δ))
    (τ : Fin cand.l ≃ Fin l) (ψ : Fin cand.l → Fin cand.m ≃ Δ)
    (hcoord : ∀ u c, ι u (τ c) = ψ c (cand.coord u c)) (c₀ : Fin cand.l) :
    Nat.card (CartProdCore.coordCompGroup cand G c₀) ≤
      Nat.card (prodCompGroup (G.map (permCongrHom ι).toMonoidHom) (τ c₀)) := by
  classical
  let φ : Perm (Fin cand.m) ≃ Perm Δ := (ψ c₀).permCongr
  refine Nat.card_le_card_of_injective
    (fun σ => ⟨φ σ.1, ?_⟩)
    (fun σ₁ σ₂ h => Subtype.ext (φ.injective (Subtype.ext_iff.1 h)))
  have hσ := σ.2
  rw [CartProdCore.mem_coordCompGroup] at hσ
  obtain ⟨w, hwG, hwc, hσ_eq⟩ := hσ
  refine ⟨ι.permCongr (cand.wrToPerm w), ⟨cand.wrToPerm w, hwG, rfl⟩,
    τ.permCongr w.right,
    fun k => (ψ (τ.symm k)).symm.trans ((w.left (w.right (τ.symm k))).trans (ψ (w.right (τ.symm k)))),
    fun z k => ?_, ?_, ?_⟩
  · have hz_c : ∀ j, cand.coord (ι.symm z) j = (ψ j).symm (z (τ j)) := fun j => by
      have h1 := hcoord (ι.symm z) j
      rw [ι.apply_symm_apply] at h1
      exact (ψ j).eq_symm_apply.2 h1.symm
    change ι (cand.wrToPerm w (ι.symm z)) (τ (w.right (τ.symm k))) = _
    rw [hcoord _ (w.right (τ.symm k))]
    have hwr : cand.coord (cand.wrToPerm w (ι.symm z)) (w.right (τ.symm k)) =
        w.left (w.right (τ.symm k)) (cand.coord (ι.symm z) (τ.symm k)) := by
      change cand.coord (cand.coordInv (vecHom cand.m cand.l w (cand.coord (ι.symm z))))
        (w.right (τ.symm k)) = _
      rw [cand.coord_coordInv]
      simp [vecHom_apply, vecAct]
    rw [hwr, hz_c (τ.symm k), τ.apply_symm_apply]
    rfl
  · change τ (w.right (τ.symm (τ c₀))) = τ c₀
    rw [τ.symm_apply_apply, hwc]
  · ext x
    simp [φ, hwc, ← hσ_eq, Equiv.permCongr_apply]

end ProductCandIso

section TWHCBranch

private theorem productGroup_le_wreathProd {Δ : Type*} {l : ℕ} (H : Subgroup (Perm Δ)) :
    productGroup H l ≤ wreathProd Δ l := by
  rintro g ⟨τ, σ, -, hg⟩
  exact ⟨τ, σ, fun _ => trivial, hg⟩

private theorem isPretransitive_leftMulHom_range (T : Type*) [Group T] :
    MulAction.IsPretransitive (leftMulHom T).range T :=
  ⟨fun a b => ⟨⟨leftMulHom T (b * a⁻¹), ⟨b * a⁻¹, rfl⟩⟩, by
    change leftMulHom T (b * a⁻¹) a = b
    simp [leftMulHom]⟩⟩

/-- Parametric TW + HC branch program using `polySliceLiftP ops stage nf 3 2`. -/
def phaseATWHCProgWith (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    BranchProg :=
  polySliceLiftP ops stage nf 3 2

#assert_computable phaseATWHCProgWith

theorem phaseATWHCProgWith_sound_cor {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (phaseATWHCProgWith ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  polySliceLiftP_sound_cor hO hO.fhs hops hg hprim 3 2 hrun

theorem phaseATWHCProgWith_sound {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (phaseATWHCProgWith ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  phaseATWHCProgWith_sound_cor hO (paWreathLiftSpec_toCorrect hops) hg hprim hrun

theorem phaseATWHCProgWith_complete_of_tw_hc_cor {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops) (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (htwhc : IsTWType (GalLab f ℓ) ∨ IsHCType (GalLab f ℓ)) :
    ∃ gens, (phaseATWHCProgWith ops stage nf f a).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  obtain ⟨T, _, _, _, r, hSimple, hNonab, hr, ι, hbase, hle_hol, htop, hcomp⟩ :=
    cartPrime_of_tw_hc hPrimLit hprim htwhc
  have hm_card : max 2 2 ≤ Fintype.card T := by
    obtain ⟨x, y, hxy⟩ := hNonab
    have hnt : Nontrivial T := ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
    have h1 : 1 < Fintype.card T := Fintype.one_lt_card
    omega
  have hprime : ∀ (c : Fin r) (x₀ y₀ : T) (hne : x₀ ≠ y₀),
      GaloisGroups.E2E.IsPrimeGraph
        (symOrbGraph (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c) x₀ y₀ hne) :=
    fun c x₀ y₀ hne => (hcomp c).2.2 x₀ y₀ hne
  obtain ⟨cand, hcand_mem, hl_eq, hm_eq, τ, ψ, hcoord⟩ :=
    findCartCandsP_complete_of_product_iso hO hO.fhs hLit.sabidussi hg hr hm_card ι
      (isPretransitive_leftMulHom_range T) hbase
      (hle_hol.trans (productGroup_le_wreathProd (holomorphPerm T))) htop hprime
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  have hle_comp : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀) ≤ cand.m ^ 3 := by
    have h1 := @coordCompGroup_card_le_of_product_iso f.natDegree r (GalLab f ℓ) cand T _ ι τ ψ hcoord c₀
    have h2 : Nat.card (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) (τ c₀)) ≤
        Nat.card (holomorphPerm T) :=
      Subgroup.card_le_of_le (hcomp (τ c₀)).2.1
    have h3 : Nat.card (holomorphPerm T) < Nat.card T ^ 3 :=
      card_holomorphPerm_lt_cube hPrimLit.kohl hSimple hNonab
    have hT : Nat.card T = cand.m := by rw [Nat.card_eq_fintype_card, hm_eq]
    rw [hT] at h3
    omega
  exact polySliceLiftP_complete_cor hO hO.fhs hops hlen hg hprim 3 2 ⟨cand, hcand_mem, cand.hm, hle_comp⟩

theorem phaseATWHCProgWith_complete_of_tw_hc {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (htwhc : IsTWType (GalLab f ℓ) ∨ IsHCType (GalLab f ℓ)) :
    ∃ gens, (phaseATWHCProgWith ops stage nf f a).run O = some gens ∧ genGroup gens = GalLab f ℓ :=
  phaseATWHCProgWith_complete_of_tw_hc_cor hO hLit hPrimLit (paWreathLiftSpec_toCorrect hops) hlen hg hprim htwhc

theorem phaseATWHCProgWith_cost_of {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCostSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (phaseATWHCProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  polySliceLiftP_cost_of_cost hO hA hops 3 2

theorem phaseATWHCProgWith_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (phaseATWHCProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  phaseATWHCProgWith_cost_of hO hA (paWreathLiftSpec_toCost hops)

theorem phaseATWHCProgWith_isTWBranchAlg_of (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hcor : ∀ O, Level0Spec O → PrimitiveLiterature → PAWreathLiftCorrectSpec O stage nf ops)
    (hcost : ∀ O, Level0Spec O → AnsSizeBound O → PAWreathLiftCostSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsTWBranchAlg (phaseATWHCProgWith ops stage nf) := by
  intro O hO
  refine ⟨fun hLit hPrimLit f a ℓ hg hprim =>
    ⟨fun gens hrun => phaseATWHCProgWith_sound_cor hO (hcor O hO hPrimLit) hg hprim hrun,
     fun htw => let ⟨gens, hrun, _⟩ :=
       phaseATWHCProgWith_complete_of_tw_hc_cor hO hLit hPrimLit (hcor O hO hPrimLit) (hlen O hO) hg hprim (Or.inl htw)
       ⟨gens, hrun⟩⟩,
    fun hA => phaseATWHCProgWith_cost_of hO hA (hcost O hO hA)⟩

theorem phaseATWHCProgWith_isTWBranchAlg (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hops : ∀ O, Level0Spec O → PAWreathLiftSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsTWBranchAlg (phaseATWHCProgWith ops stage nf) :=
  phaseATWHCProgWith_isTWBranchAlg_of ops stage nf
    (fun O hO _ => paWreathLiftSpec_toCorrect (hops O hO)) (fun O hO _ => paWreathLiftSpec_toCost (hops O hO)) hlen

theorem phaseATWHCProgWith_isHCBranchAlg_of (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hcor : ∀ O, Level0Spec O → PrimitiveLiterature → PAWreathLiftCorrectSpec O stage nf ops)
    (hcost : ∀ O, Level0Spec O → AnsSizeBound O → PAWreathLiftCostSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsHCBranchAlg (phaseATWHCProgWith ops stage nf) := by
  intro O hO
  refine ⟨fun hLit hPrimLit f a ℓ hg hprim =>
    ⟨fun gens hrun => phaseATWHCProgWith_sound_cor hO (hcor O hO hPrimLit) hg hprim hrun,
     fun hhc => let ⟨gens, hrun, _⟩ :=
       phaseATWHCProgWith_complete_of_tw_hc_cor hO hLit hPrimLit (hcor O hO hPrimLit) (hlen O hO) hg hprim (Or.inr hhc)
       ⟨gens, hrun⟩⟩,
    fun hA => phaseATWHCProgWith_cost_of hO hA (hcost O hO hA)⟩

theorem phaseATWHCProgWith_isHCBranchAlg (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hops : ∀ O, Level0Spec O → PAWreathLiftSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsHCBranchAlg (phaseATWHCProgWith ops stage nf) :=
  phaseATWHCProgWith_isHCBranchAlg_of ops stage nf
    (fun O hO _ => paWreathLiftSpec_toCorrect (hops O hO)) (fun O hO _ => paWreathLiftSpec_toCost (hops O hO)) hlen

end TWHCBranch

end GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
