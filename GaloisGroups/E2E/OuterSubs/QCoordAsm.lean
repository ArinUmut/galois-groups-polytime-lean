import GaloisGroups.E2E.OuterSubs.QCoordCC
import GaloisGroups.E2E.OuterSubs.QCoordForm
import GaloisGroups.E2E.OuterSubs.QCoordMain

/-!
# Family (Q): the last mile of the assembly

Given the two coordinate maps of the point set (complex and residue) and a corrected isometry `T'`
between the two reconstructed quadratic forms, the permutation `ιp` defined by
`ccC (ιp x) = T' (ccR x)` satisfies `ιp * ρ ∈ G`.

With `a = ιp * ρ`:

* `Rv (ι (a x)) = g (Rv (ι x)) + t` where `g = MR ∘ T' ∘ MC⁻¹` and `t = g s₀ + Rv (ι oR)`,
  `s₀ = Rv (ι (ρ⁻¹ oR))` (`hact`);
* `Q₀ (g r + t) = Q₀ r` follows from the isometry of the reconstructed quadratic forms
  (`hpres`);
* `QCoordMain.affine_symp_mem_G` gives `a ∈ G`.

Uncharged local work: none (this is the proof layer).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

namespace QAsm

variable {n d m : ℕ} {ε : ℤ} {G : Subgroup (Perm (Fin n))}

/-- **The last mile.** -/
theorem mem_mul_of_coordMaps
    (hd : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε} (hGι : tr ι G = Sp2dOmega d ε)
    {ρ : Perm (Fin n)}
    {Rc Rr : Fin n → V2 d} (hRc : ∀ x, Rc x = Rv hd hε ι x)
    (hRr : ∀ x, Rr x = Rc (ρ⁻¹ x))
    {MC MR : V2 d ≃ₗ[ZMod 2] (Fin m → ZMod 2)}
    {oR : Fin n}
    {ccC ccR : Fin n → (Fin m → ZMod 2)}
    (hC : ∀ x, ccC x = MC (Rc x + Rc oR))
    (hR : ∀ x, ccR x = MR (Rr x + Rr oR))
    (T' : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (hQT : ∀ w, Q0 d (MC.symm (T' w) + Rc oR) = Q0 d (MR.symm w + Rr oR))
    (hg : ∀ u v : V2 d, stdSympF2 d (MC.symm (T' (MR u))) (MC.symm (T' (MR v))) =
      stdSympF2 d u v)
    {ιp : Perm (Fin n)} (hιp : ∀ x, ccC (ιp x) = T' (ccR x)) :
    ιp * ρ ∈ G := by
  classical
  -- the linear part and the translation part
  set g : V2 d ≃ₗ[ZMod 2] V2 d := MR.trans (T'.trans MC.symm) with hgdef
  have hgapp : ∀ u : V2 d, g u = MC.symm (T' (MR u)) := fun u => rfl
  set t : V2 d := g (Rc (ρ⁻¹ oR)) + Rc oR with htdef
  -- the coordinate action of `a = ιp * ρ`
  have hact : ∀ x : Fin n, Rc ((ιp * ρ) x) = g (Rc x) + t := by
    intro x
    have h1 : ccC ((ιp * ρ) x) = T' (ccR (ρ x)) := hιp (ρ x)
    have h2 : ccR (ρ x) = MR (Rc x + Rr oR) := by
      rw [hR]
      have h2a : Rr (ρ x) = Rc x := by
        rw [hRr]
        simp
      rw [h2a]
    have h3 : MC (Rc ((ιp * ρ) x) + Rc oR) = T' (MR (Rc x + Rr oR)) := by
      rw [← hC, h1, h2]
    have h4 : Rc ((ιp * ρ) x) + Rc oR = MC.symm (T' (MR (Rc x + Rr oR))) := by
      rw [← h3, LinearEquiv.symm_apply_apply]
    have h5 : g (Rc x + Rr oR) = MC.symm (T' (MR (Rc x + Rr oR))) := hgapp _
    rw [← h5, map_add] at h4
    have h6 : g (Rc (ρ⁻¹ oR)) = g (Rr oR) := by rw [hRr oR]
    rw [htdef, h6]
    generalize Rc ((ιp * ρ) x) = r1 at h4 ⊢
    generalize g (Rc x) = r2 at h4 ⊢
    generalize g (Rr oR) = r3 at h4 ⊢
    generalize Rc oR = r4 at h4 ⊢
    calc r1 = r1 + (r4 + r4) := by rw [add_self_V2, add_zero]
      _ = (r1 + r4) + r4 := by abel
      _ = (r2 + r3) + r4 := by rw [h4]
      _ = r2 + (r3 + r4) := by abel
  -- the quadratic condition
  have hpres : ∀ r : V2 d, Q0 d (g r + t) = Q0 d r := by
    intro r
    have h1 := hQT (MR (r + Rr oR))
    rw [LinearEquiv.symm_apply_apply] at h1
    have h2 : MC.symm (T' (MR (r + Rr oR))) = g (r + Rr oR) := (hgapp _).symm
    rw [h2, map_add] at h1
    rw [show r + Rr oR + Rr oR = r from by
      rw [add_assoc, add_self_V2, add_zero]] at h1
    have h3 : Rr oR = Rc (ρ⁻¹ oR) := hRr oR
    rw [h3] at h1
    rw [htdef]
    convert h1 using 2
    abel
  -- the symplectic permutation
  let gs : sympPerms d := ⟨g.toEquiv, fun x y => g.map_add x y, fun x y => hg x y⟩
  have hgs : (gs : Perm (V2 d)) = g.toEquiv := rfl
  have haff : ∀ x : Fin n, Rv hd hε ι ((ιp * ρ) x) = (gs : Perm (V2 d)) (Rv hd hε ι x) + t := by
    intro x
    rw [hgs, ← hRc, ← hRc]
    exact hact x
  exact affine_symp_mem_G hd hε hGι haff hpres

end QAsm

end GaloisGroups.E2E.OuterSubs
