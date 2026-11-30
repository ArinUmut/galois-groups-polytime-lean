import Mathlib
import GaloisGroups.E2E.Interface.Literature
import GaloisGroups.E2E.Cameron.Branch
import GaloisGroups.E2E.Cameron.Structure

/-!
# WP-0's literature hypotheses and definitions in the cameron package's form

The interface (`E2E.Interface.Literature`, `E2E.Interface.ClassicalDefs`) and the cameron package
state some hypotheses and definitions in different but equivalent forms.

* `imrichMiller_of_E2E`: `E2E.ImrichMillerPower` (`φ z (τ l) = ψ_l (z l)`) gives the cameron
  package's `ImrichMillerPower` (`φ x c = ψ_c (x (π c))`), with `π = τ⁻¹`.
* `sabidussi_of_E2E`: `E2E.SabidussiUnique` (products `piBox` of prime graphs) gives the cameron
  package's `SabidussiUnique` (two prime factorizations `CartFactorization`).
* `autAlternating_of_E2E`: the two statements of `AutAlternating` agree.
* `isCameron_of_E2E`: Definition 2.6 in WP-0's form (`cameronBase ≤ G ≤ cameronTop` after the
  identification `e`) gives the cameron package's form (`A_m^r ≤ G ≤ S_m ≀ S_r` through `actVia e`).
-/

namespace GaloisGroups

open Equiv

theorem isPrimeGraph_of_E2E {V : Type} {F : SimpleGraph V} (h : E2E.IsPrimeGraph F) :
    IsPrimeGraph F :=
  h

theorem isPrimeGraph_to_E2E {V : Type} {F : SimpleGraph V} (h : IsPrimeGraph F) :
    E2E.IsPrimeGraph F :=
  h

/-- **Imrich–Miller**, WP-0's form to the cameron package's form. -/
theorem imrichMiller_of_E2E (h : E2E.ImrichMillerPower) : ImrichMillerPower := by
  intro V _ F hF r φ
  let φ' : E2E.boxPow F r ≃g E2E.boxPow F r := ⟨φ.toEquiv, fun {a b} => φ.map_rel_iff⟩
  obtain ⟨τ, ψ, hψ⟩ := h V F (isPrimeGraph_to_E2E hF) r φ'
  refine ⟨τ⁻¹, fun c => ψ (τ⁻¹ c), fun x c => ?_⟩
  have := hψ x (τ⁻¹ c)
  rw [show τ (τ⁻¹ c) = c by simp] at this
  exact this

/-- **Sabidussi**, WP-0's form to the cameron package's form. -/
theorem sabidussi_of_E2E (h : E2E.SabidussiUnique) : SabidussiUnique := by
  intro Ω _ Γ _ P Q
  have e : boxPi P.F ≃g boxPi Q.F := P.iso.symm.trans Q.iso
  let e' : E2E.piBox P.F ≃g E2E.piBox Q.F := ⟨e.toEquiv, fun {a b} => e.map_rel_iff⟩
  exact h P.r Q.r P.V Q.V P.F Q.F (fun i => isPrimeGraph_to_E2E (P.prime i))
    (fun j => isPrimeGraph_to_E2E (Q.prime j)) ⟨e'⟩

theorem autAlternating_of_E2E (h : E2E.AutAlternating) : AutAlternating :=
  h

/-- Through `e`, the action `actVia e` of `S_m ≀ S_r` is the product action. -/
theorem permCongr_actVia {Ω : Type} {m k r : ℕ} (e : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k}))
    (w : Wr m r) : Equiv.permCongr e (actVia e w) = (Wr.prodAct k w).toEquiv := by
  ext z : 1
  simp [Equiv.permCongr_apply, actVia]

/-- **Definition 2.6**, WP-0's form to the cameron package's form. -/
theorem isCameron_of_E2E {Ω : Type} {G : Subgroup (Perm Ω)} {m k r : ℕ}
    (h : E2E.IsCameron G m k r) : IsCameron G m k r := by
  obtain ⟨hk, hm, -, h11, e, hbase, htop⟩ := h
  refine ⟨hk, hm, h11, e, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hright, hleft⟩ := Wr.mem_altBase.1 hw
    have hmem : (Wr.prodAct k w).toEquiv ∈ E2E.cameronBase m k r := by
      refine E2E.mem_baseGroup.2 ⟨fun l => E2E.ksetHom (Fin m) k (w.left l),
        fun l => ⟨w.left l, hleft l, rfl⟩, ?_⟩
      ext z l : 2
      apply Subtype.ext
      simp [Wr.prodAct_apply, hright, E2E.ksetHom, E2E.ksetPerm]
    obtain ⟨g, hg, hge⟩ := hbase hmem
    have : g = actVia e w := by
      apply (Equiv.permCongr e).injective
      rw [permCongr_actVia]
      exact hge
    rw [← this]
    exact hg
  · intro g hg
    obtain ⟨τ, σ, hσ, hgσ⟩ := htop ⟨g, hg, rfl⟩
    choose s hs using hσ
    refine ⟨⟨fun c => s (τ⁻¹ c), τ⟩, (Equiv.permCongr e).injective ?_⟩
    rw [permCongr_actVia]
    ext z c : 2
    apply Subtype.ext
    have h1 := hgσ z (τ⁻¹ c)
    rw [show τ (τ⁻¹ c) = c by simp] at h1
    change (Wr.prodAct k ⟨fun c => s (τ⁻¹ c), τ⟩ z c).1 = ((Equiv.permCongr e g) z c).1
    rw [Wr.prodAct_apply]
    change _ = ((Equiv.permCongrHom e).toMonoidHom g z c).1
    rw [h1, ← hs]
    rfl

end GaloisGroups
