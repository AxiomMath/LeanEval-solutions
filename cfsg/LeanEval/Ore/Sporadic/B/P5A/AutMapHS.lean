module

public import LeanEval.Ore.Sporadic.B.P5A.AutMapThm
public import CFSG.RankThree.Native.HSMcLAut
public import CFSG.Sporadic.HS

/-!
# `C_Q(t) →* hs100R` (piece A′, instantiation)

If `E ≤ C_Q(t)` is isomorphic to `HS` and the hypotheses of `exists_conjAut` hold, conjugation on
`E`, transported along `E ≃* HS ≃* hs100P` and `MulAut hs100P ≃* hs100R`, gives a surjection
`C_Q(t) →* hs100R` with kernel `⟨t⟩`, compatible with conjugation.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore

open Subgroup CFSG.RankThree.Native

variable {Q : Type*} [Group Q] [Finite Q]

theorem centre_trivial_of_HS {Q : Type*} [Group Q] {E : Subgroup Q}
    (eE : E ≃* CFSG.Blueprint.NativeSporadic.HS) :
    ∀ x ∈ E, (∀ y ∈ E, y * x = x * y) → x = 1 := by
  obtain ⟨-, -, -, -, hcent, -⟩ := CTUC_HS_McL_full_automorphism_permutation_models.1
  set ψ : E ≃* hs100P := eE.trans hs100Equiv with hψ
  intro x hx hxc
  have : (ψ ⟨x, hx⟩ : Equiv.Perm (Fin 100)) ∈ centralizer (hs100P : Set (Equiv.Perm (Fin 100))) := by
    rw [mem_centralizer_iff]
    intro g hg
    obtain ⟨y, hy⟩ := ψ.surjective ⟨g, hg⟩
    have hgy : g = ((ψ y : hs100P) : Equiv.Perm (Fin 100)) := by rw [hy]
    rw [hgy]
    have := hxc y y.2
    have h2 := congrArg (fun z : E => ((ψ z : hs100P) : Equiv.Perm (Fin 100)))
      (Subtype.ext this : y * (⟨x, hx⟩ : E) = ⟨x, hx⟩ * y)
    simpa using h2
  rw [hcent, Subgroup.mem_bot] at this
  have h3 : ψ ⟨x, hx⟩ = 1 := Subtype.ext this
  have := ψ.injective (h3.trans (map_one ψ).symm)
  exact congrArg Subtype.val this

theorem exists_C_to_hs100R (t q : Q) (E : Subgroup Q) (eE : E ≃* CFSG.Blueprint.NativeSporadic.HS)
    (ht : orderOf t = 5) (hEt : E ≤ centralizer ({t} : Set Q))
    (hC : Nat.card (centralizer ({t} : Set Q)) = 10 * 44352000)
    (hqC : q ∈ centralizer ({t} : Set Q)) (hqN : q ∈ normalizer (E : Set Q))
    (hout : ¬ ∃ e ∈ E, ∀ x ∈ E, q * x * q⁻¹ = e * x * e⁻¹) :
    ∃ Φ' : centralizer ({t} : Set Q) →* hs100R, Function.Surjective Φ' ∧
      (∀ c, Φ' c = 1 ↔ (c : Q) ∈ zpowers t) ∧
      ∀ (c : centralizer ({t} : Set Q)) (x y : E), (y : Q) = c * x * (c : Q)⁻¹ →
        (((eE.trans hs100Equiv) y : hs100P) : Equiv.Perm (Fin 100)) =
          (Φ' c : Equiv.Perm (Fin 100)) * (((eE.trans hs100Equiv) x : hs100P) :
            Equiv.Perm (Fin 100)) * (Φ' c : Equiv.Perm (Fin 100))⁻¹ := by
  obtain ⟨-, -, -, -, hcent, ⟨e, he, -⟩, -, -, -, -, -, hcard⟩ :=
    CTUC_HS_McL_full_automorphism_permutation_models.1
  set ψ : E ≃* hs100P := eE.trans hs100Equiv with hψ
  have hEcard : Nat.card E = 44352000 := by
    rw [Nat.card_congr eE.toEquiv]; exact CFSG.Sporadic.HS.card_HS
  have hAut : Nat.card (MulAut E) = 2 * Nat.card E := by
    rw [Nat.card_congr (MulAut.congr ψ).toEquiv, ← Nat.card_congr e.toEquiv, hcard, hEcard]
  have hZ := centre_trivial_of_HS eE
  obtain ⟨Φ, hs, hf, hk⟩ :=
    exists_conjAut t q E ht hEt hZ hAut (by rw [hC, hEcard]) hqC hqN hout
  refine ⟨e.symm.toMonoidHom.comp ((MulAut.congr ψ).toMonoidHom.comp Φ), ?_, ?_, ?_⟩
  · exact e.symm.surjective.comp ((MulAut.congr ψ).surjective.comp hs)
  · intro c
    show e.symm ((MulAut.congr ψ) (Φ c)) = 1 ↔ _
    rw [map_eq_one_iff _ e.symm.injective, map_eq_one_iff _ (MulAut.congr ψ).injective]
    exact hk c
  · intro c x y hy
    have hyy : y = Φ c x := Subtype.ext (by rw [hf c x]; exact hy)
    have h1 := he (e.symm (MulAut.congr ψ (Φ c))) (ψ x)
    rw [MulEquiv.apply_symm_apply] at h1
    have h2 : (MulAut.congr ψ (Φ c)) (ψ x) = ψ (Φ c x) := by simp [MulAut.congr_apply]
    rw [hyy, ← h2]
    exact h1

end CFSG.LeanEval.Ore
