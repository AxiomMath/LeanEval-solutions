module

public import LeanEval.Ore.Lie.TwistedE6.G.DirtEntry
public import LeanEval.Ore.Lie.TwistedE6.G.Roots
public import LeanEval.Ore.Lie.TwistedE6.G.Fields
public import CFSG.LieType.Steinberg.Minuscule.ChevExtras

/-!
# ²E₆ item I2: the `ψ_i`-gradings on the 27-dimensional module

`wpsi i γ = Σ_{l adjacent to i} γ_l − γ_i`; it is `≥ 0` on every positive `E₆` root other than
`α_i`, and `wpsi i α_r` is `1` (resp. `0`) for `r` adjacent (resp. non-adjacent) to `i`.
`Gr i = fgrade (wpsi i)` grades the weight basis; root operators `E_γ` shift it by `det · wpsi i γ`,
and elements of `Rad j` shift it by `≥ 0` for each `i` in the orbit of `j`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal

@[expose] def wpsiVec (i : Fin (Tag.rank .E6)) : Fin (Tag.rank .E6) → ℤ :=
  fun l => if l = i then -1 else if Tag.cartan .E6 i l = -1 then 1 else 0

@[expose] def wpsi (i : Fin (Tag.rank .E6)) : (Fin (Tag.rank .E6) → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun γ => wpsiVec i ⬝ᵥ γ) (fun a b => dotProduct_add _ _ _)

theorem wpsi_apply (i : Fin (Tag.rank .E6)) (γ : E6V) : wpsi i γ = wpsiVec i ⬝ᵥ γ := rfl

@[expose] def Gr (i : Fin (Tag.rank .E6)) : Fin e6Data.d → ℤ := e6Data.fgrade (wpsi i)

theorem wpsi_nonneg : ∀ α ∈ e6L, 0 < ht α → ∀ i, α ≠ Pi.single i 1 → 0 ≤ wpsi i α := by
  decide +kernel

theorem e6_ht_pos_nonneg : ∀ α ∈ e6L, 0 < ht α → ∀ l, 0 ≤ α l := by decide +kernel

theorem wpsi_single_ne : ∀ i r : Fin (Tag.rank .E6), r ≠ i →
    wpsi i (Pi.single r 1) = -(Tag.cartan .E6 i r) := by decide +kernel

theorem wpsi_single_self : ∀ i : Fin (Tag.rank .E6), wpsi i (Pi.single i 1) = -1 := by decide +kernel

theorem det_pos : 0 < (Tag.cartan .E6).det := MinData.det_cartan_pos posDef_cartan_E6

theorem signed_entry {k : Type*} [Field k] {n : ℕ} {f : Module.End k (Fin n →₀ k)}
    {P : Fin n → Fin n → Prop} (hf : IsSignedMap f P) {a b : Fin n}
    (h : f (Finsupp.single a 1) b ≠ 0) : P a b := by
  rcases hf a with h0 | ⟨b', hb', hs⟩
  · exact absurd (by simp [h0]) h
  · have : b = b' := by
      rcases hs with e | e <;> rw [e] at h <;>
        by_contra hne <;> simp [Finsupp.single_apply, Ne.symm hne] at h
    exact this ▸ hb'

variable {k : Type} [Field k]

theorem sh_rootOp {γ : E6V} (hγ : IsRoot .E6 γ) (i : Fin (Tag.rank .E6)) :
    Sh (Gr i) ((Tag.cartan .E6).det * wpsi i γ) (e6Data.rootOp k γ) := by
  intro a b h
  have hp := signed_entry (e6Data_valid.isSignedMap_rootOp (R := k) hγ) h
  have := e6Data.isGrading_fgrade (wpsi i) a b γ hp
  unfold Gr
  omega

theorem sh_xu {γ : E6V} (hγ : IsRoot .E6 γ) (i : Fin (Tag.rank .E6)) (h : 0 ≤ wpsi i γ) (c : k) :
    Sh (Gr i) 0 (e6Data_valid.endo k (e6Data_valid.xm k γ c)) := by
  have h1 := sh_rootOp (k := k) hγ i
  have h2 : Sh (Gr i) 0 (e6Data.rootOp k γ) := h1.mono (by
    have := det_pos; nlinarith)
  rw [e6Data_valid.endo_xm]
  exact (Sh.one _).add (h2.smul c)

end CFSG.LeanEval.Ore.TwistedE6Core
