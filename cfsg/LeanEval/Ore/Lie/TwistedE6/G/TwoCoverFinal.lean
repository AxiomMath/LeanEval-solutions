module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoCoverGlue
public import LeanEval.Ore.Sporadic.E6Two.Final

/-!
# ²E₆(2): the cover theorem `G1two = {P f P⁻¹ · Q f Q⁻¹}` (T2-C)

`f = gens 0 * gens 15 * gens 6 * gens 22` (in the 1-based numbering of the `numerics/2e6cover` notes:
`g1 · g16 · g7 · g23`).  The proof is the `CertKit` class-product certificate for `Ω⁻₈(2)` on 119 points,
transported to `G1two` via the matrix Schreier–Sims chain (`Sporadic/E6Two/SS*`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore.E6Two CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- The element `f` (class 17a) as a word in the 24 generators. -/
@[expose] def fCover (ω : k) : fixedGroup k θ :=
  gens hθ ω 0 * gens hθ ω 15 * gens hθ ω 6 * gens hθ ω 22

/-- The matrix representation of the ambient group. -/
@[expose] def matHom (k : Type) [Field k] (θ : k →+* k) :
    fixedGroup k θ →* Module.End k (Fin 27 →₀ k) :=
  (Units.coeHom (Module.End k (Fin e6Data.d →₀ k))).comp
    ((e6Data_valid.minGroup k).subtype.comp (fixedGroup k θ).subtype)

include hθ in
theorem two_cover (hk : Nat.card k = 2 ^ 2) (hFr : ∀ c, θ c = c ^ 2) (ω : k)
    (hω : ω ^ 2 + ω + 1 = 0) :
    ∀ A ∈ G1two k θ, ∃ P ∈ G1two k θ, ∃ Q ∈ G1two k θ,
      A = P * fCover hθ ω * P⁻¹ * (Q * fCover hθ ω * Q⁻¹) := by
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  have h2 := char_two_of_frob hFr
  have hωω : ω * ω = ω + 1 := by linear_combination hω - (ω + 1) * h2
  have hinj : Function.Injective (matHom k θ) := by
    intro x y h
    exact Subtype.ext (Subtype.ext (Units.ext h))
  have hgen : ∀ i : Fin 24, PRG (matHom k θ) ω (SSD.data.Xg i) (gens hθ ω i) := by
    intro i
    have : SSD.data.Xg i = genCode.getD i.1 (0, 0) := by
      have hi25 : i.1 < SSD.data.X.length := by have := i.2; rw [SSD.X_len]; omega
      have hi24 : i.1 < (SSD.data.X.take 24).length := by simp [SSD.X_len]
      unfold SSData.Xg
      rw [← SSD.X_take, getD_of_lt _ _ _ hi25, getD_of_lt _ _ _ hi24, List.getElem_take]
    rw [this]
    exact gens_pr hθ hFr ω hω i
  have C := mkActCtx (mat := matHom k θ) (ω := ω) (G := G1two k θ) (gens := gens hθ ω) hinj h2 hωω
    (two_gen_closure hθ hk hFr ω hω) hgen
  exact two_cover_abstract C

end CFSG.LeanEval.Ore.TwistedE6Core
