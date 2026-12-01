module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GeomInt.Member
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GeomInt.Line
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs

set_option maxSynthPendingDepth 3

/-!
# `open_geomint` from the single-section statement

For `(s, t)` with `t` general (in the open set `U₀` of `exists_open_member_vanSub`), the line
`t - c s` meets `U₀` for all but finitely many `c` (`finite_line_compl`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.GeomInt

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem open_geomint_aux [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk x₀)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      (∀ g : X.functionField, g ∈ V ↔ g ∈ L k (m • A) ∧ (g = 0 ∨ x₀ ∈ (divisorOf g + m • A).supp)) →
      ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
        ∀ p ∈ U, HP647.IsPair k (m • A) (p.1 : X.functionField) (p.2 : X.functionField) →
          ∃ Bad : Set k, Bad.Finite ∧ ∀ c : k, c ∉ Bad → ∃ Y : CodimOne X, IsGeomIntegralDiv f Y ∧
            divisorOf ((p.2 : X.functionField) - algebraMap k X.functionField c *
              (p.1 : X.functionField)) + m • A = Div.ofSet {Y} := by
  letI := functionFieldAlgebra f
  obtain ⟨m₀, hm₀, h⟩ := exists_open_member_vanSub hX d hd1 hdX A hA x₀ hcl hreg
  refine ⟨m₀, hm₀, fun m hm V hV => ?_⟩
  obtain ⟨U₀, hU₀, hne, hgood⟩ := h m hm V hV
  haveI : FiniteDimensional k V := finiteDimensional_of_isZariskiOpen hU₀
  obtain ⟨u, hu⟩ := hne
  refine ⟨(LinearMap.snd k V V) ⁻¹' U₀, IsZariskiOpen.preimage_linear _ hU₀, ⟨(0, u), hu⟩,
    fun p hp _ => ?_⟩
  refine ⟨{c : k | p.2 - c • p.1 ∉ U₀}, finite_line_compl hU₀ hp, fun c hc => ?_⟩
  have hc' : p.2 - c • p.1 ∈ U₀ := not_not.1 hc
  obtain ⟨_, Y, hY, hdiv⟩ := hgood _ hc'
  refine ⟨Y, hY, ?_⟩
  have : ((p.2 - c • p.1 : V) : X.functionField) =
      (p.2 : X.functionField) - algebraMap k X.functionField c * (p.1 : X.functionField) := by
    simp [Algebra.smul_def]
  rw [← this]; exact hdiv

end KLOS.NicePencil.GeomInt

end
