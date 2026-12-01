module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Members

set_option maxSynthPendingDepth 3

/-!
# Bertini input for book 6.5.9* (cluster P-lin, `Generation/`)

Book 6.5.9 uses Bertini (10.1.15/16): for `m ≫ 0` a general member of the base-point-free-in-codim-2
linear system `|mH - P|` (`H` ample, `P` a prime divisor, `dim X ≥ 2`) is an irreducible (in char 0,
geometrically integral) prime divisor, and so is a general member of `|mH|`. Only the following
consequence is used: every prime divisor `P` is "`H - G`" with `H`, `G` geometrically integral
prime divisors avoiding any given finite set (`div h = H - P - G` for some rational function `h`).
To be provided by the Bertini cluster.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- **Bertini (10.1.15/16), consequence used in 6.5.9\*.** For a prime divisor `P` and a finite set
`F` of prime divisors there are distinct geometrically integral prime divisors `H, G ∉ F ∪ {P}` with
`H ~ P + G` (take `G` a general member of `|mA - P|` and `H` a general member of `|mA|`, `m ≫ 0`). -/
theorem exists_fresh_geomIntegral_pair [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (P : CodimOne X) (F : Finset (CodimOne X)) :
    ∃ H G : CodimOne X, H ∉ F ∧ G ∉ F ∧ H ≠ P ∧ G ≠ P ∧ H ≠ G ∧
      IsGeomIntegralDiv f H ∧ IsGeomIntegralDiv f G ∧
      LinEquiv X (Div.ofSet {H}) (Div.ofSet {P, G}) := by
  haveI := hX.normal
  obtain ⟨A, hA⟩ := exists_isAmpleDiv hX.normal f hX.proj
  obtain ⟨m₁, hm₁, h₁⟩ := FreshPair.exists_geomIntegral_residual hX d hd1 hdX hA P
  obtain ⟨m₂, hm₂, h₂⟩ := FreshPair.exists_geomIntegral_member hX d hd1 hdX hA
  set m := max m₁ m₂
  obtain ⟨G, hGF, hGP, hGg, hG⟩ := h₁ m (le_max_left _ _) F
  obtain ⟨H, hHF, hHg, hH⟩ := h₂ m (le_max_right _ _) (insert P (insert G F))
  simp only [Finset.mem_insert, not_or] at hHF
  exact ⟨H, G, hHF.2.2, hGF, hHF.1, hGP, hHF.2.1, hHg, hGg, (hH.trans hG.symm)⟩

end KLOS

end
