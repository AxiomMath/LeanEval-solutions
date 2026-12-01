module

public import StacksFrontier.RingTheory.CohenMacaulay.RegularSequence.DimensionCriterion
public import StacksFrontier.RingTheory.CohenMacaulay.Defs
public import StacksFrontier.RingTheory.Koszul.Regular
public import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.LocalRing

set_option maxSynthPendingDepth 3

/-!
# Koszul regularity of `c` elements of height `c` in a Cohen-Macaulay local ring
-/

@[expose] public noncomputable section

open IsLocalRing

namespace KLOS.Lsim.Dense

/-- In a Noetherian Cohen-Macaulay local ring, `c` elements of the maximal ideal with
`dim R/(g) + c = dim R` are a regular sequence, hence Koszul regular. -/
theorem koszulRegular_of_cm {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : IsCohenMacaulayLocalRing R) {c : ℕ} (g : Fin c → R) (hg : ∀ j, g j ∈ maximalIdeal R)
    (hdim : ringKrullDim (R ⧸ Ideal.span (Set.range g)) + c = ringKrullDim R) :
    Koszul.IsKoszulRegular g := by
  have hR' : Module.IsMaximalCohenMacaulay R R :=
    (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay R).mp hR
  refine (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (R := R) (M := R) (f := g)).2.2 ?_
  refine ((Module.IsMaximalCohenMacaulay.isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim
    hR' (List.ofFn g) ?_).1).2 ?_
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact hg j
  · have : Ideal.ofList (List.ofFn g) = Ideal.span (Set.range g) := by
      simp [Ideal.ofList]
      rfl
    rw [this, List.length_ofFn]
    exact hdim

end KLOS.Lsim.Dense

end
