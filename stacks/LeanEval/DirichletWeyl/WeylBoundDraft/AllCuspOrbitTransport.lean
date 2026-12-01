module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspStabilizer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspOrbitTransport
open Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspStabilizer CuspStabilizer
open RationalCuspAtlas HyperbolicQuotient
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A genuine group transporter between the two actual projective cusp points. -/
def Linked (i j : SingularCusp χ) (a : effectiveGamma0 q) : Prop :=
  ∃ b : CongruenceSubgroup.Gamma0 q, gamma0Projection q b=a ∧
    mapGL ℝ b.val • cusp (matrix i.val)=cusp (matrix j.val)

/-- Distinct members of the finite cusp-orbit atlas cannot be linked by Gamma0. -/
lemma atlas_eq_of_transport (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q)
    (hb : mapGL ℝ b.val • cusp (matrix i.val)=cusp (matrix j.val)) : i=j := by
  let a : realGroup q := ⟨mapGL ℝ b.val,⟨b.val,b.property,rfl⟩⟩
  have he : a • representative i.val=representative j.val := by
    apply Subtype.ext
    change mapGL ℝ b.val • (representative i.val).val=(representative j.val).val
    simpa only [cusp,matrix_infty] using hb
  have hq : (⟦representative j.val⟧ : Orbits q)=⟦representative i.val⟧ :=
    Quotient.sound ⟨a,he⟩
  rw [representative_orbit,representative_orbit] at hq
  exact Subtype.ext hq.symm

/-- All diagonal transporters are exactly the true stabilizer at the identical atlas cusp. -/
theorem linked_iff (i j : SingularCusp χ) (a : effectiveGamma0 q) :
    Linked χ i j a ↔ i=j ∧ a ∈ AllCuspStabilizer.stabilizer χ i := by
  constructor
  · rintro ⟨b,hb,hc⟩
    have hij := atlas_eq_of_transport χ i j b hc
    subst j
    exact ⟨rfl,⟨b,hc,hb⟩⟩
  · rintro ⟨rfl,b,hb,he⟩
    exact ⟨b,he,hb⟩

end DirichletWeylBound.AllCuspOrbitTransport
