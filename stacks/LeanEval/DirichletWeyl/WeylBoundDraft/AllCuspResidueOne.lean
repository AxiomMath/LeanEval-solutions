module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringPole
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPacketPrincipalParts
public import LeanEval.DirichletWeyl.WeylBoundDraft.CanonicalSimplePole

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspResidueOne
open Complex Filter Topology AllCuspLogPackets AllCuspComplexLogPackets
open AllCuspMeromorphicPacket AllCuspScatteringPole
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma quotient_germ (i j : SingularCusp χ) (g h : Test) :
    kernel χ i j g h =ᶠ[𝓝[≠] (1:ℂ)] fun z=>kernelCompleted χ i j g h z/(z-1) := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
  rw [mul_comm]
  exact (kernelCompleted_eq χ i j g h hz).symm

/-- The possible pole at one is proved at most simple, not assumed. -/
lemma poleOrder_le_one (i j : SingularCusp χ) (g h : Test) :
    AllCuspPacketPrincipalParts.poleOrder χ i j g h 1 ≤ 1 :=
  CanonicalSimplePole.poleOrder_le_one_of_quotient (meromorphic_kernel χ i j g h 1)
    (analyticAt_kernelCompleted χ i j g h (by norm_num)) (quotient_germ χ i j g h)

/-- Canonical residue of the actual continued compact-packet kernel. -/
lemma residue_eq (i j : SingularCusp χ) (g h : Test) :
    AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1=kernelCompleted χ i j g h 1 :=
  CanonicalSimplePole.residue_eq_of_quotient (meromorphic_kernel χ i j g h 1)
    (analyticAt_kernelCompleted χ i j g h (by norm_num)) (quotient_germ χ i j g h)

/-- Exact finite arithmetic residue, retaining the affine factor, widths, reflection and all characters. -/
lemma residue_arithmetic (i j : SingularCusp χ) (g h : Test) :
    AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1=
      CompactReflectedLaplace.pair g.val h.val 1*((1/2:ℂ)*prefactor χ j i 1*
        ∑ ψ : DirichletCharacter ℂ q,
          ((∑ c : ZMod q,PeriodicRowLFunction.mass ⟨q,NeZero.pos q⟩
            (FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩
              (AllCuspFiniteRowKernel.rowKernel (q:=q) χ j i) ψ) c)/(q:ℂ))/ψ.LFunction 2) := by
  rw [residue_eq,kernelCompleted,completed_one]

end DirichletWeylBound.AllCuspResidueOne
