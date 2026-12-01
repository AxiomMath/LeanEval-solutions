module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspMeromorphicPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.CanonicalMeromorphicPrincipalPart

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPacketPrincipalParts
open Complex Filter Topology AllCuspLogPackets AllCuspComplexLogPackets
open AllCuspMeromorphicPacket CanonicalMeromorphicPrincipalPart
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual pole order, derived from the true continued compact-packet kernel. -/
def poleOrder (i j : SingularCusp χ) (g h : Test) (s : ℂ) : ℕ :=
  meromorphicPolarOrderAt (kernel χ i j g h) s

/-- Every polar coefficient, including coefficients of higher-order poles. -/
def coefficient (i j : SingularCusp χ) (g h : Test) (s : ℂ) (k : Fin (poleOrder χ i j g h s)) : ℂ :=
  meromorphicPolarCoeffAt (meromorphic_kernel χ i j g h s) k

/-- The entire finite principal part at the selected actual pole. -/
def principalPart (i j : SingularCusp χ) (g h : Test) (s z : ℂ) : ℂ :=
  ∑ k : Fin (poleOrder χ i j g h s),coefficient χ i j g h s k/(z-s)^(k.val+1)

/-- The true analytic germ remaining after all polar terms have been removed. -/
def analyticPart (i j : SingularCusp χ) (g h : Test) (s : ℂ) : ℂ → ℂ :=
  meromorphicAnalyticPartAt (meromorphic_kernel χ i j g h s)

lemma analyticAt_analyticPart (i j : SingularCusp χ) (g h : Test) (s : ℂ) :
    AnalyticAt ℂ (analyticPart χ i j g h s) s :=
  meromorphicAnalyticPartAt_analyticAt (meromorphic_kernel χ i j g h s)

/-- The exact packet kernel equals its analytic germ plus every polar contribution. -/
lemma eventuallyEq_parts (i j : SingularCusp χ) (g h : Test) (s : ℂ) :
    ∀ᶠ z in 𝓝[≠] s,kernel χ i j g h z=analyticPart χ i j g h s z+principalPart χ i j g h s z :=
  eventuallyEq_meromorphicAnalyticPartAt_add_meromorphicPolarPartAt (meromorphic_kernel χ i j g h s)

/-- The residue coefficient is selected without assuming all poles simple. -/
def residueCoefficient (i j : SingularCusp χ) (g h : Test) (s : ℂ) : ℂ :=
  if hp : 0 < poleOrder χ i j g h s then coefficient χ i j g h s ⟨0,hp⟩ else 0

end DirichletWeylBound.AllCuspPacketPrincipalParts
