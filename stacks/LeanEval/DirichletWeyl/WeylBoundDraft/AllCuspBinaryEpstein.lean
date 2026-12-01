module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinPrimitive
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinFunctionalEquation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowParity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspBinaryEpstein
open Complex UpperHalfPlane AllCuspLogPackets AllCuspFiniteRowKernel
open FiniteRowCharacterProjection MultidimensionalPoisson BinaryThetaInversion

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal original cusp row kernel, projected by its unit-scaling character.
The theta coordinate order is (d,c), so the two residue entries are reversed explicitly. -/
def coefficient (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (a : Fin 2→Fin q) : ℂ :=
  project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ ((a 1).val:ZMod q) ((a 0).val:ZMod q)

lemma coefficient_scale (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (k : ℕ+) (n : Fin 2→ℤ) :
    coefficient χ i j ψ (residues 2 q (fun l=>(k:ℤ)*n l))=
      ψ (k:ZMod q)*coefficient χ i j ψ (residues 2 q n) := by
  unfold coefficient
  simp only [residue_cast,Int.cast_mul,Int.cast_natCast]
  exact project_scaling ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j)
    (rowKernel_nonunit χ i j) ψ (k:ZMod q) (n 1:ZMod q) (n 0:ZMod q)

/-- Genuine theta-Mellin continuation built from the unchanged original finite cusp row kernel. -/
def completed (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) : ℂ :=
  BinaryEpsteinContinuation.completed q (coefficient χ i j ψ) z s

/-- On the sharp convergent half-plane, the actual row continuation has its true primitive lattice
series, with both signs and the original character L-factor retained. -/
lemma completed_eq_primitive (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    completed χ i j ψ z s=(Real.pi:ℂ)^(-s)*Complex.Gamma s*ψ.LFunction (2*s)*
      BinaryEpsteinPrimitive.primitive q (coefficient χ i j ψ) z s :=
  BinaryEpsteinPrimitive.completed_eq q _ ψ (coefficient_scale χ i j ψ) z hs

/-- Actual finite-vector functional equation for these unchanged cusp row weights. -/
lemma functional_equation (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) :
    completed χ i j ψ z (1-s)=(q:ℂ)⁻¹*BinaryEpsteinContinuation.completed q
      (transform q (coefficient χ i j ψ)) z s :=
  BinaryEpsteinFunctionalEquation.functional_equation q _ z s

lemma analyticAt_completed (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (z : ℍ)
    {s : ℂ} (hs : s≠0) (hs1 : s≠1) : AnalyticAt ℂ (completed χ i j ψ z) s :=
  BinaryEpsteinContinuation.analyticAt_completed q _ z hs hs1

end DirichletWeylBound.AllCuspBinaryEpstein
