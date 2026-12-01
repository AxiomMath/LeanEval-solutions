module
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.PolarMomentODEAlgebra

/-- Exact scalar elimination of the radial divergence from a circular-coordinate PDE. -/
lemma eliminate (K s a b u v r w X Y XX XY YY M L : ℂ)
    (hcx : K*r+2*s*u= -K⁻¹*a) (hcy : K*w+2*s*v= -K⁻¹*b)
    (hxx : K*u^2+a^2/K=b^2) (hxy : K*u*v+a*b/K=0)
    (hyy : K*v^2+b^2/K=b^2)
    (hflux : a*X+b*Y+a^2*XX+2*a*b*XY+b^2*YY=0)
    (hpde : b^2*(XX+YY)= -L*M) :
    K*(r*X+w*Y+u^2*XX+2*u*v*XY+v^2*YY)+2*s*(u*X+v*Y)+L*M=0 := by
  linear_combination X*hcx+Y*hcy+XX*hxx+2*XY*hxy+YY*hyy+hpde-hflux/K

end DirichletWeylBound.PolarMomentODEAlgebra
