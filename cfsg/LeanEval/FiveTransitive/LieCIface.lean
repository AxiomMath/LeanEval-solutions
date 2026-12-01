module

public import LeanEval.FiveTransitive.LieBCSpClass

public section

/-!
# Interface for the PSp minimal-index bound (family C, q odd)

Four pieces, owned by different workers; each statement below is FIXED (change only the proofs).
* `iso_bound`          : pure linear algebra (isotropic subgroups of a nondegenerate alternating form)
* `sp_orbit_bound`     : the Heisenberg-radical orbit bound for `Sp(2(k+1),K)` (uses `heis2L_orbit_bound`)
* `sp_index_lower_k`   : the induction on `k` (simplicity of `PSp`, faithfulness, the orbit bound)
-/

namespace CFSG.Applications.LeanEval.FiveTransitive.SpGeo

open Matrix MulAction CFSG.Open

set_option synthInstance.maxHeartbeats 200000

/-- `e₀ = e_{inl 0}`, the isotropic vector whose stabiliser is the point-stabiliser parabolic. -/
@[expose] def e0 (k : ℕ) (K : Type) [Field K] : Fin (k + 1) ⊕ Fin (k + 1) → K :=
  Pi.single (Sum.inl 0) 1

end CFSG.Applications.LeanEval.FiveTransitive.SpGeo
