module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Forms
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.RedComm

/-!
# Orbit count O2a: isotypic decompositions of semisimple isometry groups

`BLUEPRINT-MSForms.md` §3.  For a semisimple group `H` of isometries, the primitive idempotents of
the centre `Z` of the commutant give the isotypic decomposition `V = ⊕ V_i`; the adjoint
involution of the form permutes them, so each `V_i` is nondegenerate (and orthogonal to the others)
or totally isotropic and paired with a unique `V_j`.  Up to isometry the decomposition, hence
`Z` up to conjugacy, is determined by discrete data (dimensions and isometry types of the pieces —
two types per dimension at most, `FormsWitt`), whence `≤ 64^n` orbits.
NOTE: `Z` is NOT determined by the decomposition alone when pieces carry field structure — but
`Z = ⊕ Z_i` with `Z_i` the centre on `V_i`; if this makes the count fail, count pairs
(decomposition, fields on the pieces) — still `≤ 64^n`.

Main results: `ctr2a_orbits_sesq`, `ctr2a_orbits_quad`.  Corresponds to Aschbacher classes C1
(nondegenerate pieces) and C2 (Kleidman–Liebeck ch. 4); uses Witt's extension theorem.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- **O2a, sesquilinear kind.** -/
theorem ctr2a_orbits_sesq {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤) :
    AlgOrbitBound (isomGL B) (ctr2a (isomGL B)) (64 ^ Fintype.card ι) := by
  obtain ⟨R₀, hR₀, hred, hcov⟩ := exists_glClassReps (ι := ι) (K := K)
  have := algOrbitBound_of_cover (G := isomGL B) (𝒞 := ctr2a (isomGL B)) hR₀
    (fun C hC => by
      obtain ⟨H, -, hH, -, rfl⟩ := hC
      exact hcov _ (commCenter_isRedComm hH))
    (fun Z₀ hZ₀ => ctr2a_class_sesq hB hnd (hred Z₀ hZ₀))
  rwa [← mul_pow] at this

/-- **O2a, quadratic kind.** -/
theorem ctr2a_orbits_quad (Q : QuadraticForm K (ι → K)) (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    AlgOrbitBound (isomQ Q) (ctr2a (isomQ Q)) (64 ^ Fintype.card ι) := by
  obtain ⟨R₀, hR₀, hred, hcov⟩ := exists_glClassReps (ι := ι) (K := K)
  have := algOrbitBound_of_cover (G := isomQ Q) (𝒞 := ctr2a (isomQ Q)) hR₀
    (fun C hC => by
      obtain ⟨H, -, hH, -, rfl⟩ := hC
      exact hcov _ (commCenter_isRedComm hH))
    (fun Z₀ hZ₀ => ctr2a_class_quad Q hnd (hred Z₀ hZ₀))
  rwa [← mul_pow] at this

end NikolovSegal.MS.Forms
