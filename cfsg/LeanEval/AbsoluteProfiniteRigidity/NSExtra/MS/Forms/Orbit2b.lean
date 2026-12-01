module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.Types
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FieldExtForms

/-!
# Orbit count O2b: extension-field structures

`BLUEPRINT-MSForms.md` §3.  If the centre `Z` of the commutant of a semisimple isometry group is a
field `E ≅ F_{q^e}` (`e > 1`), `V` is an `E`-space and the form is the trace of a unique `E`-form
`h` (sesquilinear w.r.t. the restriction of the adjoint involution to `E`, which is trivial or the
involution of `E`); the isometry class of `h` has at most 2 possibilities per `(e, kind)`
(`FormsWitt`), and two such `(E, h)` of the same type are conjugate by an isometry
(`FieldExtForms.exists_intertwine`).  Hence `≤ 8 (n+1)` orbits.

Main results: `ctr2b_orbits_sesq`, `ctr2b_orbits_quad`.  Corresponds to Aschbacher class C3
(field extensions, Kleidman–Liebeck ch. 4).  The ingredients `FormsWitt` and `FieldExtForms`
come from the random generation development (`NSExtra/ClassicalForms/`).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- **O2b, sesquilinear kind.** -/
theorem ctr2b_orbits_sesq {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤) :
    AlgOrbitBound (isomGL B) (ctr2b (isomGL B)) (8 * (Fintype.card ι + 1)) := by
  have := algOrbitBound_of_three (G := isomGL B) (𝒞 := ctr2b (isomGL B)) (typeOf B)
    (fun C hC => typeOf_lt B C (ctr2b_finrank_le _ hC))
    (fun C₁ h₁ C₂ h₂ C₃ h₃ e₁ e₂ => by
      obtain ⟨a, b⟩ := typeOf_eq e₁
      obtain ⟨c, d⟩ := typeOf_eq e₂
      exact ctr2b_three_sesq hB hnd h₁ h₂ h₃ a c b d)
  obtain ⟨R, hR, h⟩ := this
  exact ⟨R, by omega, h⟩

/-- **O2b, quadratic kind.** -/
theorem ctr2b_orbits_quad (Q : QuadraticForm K (ι → K)) (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    AlgOrbitBound (isomQ Q) (ctr2b (isomQ Q)) (8 * (Fintype.card ι + 1)) := by
  have := algOrbitBound_of_three (G := isomQ Q) (𝒞 := ctr2b (isomQ Q))
    (typeOf (σ := RingHom.id K) (QuadraticMap.polarBilin Q))
    (fun C hC => typeOf_lt _ C (ctr2b_finrank_le _ hC))
    (fun C₁ h₁ C₂ h₂ C₃ h₃ e₁ e₂ => by
      obtain ⟨a, b⟩ := typeOf_eq e₁
      obtain ⟨c, d⟩ := typeOf_eq e₂
      exact ctr2b_three_quad Q hnd h₁ h₂ h₃ a c b d)
  obtain ⟨R, hR, h⟩ := this
  exact ⟨R, by omega, h⟩

end NikolovSegal.MS.Forms
