module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Scheme2aAux

/-!
# Forms families: the case 2a scheme (idempotent in the centre of the commutant)

`BLUEPRINT-MSForms.md` §2.  Case 2a: `V|Ĺ` semisimple and the centre of the commutant has a nontrivial idempotent; `Y Ĺ = N(Z(C))` (stabiliser of the isotypic decomposition).  This file assembles the scheme from `Scheme2aAux.lean`.

**References.** Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984); Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, Ch. 4; the scheme count is the Mann–Shalev step of Nikolov–Segal, *On finitely generated profinite groups, I*, Ann. Math. 165 (2007) (arXiv 1102.3037), §§ on the class bound.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
variable [Fintype K] {Ŝ G : Subgroup (GL ι K)} {σ : K →+* K} {ε : K}
  {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- Semilinear conjugation with `φ = id` is conjugation `g ↦ A g A⁻¹`. -/
lemma semiConj_refl_apply (A g : GL ι K) : semiConj A (RingEquiv.refl K) g = A * g * A⁻¹ :=
  Units.ext (by rw [semiConj_val]; simp [semiM])

/-- An element of `H` conjugates `H` to itself. -/
lemma map_semiConj_refl_self {H : Subgroup (GL ι K)} {h : GL ι K} (hh : h ∈ H) :
    H.map (semiConj h (RingEquiv.refl K)).toMonoidHom = H := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, semiConj_refl_apply]
    exact H.mul_mem (H.mul_mem hh hy) (H.inv_mem hh)
  · intro hx
    refine ⟨h⁻¹ * x * h, H.mul_mem (H.mul_mem (H.inv_mem hh) hx) hh, ?_⟩
    simp [semiConj_refl_apply, mul_assoc]

/-- A subgroup normalises the centre of its own commutant. -/
lemma le_normSet_commCenter (H : Subgroup (GL ι K)) :
    H ≤ normSet ((commCenter H : Subalgebra K (Matrix ι ι K)) : Set (Matrix ι ι K)) := by
  intro h hh X
  have := commCenter_iff (map_semiConj_refl_self hh) X
  rw [← cj_def] at *
  exact this

/-- **Scheme 2a** (isotypic decomposition; `Y = N(Z)`, `Z` the centre of the commutant). -/
theorem hasScheme_D2a (hF : FormFamilyData Ŝ G σ ε B) (hS : LargeSimple Ŝ) {b : ℕ}
    (hO : AlgOrbitBound G (ctr2a Ŝ) b) : HasScheme (D2a Ŝ) b := by
  classical
  obtain ⟨R, hR, hO'⟩ := hO
  have hfin : R.Finite := Set.toFinite R
  have hle' : ∀ L : Subgroup (StatedProj Ŝ), liftS Ŝ L ≤ Ŝ := by
    rintro L x ⟨y, _, rfl⟩
    exact y.2
  refine hasScheme_of_linear (D := D2a Ŝ) hF.autSemilinear
    (fun H => normSet ((commCenter H : Subalgebra K (Matrix ι ι K)) : Set (Matrix ι ι K)))
    (fun L _ => le_normSet_commCenter _) ?_ ?_ ?_ ?_
  · intro L _ g hg X
    rw [← cj_def, cj_of_mem_scalars hg]
  · intro L hL
    exact not_le_normSet_commCenter hF.scalarComm (fun H hH => hS.minIndex_gt H hH) _ hL.2
  · intro A φ _ L _ hmap
    exact map_normSet A φ (fun X => commCenter_iff hmap X)
  · refine ⟨(fun r : Subalgebra K (Matrix ι ι K) => normSet (r : Set (Matrix ι ι K))) '' R,
      (Nat.card_image_le hfin).trans hR, ?_⟩
    intro L hL
    obtain ⟨r, hr, g, hg, hCg⟩ := hO' (commCenter (liftS Ŝ L))
      ⟨liftS Ŝ L, hle' L, hL.1, hL.2, rfl⟩
    refine ⟨normSet (r : Set (Matrix ι ι K)), ⟨r, hr, rfl⟩, g, RingEquiv.refl K,
      hF.normalizes g hg, ?_⟩
    apply map_normSet
    intro X
    have : semiM g (RingEquiv.refl K) X ∈ ((commCenter (liftS Ŝ L) : Subalgebra K _) :
        Set (Matrix ι ι K)) ↔ X ∈ (r : Set (Matrix ι ι K)) := by
      rw [hCg]
      constructor
      · rintro ⟨Y, hY, hYX⟩
        have : Y = X := semiM_injective g (RingEquiv.refl K) ((cj_def g Y).trans hYX)
        exact this ▸ hY
      · intro hX
        exact ⟨X, hX, (cj_def g X).symm⟩
    exact this.symm

end NikolovSegal.MS.Forms
