module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LReg.Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureQuotientStalk
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.StalkPrimes

set_option maxSynthPendingDepth 3

/-!
# Geometry of the local ring at a point of `A ∩ V` (book 8.9.6)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.CoreProof

variable {X : Scheme.{u}} {k : Type u} [Field k] [IsIntegral X] [IsLocallyNoetherian X]

/-- A point `x ∈ A ∩ V` is closed in the curve `A`, and `𝒪_{X,x}` has dimension `d + 1`. -/
theorem height_eq_zero_of_mem_inter (f : X ⟶ Spec (.of k)) [IsProper f] (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (a : X) (ha : height a = 1) (h : X) (hpr : ¬ closure {a} ⊆ closure {h})
    (x : X) (hxa : x ∈ closure {a}) (hxh : x ∈ closure {h}) :
    height x = 0 ∧ ringKrullDim (X.presheaf.stalk x) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
  have hne : x ≠ a := by
    rintro rfl
    exact hpr (closure_minimal (Set.singleton_subset_iff.2 hxh) isClosed_closure)
  have hle : x ≤ a := Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 hxa)
  have hlt : x < a :=
    lt_iff_le_not_ge.2 ⟨hle, fun hge => hne (Stacks.Chow.scheme_eq_of_le_of_le hle hge)⟩
  have h0 : height x = 0 := by
    have := height_add_one_le hlt
    rw [ha] at this
    have h1 : height x + 1 ≤ 0 + 1 := by simpa using this
    have := (ENat.add_le_add_iff_right (by simp)).1 h1
    exact le_antisymm this bot_le
  refine ⟨h0, ?_⟩
  have h1 := height_add_coheight_eq (f := f) x
  rw [hdX, h0] at h1
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
  simpa using h1.symm

/-- The stalk at `x` of the ideal sheaf of `closure {h}` is the prime of `𝒪_{X,x}` cutting out `h`. -/
theorem exists_prime_stalk_integralComponentAt (h x : X) (hxh : x ∈ closure {h}) :
    ∃ p : PrimeSpectrum (X.presheaf.stalk x), X.fromSpecStalk x p = h ∧
      IdealSheafData.stalk (Stacks.Chow.integralComponentAt h) x = p.asIdeal := by
  obtain ⟨p, hp⟩ := Stacks.Chow.exists_fromSpecStalk_eq (specializes_iff_mem_closure.2 hxh)
  refine ⟨p, hp, ?_⟩
  subst hp
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_eq_stalk]
  exact Stacks.Chow.stalkIdeal_integralComponentAt_fromSpecStalk x p

/-- If an ideal is contained in `𝔪` and `𝔪` is the only prime containing it, its radical is `𝔪`. -/
theorem radical_eq_maximalIdeal_of_forall_prime {R : Type*} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (hI : ∀ P : Ideal R, P.IsPrime → I ≤ P → P = IsLocalRing.maximalIdeal R)
    (hle : I ≤ IsLocalRing.maximalIdeal R) : I.radical = IsLocalRing.maximalIdeal R := by
  rw [Ideal.radical_eq_sInf]
  refine le_antisymm (sInf_le ⟨hle, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩) ?_
  exact le_sInf fun J hJ => (hI J hJ.2 hJ.1).ge

/-- Two strict specializations below a height-one point are impossible. -/
theorem eq_of_specializes_of_mem_closure (a : X) (ha : height a = 1) (x y : X) (hx : height x = 0)
    (hxy : y ⤳ x) (hya : y ∈ closure {a}) (hne : y ≠ a) : y = x := by
  by_contra hyx
  have hxy' : x ≤ y := Scheme.le_iff_specializes.2 hxy
  have hya' : y ≤ a := Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 hya)
  have h1 : x < y :=
    lt_iff_le_not_ge.2 ⟨hxy', fun hge => hyx (Stacks.Chow.scheme_eq_of_le_of_le hge hxy')⟩
  have h2 : y < a :=
    lt_iff_le_not_ge.2 ⟨hya', fun hge => hne (Stacks.Chow.scheme_eq_of_le_of_le hya' hge)⟩
  have h3 := height_add_one_le h1
  have h4 := height_add_one_le h2
  rw [hx] at h3
  rw [ha] at h4
  have h5 : (1 : ℕ∞) ≤ height y := by simpa using h3
  have h6 : (1 : ℕ∞) + 1 ≤ 1 := le_trans (add_le_add_left h5 1 |>.trans (by simpa [add_comm] using h4)) le_rfl
  have : (2 : ℕ∞) ≤ 1 := by simpa [one_add_one_eq_two] using h6
  exact absurd this (by decide)

end KLOS.CoreProof

end
