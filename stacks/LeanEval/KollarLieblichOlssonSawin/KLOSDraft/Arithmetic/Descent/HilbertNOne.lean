module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertNCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertSetBasic

set_option maxSynthPendingDepth 3

/-!
# `IsHilbertSetN 1` versus `IsHilbertSet`
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

/-- Mapping a polynomial along a ring isomorphism of domains and then to fraction fields is
mapping to the fraction field and then along an isomorphism of fraction fields. -/
theorem exists_map_fraction_eq {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Field K] [Field L] [Algebra A K] [Algebra B L] [IsFractionRing A K]
    [IsFractionRing B L] (h : A ≃+* B) (f : A[X]) :
    ∃ φ : K ≃+* L, (f.map (h : A →+* B)).map (algebraMap B L) =
      (f.map (algebraMap A K)).map (φ : K →+* L) := by
  let φ : K ≃+* L := IsFractionRing.ringEquivOfRingEquiv h
  have hφ : (φ : K →+* L).comp (algebraMap A K) = (algebraMap B L).comp (h : A →+* B) := by
    refine RingHom.ext fun a => ?_
    show IsFractionRing.ringEquivOfRingEquiv h (algebraMap A K a) = algebraMap B L (h a)
    erw [IsLocalization.ringEquivOfRingEquiv_eq]
  exact ⟨φ, by rw [Polynomial.map_map, Polynomial.map_map, hφ]⟩

/-- Irreducibility over the fraction field is transported along a ring isomorphism. -/
theorem irreducible_map_fraction_iff {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Field K] [Field L] [Algebra A K] [Algebra B L] [IsFractionRing A K]
    [IsFractionRing B L] (h : A ≃+* B) (f : A[X]) :
    Irreducible (f.map (algebraMap A K)) ↔
      Irreducible ((f.map (h : A →+* B)).map (algebraMap B L)) := by
  obtain ⟨φ, hφ⟩ := exists_map_fraction_eq (K := K) (L := L) h f
  rw [hφ]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ).toMulEquiv).symm

theorem separable_map_fraction_iff {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Field K] [Field L] [Algebra A K] [Algebra B L] [IsFractionRing A K]
    [IsFractionRing B L] (h : A ≃+* B) (f : A[X]) :
    (f.map (algebraMap A K)).Separable ↔
      ((f.map (h : A →+* B)).map (algebraMap B L)).Separable := by
  obtain ⟨φ, hφ⟩ := exists_map_fraction_eq (K := K) (L := L) h f
  rw [hφ]
  exact (Polynomial.separable_map (φ : K →+* L)).symm

/-- `k[X] ≃ k[T₁]`, `X ↦ T₀`. -/
def polyEquivMv1 (k : Type*) [Field k] : k[X] ≃ₐ[k] MvPolynomial (Fin 1) k :=
  (MvPolynomial.pUnitAlgEquiv k).symm.trans
    (MvPolynomial.renameEquiv k (⟨fun _ => 0, fun _ => PUnit.unit, fun _ => rfl, fun i => Subsingleton.elim _ _⟩ : PUnit.{1} ≃ Fin 1))

theorem polyEquivMv1_X (k : Type*) [Field k] : polyEquivMv1 k X = MvPolynomial.X 0 := by
  simp [polyEquivMv1]

theorem eval_polyEquivMv1 (k : Type*) [Field k] (a : Fin 1 → k) (p : k[X]) :
    MvPolynomial.eval a (polyEquivMv1 k p) = p.eval (a 0) := by
  have : (MvPolynomial.eval a).comp ((polyEquivMv1 k : k[X] ≃ₐ[k] _) : k[X] →+* _) =
      Polynomial.evalRingHom (a 0) := by
    refine Polynomial.ringHom_ext (fun x => ?_) ?_
    · simp only [RingHom.comp_apply, coe_evalRingHom]
      simpa using congrArg (MvPolynomial.eval a) ((polyEquivMv1 k).commutes x)
    · simp [polyEquivMv1_X]
  exact congrArg (fun F => F p) this

theorem isHilbertSet_iff_isHilbertSetN_one {k : Type*} [Field k] [CharZero k] (H : Set k) :
    IsHilbertSet H ↔ IsHilbertSetN 1 {a : Fin 1 → k | a 0 ∈ H} := by
  let ι : k[X] ≃+* MvPolynomial (Fin 1) k := (polyEquivMv1 k).toRingEquiv
  have hι : ∀ p, ι p = polyEquivMv1 k p := fun p => rfl
  have hιevalhom : ∀ a : Fin 1 → k, (MvPolynomial.eval a).comp (ι : k[X] →+* _) =
      Polynomial.evalRingHom (a 0) := fun a =>
    RingHom.ext fun p => eval_polyEquivMv1 k a p
  constructor
  · rintro ⟨m, f, g, hg, hf, hsub⟩
    refine ⟨m, fun i => (f i).map (ι : k[X] →+* _), ι g,
      (map_ne_zero_iff _ ι.injective).2 hg, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (irreducible_map_fraction_iff (K := RatFunc k) (L := FracN k 1) ι (f i)).1
        ((((hf i).1.isPrimitive (hf i).2.1.ne').irreducible_iff_irreducible_map_fraction_map
          (K := RatFunc k)).1 (hf i).1)
    · rw [natDegree_map_eq_of_injective ι.injective]; exact (hf i).2.1
    · exact (separable_map_fraction_iff (K := RatFunc k) (L := FracN k 1) ι (f i)).1 (hf i).2.2
    · rintro a ⟨ha, hai⟩
      refine hsub ⟨?_, fun i => ?_⟩
      · rwa [hι, eval_polyEquivMv1] at ha
      · have := hai i
        rwa [Polynomial.map_map, hιevalhom] at this
  · rintro ⟨m, f, g, hg, hf, hsub⟩
    refine isHilbertSet_of_frac (fun i => (f i).map (ι.symm : MvPolynomial (Fin 1) k →+* k[X]))
      (ι.symm g) ((map_ne_zero_iff _ ι.symm.injective).2 hg) (fun i => ⟨?_, ?_⟩) ?_
    · have := (irreducible_map_fraction_iff (K := FracN k 1) (L := RatFunc k) ι.symm (f i)).1
        (hf i).1
      exact this
    · rw [natDegree_map_eq_of_injective ι.symm.injective]; exact (hf i).2.1
    · rintro c ⟨hc, hci⟩
      let a : Fin 1 → k := fun _ => c
      have h1 : MvPolynomial.eval a = (Polynomial.evalRingHom c).comp
          (ι.symm : MvPolynomial (Fin 1) k →+* k[X]) := by
        refine RingHom.ext fun x => ?_
        obtain ⟨p, rfl⟩ := ι.surjective x
        have := congrArg (fun F => F p) (hιevalhom a)
        simpa using this
      refine (hsub (a := a) ⟨?_, fun i => ?_⟩ : a 0 ∈ H)
      · rw [show MvPolynomial.eval a g = (ι.symm g).eval c by rw [h1]; rfl]
        exact hc
      · have := hci i
        rw [Polynomial.map_map] at this
        rwa [h1, ← Polynomial.map_map] at *

end KLOS.Descent

end
