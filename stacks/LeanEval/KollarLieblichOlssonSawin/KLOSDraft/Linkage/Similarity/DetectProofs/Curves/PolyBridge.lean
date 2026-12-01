module

public import StacksFrontier.AlgebraicGeometry.AffineSpaceOpenFieldDescent
public import Mathlib.AlgebraicGeometry.AffineSpace

set_option maxSynthPendingDepth 3

/-!
# Nonempty opens of `𝔸(ι; Spec k)` contain the nonvanishing locus of a polynomial

General version (any finite index type) of `KLOS.Bertini.exists_poly_param_mem`, for the
`k`-rational points `homOfVector (𝟙 _) (ΓSpecIso.inv ∘ a)`. This is the bridge from
scheme-theoretic openness to `IsGeneric`/`IsGeneral`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace KLOS.Lsim.Avoid

variable {k : Type u} [Field k] {ι : Type u}

/-- The rational point of `𝔸(ι; Spec k)` with coordinates `a`. -/
def ratPoint (a : ι → k) : Spec (.of k) ⟶ 𝔸(ι; Spec (.of k)) :=
  AffineSpace.homOfVector (𝟙 (Spec (.of k))) (fun j => (Scheme.ΓSpecIso (.of k)).inv (a j))

theorem ratPoint_eq_specMap_eval (a : ι → k) :
    ratPoint a = Spec.map (CommRingCat.ofHom (MvPolynomial.eval a)) ≫
      (AffineSpace.SpecIso ι (.of k)).inv := by
  set ψ := MvPolynomial.eval a with hψ
  refine AffineSpace.hom_ext ?_ fun i => ?_
  · rw [ratPoint, AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
      ← Spec.map_comp]
    have : (CommRingCat.ofHom (RingHom.id k)) =
        CommRingCat.ofHom (MvPolynomial.C (σ := ι) (R := k)) ≫ CommRingCat.ofHom ψ := by
      ext x
      simp [ψ]
    rw [← this]
    simp
  · rw [ratPoint, AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord]
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ))) (MvPolynomial.X i)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [← h]
    simp [ψ]

/-- A nonempty open of `𝔸(ι; Spec k)` contains all rational points where a fixed nonzero
polynomial does not vanish. -/
theorem exists_poly_of_isOpen (U : (𝔸(ι; Spec (.of k))).Opens) (hU : U.1.Nonempty) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ ∀ a : ι → k, MvPolynomial.eval a P ≠ 0 →
      ∀ p : Spec (.of k), ratPoint a p ∈ U := by
  let e := AffineSpace.SpecIso ι (.of k)
  let h := Scheme.homeoOfIso e
  have hopen : IsOpen (h '' U.1) := h.isOpenMap _ U.isOpen
  have hne : (h '' U.1).Nonempty := hU.image _
  obtain ⟨g, hg0, hg⟩ := AffineSpace.exists_ne_zero_forall_mem_of_isAlgebraic (n := ι)
    k k hopen hne
  refine ⟨g, hg0, fun a ha p => ?_⟩
  set ψ := MvPolynomial.eval a with hψ
  have key : h (ratPoint a p) = (Spec.map (CommRingCat.ofHom ψ)) p := by
    rw [ratPoint_eq_specMap_eval]
    show e.hom.base (e.inv.base ((Spec.map (CommRingCat.ofHom ψ)).base p)) = _
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
    rfl
  refine (h.injective.mem_set_image).mp (hg _ ?_)
  rw [key]
  have hp0 := @Ideal.eq_bot_of_prime k _ (PrimeSpectrum.asIdeal (R := k) p)
    (PrimeSpectrum.isPrime (R := k) p)
  intro hmem
  have hmem0 : ψ (MvPolynomial.map (algebraMap k k) g) ∈ PrimeSpectrum.asIdeal (R := k) p := hmem
  have e1' : ψ (MvPolynomial.map (algebraMap k k) g) = ψ g := by
    rw [Algebra.algebraMap_self, MvPolynomial.map_id]
  have hmem' : ψ g ∈ PrimeSpectrum.asIdeal (R := k) p :=
    (congrArg (· ∈ PrimeSpectrum.asIdeal (R := k) p) e1').mp hmem0
  rw [hp0] at hmem'
  exact ha (by simpa using hmem')

end KLOS.Lsim.Avoid

end
