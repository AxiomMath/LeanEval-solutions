module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge

set_option maxSynthPendingDepth 3

/-!
# Supports of zero schemes of linear combinations

For an invertible sheaf `M` on `X`, the zero scheme of a section `s` has support the set where `s`
vanishes. We show that the common zero locus of two sections is contained in the zero locus of every
linear combination `a • s + b • t` with `a, b ∈ Γ(X, ⊤)`.

## Main results
* `KLOS.support_add_smul_subset` : `supp Z(s) ∩ supp Z(t) ⊆ supp Z(a • s + b • t)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} (M : X.Modules)
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]

theorem support_add_smul_subset (s t : Γ(M, ⊤)) (a b : Γ(X, ⊤)) :
    ((zeroScheme X M s).support : Set X) ∩ (zeroScheme X M t).support ⊆
      (zeroScheme X M (a • s + b • t)).support := by
  rintro x ⟨hs, ht⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let U' : X.affineOpens := ⟨U, hU⟩
  rw [SetLike.mem_coe] at hs ht ⊢
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U') hxU] at hs ht ⊢
  rw [zeroScheme_ideal]
  rw [zeroScheme_ideal] at hs ht
  set I1 := Ideal.span {a | ∃ φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(X, U),
    a = φ (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s)} with hI1
  set I2 := Ideal.span {a | ∃ φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(X, U),
    a = φ (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)} with hI2
  have h3 : Ideal.span {c | ∃ φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(X, U),
      c = φ (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (a • s + b • t))} ≤ I1 ⊔ I2 := by
    rw [Ideal.span_le]
    rintro c ⟨φ, rfl⟩
    have e1 : ∀ (c : Γ(X, ⊤)) (m : Γ(M, ⊤)), M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (c • m) =
        (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op c) • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op m :=
      fun c m => Stacks.ProjectiveFromSections.resM_smul le_top c m
    rw [map_add, e1, e1, map_add, map_smul, map_smul]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨φ, rfl⟩))) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨φ, rfl⟩)))
  have h4 : x ∈ X.zeroLocus (U := U) (((I1 ⊔ I2 : Ideal Γ(X, U)) : Set Γ(X, U))) := by
    rw [show I1 ⊔ I2 = Ideal.span ((I1 : Set Γ(X, U)) ∪ (I2 : Set Γ(X, U))) by
      rw [Ideal.span_union, Ideal.span_eq, Ideal.span_eq], Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    intro f hf
    rcases hf with hf | hf
    · exact (Scheme.mem_zeroLocus_iff _ _ _).1 hs f hf
    · exact (Scheme.mem_zeroLocus_iff _ _ _).1 ht f hf
  exact Scheme.zeroLocus_mono X (fun c hc => h3 hc) h4

end KLOS
end
