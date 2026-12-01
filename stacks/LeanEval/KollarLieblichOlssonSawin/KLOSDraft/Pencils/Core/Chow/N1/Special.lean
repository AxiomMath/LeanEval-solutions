module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Universal

set_option maxSynthPendingDepth 3

/-!
# N1.4: specialisation of the universal family at the chart point of a geometric component
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The `k`-algebra map `A → Ω` has a prime kernel, a point of `Spec A`. -/
def kerPt {A : Type u} [CommRing A] [Algebra k A] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (φ : A →ₐ[k] Ω) : PrimeSpectrum A :=
  ⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime _⟩

/-- Lift of `φ : A → Ω` to the residue field at its kernel. -/
def liftRes {A : Type u} [CommRing A] [Algebra k A] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (φ : A →ₐ[k] Ω) : kappa A (kerPt φ) →ₐ[k] Ω :=
  Ideal.ResidueField.liftₐ (kerPt φ).asIdeal φ le_rfl (by
    intro x hx
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
    refine isUnit_iff_ne_zero.2 ?_
    intro h0
    exact hx (by simpa [kerPt] using h0))

theorem liftRes_comp {A : Type u} [CommRing A] [Algebra k A] {Ω : Type u} [Field Ω]
    [Algebra k Ω] (φ : A →ₐ[k] Ω) : (liftRes φ).comp (resHom (k := k) A (kerPt φ)) = φ :=
  Ideal.ResidueField.liftₐ_comp_toAlgHom _ _ _ _

theorem isField_range {A : Type u} [CommRing A] [Algebra k A] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [Algebra.IsAlgebraic k Ω] (φ : A →ₐ[k] Ω) : IsField φ.range := by
  have hint : Algebra.IsIntegral k φ.range := by
    haveI : Algebra.IsAlgebraic k φ.range :=
      Algebra.IsAlgebraic.of_injective φ.range.val Subtype.val_injective
    exact Algebra.IsAlgebraic.isIntegral
  exact isField_of_isIntegral_of_isField' (R := k) (S := φ.range) (Field.toIsField k)

theorem isClosed_kerPt {A : Type u} [CommRing A] [Algebra k A] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [Algebra.IsAlgebraic k Ω] (φ : A →ₐ[k] Ω) :
    IsClosed ({kerPt φ} : Set (PrimeSpectrum A)) := by
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  letI : Field φ.range := (isField_range φ).toField
  have hsurj : Function.Surjective (φ.rangeRestrict : A →+* φ.range) := φ.rangeRestrict_surjective
  have := RingHom.ker_isMaximal_of_surjective (φ.rangeRestrict : A →+* φ.range) hsurj
  have e : RingHom.ker (φ.rangeRestrict : A →+* φ.range) = (kerPt φ).asIdeal := by
    ext x
    simp [kerPt, RingHom.mem_ker, Subtype.ext_iff]
  rw [e] at this
  exact this

/-- The image of the lift to the residue field is the (field) image of `φ`. -/
theorem range_liftRes {A : Type u} [CommRing A] [Algebra k A] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [Algebra.IsAlgebraic k Ω] (φ : A →ₐ[k] Ω) :
    Set.range (liftRes φ) = (φ.range : Set Ω) := by
  have hF := isField_range φ
  letI : Field φ.range := hF.toField
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ (kerPt φ).asIdeal)
      (K := kappa A (kerPt φ)) z
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : φ b' ≠ 0 := by
      intro h0
      apply nonZeroDivisors.ne_zero hb
      rw [Ideal.Quotient.eq_zero_iff_mem]
      simpa [kerPt] using h0
    have e : ∀ c : A, liftRes φ (algebraMap (A ⧸ (kerPt φ).asIdeal) (kappa A (kerPt φ))
        (Ideal.Quotient.mk _ c)) = φ c := by
      intro c
      exact Ideal.ResidueField.liftₐ_algebraMap _ _ _ _ c
    rw [map_div₀, e, e]
    obtain ⟨c, hc⟩ := hF.mul_inv_cancel (a := (⟨φ b', b', rfl⟩ : φ.range))
      (fun h => hb' (congrArg Subtype.val h))
    have hcinv : (c : Ω) = (φ b')⁻¹ := by
      have := congrArg Subtype.val hc
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at this
      exact eq_inv_of_mul_eq_one_right this
    rw [div_eq_mul_inv, ← hcinv]
    exact φ.range.mul_mem ⟨a', rfl⟩ c.2
  · rintro ⟨r, rfl⟩
    exact ⟨algebraMap A (kappa A (kerPt φ)) r, Ideal.ResidueField.liftₐ_algebraMap _ _ _ _ r⟩

namespace SectionCalculus

variable (sc : SectionCalculus f)

/-- **Fibre of the universal family over the chart point of `Γ`**: it is the image of `Γ`. -/
theorem univW_inter_fibre_eq {Ω : Type u} [Field Ω] [Algebra k Ω] (π : Finset (Fin sc.M))
    (φ : sc.Coord π →ₐ[k] Ω) (Γ : Set (XA f Ω))
    (hI : sc.ideal Ω Γ = Submodule.span Ω (Set.range (row π (fun x => φ (MvPolynomial.X x)))))
    (hcut : Γ = ⋂ c ∈ sc.ideal Ω Γ, sc.Bs Ω c) :
    sc.univW π ∩ fibreOver f (specOver k (sc.Coord π))
        (show ↥(Spec (CommRingCat.of (sc.Coord π))) from kerPt φ) = xmap f φ '' Γ := by
  rw [sc.univW_inter_fibre π (kerPt φ)]
  have hrows : sc.rowsBs Ω π (fun x => φ (MvPolynomial.X x)) = Γ :=
    sc.rowsBs_eq_of_ideal π _ Γ hI hcut
  have hT : sc.rowsBs (kappa (sc.Coord π) (kerPt φ)) π
      (fun x => resHom (k := k) (sc.Coord π) (kerPt φ) (MvPolynomial.X x)) =
      xmap f (liftRes φ) '' Γ := by
    ext w
    constructor
    · intro hw
      obtain ⟨w', rfl⟩ := xmap_surjective f (liftRes φ) w
      refine ⟨w', ?_, rfl⟩
      rw [← hrows]
      have := (sc.mem_rowsBs_map (liftRes φ) π _ w').2 hw
      convert this using 2
      funext x
      simp [← liftRes_comp φ]
    · rintro ⟨w', hw', rfl⟩
      rw [← hrows] at hw'
      have := (sc.mem_rowsBs_map (liftRes φ) π
        (fun x => resHom (k := k) (sc.Coord π) (kerPt φ) (MvPolynomial.X x)) w').1
      refine this ?_
      convert hw' using 2
      funext x
      simp [← liftRes_comp φ]
  rw [hT, Set.image_image]
  have := xmap_comp f (resHom (k := k) (sc.Coord π) (kerPt φ)) (liftRes φ)
  rw [liftRes_comp] at this
  rw [this]
  rfl

end SectionCalculus

namespace SectionCalculus

variable (sc : SectionCalculus f)

/-- The pivot set of a component's chart is nonempty (`Γ ≠ X_Ω`). -/
theorem pivots_nonempty [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (J : Set (CodimOne X)) (hcut : sc.Cutout J)
    {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (π : Finset (Fin sc.M))
    (a : Fr π → Ω) (Γ : Set (XA f Ω)) (j : CodimOne X) (hj : j ∈ J)
    (hΓ : IsComp (divA f Ω j.1) Γ)
    (hI : sc.ideal Ω Γ = Submodule.span Ω (Set.range (row π a))) : π.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  have hrange : Set.range (row (∅ : Finset (Fin sc.M)) a) = ∅ := by
    ext c; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨p, -⟩; exact absurd p.2 (Finset.notMem_empty _)
  rw [hrange, Submodule.span_empty] at hI
  have h0 := hcut Ω j hj Γ hΓ
  have : Γ = Set.univ := by
    rw [h0]
    ext w
    simp only [Set.mem_iInter, Set.mem_univ, iff_true]
    intro c hc
    rw [hI] at hc
    have : c = 0 := hc
    subst this
    rw [sc.bs_zero]; trivial
  exact divA_ne_univ hX d hdX Ω j (Set.eq_univ_of_univ_subset (this ▸ hΓ.2.1))

end SectionCalculus

end KLOS.Chow.N1
