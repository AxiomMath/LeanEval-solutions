module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Rings
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Assembly657.Bridges
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField

set_option maxSynthPendingDepth 3

/-!
# `k` is algebraically closed in the residue field at a geometrically integral prime divisor
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.Plin

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- A nonzero germ is a nonunit of the stalk at a codimension-one point iff its order is positive. -/
theorem mem_maximalIdeal_iff_ord {y : X} (hy : coheight y = 1) (s : X.presheaf.stalk y) :
    s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) ↔
      algebraMap (X.presheaf.stalk y) X.functionField s = 0 ∨
        0 < X.ord (algebraMap (X.presheaf.stalk y) X.functionField s) y := by
  have hinj : Function.Injective (algebraMap (X.presheaf.stalk y) X.functionField) :=
    IsFractionRing.injective _ _
  by_cases hs0 : s = 0
  · simp [hs0]
  have hx0 : algebraMap (X.presheaf.stalk y) X.functionField s ≠ 0 :=
    fun h => hs0 (hinj (by simpa using h))
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  simp only [hx0, false_or]
  have hnn : 0 ≤ X.ord (algebraMap (X.presheaf.stalk y) X.functionField s) y :=
    (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hx0).1 ⟨s, rfl⟩
  constructor
  · intro hnu
    by_contra hnot
    have h0 : X.ord (algebraMap (X.presheaf.stalk y) X.functionField s) y = 0 := by omega
    have : (algebraMap (X.presheaf.stalk y) X.functionField s)⁻¹ ∈
        (algebraMap (X.presheaf.stalk y) X.functionField).range := by
      refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy (inv_ne_zero hx0)).2 ?_
      rw [ord_inv hx0, h0]; norm_num
    obtain ⟨u, hu⟩ := this
    apply hnu
    refine IsUnit.of_mul_eq_one u (hinj ?_)
    rw [map_mul, map_one, hu, mul_inv_cancel₀ hx0]
  · intro hpos hu
    obtain ⟨u, hu1⟩ := hu.exists_right_inv
    have h1 : algebraMap (X.presheaf.stalk y) X.functionField s *
        algebraMap (X.presheaf.stalk y) X.functionField u = 1 := by
      rw [← map_mul, hu1, map_one]
    have hu0 : algebraMap (X.presheaf.stalk y) X.functionField u ≠ 0 := fun h => by
      rw [h, mul_zero] at h1; exact zero_ne_one h1
    have hnnu := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hu0).1 ⟨u, rfl⟩
    have h2 : X.ord (algebraMap (X.presheaf.stalk y) X.functionField s *
        algebraMap (X.presheaf.stalk y) X.functionField u) y = X.ord 1 y := by rw [h1]
    rw [Scheme.ord_mul hx0 hu0, ord_one] at h2
    omega


variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **Residue field at the generic point of a geometrically irreducible closed subscheme**:
if `ι : Z ⟶ X` makes `ι ≫ f` geometrically irreducible and `ι (η_Z)` has codimension one, then the
residue of an element of `𝒪_{X,y}` satisfying a nonzero polynomial over `k` modulo `𝔪_y` is
the residue of a constant. -/
theorem residue_aux [CharZero k] {Z : Scheme.{u}} [IrreducibleSpace Z] (ι : Z ⟶ X)
    (hirr : GeometricallyIrreducible (ι ≫ f))
    (hcod : coheight (ι (genericPoint Z)) = 1) :
    letI := functionFieldAlgebra f
    ∀ x : X.functionField, 0 ≤ X.ord x (ι (genericPoint Z)) → ∀ P : k[X], P ≠ 0 →
      (aeval x P = 0 ∨ 0 < X.ord (aeval x P) (ι (genericPoint Z))) →
      ∃ c : k, x = algebraMap k _ c ∨ 0 < X.ord (x - algebraMap k _ c) (ι (genericPoint Z)) := by
  letI := functionFieldAlgebra f
  intro x hx P hP hPx
  by_cases hx0 : x = 0
  · exact ⟨0, Or.inl (by simp [hx0])⟩
  have htf := geometricallyIrreducible_tfae_functionField k Z (ι ≫ f) (genericPoint Z)
    (genericPoint_spec Z)
  have hsep := (htf.out 1 3).1 hirr
  set η := genericPoint Z with hη
  set y' := ι η with hy'
  -- ring homomorphisms
  let kS : k →+* X.presheaf.stalk y' :=
    (X.presheaf.germ ⊤ y' trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  let ρ : X.presheaf.stalk y' →+* X.residueField y' := (X.residue y').hom
  let ψ : k →+* X.residueField y' := ρ.comp kS
  let φ : X.residueField y' →+* Z.residueField η := (ι.residueFieldMap η).hom
  let θ : k →+* Z.residueField η :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (ι ≫ f).appTop ≫ Z.Γevaluation η).hom
  have hθ : φ.comp ψ = θ := by
    ext c
    have h1 := Scheme.Γevaluation_naturality_apply ι η
      (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
    exact h1
  have hcompat : (algebraMap (X.presheaf.stalk y') X.functionField).comp kS =
      algebraMap k X.functionField := by
    ext c
    exact Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) trivial
      (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
  obtain ⟨s, hs⟩ := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hcod hx0).2 hx
  set t : X.presheaf.stalk y' := P.eval₂ kS s with ht
  have hxP : algebraMap (X.presheaf.stalk y') X.functionField t = aeval x P := by
    rw [ht, Polynomial.hom_eval₂, hcompat, hs, aeval_def]
  have htm : t ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y') := by
    rw [mem_maximalIdeal_iff_ord hcod, hxP]; exact hPx
  have hρt : ρ t = 0 := (IsLocalRing.residue_eq_zero_iff t).2 htm
  have hr : P.eval₂ ψ (ρ s) = 0 := by
    have : ρ t = P.eval₂ ψ (ρ s) := by rw [ht, Polynomial.hom_eval₂]
    rw [← this]; exact hρt
  have hφ : P.eval₂ θ (φ (ρ s)) = 0 := by
    rw [← hθ, ← Polynomial.hom_eval₂, hr, map_zero]
  letI : Algebra k (Z.residueField η) := θ.toAlgebra
  have halg : IsAlgebraic k (φ (ρ s)) := ⟨P, hP, by rw [aeval_def]; exact hφ⟩
  haveI : PerfectField k := PerfectField.ofCharZero
  have hmem : φ (ρ s) ∈ separableClosure k (Z.residueField η) :=
    (mem_separableClosure_iff).2
      (PerfectField.separable_of_irreducible (minpoly.irreducible (IsAlgebraic.isIntegral halg)))
  rw [hsep] at hmem
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
  have h1 : φ (ψ c) = φ (ρ s) := by
    have : φ (ψ c) = θ c := RingHom.congr_fun hθ c
    rw [this]; exact hc
  have h2 : ψ c = ρ s := φ.injective h1
  have h3 : ρ (s - kS c) = 0 := by
    rw [map_sub]
    show ρ s - ψ c = 0
    rw [h2]; exact sub_self _
  have h4 : s - kS c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y') :=
    (IsLocalRing.residue_eq_zero_iff _).1 h3
  rw [mem_maximalIdeal_iff_ord hcod] at h4
  have h5 : algebraMap (X.presheaf.stalk y') X.functionField (s - kS c) =
      x - algebraMap k X.functionField c := by
    rw [map_sub, hs]
    exact congrArg (fun z => x - z) (RingHom.congr_fun hcompat c)
  rw [h5] at h4
  refine ⟨c, ?_⟩
  rcases h4 with h4 | h4
  · left; exact sub_eq_zero.1 h4
  · right; exact h4


/-- **Leaf 2 of book 6.5.7 (b).** At a geometrically integral prime divisor `y`: if `x ∈ 𝒪_y`
has a residue satisfying a nonzero polynomial over `k`, then the residue lies in `k`. -/
theorem residue_algebraic_mem {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ y : CodimOne X, IsGeomIntegralDiv f y → ∀ x : X.functionField, 0 ≤ X.ord x y.1 →
      ∀ P : k[X], P ≠ 0 → (aeval x P = 0 ∨ 0 < X.ord (aeval x P) y.1) →
      ∃ c : k, x = algebraMap k _ c ∨ 0 < X.ord (x - algebraMap k _ c) y.1 := by
  letI := functionFieldAlgebra f
  haveI : CharZero k := hX.charZero
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  intro y hy
  letI : IsIntegral (primeDivisorOf y).idealSheaf.subscheme := (primeDivisorOf y).integral
  haveI : GeometricallyIntegral ((primeDivisorOf y).idealSheaf.subschemeι ≫ f) := hy
  have hη : (primeDivisorOf y).idealSheaf.subschemeι
      (genericPoint (primeDivisorOf y).idealSheaf.subscheme) = y.1 :=
    Stacks.Divisors.PrimeDivisor.genericPoint_ofCoheightOne y.1 y.2
  have key := residue_aux (f := f) (primeDivisorOf y).idealSheaf.subschemeι inferInstance
    (by rw [hη]; exact y.2)
  rw [hη] at key
  exact key

end KLOS.Plin

end
