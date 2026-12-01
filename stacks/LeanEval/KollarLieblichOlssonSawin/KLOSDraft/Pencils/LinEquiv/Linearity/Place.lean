module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Linearity.Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Linearity.Trdeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Linearity.Geom

set_option maxSynthPendingDepth 3

/-!
# Book 6.1.13 (2) / 6.5.4 (1),(2): a geometrically integral vertical divisor is `k`-rational
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem isKRational_aux (hN : IsNormalScheme X) [CharZero k] :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 →
      ∀ y : CodimOne X, IsVertical F y → IsGeomIntegralDiv f y → IsKRational F y := by
  intro F htr y hv hy
  letI := functionFieldAlgebra f
  letI : Algebra k (X.residueField y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation y.1).hom.toAlgebra
  have hk : ∀ c : k, algebraMap k X.functionField c ∈ pencilRing F y.1 := fun c =>
    ⟨F.algebraMap_mem c, algebraMap_mem_range_stalk f c y.1⟩
  let R : Subalgebra k F :=
    { carrier := {z | (z : X.functionField) ∈ pencilRing F y.1}
      mul_mem' := by
        intro a b ha hb
        exact mul_mem (show (a : X.functionField) ∈ pencilRing F y.1 from ha) hb
      add_mem' := by
        intro a b ha hb
        exact add_mem (show (a : X.functionField) ∈ pencilRing F y.1 from ha) hb
      one_mem' := by
        show (((1 : F)) : X.functionField) ∈ pencilRing F y.1
        exact one_mem _
      zero_mem' := by
        show (((0 : F)) : X.functionField) ∈ pencilRing F y.1
        exact zero_mem _
      algebraMap_mem' := fun c => hk c }
  have hval : ∀ z : F, z ≠ 0 → z ∈ R ∨ z⁻¹ ∈ R := by
    intro z hz
    have hz0 : (z : X.functionField) ≠ 0 := by simpa using hz
    rcases stalk_valuation hN y z hz0 with h1 | h1
    · exact Or.inl ⟨z.2, h1⟩
    · exact Or.inr ⟨(z⁻¹).2, by simpa using h1⟩
  have hnt : ∃ z : F, z ∉ R := by
    by_contra hcon
    push Not at hcon
    apply hv
    ext z
    refine ⟨fun hz => hz.1, fun hz => ?_⟩
    exact hcon ⟨z, hz⟩
  let A := X.presheaf.stalk y.1
  let g : A →+* X.functionField := algebraMap A X.functionField
  have hginj : Function.Injective g := IsFractionRing.injective A X.functionField
  let e : A ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun a b h => hginj (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
  have hsymm : ∀ x : g.range, g (e.symm x) = (x : X.functionField) := by
    intro x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  let ψ : R →+* X.functionField := (F.val.comp R.val).toRingHom
  have hψ : ∀ r : R, ψ r ∈ g.range := fun r => r.2.2
  let φ1 : R →+* g.range := ψ.codRestrict g.range hψ
  let ρ0 : R →+* X.residueField y.1 := (X.residue y.1).hom.comp (e.symm.toRingHom.comp φ1)
  have hcomm : ∀ c : k, ρ0 (algebraMap k R c) = algebraMap k (X.residueField y.1) c := by
    intro c
    have h1 : e.symm (φ1 (algebraMap k R c)) =
        (X.presheaf.germ ⊤ y.1 trivial).hom (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) := by
      apply hginj
      rw [hsymm]
      exact algebraMap_eq_germ f c y.1
    show (X.residue y.1).hom (e.symm (φ1 (algebraMap k R c))) = _
    rw [h1]
    rfl
  let ρ : R →ₐ[k] X.residueField y.1 := { ρ0 with commutes' := hcomm }
  have hnu : ∀ x : R, (∀ u : R, x * u ≠ 1) → ρ x = 0 := by
    intro x hx
    show IsLocalRing.residue A (e.symm (φ1 x)) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    by_contra hmax
    obtain ⟨t, ht⟩ := (IsLocalRing.notMem_maximalIdeal.mp hmax).exists_right_inv
    have h1 : (x : F) * 0 = 0 := mul_zero _
    have hxK : ((x : F) : X.functionField) * g t = 1 := by
      have := congrArg g ht
      rw [map_mul, hsymm, map_one] at this
      exact this
    have hx0 : ((x : F) : X.functionField) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hxK; exact zero_ne_one hxK
    have hxF0 : (x : F) ≠ 0 := by
      intro h0; apply hx0; rw [h0]; rfl
    have hinv : (((x : F)⁻¹ : F) : X.functionField) = g t := by
      rw [IntermediateField.coe_inv]
      exact (eq_inv_of_mul_eq_one_right hxK).symm
    have hw : ((x : F)⁻¹) ∈ R := ⟨((x : F)⁻¹).2, ⟨t, hinv.symm⟩⟩
    apply hx ⟨(x : F)⁻¹, hw⟩
    apply Subtype.ext
    exact mul_inv_cancel₀ hxF0
  have hκ : ∀ a : R, IsAlgebraic k (ρ a) → ∃ c : k, ρ a = algebraMap k (X.residueField y.1) c :=
    fun a ha => residueField_algebraic_of_isGeomIntegralDiv f y hy (ρ a) ha
  have main := residue_mem_base_of_trdeg_one htr R hval ρ hnu hnt hκ
  intro r hr
  have hrF : r ∈ F := hr.1
  obtain ⟨c, hc⟩ := main ⟨⟨r, hrF⟩, hr⟩
  refine ⟨c, ?_⟩
  rintro ⟨u, hu, hu1⟩
  have hu' : (⟨u, hu.1⟩ : F) ∈ R := hu
  have hprod : ((⟨⟨r, hrF⟩, hr⟩ : R) - algebraMap k R c) * ⟨⟨u, hu.1⟩, hu⟩ = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact hu1
  have := congrArg ρ hprod
  rw [map_mul, map_sub, hc, AlgHom.commutes, sub_self, zero_mul, map_one] at this
  exact zero_ne_one this

end KLOS

end
