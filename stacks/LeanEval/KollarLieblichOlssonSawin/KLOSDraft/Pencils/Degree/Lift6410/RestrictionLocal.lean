module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreSectionBridge

set_option maxSynthPendingDepth 3

/-!
# Local algebra for `fibre_restriction_mult` (book 6.4.12)

* a section of an invertible sheaf whose zero scheme misses the generic point has nonzero generic
  value;
* two elements of `𝒪_{X,w}` (`X` normal) with the same orders at all codimension-one points
  through `w` generate the same ideal.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim Stacks.Divisors

universe u

namespace KLOS.Lift6410.RL

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]

theorem genVal_ne_zero_of_notMem_support (t : Γ(M, ⊤))
    (h : genericPoint X ∉ (Stacks.Chow.zeroSchemeOfSection X M t).support) : genVal M t ≠ 0 := by
  intro h0
  haveI hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M := inferInstance
  have htop := (IdealSheafData.stalk_eq_top_iff_notMem_support
    (Stacks.Chow.zeroSchemeOfSection X M t) (genericPoint X)).mpr h
  obtain ⟨U, eU, -, hzU, -⟩ := Stacks.Chow.exists_affine_frame_subset X M (genericPoint X) ⊤ trivial
  have : Nonempty (U : X.Opens) := ⟨⟨genericPoint X, hzU⟩⟩
  have hideal : (Stacks.Divisors.zeroScheme X M t).ideal U =
      Ideal.span {Stacks.Divisors.frameSections X M eU (M.presheaf.map (homOfLE le_top).op t)} :=
    Stacks.Divisors.zeroScheme_ideal_of_trivialization X M t U
      (Stacks.Divisors.frameSections X M eU) _ rfl
  have hspan := IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := U) hzU hideal
  obtain ⟨m, hm, hsa⟩ := Stacks.ChernCap42.isCoordinateAt_frameSections M t eU (genericPoint X) hzU
  have h0' : (ConcreteCategory.hom (M.presheaf.germ ⊤ (genericPoint X) trivial)) t = 0 := h0
  rw [h0'] at hsa
  have hc0 : (X.germToFunctionField U.1)
      (Stacks.Divisors.frameSections X M eU (M.presheaf.map (homOfLE le_top).op t)) = 0 := by
    have h3 := (hm.toGenericStalk (isTrivializedNear_of_isInvertible M (genericPoint X))).injective
      (a₁ := (X.germToFunctionField U.1)
        (Stacks.Divisors.frameSections X M eU (M.presheaf.map (homOfLE le_top).op t))) (a₂ := 0)
      (by rw [← hsa]; simp)
    exact h3
  have hg0 : X.presheaf.germ U.1 (genericPoint X) hzU
      (Stacks.Divisors.frameSections X M eU (M.presheaf.map (homOfLE le_top).op t)) = 0 := by
    exact hc0
  have : IdealSheafData.stalk (Stacks.Divisors.zeroScheme X M t) (genericPoint X) = ⊤ := htop
  rw [hspan, hg0, Ideal.span_singleton_eq_bot.mpr rfl] at this
  exact bot_ne_top this

theorem dvd_of_ord_le [IsNormal X] (w : X) (a b : X.presheaf.stalk w)
    (ha : algebraMap (X.presheaf.stalk w) X.functionField a ≠ 0)
    (hb : algebraMap (X.presheaf.stalk w) X.functionField b ≠ 0)
    (h : ∀ y : X, coheight y = 1 → y ⤳ w →
      X.ord (algebraMap (X.presheaf.stalk w) X.functionField b) y ≤
        X.ord (algebraMap (X.presheaf.stalk w) X.functionField a) y) : b ∣ a := by
  set A := algebraMap (X.presheaf.stalk w) X.functionField a
  set Bb := algebraMap (X.presheaf.stalk w) X.functionField b
  have hz : A * Bb⁻¹ ≠ 0 := mul_ne_zero ha (inv_ne_zero hb)
  obtain ⟨c, hc⟩ := Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord w hz (fun y hy hyw => by
    rw [Scheme.ord_mul ha (inv_ne_zero hb), KLOS.ord_inv hb]
    have := h y hy hyw
    omega)
  refine ⟨c, ?_⟩
  apply IsFractionRing.injective (X.presheaf.stalk w) X.functionField
  rw [map_mul]
  change A = _ 
  rw [hc]
  field_simp
  rfl

theorem span_eq_of_ord_eq [IsNormal X] (w : X) (a b : X.presheaf.stalk w)
    (ha : algebraMap (X.presheaf.stalk w) X.functionField a ≠ 0)
    (hb : algebraMap (X.presheaf.stalk w) X.functionField b ≠ 0)
    (h : ∀ y : X, coheight y = 1 → y ⤳ w →
      X.ord (algebraMap (X.presheaf.stalk w) X.functionField a) y =
        X.ord (algebraMap (X.presheaf.stalk w) X.functionField b) y) :
    Ideal.span {a} = Ideal.span {b} :=
  Ideal.span_singleton_eq_span_singleton.mpr
    (associated_of_dvd_dvd (dvd_of_ord_le w b a hb ha fun y hy hyw => (h y hy hyw).le)
      (dvd_of_ord_le w a b ha hb fun y hy hyw => (h y hy hyw).ge))

end KLOS.Lift6410.RL

end
