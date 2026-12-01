module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.GLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.TensorPowerClass
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.IntegralDivisorGeneration
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.GysinZeroSectionDischarge

set_option maxSynthPendingDepth 3

/-!
# (GD) `Z(t') = G` implies `G ~ (M m) H`

The meromorphic section of `N = L^{⊗ M}` given by `t'` is regular with Weil divisor `[G]`, so
`[N] = [G]` in `Cl(X)`; also `[N] = M [L] = M m [H]`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Opposite

universe u

namespace KLOS.GProofs

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The class of an invertible sheaf with a nonzero section whose zero scheme is an integral
closed subscheme `E` is the class of the prime divisor `E`. -/
theorem class_eq_of_zeroScheme_eq (N : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
    (t : Γ(N, (⊤ : X.Opens))) (ht : t ≠ 0) (E : X.IdealSheafData) [IsIntegral E.subscheme]
    (hE : Stacks.Divisors.zeroScheme X N t = E) :
    ∃ hcart : Stacks.Divisors.IsEffectiveCartierDivisor E,
      weilDivisorClassOfInvertibleSheaf X N =
        ((PrimeDivisor.ofEffectiveCartier E hcart).toWeilDivisor : weilDivisorClassGroup X) := by
  have hcart : Stacks.Divisors.IsEffectiveCartierDivisor E := by
    obtain ⟨σ, rfl⟩ := Stacks.Chow.exists_sections_eval_eq N t
    rw [← hE]
    exact Stacks.Divisors.isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero X N σ ht
  refine ⟨hcart, ?_⟩
  haveI : N.IsQuasicoherent := isQuasicoherent_of_isInvertible N
  have hs := isRegularMeromorphicSection_ofGenericStalk_germ N t ht
  rw [weilDivisorClassOfInvertibleSheaf_eq X N _ hs]
  congr 1
  refine Subtype.ext (funext fun Z => ?_)
  rw [weilDivisorOfMeromorphicSection_apply]
  obtain ⟨U, eU, -, hxU, -⟩ := Stacks.Chow.exists_affine_frame_subset X N Z.genericPoint ⊤ trivial
  haveI : Nonempty (U : X.Opens) := ⟨⟨Z.genericPoint, hxU⟩⟩
  have hideal : (Stacks.Divisors.zeroScheme X N t).ideal U =
      Ideal.span {(Stacks.Divisors.frameSections X N eU
        (N.presheaf.map (homOfLE le_top).op t))} :=
    zeroScheme_ideal_of_trivialization X N t U (Stacks.Divisors.frameSections X N eU) _ rfl
  rw [hE] at hideal
  rw [ord_eq_toWeilDivisor_val_of_stalk_eq_span hcart Z _
      (IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := U) hxU hideal),
    Scheme.algebraMap_germ_eq_germToFunctionField X hxU]
  exact orderOfVanishingMeromorphic_ofGenericStalk_germ N t hs Z eU hxU

end KLOS.GProofs

namespace KLOS.GProofs

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

attribute [local instance] isInvertible_sheafObj_of_presheaf

/-- **(GD)** If `Z(t') = G` (prime divisor) and `L ~ m H` then `G ~ (M m) H`. -/
theorem linEquiv_of_zeroScheme_eq (hX : NPVar X k f) (H : CodimOne X)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ)
    (hL : HasDivClass L (m • primeDiv H)) (M : ℕ) (t' : Γ(Nt L M, ⊤)) (G : CodimOne X)
    (hG : Stacks.Chow.zeroSchemeOfSection X (Nt L M) t' = Stacks.Chow.integralComponentAt G.1) :
    LinEquiv X (primeDiv G) ((M * m) • primeDiv H) := by
  set e := codimOneEquivPrimeDivisor X
  haveI : IsIntegral (Stacks.Chow.integralComponentAt G.1).subscheme :=
    Stacks.Chow.isIntegral_integralComponentAt G.1
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (Nt L M) :=
    isInvertible_tensorPower L (M : ℤ)
  have hG' : Stacks.Divisors.zeroScheme X (Nt L M) t' = Stacks.Chow.integralComponentAt G.1 := hG
  have ht : t' ≠ 0 := by
    rintro rfl
    rw [Stacks.Divisors.zeroScheme_zero_eq_bot] at hG'
    have h1 := congrArg (fun I : X.IdealSheafData => (I.support : Set X)) hG'
    simp only [Stacks.Chow.coe_support_integralComponentAt] at h1
    have h2 : genericPoint X ∈ closure ({G.1} : Set X) := by
      rw [← h1]; simp
    have h3 : G.1 = genericPoint X :=
      ((specializes_iff_mem_closure.2 h2).antisymm (genericPoint_specializes G.1)).eq
    have h4 : coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.2 fun b _ => genericPoint_specializes b
    have := G.2
    rw [h3, h4] at this
    exact zero_ne_one this
  obtain ⟨hcart, hcl⟩ := class_eq_of_zeroScheme_eq (Nt L M) t' ht _ hG'
  -- the prime divisor of `E` is `e G`
  have hZ : PrimeDivisor.ofEffectiveCartier (Stacks.Chow.integralComponentAt G.1) hcart = e G :=
    rfl
  rw [hZ, weilDivisorClassOfInvertibleSheaf_tensorPower L M] at hcl
  have hsingle : ∀ (x : CodimOne X) (W : PrimeDivisor X),
      primeDiv x (e.symm W) = (e x).toWeilDivisor.val W := by
    intro x W
    by_cases hW : W = e x
    · subst hW
      simp [primeDiv]
    · rw [PrimeDivisor.toWeilDivisor_val_of_ne hW]
      have : e.symm W ≠ x := fun h => hW (by rw [← h, Equiv.apply_symm_apply])
      simp [primeDiv, Pi.single_apply, this]
  obtain ⟨W, hW, hWc⟩ := hL
  have hW' : W = (m : ℤ) • (e H).toWeilDivisor := by
    refine Subtype.ext (funext fun Y => ?_)
    have := hW (e.symm Y)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    change ((m • primeDiv H) (e.symm Y)) = (m : ℤ) * (e H).toWeilDivisor.val Y
    rw [Pi.smul_apply, hsingle, nsmul_eq_mul]
  have hcls : (((e G).toWeilDivisor - ((M * m : ℕ) : ℤ) • (e H).toWeilDivisor : WeilDivisor X) :
      weilDivisorClassGroup X) = 0 := by
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, sub_eq_zero, ← hcl]
    change M • weilDivisorClassOfInvertibleSheaf X L = _
    rw [hWc, hW', QuotientAddGroup.mk_zsmul, ← natCast_zsmul, smul_smul]
    push_cast
    rfl
  have hE := (isPrincipal_iff_class_eq_zero _).mpr hcls
  have hG'' : IsPrincipal X (primeDiv G - (M * m) • primeDiv H) := by
    convert hE using 2
    funext x
    change primeDiv G x - ((M * m) • primeDiv H) x =
      (e G).toWeilDivisor.val (e x) - (((M * m : ℕ) : ℤ) * (e H).toWeilDivisor.val (e x))
    rw [Pi.smul_apply, nsmul_eq_mul, ← hsingle G, ← hsingle H, Equiv.symm_apply_apply]
  exact hG''

end KLOS.GProofs

end
