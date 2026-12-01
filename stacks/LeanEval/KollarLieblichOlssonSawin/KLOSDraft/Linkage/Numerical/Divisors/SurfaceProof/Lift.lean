module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.TensorPow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Calculus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.BridgeConv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus

set_option maxSynthPendingDepth 3

/-!
# Prime divisors from irreducible zero loci

An irreducible zero locus of a nonzero section of `L^{⊗ a}` (`L` ample of class `[mH]`) is the
closure of a codimension-one point `D'`, and `D' ~sa H`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem exists_prime_of_irreducible_zero (hX : NPVar X k f) (H : CodimOne X)
    (hH : IsAmpleDiv (primeDiv H)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L) (m : ℕ) (hm : 1 ≤ m)
    (hL : HasDivClass L (m • primeDiv H)) (a : ℕ) (ha : 1 ≤ a) (t : Γ(Nt L a, ⊤)) (ht : t ≠ 0)
    (hirr : IsIrreducible (zeroSetOf (Nt L a) t)) :
    ∃ D' : CodimOne X, zeroSetOf (Nt L a) t = closure {D'.1} ∧
      LinSimilarAmple (primeDiv D') (primeDiv H) := by
  haveI : Stacks.Ample.IsInvertibleModule X (Nt L a) :=
    Stacks.SheafOfModules.Invertible.tensorPower_isInvertible _ _ _ _
  obtain ⟨D', hD'⟩ := Link.Lift.exists_codimOne_of_irreducible (Nt L a) t ht hirr
  have hz : zeroSetOf (Nt L a) t = closure {D'.1} := hD'
  refine ⟨D', hz, Lsim.isAmpleDiv_of_ample_section_aux D' L hLa a ha t hz, hH, ?_⟩
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (Nt L a) :=
    isInvertible_Nt L a
  have hη : genericPoint X ∉ zeroSetOf (Nt L a) t := by
    rw [hz]
    intro h
    have h1 : D'.1 ⤳ genericPoint X := specializes_iff_mem_closure.2 h
    have h2 : genericPoint X ⤳ D'.1 := genericPoint_specializes _
    have h3 : D'.1 = genericPoint X := h1.antisymm h2 |>.eq
    have h4 : coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.2 fun b _ => genericPoint_specializes b
    have := D'.2
    rw [h3, h4] at this
    exact zero_ne_one this
  have hgv : Lsim.genVal (Nt L a) t ≠ 0 := Lsim.genVal_ne_zero_of_notMem_zeroSetOf hη
  have hcls := ODB.hasDivClass_ordAt (L := Nt L a) hgv
  set r := Lsim.ordAt (Nt L a) (Lsim.genVal (Nt L a) t) D'.1 with hr
  have hrpos : 0 < r := (Lsim.ordAt_pos_iff_mem_zeroSetOf hgv D').2 (by
    rw [hz]; exact subset_closure rfl)
  have hE : (fun y : CodimOne X => Lsim.ordAt (Nt L a) (Lsim.genVal (Nt L a) t) y.1) =
      r • primeDiv D' := by
    funext y
    by_cases hy : y = D'
    · subst hy; simp [primeDiv, hr]
    · have h0 : ¬ 0 < Lsim.ordAt (Nt L a) (Lsim.genVal (Nt L a) t) y.1 := by
        rw [Lsim.ordAt_pos_iff_mem_zeroSetOf hgv y, hz]
        intro hmem
        exact hy (Subtype.ext (Lsim.eq_of_mem_closure_codimOne D'.2 y.2 hmem))
      have h1 := Lsim.ordAt_genVal_nonneg t y.1
      simp [primeDiv, Pi.single_eq_of_ne hy]
      omega
  rw [hE] at hcls
  have hcl2 : HasDivClass (Nt L a) ((a • (m • primeDiv H) : Div X)) := hL.tpow a
  have hle := hcls.linEquiv hcl2
  refine ⟨r, (a * m : ℕ), hrpos.ne', ?_, ?_⟩
  · exact_mod_cast (Nat.mul_pos ha hm).ne'
  · convert hle using 2
    push_cast
    rw [mul_smul, natCast_zsmul, natCast_zsmul]

end KLOS

end
