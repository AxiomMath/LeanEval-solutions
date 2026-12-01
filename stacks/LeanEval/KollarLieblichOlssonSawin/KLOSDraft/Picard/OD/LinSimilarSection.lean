module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Sim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.ZeroSupp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External

set_option maxSynthPendingDepth 3

/-!
# `exists_section_of_linSimilar` from the OD bridge (book 8.9.6 (2) ⇒ (1))

If `s ~sa H` and `L` has class `[m H]`, then `L^{⊗ b}` has a section with divisor `m a [s]`, where
`a s ~ b H` (`a, b > 0`, `Sim.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem exists_section_of_linSimilar_aux (hX : NPVar X k f) (H s : CodimOne X)
    (hs : LinSimilarAmple (primeDiv s) (primeDiv H)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) (hm : 1 ≤ m)
    (hL : HasDivClass L (m • primeDiv H)) :
    ∃ (e : ℕ) (M : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M)
      (t : Γ(M, ⊤)), 1 ≤ e ∧
      Nonempty (M ≅ Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (e : ℤ)) ∧
      ((Stacks.Chow.zeroSchemeOfSection X M t).support : Set X) = closure {s.1} := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.isProper
  obtain ⟨a, b, ha, hb, hab⟩ := exists_pos_of_linSimilar hX.normal f (primeDiv_nonneg' s)
    (primeDiv_nonneg' H) (primeDiv_ne_zero s) hs.2.2
  have hcls := hL.tpow b
  have e1 : LinEquiv X ((m * a) • primeDiv s) (b • (m • primeDiv H)) := by
    have := linEquiv_nsmul m hab
    rw [← mul_smul] at this
    rw [smul_comm]
    exact this
  have hpos : 1 ≤ m * a := Nat.mul_pos hm ha
  obtain ⟨t, ht, hord⟩ := exists_section_of_effective_linEquiv hcls (E := (m * a) • primeDiv s)
    (fun y => nsmul_nonneg (primeDiv_nonneg' s y) _) e1
  refine ⟨b, tpow X L b, inferInstance, t, hb, ⟨Iso.refl _⟩, ?_⟩
  rw [zeroSchemeOfSection_support_eq_zeroSetOf _ ht, zeroSetOf_eq_supp ht hord,
    supp_nsmul_primeDiv s hpos]

end KLOS.ODB

end
