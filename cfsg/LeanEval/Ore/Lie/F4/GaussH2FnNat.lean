module

public import LeanEval.Ore.Lie.F4.GaussH2FnShift

/-!
# H2′ char-free: `Fn`, `En` as matrices of `yCoeff`, `xCoeff`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]

theorem Fn_apply (j : Fin τ.rank) (n : ℕ) (a b : Fin (nLab τ)) :
    Fn τ K j n a b =
      yCoeff τ K j n (Finsupp.single ((posEquiv τ).symm b) 1) ((posEquiv τ).symm a) := by
  have h1 : Fn τ K j n a b = ((yCoeff τ ℤ j n (Finsupp.single ((posEquiv τ).symm b) 1)
      ((posEquiv τ).symm a) : ℤ) : K) := by
    have e : Fn τ K j n a b = (((Ay τ j a b).coeff n : ℤ) : K) := rfl
    rw [e, Ay, natMat_apply, coeff_yOp_X_single_apply]
  rw [h1]
  have := congrArg (fun v => v ((posEquiv τ).symm a))
    (mapRange_yCoeff_single (f := Int.castRingHom K) j n ((posEquiv τ).symm b))
  simpa using this

theorem Fn_eq_natMat (j : Fin τ.rank) (n : ℕ) : Fn τ K j n = natMat τ K (yCoeff τ K j n) := by
  ext a b
  rw [natMat_apply, Fn_apply]

theorem En_apply (j : Fin τ.rank) (n : ℕ) (a b : Fin (nLab τ)) :
    En τ K j n a b =
      xCoeff τ K j n (Finsupp.single ((posEquiv τ).symm b) 1) ((posEquiv τ).symm a) := by
  have h1 : En τ K j n a b = ((xCoeff τ ℤ j n (Finsupp.single ((posEquiv τ).symm b) 1)
      ((posEquiv τ).symm a) : ℤ) : K) := by
    have e : En τ K j n a b = (((AxP τ j a b).coeff n : ℤ) : K) := rfl
    rw [e, AxP, natMat_apply, coeff_xOp_X_single_apply]
  rw [h1]
  have := congrArg (fun v => v ((posEquiv τ).symm a))
    (mapRange_xCoeff_single (f := Int.castRingHom K) j n ((posEquiv τ).symm b))
  simpa using this

theorem En_eq_natMat (j : Fin τ.rank) (n : ℕ) : En τ K j n = natMat τ K (xCoeff τ K j n) := by
  ext a b
  rw [natMat_apply, En_apply]

end CFSG.LeanEval.Ore.Chev
