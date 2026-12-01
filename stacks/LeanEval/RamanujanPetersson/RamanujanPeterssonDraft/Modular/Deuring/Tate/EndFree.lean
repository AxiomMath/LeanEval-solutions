module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.SSEnd
public import Mathlib.LinearAlgebra.FreeModule.PID

set_option maxSynthPendingDepth 3

/-!
# `End_F(E)` is free of rank `2` over `ℤ` (node L10′-3)

`finrank_hom_of_isOrdinary` + torsion-free (a domain of char 0) + finitely generated.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti.Isogeny

variable {F : Type*} [Field F] [Finite F]

/-- **Node L10′-3.** A `ℤ`-basis `e₁, e₂` of `End_F(E)` when `a_E² < 4q`. -/
theorem exists_basis_hom_of_sq_lt (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ)) :
    ∃ e₁ e₂ : Hom W.toAffine W.toAffine,
      ∀ f : Hom W.toAffine W.toAffine, ∃! c : ℤ × ℤ, f = c.1 • e₁ + c.2 • e₂ := by
  classical
  have hfin := SS.module_finite_hom W (SS.frobenius_notMem_range_of_sq_lt W ht)
  haveI : Module.Free ℤ (Hom W.toAffine W.toAffine) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasisOfFinrankEq ℤ (Hom W.toAffine W.toAffine) (SS.finrank_hom W (SS.frobenius_notMem_range_of_sq_lt W ht))
  have key : ∀ c0 c1 : ℤ, b.repr (c0 • b 0 + c1 • b 1) = Finsupp.single 0 c0 + Finsupp.single 1 c1 := by
    intro c0 c1
    rw [map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  refine ⟨b 0, b 1, fun f => ⟨(b.repr f 0, b.repr f 1), ?_, ?_⟩⟩
  · have := b.sum_repr f
    rw [Fin.sum_univ_two] at this
    exact this.symm
  · rintro ⟨c0, c1⟩ hc
    simp only at hc
    have h := congrArg b.repr hc
    rw [key] at h
    have h0 := congrArg (fun g => g 0) h
    have h1 := congrArg (fun g => g 1) h
    simp at h0 h1
    exact Prod.ext h0.symm h1.symm

end RamanujanPetersson
