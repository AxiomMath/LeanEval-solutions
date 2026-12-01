module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Helpers
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.GLemmas

set_option maxSynthPendingDepth 3

/-!
# Tensor powers and degrees of curves
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {Y : Scheme.{u}} {k : Type u} [Field k] [IsIntegral Y] [IsLocallyNoetherian Y]

/-- `Nt A a` is invertible. -/
theorem isInvertible_Nt (A : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    (a : ℕ) : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (Nt A a) :=
  Stacks.SheafOfModules.Invertible.tensorPower_isInvertible Y.presheaf Y.ringCatSheaf.2 A a

/-- A positive tensor power of an ample invertible sheaf is ample. -/
theorem isAmple_Nt (A : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple Y A) (a : ℕ) (ha : 1 ≤ a) : Scheme.Modules.IsAmple Y (Nt A a) :=
  (AlgebraicGeometry.isAmple_iff_tensorPower_isAmple Y A a ha).1 hA

/-- `(A^{⊗ a})^{⊗ b} ≅ A^{⊗ ab}`, by induction on `b` from the successor and multiplication
comparisons of the tensor powers. -/
theorem Nt_Nt_iso (A : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    (a b : ℕ) :
    haveI := isInvertible_Nt A a
    Nonempty (Nt (Nt A a) b ≅ Nt A (a * b)) := by
  haveI := isInvertible_Nt A a
  induction b with
  | zero => exact ⟨Iso.refl _⟩
  | succ b ih =>
    obtain ⟨i⟩ := ih
    exact ⟨(Stacks.SheafOfModules.TensorPower.tensorPowerReindex Y.presheaf Y.ringCatSheaf.2
        (Nt A a) (show ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 by push_cast; rfl)) ≪≫
      (Stacks.SheafOfModules.TensorPower.tensorPowerSuccIso Y.presheaf Y.ringCatSheaf.2
        (Nt A a) b).symm ≪≫
      Stacks.SheafOfModules.TensorPower.tensorSheafMapIso Y.presheaf Y.ringCatSheaf.2 i
        (Iso.refl (Nt A a)) ≪≫
      Stacks.SheafOfModules.TensorPower.tensorPowerMulIso Y.presheaf Y.ringCatSheaf.2 A
        (a * b : ℕ) a ≪≫
      Stacks.SheafOfModules.TensorPower.tensorPowerReindex Y.presheaf Y.ringCatSheaf.2 A
        (show ((a * b : ℕ) : ℤ) + a = ((a * (b + 1) : ℕ) : ℤ) by push_cast; ring)⟩

/-- The degree of a curve with respect to `A^{⊗ a}` is `a` times its degree with respect to `A`. -/
theorem cycleDegree_Nt (g : Y ⟶ Spec (.of k)) [IsProper g] (A : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A] (a : ℕ) (z : Y)
    (hz : height z = 1) :
    haveI := isInvertible_Nt A a
    cycleDegree k g (Nt A a) z = a * cycleDegree k g A z := by
  haveI := isInvertible_Nt A a
  have hd : (height z).toNat = 1 := by rw [hz]; rfl
  unfold cycleDegree
  by_cases h : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme ≤
      ((height z).toNat : WithBot ℕ∞)
  · rw [dif_pos h, dif_pos h]
    have key : ∀ (d : ℕ) (h : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme ≤ d)
        (hd : d = 1),
        intersectionNumber k g (Stacks.Chow.integralComponentAt z).subschemeι d h
          (fun _ => Nt A a) =
        a * intersectionNumber k g (Stacks.Chow.integralComponentAt z).subschemeι d h (fun _ => A) := by
      rintro d h rfl
      have := intersectionNumber_tensorPowers (k := k) (f := g)
        (Stacks.Chow.integralComponentAt z).subschemeι 1 h A (fun _ => a) (fun _ => Nt A a)
        (fun _ => ⟨Iso.refl _⟩)
      simpa using this
    exact key _ h hd
  · rw [dif_neg h, dif_neg h]; simp

end KLOS

end
