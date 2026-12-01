module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.CommClassesData
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.CommClassesAssemble

/-!
# Dictionary between stable subspaces and submodules over `K[S]`
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.CommClasses

open Matrix Module

variable {n : ℕ} {K : Type} [Field K] {S : Set (Matrix (Fin n) (Fin n) K)}

theorem mem_centralizer_iff_isLin (x : Matrix (Fin n) (Fin n) K) :
    x ∈ Subalgebra.centralizer K S ↔ IsLin (GenRing S) (Matrix.toLin' x) := by
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h r m
    have key : ∀ a : Module.End K (Fin n → K), a ∈ genAlg S →
        ∀ m, Matrix.toLin' x (a m) = a (Matrix.toLin' x m) := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨M, hM, rfl⟩ := hy
        intro m
        have := congrArg (fun z => Matrix.toLin' z m) (h M hM)
        simp only [Matrix.toLin'_mul, Module.End.mul_apply] at this
        exact this.symm
      | algebraMap r => intro m; simp [Module.algebraMap_end_apply]
      | add y z _ _ hy hz => intro m; rw [LinearMap.add_apply, map_add, hy m, hz m]; rfl
      | mul y z _ _ hy hz => intro m; simp [hz m, hy (z m)]
    exact key _ (GenRing.valHom_mem r) m
  · intro h M hM
    refine Matrix.toLin'.injective (LinearMap.ext fun m => ?_)
    have := h (GenRing.ofMem (Matrix.toLin' M) (toLin_mem_genAlg hM)) m
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    exact this.symm

end NikolovSegal.MS.PSL.CommClasses
