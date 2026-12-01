module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.QS2DImage
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.QS2DDescentAux

/-!
# Descent of an absolutely irreducible `T ≤ SL_2(F)` to its trace field

Part of node 11 (`quasisimple_two_dim`, B5, `n = 2`) of `BLUEPRINT-AbsIrr.md` (§2).  The main
result `exists_conj_mem_sl2Sub`: a finite-field absolutely irreducible subgroup `T ≤ SL_2(F)` whose
traces lie in a subfield `K` is `GL_2(F)`-conjugate into `SL_2(K)` (`sl2Sub K`).  The proof uses
`kform_conj` (a `K`-form of `F²` stable under `T`, from `QS2DDescentAux.lean`).

Literature: Dickson's classification of subgroups of `PSL_2(q)` and the standard trace-field/
`K`-form descent (Wedderburn's little theorem; cf. Huppert, *Endliche Gruppen I*, II.8).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS

variable {F : Type} [Field F]

/-- **Trace-field descent.**  If `T ≤ SL_2(F)` (`F` finite) is absolutely irreducible (its
`F`-span is `M_2(F)`) and all traces of `T` lie in a subfield `K`, then `T` is `GL_2(F)`-conjugate
into `SL_2(K)`.  (Proof: the `K`-span `A` of `T` has `K`-dimension 4 by non-degeneracy of the trace
form, is not a division ring by Wedderburn, so contains a rank-one `u wᵀ`; then `A u` is a
`K`-form of `F²` stable under `T`.) -/
theorem exists_conj_mem_sl2Sub [Finite F] (T : Subgroup (SpecialLinearGroup (Fin 2) F))
    (hT : AbsIrrSL T) (K : Subfield F)
    (hK : ∀ t ∈ T, (t : Matrix (Fin 2) (Fin 2) F).trace ∈ K) :
    ∃ g : GL (Fin 2) F, ∀ t ∈ T, ∃ s ∈ sl2Sub K,
      Matrix.SpecialLinearGroup.toGL s = g * Matrix.SpecialLinearGroup.toGL t * g⁻¹ := by
  classical
  let P : Set (Matrix (Fin 2) (Fin 2) F) := {m | ∃ t ∈ T, (t : Matrix (Fin 2) (Fin 2) F) = m}
  have h1 : (1 : Matrix (Fin 2) (Fin 2) F) ∈ P := ⟨1, T.one_mem, rfl⟩
  have hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact ⟨s * t, T.mul_mem hs ht, by simp⟩
  have hspan : Submodule.span F P = ⊤ := by
    have : P = ((↑) : SpecialLinearGroup (Fin 2) F → Matrix (Fin 2) (Fin 2) F) ''
        (T : Set (SpecialLinearGroup (Fin 2) F)) := by
      rfl
    rw [this]; exact hT
  have htr : ∀ x ∈ P, x.trace ∈ K := by
    rintro _ ⟨t, ht, rfl⟩; exact hK t ht
  obtain ⟨g, hg⟩ := kform_conj K P h1 hmul hspan htr
  refine ⟨g, fun t ht => ?_⟩
  have hM := hg _ ⟨t, ht, rfl⟩
  let M : Matrix (Fin 2) (Fin 2) F := (g : Matrix (Fin 2) (Fin 2) F) * t * ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  let MK : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hMK : (algebraMap K F).mapMatrix MK = M := by ext i j; rfl
  have hdetM : M.det = 1 := by
    have h1 : (g : Matrix (Fin 2) (Fin 2) F).det * ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = 1 := by
      rw [← Matrix.det_mul]; simp
    simp only [M, Matrix.det_mul, t.2, mul_one]
    exact h1
  have hdetMK : MK.det = 1 := by
    apply (algebraMap K F).injective
    rw [RingHom.map_det, hMK, hdetM, map_one]
  refine ⟨Matrix.SpecialLinearGroup.map K.subtype ⟨MK, hdetMK⟩,
    ⟨⟨MK, hdetMK⟩, Subgroup.mem_top _, rfl⟩, ?_⟩
  apply Units.ext
  ext i j
  rfl

end NikolovSegal.MS.Forms.AbsIrr
