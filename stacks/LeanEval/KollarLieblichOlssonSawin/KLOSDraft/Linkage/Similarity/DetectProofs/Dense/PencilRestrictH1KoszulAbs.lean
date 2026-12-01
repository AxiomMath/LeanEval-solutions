module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.Algebra.Homology.ShortComplex.Exact

set_option maxSynthPendingDepth 3

/-!
# Abstract wiring of the Koszul filtration: from an exact complex to the short exact sequences
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

namespace KLOS.Lsim.Dense

variable {C : Type u} [Category.{v} C] [Abelian C] [HasZeroObject C]

/-- The cycle objects `Z p = Im (K_p ⟶ K_{p-1})` of a chain complex `K_• ` indexed by `ℕ` (with
`d q : K (q+1) ⟶ K q`); `Z 0 = 0`. -/
def koszulZ (K : ℕ → C) (d : ∀ q, K (q + 1) ⟶ K q) : ℕ → C
  | 0 => 0
  | q + 1 => Abelian.image (d q)

/-- The short exact sequence `0 → Z_{q+2} → K_{q+1} → Z_{q+1} → 0` of an exact complex. -/
def koszulSES (K : ℕ → C) (d : ∀ q, K (q + 1) ⟶ K q) (hdd : ∀ q, d (q + 1) ≫ d q = 0) (q : ℕ) :
    ShortComplex C where
  X₁ := Abelian.image (d (q + 1))
  X₂ := K (q + 1)
  X₃ := Abelian.image (d q)
  f := Abelian.image.ι (d (q + 1))
  g := Abelian.factorThruImage (d q)
  zero := by
    rw [← cancel_mono (Abelian.image.ι (d q))]
    simp [hdd]

theorem koszulSES_shortExact (K : ℕ → C) (d : ∀ q, K (q + 1) ⟶ K q)
    (hdd : ∀ q, d (q + 1) ≫ d q = 0) (q : ℕ)
    (hex : (ShortComplex.mk (d (q + 1)) (d q) (hdd q)).Exact) :
    (koszulSES K d hdd q).ShortExact := by
  have hzero : d (q + 1) ≫ Abelian.factorThruImage (d q) = 0 := by
    rw [← cancel_mono (Abelian.image.ι (d q))]; simp [hdd]
  let φ1 : ShortComplex.mk (d (q + 1)) (Abelian.factorThruImage (d q)) hzero ⟶
          ShortComplex.mk (d (q + 1)) (d q) (hdd q) :=
    ⟨𝟙 _, 𝟙 _, Abelian.image.ι (d q), by simp, by simp⟩
  have e1 : Epi φ1.τ₁ := (inferInstance : Epi (𝟙 _))
  have e2 : IsIso φ1.τ₂ := (inferInstance : IsIso (𝟙 _))
  have e3 : Mono φ1.τ₃ := (inferInstance : Mono (Abelian.image.ι (d q)))
  have h1 := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ1).2 hex
  let φ2 : ShortComplex.mk (d (q + 1)) (Abelian.factorThruImage (d q)) hzero ⟶
          koszulSES K d hdd q :=
    ⟨Abelian.factorThruImage (d (q + 1)), 𝟙 _, 𝟙 _, by simp [koszulSES], by simp [koszulSES]⟩
  have f1 : Epi φ2.τ₁ := (inferInstance : Epi (Abelian.factorThruImage (d (q + 1))))
  have f2 : IsIso φ2.τ₂ := (inferInstance : IsIso (𝟙 _))
  have f3 : Mono φ2.τ₃ := (inferInstance : Mono (𝟙 _))
  have h2 := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ2).1 h1
  haveI : Mono (koszulSES K d hdd q).f := by dsimp [koszulSES]; infer_instance
  haveI : Epi (koszulSES K d hdd q).g := by dsimp [koszulSES]; infer_instance
  exact ShortComplex.ShortExact.mk' h2 inferInstance inferInstance

/-- In an abelian category, for an exact short complex the image of `f` is the kernel of `g`. -/
def imageIsoKernelOfExact (S : ShortComplex C) (h : S.Exact) : Abelian.image S.f ≅ kernel S.g := by
  have hzero : Abelian.image.ι S.f ≫ S.g = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage S.f)]
    simp [S.zero]
  let S' : ShortComplex C := ShortComplex.mk (Abelian.image.ι S.f) S.g hzero
  let φ : S ⟶ S' := ⟨Abelian.factorThruImage S.f, 𝟙 _, 𝟙 _, by simp [S'], by simp [S']⟩
  have e1 : Epi φ.τ₁ := (inferInstance : Epi (Abelian.factorThruImage S.f))
  have e2 : IsIso φ.τ₂ := (inferInstance : IsIso (𝟙 _))
  have e3 : Mono φ.τ₃ := (inferInstance : Mono (𝟙 _))
  have h' : S'.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 h
  haveI : Mono S'.f := (inferInstance : Mono (Abelian.image.ι S.f))
  exact IsLimit.conePointUniqueUpToIso h'.fIsKernel (limit.isLimit (parallelPair S.g 0))

end KLOS.Lsim.Dense

end
