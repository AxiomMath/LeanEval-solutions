module

public import Mathlib

/-!
# Aschbacher's geometric classes for `SL_n(K)` (definitions)

For a field `K` and `V = Fin n → K`, predicates on subgroups `H ≤ SL_n(K)` expressing that `H`
preserves one of the geometric structures of Aschbacher's theorem (M. Aschbacher, *On the maximal
subgroups of the finite classical groups*, Invent. Math. 76 (1984); Kleidman–Liebeck, *The subgroup
structure of the finite classical groups*, Ch. 4), in the case of the linear groups:

* `𝒞₁` `IsReducibleSL`: a proper nonzero subspace;
* `𝒞₂` `IsImprimitiveSL`: a decomposition `V = W₁ ⊕ ⋯ ⊕ W_t`, `t ≥ 2`, into equidimensional
  subspaces, permuted by `H`;
* `𝒞₃` `PreservesFieldExtensionSL`: an extension field `E ⊆ End_K(V)` of prime degree `s ∣ n`,
  normalised by `H` (`H` acts `E`-semilinearly);
* `𝒞₄` `PreservesTensorDecompositionSL`: `V ≅ V₁ ⊗ V₂`, `2 ≤ dim V₁ < dim V₂`, `H ≤ GL(V₁) ⊗ GL(V₂)`;
* `𝒞₅` `IsSubfieldTypeSL`: up to scalars and conjugation, `H` is realised over a proper subfield;
* `𝒞₆` `NormalizesSymplecticTypeSL`: `H` normalises an irreducible `r`-group (`r ≠ char K`) all
  of whose characteristic abelian subgroups are cyclic;
* `𝒞₇` `PreservesTensorInducedSL`: `V ≅ ⨂_{i < t} W`, `t ≥ 2`, `dim W ≥ 2`, `H ≤ (GL(W) ≀ S_t)`;
* `𝒞₈` `PreservesFormSL`: a nondegenerate alternating/symmetric bilinear, quadratic, or hermitian
  form, up to scalars.

The predicates are deliberately at least as inclusive as Aschbacher's classes (e.g. `𝒞₆` asks for
irreducibility over `K` only, `𝒞₅` allows every proper subfield): the residual class — maximal
subgroups satisfying none of them — is then contained in Aschbacher's class `𝒮`.
`AschbacherGeometricSL H` is the disjunction.
-/

@[expose] public section

namespace RandomGeneration

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The linear map of `V = Fin n → K` given by `g ∈ SL_n(K)`. -/
noncomputable def slLin (g : SpecialLinearGroup (Fin n) K) : (Fin n → K) →ₗ[K] (Fin n → K) :=
  Matrix.toLin' (g : Matrix (Fin n) (Fin n) K)

/-- `𝒞₁`: `H` stabilises a proper nonzero subspace. -/
def IsReducibleSL (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∃ U : Submodule K (Fin n → K), U ≠ ⊥ ∧ U ≠ ⊤ ∧ ∀ g ∈ H, U.map (slLin g) = U

/-- `𝒞₂`: `H` permutes the summands of a decomposition of `V` into `t ≥ 2` nonzero subspaces of
equal dimension. -/
def IsImprimitiveSL (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∃ (t : ℕ) (W : Fin t → Submodule K (Fin n → K)), 2 ≤ t ∧ DirectSum.IsInternal W ∧
    (∀ i, W i ≠ ⊥) ∧ (∀ i j, Module.finrank K (W i) = Module.finrank K (W j)) ∧
    ∀ g ∈ H, ∀ i, ∃ j, (W i).map (slLin g) = W j

/-- `𝒞₃`: `H` normalises a subfield `E` of `End_K(V)` of prime degree `s ∣ n` over `K`. -/
def PreservesFieldExtensionSL (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∃ (s : ℕ) (E : Subalgebra K (Module.End K (Fin n → K))), s.Prime ∧ s ∣ n ∧ IsField E ∧
    Module.finrank K E = s ∧
    ∀ g ∈ H, ∀ e ∈ E, slLin g ∘ₗ e ∘ₗ slLin g⁻¹ ∈ E

/-- `𝒞₄`: `H` preserves a tensor decomposition `V ≅ K^a ⊗ K^b` with `2 ≤ a < b`. -/
def PreservesTensorDecompositionSL (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∃ (a b : ℕ) (e : (Fin n → K) ≃ₗ[K] TensorProduct K (Fin a → K) (Fin b → K)), 2 ≤ a ∧ a < b ∧
    ∀ g ∈ H, ∃ (x : Module.End K (Fin a → K)) (y : Module.End K (Fin b → K)),
      e.toLinearMap ∘ₗ slLin g = TensorProduct.map x y ∘ₗ e.toLinearMap

/-- `𝒞₅`: after a change of basis `A` and up to scalars, `H` has entries in a proper subfield. -/
def IsSubfieldTypeSL (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∃ (K₀ : Subfield K) (A : GL (Fin n) K), K₀ ≠ ⊤ ∧
    ∀ g ∈ H, ∃ c : Kˣ, ∀ i j,
      ((A⁻¹ : GL (Fin n) K) * (c • (g : Matrix (Fin n) (Fin n) K)) * (A : Matrix (Fin n) (Fin n) K))
        i j ∈ K₀

/-- `𝒞₆`: `H` normalises an `r`-subgroup `R` (`r ≠ char K` prime) acting irreducibly on `V`, all of
whose characteristic abelian subgroups are cyclic (an `r`-group of symplectic type). -/
def NormalizesSymplecticTypeSL (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∃ (r : ℕ) (R : Subgroup (SpecialLinearGroup (Fin n) K)), r.Prime ∧ r ≠ ringChar K ∧
    IsPGroup r R ∧
    (∀ U : Submodule K (Fin n → K), (∀ g ∈ R, U.map (slLin g) = U) → U = ⊥ ∨ U = ⊤) ∧
    (∀ A : Subgroup R, A.Characteristic → IsMulCommutative A → IsCyclic A) ∧
    H ≤ Subgroup.normalizer (R : Set (SpecialLinearGroup (Fin n) K))

/-- `𝒞₇`: `H` preserves a tensor-induced decomposition `V ≅ ⨂_{i < t} K^m` (`t ≥ 2`, `m ≥ 2`):
each element acts as a tensor product of linear maps followed by a permutation of the factors. -/
def PreservesTensorInducedSL (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∃ (m t : ℕ) (e : (Fin n → K) ≃ₗ[K] PiTensorProduct K (fun _ : Fin t => Fin m → K)),
    2 ≤ t ∧ 2 ≤ m ∧
    ∀ g ∈ H, ∃ (σ : Equiv.Perm (Fin t)) (x : Fin t → Module.End K (Fin m → K)),
      e.toLinearMap ∘ₗ slLin g =
        (PiTensorProduct.reindex K (fun _ : Fin t => Fin m → K) σ).toLinearMap ∘ₗ
          PiTensorProduct.map x ∘ₗ e.toLinearMap

/-- `𝒞₈`: `H` preserves, up to scalars, a nondegenerate alternating or symmetric bilinear form, a
quadratic form with nondegenerate polar form, or a nondegenerate hermitian form (for an
involutory field automorphism `σ`). -/
def PreservesFormSL (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  (∃ B : LinearMap.BilinForm K (Fin n → K), B.Nondegenerate ∧ (B.IsSymm ∨ B.IsAlt) ∧
    ∀ g ∈ H, ∃ c : K, ∀ x y, B (slLin g x) (slLin g y) = c * B x y) ∨
  (∃ Q : QuadraticForm K (Fin n → K), (QuadraticMap.polarBilin Q).Nondegenerate ∧
    ∀ g ∈ H, ∃ c : K, ∀ x, Q (slLin g x) = c * Q x) ∨
  (∃ (σ : K ≃+* K) (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₛₗ[(σ : K →+* K)] K),
    σ ≠ RingEquiv.refl K ∧ (∀ a, σ (σ a) = a) ∧ B.Nondegenerate ∧ (∀ x y, B x y = σ (B y x)) ∧
    ∀ g ∈ H, ∃ c : K, ∀ x y, B (slLin g x) (slLin g y) = c * B x y)

/-- `H` lies in one of Aschbacher's geometric classes `𝒞₁, …, 𝒞₈`. -/
def AschbacherGeometricSL (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  IsReducibleSL H ∨ IsImprimitiveSL H ∨ PreservesFieldExtensionSL H ∨
    PreservesTensorDecompositionSL H ∨ IsSubfieldTypeSL H ∨ NormalizesSymplecticTypeSL H ∨
    PreservesTensorInducedSL H ∨ PreservesFormSL H

/-- The preimage in `SL_n(K)` of a subgroup of `PSL_n(K)`. -/
def pslPreimage (M : Subgroup (ProjectiveSpecialLinearGroup (Fin n) K)) :
    Subgroup (SpecialLinearGroup (Fin n) K) :=
  M.comap (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin n) K)))

end RandomGeneration
