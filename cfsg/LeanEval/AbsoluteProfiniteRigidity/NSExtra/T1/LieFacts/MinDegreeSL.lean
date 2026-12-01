module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.FieldTheory.Finite.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.MinDegreeSL.Core
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.MinDegreeSL.Matrices
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.MinDegreeSL.Dual

/-!
# Landazuri–Seitz for `SL_n(q)` (elementary unipotent-radical argument)

For `n ≥ 3`: let `Q ≅ F_q^(n-1)` be the abelian group of matrices `[[1, v], [0, I]]`.  A nontrivial
representation `ρ` of `SL_n(q)` is nontrivial on `Q` (the normal closure of `Q` contains all
transvections, which generate `SL_n(q)`); so `ρ|_Q` contains a nontrivial character `ψ` of `Q`, and
all its conjugates under the Levi factor `SL_{n-1}(q)` (which acts transitively on the `q^(n-1) - 1`
nontrivial characters of `Q ≅ F_q^(n-1)`, i.e. on nonzero linear functionals); the corresponding
eigenspaces are independent, so `dim ρ ≥ q^(n-1) - 1`.  (Landazuri–Seitz 1974; NS12 Prop. 1.22.)
For `n = 2` the torus acts on `Q ≅ F_q` by squares, giving `dim ρ ≥ (q-1)/2`.

## Main results

* `isQuasirandom_SL`: for `n ≥ 3`, `SL_n(F_q)` is `(q^(n-1) - 1)`-quasirandom.
* `isQuasirandom_SL_two`: `SL_2(F_q)` is `((q-1)/2)`-quasirandom.
* `IsQuasirandom.of_surjective`: quasirandomness passes to quotients (surjective images).

## Blueprint

Node `LS-A` (`lieQuasirandomWeak_typeA`, `LS/TypeA`) and the Levi-type nodes `LS-Levi` of
`BLUEPRINT.md`; also feeds `MS/MinIndex`.  The pieces are in `MinDegreeSL/Core.lean` (eigencharacters),
`MinDegreeSL/Matrices.lean` (unipotent radical, Levi factor, transvections) and
`MinDegreeSL/Dual.lean` (additive characters of `F^ι`).

## References

* V. Landazuri, G. Seitz, *On the minimal degrees of projective representations of the finite
  Chevalley groups*, J. Algebra 32 (1974).
* N. Nikolov, D. Segal, arXiv 1102.3037 (Invent. Math. 190 (2012)), Prop. 1.22 ("NS12 Prop. 1.22").
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

open Matrix

section Assembly

variable {F : Type u} [Field F] [Fintype F] {m : ℕ}

/-- If `ρ` is a nontrivial representation of `SL_{m+1}(F)` (`m ≥ 1`), then the character
`c ↦ ψ₀ (u₀ ⬝ c)` of the unipotent radical is an eigenfunction for some `u₀ ≠ 0`. -/
lemma exists_dotChar_mem_eigFun (hm : 1 ≤ m) {d : ℕ}
    (ρ : Matrix.SpecialLinearGroup (Fin (m + 1)) F →* GL (Fin d) ℂ) (hρ : ρ ≠ 1)
    (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀ ≠ 1) :
    ∃ u₀ : Fin m → F, u₀ ≠ 0 ∧ ⇑(dotChar ψ₀ u₀) ∈ eigFun (xHom (K := F) (m := m)) ρ := by
  classical
  have hnt : ρ.comp (xHom (K := F) (m := m)) ≠ 1 := by
    intro h
    apply hρ
    have hN : ρ.ker = ⊤ := by
      refine eq_top_of_normal_of_xSL_mem hm ρ.ker fun c => ?_
      rw [MonoidHom.mem_ker]
      exact congrArg (fun f => f (Multiplicative.ofAdd c)) h
    ext1 g
    have : g ∈ ρ.ker := hN ▸ Subgroup.mem_top g
    simpa using this
  obtain ⟨χ, hχ, w, hw⟩ := exists_nontrivial_eigFun (xHom (K := F) (m := m)) ρ hnt
  obtain ⟨ψ, rfl⟩ := eigFun_addChar (xHom (K := F) (m := m)) ρ hχ
  obtain ⟨u₀, rfl⟩ := dotChar_surjective hψ₀ ψ
  refine ⟨u₀, ?_, hχ⟩
  rintro rfl
  apply hw
  simp

/-- Conjugation of eigenfunctions by the Levi factor. -/
lemma dotChar_mem_eigFun_of_mulVec_eq (hm : 2 ≤ m) {d : ℕ}
    (ρ : Matrix.SpecialLinearGroup (Fin (m + 1)) F →* GL (Fin d) ℂ) (ψ₀ : AddChar F ℂ)
    {u₀ u : Fin m → F} (hu₀ : ⇑(dotChar ψ₀ u₀) ∈ eigFun (xHom (K := F) (m := m)) ρ) (hu : u₀ ≠ 0) (hu' : u ≠ 0) :
    ⇑(dotChar ψ₀ u) ∈ eigFun (xHom (K := F) (m := m)) ρ := by
  classical
  obtain ⟨B, hB⟩ := exists_SL_mulVec_eq hm hu hu'
  set A : Matrix.SpecialLinearGroup (Fin m) F := (B.transpose)⁻¹ with hA
  have hAinv : ((A⁻¹ : Matrix.SpecialLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) =
      (B : Matrix (Fin m) (Fin m) F)ᵀ := by
    rw [hA, inv_inv, Matrix.SpecialLinearGroup.coe_transpose]
  have hconj : ∀ c : Fin m → F, (lvHom A)⁻¹ * xHom (Multiplicative.ofAdd c) * lvHom A =
      xHom (Multiplicative.ofAdd (((A⁻¹ : Matrix.SpecialLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) *ᵥ c)) := by
    intro c
    have h := lvSL_mul_xSL A⁻¹ c
    rw [map_inv] at h
    change (lvHom A)⁻¹ * xSL c * lvHom A = xSL _
    rw [h, inv_mul_cancel_right]; rfl
  have key := eigFun_comp (xHom (K := F) (m := m)) ρ hu₀ (lvHom A)
    (fun c => ((A⁻¹ : Matrix.SpecialLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) *ᵥ c) hconj
  convert key using 1
  funext c
  simp only [Function.comp_apply, dotChar_apply, hAinv, dotProduct_mulVec, vecMul_transpose, hB]

/-- The torus element `diag(t, t⁻¹)` of `SL_2(F)`. -/
def torusSL (t : Fˣ) : Matrix.SpecialLinearGroup (Fin (1 + 1)) F :=
  ⟨!![(t : F), 0; 0, ((t⁻¹ : Fˣ) : F)], by simp [Matrix.det_fin_two]⟩

/-- The underlying matrix of `torusSL t`. -/
lemma coe_torusSL (t : Fˣ) : ((torusSL t : Matrix.SpecialLinearGroup (Fin (1 + 1)) F) :
    Matrix (Fin (1 + 1)) (Fin (1 + 1)) F) = !![(t : F), 0; 0, ((t⁻¹ : Fˣ) : F)] := rfl

/-- Conjugating the unipotent `x(c)` by the torus element `diag(t, t⁻¹)` scales `c` by `t²`. -/
lemma torusSL_conj (t : Fˣ) (c : Fin 1 → F) :
    (torusSL t)⁻¹ * xSL c * torusSL t = xSL (((t : F) ^ 2) • c) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  refine Subtype.ext ?_
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [coe_torusSL, coe_xSL, xMat, colV, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply,
      Matrix.one_apply, Pi.single_apply] <;> field_simp

/-- The squaring map on `Fˣ` is at most `2`-to-`1`, so `|Fˣ| ≤ 2 · |{t² : t ∈ Fˣ}|`. -/
lemma card_units_le_two_mul_card_image_sq (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card Fˣ ≤ 2 * (Finset.univ.image fun t : Fˣ => (t : F) ^ 2).card := by
  have := Finset.card_le_mul_card_image (Finset.univ : Finset Fˣ) 2
    (f := fun t : Fˣ => (t : F) ^ 2) (fun a ha => ?_)
  · simpa using this
  obtain ⟨t0, -, rfl⟩ := Finset.mem_image.1 ha
  refine (Finset.card_le_card (t := {t0, -t0}) ?_).trans Finset.card_le_two
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with h | h
  · simp [Units.ext h]
  · simp [Units.ext (by simpa using h : (t : F) = ((-t0 : Fˣ) : F))]

end Assembly

/-- `SL_n(F_q)`, `n ≥ 3`, is `(q^(n-1) - 1)`-quasirandom. -/
theorem isQuasirandom_SL (F : Type u) [Field F] [Fintype F] {n : ℕ} (hn : 3 ≤ n) :
    IsQuasirandom (Matrix.SpecialLinearGroup (Fin n) F) (Fintype.card F ^ (n - 1) - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro d hd ρ
  by_contra hρ
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one (F := F)
  obtain ⟨u₀, hu₀, hmem⟩ := exists_dotChar_mem_eigFun (by omega) ρ hρ ψ₀ hψ₀
  have hinj : Function.Injective fun u : Fin m → F => ⇑(dotChar ψ₀ u) :=
    DFunLike.coe_injective.comp (dotChar_injective hψ₀)
  have hcard := card_le_of_subset_eigFun (xHom (K := F) (m := m)) ρ
    ((Finset.univ.erase (0 : Fin m → F)).image fun u => ⇑(dotChar ψ₀ u)) (by
      intro χ hχ
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hχ
      exact dotChar_mem_eigFun_of_mulVec_eq (by omega) ρ ψ₀ hmem hu₀ (Finset.ne_of_mem_erase hu))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  simp only [Nat.add_sub_cancel] at hd
  omega

/-- `SL_2(F_q)` is `(q-1)/2`-quasirandom. -/
theorem isQuasirandom_SL_two (F : Type u) [Field F] [Fintype F] :
    IsQuasirandom (Matrix.SpecialLinearGroup (Fin 2) F) ((Fintype.card F - 1) / 2) := by
  classical
  intro d hd ρ
  by_contra hρ
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one (F := F)
  obtain ⟨u₀, hu₀, hmem⟩ := exists_dotChar_mem_eigFun (m := 1) le_rfl ρ hρ ψ₀ hψ₀
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu₀
  have hall : ∀ t : Fˣ, ⇑(dotChar ψ₀ (((t : F) ^ 2) • u₀)) ∈ eigFun (xHom (K := F) (m := 1)) ρ := by
    intro t
    have key := eigFun_comp (xHom (K := F) (m := 1)) ρ hmem (torusSL t)
      (fun c => ((t : F) ^ 2) • c) (fun c => torusSL_conj t c)
    convert key using 1
    funext c
    simp [dotChar_apply, dotProduct_smul, smul_dotProduct]
  set g : F → (Fin 1 → F) → ℂ := fun s => ⇑(dotChar ψ₀ (s • u₀)) with hg
  have hginj : Function.Injective g := by
    intro s s' h
    have h' : dotChar ψ₀ (s • u₀) = dotChar ψ₀ (s' • u₀) := DFunLike.coe_injective h
    have := dotChar_injective hψ₀ h'
    have := congrFun this i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hi this
  have hcard := card_le_of_subset_eigFun (xHom (K := F) (m := 1)) ρ
    ((Finset.univ.image fun t : Fˣ => (t : F) ^ 2).image g) (by
      intro χ hχ
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hχ
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hs
      exact hall t)
  rw [Finset.card_image_of_injective _ hginj] at hcard
  have h2 := card_units_le_two_mul_card_image_sq F
  rw [Fintype.card_units] at h2
  omega

/-- Quasirandomness passes to quotients. -/
theorem IsQuasirandom.of_surjective {G H : Type*} [Group G] [Group H] {m : ℕ}
    (hG : IsQuasirandom G m) (f : G →* H) (hf : Function.Surjective f) : IsQuasirandom H m := by
  intro n hn ρ
  have h := hG n hn (ρ.comp f)
  ext1 x
  obtain ⟨g, rfl⟩ := hf x
  simpa using congrArg (fun r => r g) h

end NikolovSegal.KeyThm.T1
