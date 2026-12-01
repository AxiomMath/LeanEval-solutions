module

public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Eigencharacters of an abelian subgroup in a complex representation

Let `e : Multiplicative W →* G` be a homomorphism from a finite abelian group `W` and
`ρ : G →* GL_d(ℂ)`.  We call `χ : W → ℂ` an *eigenfunction* if `ρ (e w) v = χ w • v` for all `w`
and some `v ≠ 0`.  We show: eigenfunctions are additive characters; the set of eigenfunctions is
stable under twisting by normalising elements of `G`; if `ρ ∘ e ≠ 1` there is a non-trivial
eigenfunction; and any finite set of distinct eigenfunctions has at most `d` elements.

## Main definitions

* `repOp`, `eop`: the operator form of `ρ` and of `ρ ∘ e`.
* `eigFun e ρ`: the set of eigenfunctions of `ρ ∘ e`.

## Blueprint

Representation-theoretic core of the minimal-degree argument in `LieFacts/MinDegreeSL.lean`,
i.e. node `LS-A` (`lieQuasirandomWeak_typeA`) of `BLUEPRINT.md`.

## References

Landazuri–Seitz, J. Algebra 32 (1974); Nikolov–Segal, arXiv 1102.3037 (Invent. Math. 190 (2012)),
Prop. 1.22.  The arguments here are elementary linear algebra (commuting operators on `ℂ^d`).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open Matrix

variable {G : Type*} [Group G] {W : Type*} [AddCommGroup W] {d : ℕ}

/-- The matrix representation `ρ` viewed as a homomorphism into `End (ℂ^d)`. -/
noncomputable def repOp (ρ : G →* GL (Fin d) ℂ) : G →* Module.End ℂ (Fin d → ℂ) :=
  ((Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin d → ℂ)).toMonoidHom.comp
    (Units.coeHom (Matrix (Fin d) (Fin d) ℂ))).comp ρ

/-- `repOp ρ g` acts on vectors by the matrix `ρ g`. -/
lemma repOp_apply (ρ : G →* GL (Fin d) ℂ) (g : G) (v : Fin d → ℂ) :
    repOp ρ g v = (ρ g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v := by
  simp [repOp, Matrix.toLinAlgEquiv'_apply]

/-- `χ : W → ℂ` is an eigenfunction of `ρ ∘ e` if some nonzero vector is a joint eigenvector. -/
def eigFun (e : Multiplicative W →* G) (ρ : G →* GL (Fin d) ℂ) : Set (W → ℂ) :=
  {χ | ∃ v : Fin d → ℂ, v ≠ 0 ∧ ∀ w, repOp ρ (e (Multiplicative.ofAdd w)) v = χ w • v}

/-- The operator `ρ (e w)`. -/
noncomputable def eop (e : Multiplicative W →* G) (ρ : G →* GL (Fin d) ℂ) (w : W) :
    Module.End ℂ (Fin d → ℂ) := repOp ρ (e (Multiplicative.ofAdd w))

/-- `eop` turns addition in `W` into composition of operators. -/
lemma eop_add (e : Multiplicative W →* G) (ρ : G →* GL (Fin d) ℂ) (a b : W) :
    eop e ρ (a + b) = eop e ρ a * eop e ρ b := by
  simp [eop, ofAdd_add]

/-- `eop e ρ 0` is the identity operator. -/
lemma eop_zero (e : Multiplicative W →* G) (ρ : G →* GL (Fin d) ℂ) : eop e ρ 0 = 1 := by
  simp [eop]

/-- The operators `eop e ρ a` and `eop e ρ b` commute. -/
lemma eop_commute (e : Multiplicative W →* G) (ρ : G →* GL (Fin d) ℂ) (a b : W) :
    Commute (eop e ρ a) (eop e ρ b) := by
  show _ * _ = _ * _
  rw [← eop_add, ← eop_add, add_comm]

variable (e : Multiplicative W →* G) (ρ : G →* GL (Fin d) ℂ)

/-- Eigenfunctions are additive characters. -/
lemma eigFun_addChar {χ : W → ℂ} (hχ : χ ∈ eigFun e ρ) : ∃ ψ : AddChar W ℂ, ⇑ψ = χ := by
  obtain ⟨v, hv0, hv⟩ := hχ
  have h0 : χ 0 = 1 := by
    have := hv 0
    simp only [eop, ofAdd_zero, map_one, Module.End.one_apply] at this
    exact smul_left_injective ℂ hv0 (show χ 0 • v = (1 : ℂ) • v by rw [one_smul]; exact this.symm)
  refine ⟨⟨χ, h0, fun a b => ?_⟩, rfl⟩
  have h := hv (a + b)
  have h' : repOp ρ (e (Multiplicative.ofAdd (a + b))) v =
      χ b • χ a • v := by
    rw [ofAdd_add, map_mul, map_mul, Module.End.mul_apply, hv b, map_smul, hv a]
  rw [h'] at h
  refine smul_left_injective ℂ hv0 ?_
  simp only [smul_smul] at h ⊢
  rw [← h]; congr 1; ring

/-- Twisting an eigenfunction by a normalising element gives an eigenfunction. -/
lemma eigFun_comp {χ : W → ℂ} (hχ : χ ∈ eigFun e ρ) (g : G) (τ : W → W)
    (h : ∀ w, g⁻¹ * e (Multiplicative.ofAdd w) * g = e (Multiplicative.ofAdd (τ w))) :
    (χ ∘ τ) ∈ eigFun e ρ := by
  obtain ⟨v, hv0, hv⟩ := hχ
  refine ⟨repOp ρ g v, ?_, fun w => ?_⟩
  · intro h0
    apply hv0
    have := congrArg (repOp ρ g⁻¹) h0
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero,
      Module.End.one_apply] at this
  · have key : e (Multiplicative.ofAdd w) * g = g * e (Multiplicative.ofAdd (τ w)) := by
      rw [← h]; group
    rw [← Module.End.mul_apply, ← map_mul, key, map_mul, Module.End.mul_apply, hv, map_smul]
    rfl

/-- If `ρ ∘ e` is nontrivial, there is a nontrivial eigenfunction. -/
lemma exists_nontrivial_eigFun [Finite W] (hne : ρ.comp e ≠ 1) :
    ∃ χ ∈ eigFun e ρ, ∃ w, χ w ≠ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hss : ∀ w, (eop e ρ w).IsSemisimple := by
    intro w
    have hN : 0 < Nat.card W := Nat.card_pos
    have hpow : eop e ρ w ^ Nat.card W = 1 := by
      have : (Multiplicative.ofAdd w) ^ Nat.card W = 1 := by
        have := pow_card_eq_one' (G := Multiplicative W) (x := Multiplicative.ofAdd w)
        simpa [Nat.card_congr (Multiplicative.toAdd : Multiplicative W ≃ W)] using this
      rw [eop, ← map_pow, ← map_pow, this, map_one, map_one]
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ Nat.card W - Polynomial.C 1) ?_ ?_
    · exact (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hN.ne') one_ne_zero).squarefree
    · simp [hpow]
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (eop e ρ) (fun i j _ => eop_commute e ρ i j)
    (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
  simp only [fun w => (hss w).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at htop
  apply hne
  refine MonoidHom.ext fun x => ?_
  suffices h : eop e ρ (Multiplicative.toAdd x) = 1 by
    have h1 : (ρ (e x) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      refine Matrix.toLinAlgEquiv'.injective ?_
      refine LinearMap.ext fun v => ?_
      have := congrArg (fun f => f v) h
      simpa [eop, repOp_apply] using this
    exact Units.ext (by simpa using h1)
  set w := Multiplicative.toAdd x
  have hle : (⨆ χ : W → ℂ, ⨅ i, (eop e ρ i).eigenspace (χ i)) ≤ (eop e ρ w).eigenspace 1 := by
    refine iSup_le fun χ => ?_
    by_cases hχ : χ w = 1
    · exact (iInf_le _ w).trans (by rw [hχ])
    · have : (⨅ i, (eop e ρ i).eigenspace (χ i)) = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        by_contra hv0
        apply hχ
        refine hcon χ ⟨v, hv0, fun i => ?_⟩ w
        exact Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv i)
      rw [this]; exact bot_le
  rw [htop] at hle
  refine LinearMap.ext fun v => ?_
  have := hle (Submodule.mem_top (x := v))
  simpa using Module.End.mem_eigenspace_iff.1 this

/-- Joint eigenvectors with distinct eigenfunctions are linearly independent. -/
lemma linearIndependent_of_eigFun {ι : Type*} (χ : ι → (W → ℂ)) (hχ : Function.Injective χ)
    (v : ι → (Fin d → ℂ)) (hv : ∀ i w, eop e ρ w (v i) = χ i w • v i) (hv0 : ∀ i, v i ≠ 0) :
    LinearIndependent ℂ v := by
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (eop e ρ)
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (eop_commute e ρ j i) φ)
  refine (hind.comp hχ).linearIndependent _ (fun i => ?_) hv0
  simp only [Function.comp_apply, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
  exact fun a => ⟨1, by simp [hv i a]⟩

/-- A finite set of eigenfunctions has at most `d` elements. -/
lemma card_le_of_subset_eigFun (T : Finset (W → ℂ)) (hT : ∀ χ ∈ T, χ ∈ eigFun e ρ) :
    T.card ≤ d := by
  classical
  choose v hv0 hv using fun χ : T => hT χ.1 χ.2
  have hli := linearIndependent_of_eigFun e ρ (fun χ : T => χ.1) Subtype.val_injective v
    (fun i w => hv i w) hv0
  have := hli.fintype_card_le_finrank
  simpa using this

end NikolovSegal.KeyThm.T1
