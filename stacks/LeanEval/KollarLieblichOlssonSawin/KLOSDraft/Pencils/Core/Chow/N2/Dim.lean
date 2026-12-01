module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Geom

set_option maxSynthPendingDepth 3

/-!
# N2: elementary dimension lemmas

Monotonicity, nonnegativity, and the consequence `dim closure (p '' T) ≤ dim T` of the dimension
formula.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2

/-- Dimension is monotone on subsets. -/
theorem dim_mono {α : Type*} [TopologicalSpace α] {A B : Set α} (h : A ⊆ B) :
    topologicalKrullDim A ≤ topologicalKrullDim B :=
  (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- A nonempty subset has dimension `≥ 0`. -/
theorem dim_nonneg {α : Type*} [TopologicalSpace α] {A : Set α} (h : A.Nonempty) :
    (0 : WithBot ℕ∞) ≤ topologicalKrullDim A := by
  obtain ⟨a, ha⟩ := h
  haveI : Nonempty (TopologicalSpace.IrreducibleCloseds A) :=
    ⟨⟨closure {(⟨a, ha⟩ : A)}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

theorem dim_univ {α : Type*} [TopologicalSpace α] :
    topologicalKrullDim (Set.univ : Set α) = topologicalKrullDim α :=
  (Homeomorph.Set.univ α).isHomeomorph.topologicalKrullDim_eq _ |>.trans rfl

theorem exists_nat_of_nonneg_le {a : WithBot ℕ∞} {n : ℕ} (h0 : 0 ≤ a) (h : a ≤ n) :
    ∃ b : ℕ, a = b := by
  induction a using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h (not_le.2 (by exact_mod_cast ENat.coe_lt_top n))
    | coe b => exact ⟨b, rfl⟩

variable {k : Type u} [Field k]

/-- The generic point of `T` maps to `ζ`, so the generic fibre is nonempty. -/
theorem generic_mem_fibre {S R : Scheme.{u}} (p : S ⟶ R) {T : Set S} (hT : IsIrreducible T)
    (hTc : IsClosed T) (ζ : R) (hζ : closure (p '' T) = closure {ζ}) :
    (T ∩ p ⁻¹' {ζ}).Nonempty := by
  obtain ⟨t, ht⟩ := QuasiSober.sober hT hTc
  have htT : t ∈ T := ht.mem
  refine ⟨t, htT, ?_⟩
  have h1 : closure (p '' T) = closure {p t} := by
    rw [← ht.def, ← closure_image_closure p.continuous]
    simp [closure_image_closure p.continuous]
  have : Inseparable (p t) ζ := by
    rw [inseparable_iff_closure_eq, ← h1, hζ]
  exact this.eq

theorem dim_image_le {S R : Scheme.{u}} (gS : S ⟶ Spec (.of k)) (gR : R ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] [QuasiCompact gS] [LocallyOfFiniteType gR] [QuasiCompact gR]
    (p : S ⟶ R) (hp : p ≫ gR = gS) {T : Set S} (hT : IsIrreducible T) (hTc : IsClosed T) (ζ : R)
    (hζ : closure (p '' T) = closure {ζ}) :
    topologicalKrullDim (closure {ζ} : Set R) ≤ topologicalKrullDim T := by
  rw [dim_formula gS gR p hp hT hTc ζ hζ]
  exact le_add_of_nonneg_right (dim_nonneg (generic_mem_fibre p hT hTc ζ hζ))

end KLOS.Chow.N2

end
