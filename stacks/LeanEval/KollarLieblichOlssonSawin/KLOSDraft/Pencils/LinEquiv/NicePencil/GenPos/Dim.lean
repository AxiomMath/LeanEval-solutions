module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ImmediateSpecialization

set_option maxSynthPendingDepth 3

/-!
# Dimension drop along an immediate specialization gives an intermediate point
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS.NicePencil.GenPos

theorem exists_between_of_dim {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {n : ℕ} (hdX : topologicalKrullDim X = n) (z b : X)
    (hb : b ∈ closure ({z} : Set X))
    (h : topologicalKrullDim (closure ({b} : Set X)) + 2 ≤
      topologicalKrullDim (closure ({z} : Set X))) :
    ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b := by
  by_contra hno
  push Not at hno
  have hzb : z ⤳ b := specializes_iff_mem_closure.2 hb
  have hz_le : topologicalKrullDim (closure ({z} : Set X)) ≤ n := by
    rw [← hdX]; exact topologicalKrullDim_subspace_le X _
  have key : ∀ (a c : ℕ∞), ((a : ℕ∞) : WithBot ℕ∞) + 2 ≤ (c : WithBot ℕ∞) →
      (c : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) → c ≤ a + 1 → False := by
    intro a c h1 h2 h3
    have h2' : c ≤ (n : ℕ∞) := by exact_mod_cast h2
    have h1' : a + 2 ≤ c := WithBot.coe_le_coe.1 (by push_cast; exact h1)
    have hc : c ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) h2'
    have ha : a ≠ ⊤ := by
      intro ha; rw [ha] at h1'; simp at h1'; exact hc h1'
    lift a to ℕ using ha
    lift c to ℕ using hc
    have h1'' : a + 2 ≤ c := by exact_mod_cast h1'
    have h3' : c ≤ a + 1 := by exact_mod_cast h3
    omega
  letI : Algebra k (X.residueField z) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation z).hom.toAlgebra
  letI : Algebra k (X.residueField b) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation b).hom.toAlgebra
  have hdz := topologicalKrullDim_closure_singleton_eq_trdeg k X f z
  have hdb := topologicalKrullDim_closure_singleton_eq_trdeg k X f b
  rw [hdz, hdb] at h
  rw [hdz] at hz_le
  by_cases hzbeq : z = b
  · subst hzbeq
    exact key _ _ h hz_le (le_self_add)
  · have himm : IsImmediateSpecialization z b :=
      ⟨hzb, hzbeq, fun w h1 h2 => by
        by_contra hc
        push Not at hc
        exact hc.2 (hno w h1 h2 hc.1)⟩
    have h3 := trdeg_residueField_eq_add_one_of_isImmediateSpecialization k X f himm
    have h4 : Cardinal.toENat (Algebra.trdeg k (X.residueField z)) =
        Cardinal.toENat (Algebra.trdeg k (X.residueField b)) + 1 := by
      rw [h3]; simp
    exact key _ _ h hz_le (le_of_eq h4)

end KLOS.NicePencil.GenPos

end
