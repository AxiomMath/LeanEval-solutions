module
public import Mathlib.NumberTheory.ModularForms.Cusps

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.RationalCuspAtlas
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup OnePoint
open scoped MatrixGroups

@[expose] def realGroup (q : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 q).map (mapGL ℝ)

instance arithmetic (q : ℕ) [NeZero q] : (realGroup q).IsArithmetic :=
  inferInstanceAs ((Gamma0 q).map (mapGL ℝ)).IsArithmetic

abbrev Orbits (q : ℕ) := CuspOrbits (realGroup q)

instance finiteOrbits (q : ℕ) [NeZero q] : Finite (Orbits q) := inferInstanceAs (Finite (CuspOrbits (realGroup q)))

instance fintypeOrbits (q : ℕ) [NeZero q] : Fintype (Orbits q) := Fintype.ofFinite _

@[expose] def representative {q : ℕ} (i : Orbits q) : cuspsSubMulAction (realGroup q) := Quotient.out i

theorem representative_orbit {q : ℕ} (i : Orbits q) : ⟦representative i⟧ = i := Quotient.out_eq i

theorem exists_matrix {q : ℕ} [NeZero q] (i : Orbits q) :
    ∃ σ : SL(2,ℤ), mapGL ℝ σ • (∞ : OnePoint ℝ) = (representative i).val := by
  have hc := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (realGroup q)).mp (representative i).property
  obtain ⟨σ,hσ⟩ := isCusp_SL2Z_iff'.mp hc
  exact ⟨σ,hσ.symm⟩

@[expose] def matrix {q : ℕ} [NeZero q] (i : Orbits q) : SL(2,ℤ) := (exists_matrix i).choose

theorem matrix_infty {q : ℕ} [NeZero q] (i : Orbits q) :
    mapGL ℝ (matrix i) • (∞ : OnePoint ℝ) = (representative i).val := (exists_matrix i).choose_spec

/-- These representatives cover every actual cusp, by the original integral Gamma0 action. -/
theorem complete {q : ℕ} [NeZero q] (c : OnePoint ℝ) (hc : IsCusp c (realGroup q)) :
    ∃ i : Orbits q, ∃ g : Gamma0 q,
      mapGL ℝ g.val • (mapGL ℝ (matrix i) • (∞ : OnePoint ℝ)) = c := by
  let c' : cuspsSubMulAction (realGroup q) := ⟨c,hc⟩
  let i : Orbits q := ⟦c'⟧
  have he : (⟦c'⟧ : Orbits q) = ⟦representative i⟧ := (representative_orbit i).symm
  obtain ⟨g,hg⟩ := Quotient.exact he
  obtain ⟨a,ha,heq⟩ := g.property
  refine ⟨i,⟨a,ha⟩,?_⟩
  rw [matrix_infty]
  have h := congrArg Subtype.val hg
  change g.val • (representative i).val = c at h
  simpa only [heq] using h

/-- Every rational projective cusp is present; no restriction to infinity is made. -/
theorem rational_complete {q : ℕ} [NeZero q] (c : OnePoint ℚ) :
    ∃ i : Orbits q, ∃ g : Gamma0 q,
      mapGL ℝ g.val • (mapGL ℝ (matrix i) • (∞ : OnePoint ℝ)) = OnePoint.map Rat.cast c := by
  apply complete
  apply (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (realGroup q)).mpr
  exact isCusp_SL2Z_iff.mpr ⟨c,rfl⟩

end DirichletWeylBound.RationalCuspAtlas
