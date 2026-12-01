module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.SpecializationTrdeg
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField

set_option maxSynthPendingDepth 3

/-!
# N2: (D1) dimension and transcendence degree

`dim closure {t} = trdeg_k κ(t)` (StacksDraft) and its consequences `dim_finite`,
`dim_lt_of_ssubset`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2

variable {k : Type u} [Field k]

/-- The transcendence degree of `κ(t)` over `k`, as an extended natural number. -/
def trdegAt {S : Scheme.{u}} (gS : S ⟶ Spec (.of k)) (t : S) : ℕ∞ :=
  letI : Algebra k (S.residueField t) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ gS.appTop ≫ S.Γevaluation t).hom.toAlgebra
  Cardinal.toENat (Algebra.trdeg k (S.residueField t))

theorem dim_closure_singleton {S : Scheme.{u}} (gS : S ⟶ Spec (.of k)) [LocallyOfFiniteType gS]
    (t : S) : topologicalKrullDim (closure {t} : Set S) = (trdegAt gS t : WithBot ℕ∞) :=
  topologicalKrullDim_closure_singleton_eq_trdeg k S gS t

theorem trdegAt_lt_top {S : Scheme.{u}} (gS : S ⟶ Spec (.of k)) [LocallyOfFiniteType gS]
    (t : S) : trdegAt gS t < ⊤ := by
  letI : Algebra k (S.residueField t) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ gS.appTop ≫ S.Γevaluation t).hom.toAlgebra
  exact Cardinal.toENat_lt_top.mpr (finTrdeg_iff_trdeg.mp (residueField_finTrdeg k gS t))

theorem trdegAt_lt_of_specializes {S : Scheme.{u}} (gS : S ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] {x x' : S} (h : x ⤳ x') (hne : x ≠ x') :
    trdegAt gS x' < trdegAt gS x := by
  letI : Algebra k (S.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ gS.appTop ≫ S.Γevaluation x).hom.toAlgebra
  letI : Algebra k (S.residueField x') :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ gS.appTop ≫ S.Γevaluation x').hom.toAlgebra
  have hlt := trdeg_residueField_lt_of_specialization k S gS h hne
  have h1 := (finTrdeg_iff_trdeg.mp (residueField_finTrdeg k gS x)).le
  have h2 := (finTrdeg_iff_trdeg.mp (residueField_finTrdeg k gS x')).le
  exact Cardinal.toENat_strictMonoOn h2 h1 hlt

/-- **(D1) finiteness.**  A nonempty irreducible closed subset of a scheme of finite type over a
field has finite dimension. -/
theorem dim_finite {S : Scheme.{u}} (gS : S ⟶ Spec (.of k)) [LocallyOfFiniteType gS]
    [QuasiCompact gS] {T : Set S} (hT : IsIrreducible T) (hTc : IsClosed T) :
    ∃ n : ℕ, topologicalKrullDim T = n := by
  obtain ⟨t, ht⟩ := QuasiSober.sober hT hTc
  have hcl : closure {t} = T := ht.def
  have h := dim_closure_singleton gS t
  rw [hcl] at h
  rw [h]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (trdegAt_lt_top gS t).ne
  exact ⟨n, by rw [← hn]; rfl⟩

/-- **(D1) strict monotonicity.**  An irreducible closed proper subset of an irreducible closed
subset of a scheme of finite type over a field has strictly smaller dimension. -/
theorem dim_lt_of_ssubset {S : Scheme.{u}} (gS : S ⟶ Spec (.of k)) [LocallyOfFiniteType gS]
    [QuasiCompact gS] {T T' : Set S} (hT : IsIrreducible T) (hT' : IsIrreducible T')
    (hTc : IsClosed T) (hT'c : IsClosed T') (hsub : T' ⊆ T) (hne : T' ≠ T) :
    topologicalKrullDim T' < topologicalKrullDim T := by
  obtain ⟨t, ht⟩ := QuasiSober.sober hT hTc
  obtain ⟨t', ht'⟩ := QuasiSober.sober hT' hT'c
  have hcl : closure {t} = T := ht.def
  have hcl' : closure {t'} = T' := ht'.def
  have hspec : t ⤳ t' := specializes_iff_mem_closure.2 (by
    rw [hcl]; exact hsub (hcl' ▸ subset_closure rfl))
  have hne' : t ≠ t' := by
    rintro rfl
    exact hne (by rw [← hcl, ← hcl'])
  have h := trdegAt_lt_of_specializes gS hspec hne'
  rw [← hcl, ← hcl', dim_closure_singleton gS t, dim_closure_singleton gS t']
  exact WithBot.coe_lt_coe.2 h

end KLOS.Chow.N2

end
