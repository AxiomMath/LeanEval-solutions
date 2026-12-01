module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Galois
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.GroupTheory

set_option maxSynthPendingDepth 3

/-!
# Weak Mordell–Weil for abelian varieties over number fields

`weak_mordell_weil_abelianVariety` is proved from the nodes `D1–D4`, `S*`, `G1–G3`, `K1` (all
proved in the imported files; no `sorry` here)
and the (proved) abstract Kummer lemma `finite_quotient_fixed_of_kummer`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak

/-- **Weak Mordell–Weil** for an abelian variety `A` over a number field `K`:
`A(K)/2A(K)` is finite. -/
theorem weak_mordell_weil_abelianVariety (K : Type u) [Field K] [NumberField K]
    (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [IsAbelianVariety K A] :
    Finite (Pts A K ⧸ (nsmulAddMonoidHom (α := Pts A K) 2).range) := by
  classical
  let Kb := AlgebraicClosure K
  obtain ⟨K', hK'fin, hK'tors⟩ := exists_finite_rational_torsion A Kb
  haveI := hK'fin
  haveI : NumberField K' := NumberField.of_module_finite K K'
  obtain ⟨R, hR, hunr⟩ := division_points_unramified A Kb K'
  obtain ⟨M, hMfin, hM⟩ := exists_finite_of_unramified_exp_two R Kb
  haveI := hMfin
  haveI : FiniteDimensional K (M.restrictScalars K) := by
    change FiniteDimensional K M
    exact FiniteDimensional.trans K K' M
  haveI := finiteIndex_fixingSubgroup Kb (M.restrictScalars K)
  have hkey := finite_quotient_fixed_of_kummer (Γ := Kb ≃ₐ[K] Kb) (D := Pts A Kb)
    (M.restrictScalars K).fixingSubgroup (finite_pts_two_torsion A Kb)
    (fun P _ => pts_two_divisible A Kb P)
    (fun Q hQ => fixed_of_unramified_halves A Kb K' hK'tors R M hM Q hQ (by
      obtain ⟨P0, hP0⟩ := exists_pts_of_fixed A Kb _ hQ
      refine hunr Q ⟨Pts.map (Algebra.ofId K K') P0, ?_⟩
      rw [Pts.map_map, ← hP0]; congr 1))
  -- transport along `A(K) ≃+ A(Kb)^Γ`
  let emb : Pts A K →+ ↥(FixedPoints.addSubgroup (Kb ≃ₐ[K] Kb) (Pts A Kb)) :=
    AddMonoidHom.codRestrict (Pts.map (Algebra.ofId K Kb)) _ (fun P g => smul_pts_map A Kb P g)
  have hemb : Function.Bijective emb := by
    refine ⟨fun a b h => pts_map_injective A Kb (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨P, hP⟩ := exists_pts_of_fixed A Kb x.1 x.2
    exact ⟨P, Subtype.ext hP⟩
  let e := AddEquiv.ofBijective emb hemb
  refine @Finite.of_equiv _ _ hkey
    (QuotientAddGroup.congr _ _ e.symm ?_).toEquiv
  ext x
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨e.symm y, by simp [map_nsmul]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨e y, rfl⟩, by simp [map_nsmul]⟩

end KLOS.MordellWeil.Weak

end
