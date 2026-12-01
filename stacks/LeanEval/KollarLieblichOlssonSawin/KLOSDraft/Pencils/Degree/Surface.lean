module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.QCartierGP
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Wire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.CofLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.RegCartier
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External

set_option maxSynthPendingDepth 3

/-!
# Normal surfaces: pencils with base locus in the regular locus have `ℚ`-Cartier fibres

On a normal surface the singular locus is a finite set of closed points, and a fibre divisor of an
algebraic pencil is Cartier off the base locus and at the regular points (regular local rings are
UFDs).  Hence a pencil whose base locus misses the singular points has all fibres `ℚ`-Cartier; this
replaces the BGS11 finiteness theorem for surfaces.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Surf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem isQCartierPencilCof_of_surface [IsProper f] (hX : NPVar X k f)
    (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsAlgTPencil f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B)
    (hreg : ∀ b ∈ B, IsRegPt b) : IsQCartierPencilCof f 𝒟 := by
  haveI : IsNoetherian X := isNoetherian_of_isProjectiveHom hX.proj
  haveI := Pencils.NPVar.compactSpace hX
  letI := functionFieldAlgebra f
  obtain ⟨F, hF, rfl⟩ := (isAlgTPencil_iff 𝒟).1 h𝒟
  obtain ⟨F', -, hF'p, hF'rc, -, hT⟩ := exists_isRelClosed hX F hF
  have hB' : IsTPencilWith (pTPencil f F') B := hT ▸ hB
  have hBeq : B = pBase f F' :=
    HP647.IsTPencilWith.base_unique (HP647.IsTPencilWith.infinite hX hB') hB'
      (isTPencilWith_pTPencil hX F' hF'p)
  subst hBeq
  refine ⟨F', hF'p, hF'rc, hT.symm, ?_⟩
  refine (Set.finite_empty).subset ?_
  rintro y ⟨hy, hyb⟩
  exfalso
  apply hyb
  have hD : (fibreDiv F' y).IsFin :=
    (finite_pComponents hX F' hF'p hy).subset fun y' hy' =>
      by
        by_contra h
        apply hy'
        unfold fibreDiv
        rw [if_neg]
        exact fun hc => h ⟨hc.1, hc.2⟩
  refine isQCartier_of_forall hD fun x => ⟨1, one_pos, ?_⟩
  rw [one_smul]
  by_cases hxB : x ∈ pBase f F'
  · exact RegC.isCartierAt_of_isRegPt hD (hreg x hxB)
  · exact Pdeg.isCartierAt_fibreDiv hX F' hF'p hy hxB

/-- On a normal surface the non-regular points form a finite set of closed points. -/
theorem finite_nonReg [IsProper f] (hX : NPVar X k f)
    (hdX : topologicalKrullDim X = 2) : {x : X | ¬ IsRegPt x}.Finite := by
  haveI := hX.irreducible
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.isProper
  haveI := Pencils.NPVar.compactSpace hX
  haveI : IsNoetherian X := isNoetherian_of_isProjectiveHom hX.proj
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  obtain ⟨S, hS, hsing⟩ := exists_singLocus hX
  have hcl : ∀ b ∈ S, IsClosed ({b} : Set X) := by
    intro b hb
    have h := KLOS.height_add_coheight_eq (f := f) b
    rw [hdX] at h
    have h2 := hS.2 b hb
    have hh : height b = 0 := by
      have h' : ((2 : ℕ) : ℕ∞) = height b + coheight b := by
        have := WithBot.coe_injective (h.trans (WithBot.coe_add _ _).symm)
        exact_mod_cast this
      by_contra hne
      have h3 : 1 ≤ height b := ENat.one_le_iff_ne_zero.mpr hne
      have : (3 : ℕ∞) ≤ height b + coheight b := by
        calc (3 : ℕ∞) = 1 + 2 := by norm_num
          _ ≤ _ := add_le_add h3 h2
      rw [← h'] at this
      norm_num at this
    exact (isMin_iff_isClosed_singleton b).mp (Order.height_eq_zero.mp hh)
  exact (P648.finite_of_closed_of_closedPts hS.1 hcl).subset fun x hx => hsing x hx

end KLOS.Surf

end
