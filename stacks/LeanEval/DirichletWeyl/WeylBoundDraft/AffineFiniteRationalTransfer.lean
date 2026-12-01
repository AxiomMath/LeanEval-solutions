module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineThetaFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineRationalSplitConjugacy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineFiniteRationalTransfer
open UpperHalfPlane Matrix CongruenceSubgroup
open TernaryThetaEffectiveOrbits TernaryThetaFiniteSplitOrbits TernaryThetaRationalSplitConjugacy
variable {q : ℕ} [NeZero q]

lemma selected_action (g : TernaryThetaPrincipalDomain.group (q*q)) (w : Fiber (q*q) 0 1) :
    AffineSplitSelector.selected (q*q) (embedding (g • w)).val ↔
      AffineSplitSelector.selected (q*q) (embedding w).val := by
  obtain ⟨a,rfl⟩ := projection_surjective (q*q) g
  rw [embedding_action]
  exact AffineSplitSelector.conjugate_iff (q*q) (TernaryThetaDualAction.principal a) _

/-- The literal selector is independent of the arbitrary representative chosen for an effective orbit. -/
lemma selected_out (w : Fiber (q*q) 0 1) :
    AffineSplitSelector.selected (q*q) (embedding ((Quotient.mk _ w : Orbits (q*q) 0 1).out)).val ↔
      AffineSplitSelector.selected (q*q) (embedding w).val := by
  obtain ⟨g,hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk _ w : Orbits (q*q) 0 1))
  rw [←hg,selected_action]

/-- An independently defined finite arithmetic cardinality, with no dependence on periods. -/
def count (q : ℕ) [NeZero q] : ℕ := by
  classical
  exact (Finset.univ.filter (fun o : Orbits (q*q) 0 1=>
    AffineSplitSelector.selected (q*q) (embedding o.out).val)).card

lemma count_pos (q : ℕ) [NeZero q] : 0<count q := by
  classical
  let w : Fiber (q*q) 0 1 := TernaryThetaRamifiedSplitGeometry.diagonal
  have hw : AffineSplitSelector.selected (q*q) (embedding w).val := by
    change AffineSplitSelector.selected (q*q) ![1,0,((q*q:ℕ):ℤ)*0]
    simpa using AffineSplitSelector.diagonal (q*q)
  apply Finset.card_pos.mpr
  refine ⟨Quotient.mk _ w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  exact (selected_out w).mpr hw

/-- Complete finite transfer of the actual affine test over all original effective norm-one orbits. -/
def transfer (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z : ℍ) : ℂ :=
  ∑o : Orbits (q*q) 0 1,star (AffineThetaFinite.indexed χ o.out.val)*F (real o.out • z)

lemma transfer_eq (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ)
    (hF : ∀g : Gamma0 (q*q),∀z : ℍ,F (g.val • z)=F z) (z : ℍ) :
    transfer χ F z=(count q:ℂ)*F z := by
  classical
  have hs (o : Orbits (q*q) 0 1) :
      star (AffineThetaFinite.indexed χ o.out.val)*F (real o.out • z)=
        if AffineSplitSelector.selected (q*q) (embedding o.out).val then F z else 0 := by
    rw [AffineThetaFinite.indexed_eq]
    change star (if AffineSplitSelector.selected (q*q) (embedding o.out).val then (1:ℂ) else 0)*_= _
    split_ifs with h
    · rw [star_one,one_mul,AffineRationalSplitConjugacy.source_pullback F hF o.out h z]
    · rw [star_zero,zero_mul]
  unfold transfer
  simp_rw [hs]
  simp [Finset.sum_ite,count,nsmul_eq_mul]

lemma continuous (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F) :
    Continuous (transfer χ F) := by
  apply continuous_finsetSum
  intro o _
  exact continuous_const.mul (hF.comp (TernaryThetaRationalSplitGaussian.continuous_action o.out))

end DirichletWeylBound.AffineFiniteRationalTransfer
