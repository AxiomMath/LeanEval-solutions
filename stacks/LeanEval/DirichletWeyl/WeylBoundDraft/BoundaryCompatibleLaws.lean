module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundarySeparatedLaws
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleNormalForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryOriginalMixedRow
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFixedScalarExpansion
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryCompatibleLaws
open Complex BoundaryCompatibleNormalForm BoundaryCharacterCRTProduct
  BoundarySeparatedRow BoundaryRowSpace BoundaryFixedScalarExpansion

/-- A compatible fixed-character normal form satisfies the exact full boundary laws
and is supported on determinant-one finite bottom-row fibers. -/
theorem space_and_support {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : HasForm χ K)
    (hψ : BoundaryScalarProjection.HasCharacter ψ K) :
    K∈space χ ψ ∧ ∀ c d, K (c,d)≠0 → Nonempty (FiniteTopRows.Row c d) := by
  obtain ⟨a,b,rfl,h,κ,η,hK,hc⟩ := hK
  have ha : NeZero a := ⟨by intro hz; exact NeZero.ne (a*b) (by rw [hz,zero_mul])⟩
  have hb : NeZero b := ⟨by intro hz; exact NeZero.ne (a*b) (by rw [hz,mul_zero])⟩
  let e := ZMod.chineseRemainder h
  have he : K=(fun cd => row h κ η cd.1 cd.2) := by
    funext cd
    rcases cd with ⟨c,d⟩
    obtain ⟨c,rfl⟩ := ZMod.intCast_surjective c
    obtain ⟨d,rfl⟩ := ZMod.intCast_surjective d
    exact hK c d
  rw [he] at hψ ⊢
  have hp : character e κ η=(χ⁻¹)^2 := by
    apply MulChar.ext'
    intro z
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective z
    simpa only [character_apply,map_intCast,Prod.fst_intCast,Prod.snd_intCast] using (hc z).symm
  have hn : (fun cd : ZMod (a*b)×ZMod (a*b) => row h κ η cd.1 cd.2)≠0 := by
    intro hz
    have hh := congrFun hz (e.symm (0,1),e.symm (1,0))
    change BoundaryPartialFourierDecomposition.axis κ (e (e.symm (0,1))).1
      (e (e.symm (1,0))).1 * η⁻¹ (e (e.symm (0,1))).2 = 0 at hh
    simp only [e.apply_symm_apply,BoundaryPartialFourierDecomposition.axis,ite_true,
      map_one,mul_one] at hh
    exact one_ne_zero hh
  have hs : ψ=character e κ η⁻¹ := BoundaryOriginalMixedRow.character_unique _ _ _ hn hψ
    (fun u c d=>BoundarySeparatedLaws.scalar h κ η u c d)
  refine ⟨⟨?_,?_,?_⟩,fun c d hr=>BoundarySeparatedLaws.nonempty_topRow h κ η c d hr⟩
  · intro c d t
    exact BoundarySeparatedLaws.unipotent h κ η c d t
  · intro u c d
    dsimp only
    rw [BoundarySeparatedLaws.diagonal,hp]
  · intro u c d
    dsimp only
    rw [BoundarySeparatedLaws.scalar,hs]

/-- Every literal fixed-scalar atom at odd level belongs to the original boundary-law
subspace and has primitive finite support, furnishing the converse to atom generation. -/
theorem fixed_atom {q : ℕ} [NeZero q] (ho : Odd q) (χ ψ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : FixedAtom χ ψ K) :
    K∈space χ ψ ∧ ∀ c d, K (c,d)≠0 → Nonempty (FiniteTopRows.Row c d) :=
  space_and_support χ ψ K (of_atom hK.1 ho) hK.2.1

end DirichletWeylBound.BoundaryCompatibleLaws
