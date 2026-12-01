module

public import Mathlib.LinearAlgebra.Determinant
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiLines
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option maxSynthPendingDepth 3

/-!
# Linear independence of a family of vectors is a Zariski open condition
-/

@[expose] public noncomputable section

universe u v

open Module

namespace KLOS

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Independence of `finrank` many vectors is Zariski open. -/
lemma isZariskiOpen_linearIndependent (hn : 0 < finrank k V) :
    IsZariskiOpen (k := k) {y : Fin (finrank k V) → V | LinearIndependent k y} := by
  classical
  haveI : Nonempty (Fin (finrank k V)) := ⟨⟨0, hn⟩⟩
  let b0 : Basis (Fin (finrank k V)) k V := finBasis k V
  let N := finrank k V
  let e : (Σ _ : Fin N, Fin N) ≃ Fin (Fintype.card (Σ _ : Fin N, Fin N)) := Fintype.equivFin _
  let bE : Basis (Fin (Fintype.card (Σ _ : Fin N, Fin N))) k (Fin N → V) :=
    (Pi.basis fun _ : Fin N => b0).reindex e
  refine ⟨_, bE, {Matrix.det (Matrix.of fun i j : Fin N => MvPolynomial.X (e ⟨j, i⟩))}, ?_⟩
  ext y
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
  have hdet : MvPolynomial.eval (fun t => bE.repr y t)
      (Matrix.det (Matrix.of fun i j : Fin N => MvPolynomial.X (e ⟨j, i⟩))) = b0.det y := by
    rw [RingHom.map_det, Basis.det_apply]
    congr 1
    ext i j
    simp [bE, Basis.toMatrix_apply, Pi.basis_repr]
  rw [hdet]
  constructor
  · intro h
    by_contra h0
    apply h
    have : IsUnit (b0.det y) := (isUnit_iff_ne_zero).2 h0
    exact ((Basis.is_basis_iff_det b0).2 this).1
  · intro h0 hli
    have htop : Submodule.span k (Set.range y) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp)
    have := (Basis.is_basis_iff_det b0).1 ⟨hli, htop⟩
    exact absurd h0 (isUnit_iff_ne_zero.1 this)

end KLOS

end
