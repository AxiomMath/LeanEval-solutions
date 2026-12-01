module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.SurfaceReduction
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeSurface
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Intersect2

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf (6.4.3.2): `numTrivial_of_zero`

* `d = 1`: `hodge_index_surface` directly.
* `d ≥ 2`: reduction to a normal projective surface `S̃ → X` through a given curve
  (`surface_reduction`, assembled in `SurfaceReduction.lean` from five lemmas), then `hodge_index_surface` on `S̃`.

NB: `HodgeSurface`/`Intersect2` are imported *privately*: their public import brings StacksDraft
`RegularModelSituation` instances that make `DiscreteTopology` searches time out in `Wire.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- Hodge index on a normal projective surface, in terms of `inum`. -/
theorem surface_hodge {S : Scheme.{u}} {g : S ⟶ Spec (.of k)} (hS : NPVar S k g)
    (hdim : topologicalKrullDim S = 2) (H M : Inv S) (hH : Scheme.Modules.IsAmple S H.1)
    (h1 : haveI := hS.isProper; inum g 2 hdim.le ![H, M] = 0)
    (h2 : haveI := hS.isProper; inum g 2 hdim.le ![M, M] = 0) :
    haveI := hS.isProper; ∀ z : S, height z = 1 → cdeg g M z = 0 := by
  haveI := hS.isIntegral
  haveI := hS.isLocallyNoetherian
  haveI := hS.isProper
  haveI := hS.charZero
  haveI : IsNoetherian S := isNoetherian_of_isProjectiveHom hS.proj
  have inum_two : ∀ A B : Inv S, inum g 2 hdim.le ![A, B] = KLOS.intersect2 g hdim.le A.1 B.1 := by
    intro A B
    unfold inum KLOS.intersect2
    congr 1
    funext j; fin_cases j <;> rfl
  have h1' : KLOS.intersect2 g hdim.le M.1 H.1 = 0 := by
    rw [KLOS.intersect2_comm, ← inum_two]; exact h1
  have h2' : KLOS.intersect2 g hdim.le M.1 M.1 = 0 := by
    rw [← inum_two]; exact h2
  intro z hz
  by_contra hz0
  have hnt : ¬ KLOS.IsNumTrivial g M.1 := fun h => hz0 (h z hz)
  have := KLOS.hodge_index_surface hS hdim H.1 M.1 hH h1' hnt
  rw [h2'] at this
  exact lt_irrefl _ this

theorem fam3_HH (H M : Inv X) (d : ℕ) : fam3 H H M (d + 1) = fam H M (d + 1) d := by
  funext j; simp only [fam3, fam]; split_ifs <;> first | rfl | omega

theorem fam3_HM (H M : Inv X) (d : ℕ) (h : 1 ≤ d) : fam3 H M M (d + 1) = fam H M (d + 1) (d - 1) := by
  funext j; simp only [fam3, fam]; split_ifs <;> first | rfl | omega

/-- **`numTrivial_of_zero`** for all `d ≥ 1`. -/
theorem numTrivial_of_zero' (d : ℕ) (hd1 : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (hX : NPVar X k f) (H M : Inv X) (hH : Scheme.Modules.IsAmple X H.1)
    (h1 : inum f (d + 1) hdX.le (fam H M (d + 1) d) = 0)
    (h2 : inum f (d + 1) hdX.le (fam H M (d + 1) (d - 1)) = 0) :
    ∀ z : X, height z = 1 → cdeg f M z = 0 := by
  rcases Nat.eq_or_lt_of_le hd1 with h | h
  · subst h
    have hdim : topologicalKrullDim X = 2 := by simpa using hdX
    have e1 : fam H M (1 + 1) 1 = ![H, M] := by
      funext j; fin_cases j <;> simp [fam]
    have e2 : fam H M (1 + 1) (1 - 1) = ![M, M] := by
      funext j; fin_cases j <;> simp [fam]
    rw [e1] at h1
    rw [e2] at h2
    exact surface_hodge hX hdim H M hH h1 h2
  · intro z hz
    obtain ⟨S, g, hS, π, hπ, pull, hdS, hamp, N, μ, hN, hμ, hpair, w, hw, hwd⟩ :=
      surface_reduction f d h hdX hX H hH z hz
    have a1 : haveI := hS.isProper; inum g 2 hdS.le ![pull H, pull M] = 0 := by
      haveI := hS.isProper
      rw [hpair, fam3_HH, h1, mul_zero]
    have a2 : haveI := hS.isProper; inum g 2 hdS.le ![pull M, pull M] = 0 := by
      haveI := hS.isProper
      rw [hpair, fam3_HM H M d hd1, h2, mul_zero]
    have h0 := surface_hodge hS hdS (pull H) (pull M) hamp a1 a2 w hw
    haveI := hS.isProper
    rw [hwd] at h0
    exact (mul_eq_zero.mp h0).resolve_left hμ.ne'

end KLOS.P648.Hodge

end
