module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.AdScalar

/-!
# Conjugation by `pinnedWordC ds * torusElt i v` on a layer, and the left-inverse criterion
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcSmall.Fpf CFSG.LeanEval.Ore.ExcResidue
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit

variable {τ : Tag} {K : Type} [Field K] [CharP K 2]

/-- pairing with the coroot `α_i^∨` -/
@[expose] def psiT (τ : Tag) (i : Fin τ.rank) (v : Fin τ.rank → ℤ) : ℤ := ∑ j, τ.cartan i j * v j

theorem psiT_add (i : Fin τ.rank) (u v : Fin τ.rank → ℤ) : psiT τ i (u + v) = psiT τ i u + psiT τ i v := by
  simp only [psiT, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem psiT_zero (i : Fin τ.rank) : psiT τ i 0 = 0 := by simp [psiT]

theorem conj_torus_E (i : Fin τ.rank) (u : Kˣ) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    conjLin (torusElt τ K i u) (pinnedE τ K α) = ((u ^ psiT τ i α : Kˣ) : K) • pinnedE τ K α := by
  classical
  have hz' : ∀ l : Label τ, (torusElt τ K i u : Module.End K (RootModule τ K)) (Finsupp.single l 1) =
      ((u ^ (fun l : Label τ => psiT τ i (labelWt τ l)) l : Kˣ) : K) • Finsupp.single l 1 := by
    rintro (j | ⟨β, hβ⟩)
    · have := torusElt_hVec (τ := τ) (R := K) i j u
      simp only [hVec] at this
      simp only [labelWt, psiT_zero, zpow_zero, Units.val_one, one_smul]
      exact this
    · have := torusElt_rootVec (τ := τ) (R := K) i u hβ
      simp only [rootVec, dif_pos hβ] at this
      simp only [labelWt, psiT]
      exact this
  have hE := homDeg_pinnedE (K := K) (psiT τ i) (psiT_add i) hα
  have := torus_mul_hom _ _ u hz' hE
  rw [conjLin_apply, this, smul_mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

/-- matrix of an element `pinnedWordC ds * torusElt i v` on a layer -/
@[expose] def eltMat (τ : Tag) (K : Type) [Field K] (L : List (Fin τ.rank → ℤ))
    (ds : List ((Fin τ.rank → ℤ) × K)) (i : Fin τ.rank) (v : Kˣ) :
    Matrix (Fin L.length) (Fin L.length) K :=
  prodMatK τ K L ds * Matrix.diagonal (fun j => ((v ^ psiT τ i (L.get j) : Kˣ) : K))

theorem conj_elt (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v) (e : ℤ) (he : 1 ≤ e)
    (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup) (hLay : ∀ β, (IsRoot τ β ∧ ρ β = e) ↔ β ∈ L)
    (ds : List ((Fin τ.rank → ℤ) × K)) (hds : ∀ p ∈ ds, IsRoot τ p.1 ∧ ρ p.1 = 0)
    (i : Fin τ.rank) (v : Kˣ) (j : Fin L.length) :
    conjLin (pinnedWordC τ K ds * torusElt τ K i v) (pinnedE τ K (L.get j)) =
      ∑ k : Fin L.length, eltMat τ K L ds i v k j • pinnedE τ K (L.get k) := by
  classical
  have hroot : IsRoot τ (L.get j) := ((hLay _).2 (List.get_mem L j)).1
  rw [conjLin_mul, conj_torus_E i v hroot, map_smul, conj_wordK ρ hρ e he L hnd hLay ds hds j,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, eltMat, Matrix.mul_diagonal, mul_comm]

/-- **Left-inverse criterion** for an element whose conjugation matrix on the layer is `M`. -/
theorem hgr_of_conj (J : Set (Fin τ.rank)) (d : ℤ) (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup)
    (hLay : ∀ α, (IsRoot τ α ∧ parabolicDegree τ J α = d) ↔ α ∈ L)
    (e : ModGL τ K) (M Lft : Matrix (Fin L.length) (Fin L.length) K)
    (hconj : ∀ j : Fin L.length, conjLin e (pinnedE τ K (L.get j)) =
      ∑ i : Fin L.length, M i j • pinnedE τ K (L.get i))
    (hLft : Lft * (M - 1) = 1) :
    ∀ A ∈ adGraded τ K J d,
      (e : Module.End K (RootModule τ K)) * A = A * (e : Module.End K (RootModule τ K)) → A = 0 := by
  classical
  have hroot : ∀ α ∈ L, IsRoot τ α := fun α h => ((hLay α).2 h).1
  have hinj : Function.Injective L.get := fun a b h => hnd.get_inj_iff.1 h
  have hE := pinnedE_linearIndependent (τ := τ) (K := K) L.get hinj
    (fun i => hroot _ (List.get_mem _ _))
  have hspan : adGraded τ K J d = Submodule.span K (Set.range fun i : Fin L.length =>
      pinnedE τ K (L.get i)) := by
    unfold adGraded
    congr 1
    ext A
    constructor
    · rintro ⟨α, hα, hdα, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 ((hLay α).1 ⟨hα, hdα⟩)
      exact ⟨i, by show pinnedE τ K (L.get i) = _; rw [hi]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨L.get i, ((hLay _).2 (List.get_mem _ _)).1, ((hLay _).2 (List.get_mem _ _)).2, rfl⟩
  intro A hA hcomm
  rw [hspan] at hA
  have hfix : conjLin e A = A := by
    rw [conjLin_apply, hcomm, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  exact fixed_eq_zero_of_leftInverse (fun i : Fin L.length => pinnedE τ K (L.get i)) hE
    (conjLin e) M Lft hconj hLft A hA hfix

end CFSG.LeanEval.Ore.ExcResidue.F4Four
