module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs

/-!
# Absolutely irreducible subgroups, case A: the index of the centre

Node 4 (A2) of `BLUEPRINT-AbsIrr.md` (§1; split from `CaseA.lean`).

* `indexCenterLe_linearIndependent_of_eigen`: simultaneous eigenvectors of a family of linear
  maps with pairwise distinct characters are linearly independent (a general fact; it is the
  "shortest relation" argument, cf. Artin's independence of characters).
* `index_center_le`: if `H ≤ GL ι F` spans `Matrix ι ι F` and `H / Z(H)` is abelian then
  `|H : Z(H)| ≤ |ι|²`.  The elements of a transversal are linearly independent in the matrix algebra
  because the maps `X ↦ h X h⁻¹` act on them through the distinct characters `x ↦ [x, ·]`.

Literature: Isaacs, *Character Theory of Finite Groups*, Lemma 2.27 and Thm 2.30 (`χ(1)² = |G : Z|`
for `G / Z` abelian).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix
open scoped commutatorElement

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- Simultaneous eigenvectors for pairwise distinct characters are linearly independent: if
`A g (v i) = χ i g • v i` with `v i ≠ 0` and `χ i ≠ χ j` for `i ≠ j`, then `v` is linearly independent. -/
theorem indexCenterLe_linearIndependent_of_eigen {V : Type} [AddCommGroup V] [Module F V]
    {G κ : Type} (A : G → V →ₗ[F] V) (v : κ → V) (χ : κ → G → F)
    (hv : ∀ i g, A g (v i) = χ i g • v i) (hv0 : ∀ i, v i ≠ 0)
    (hχ : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g) : LinearIndependent F v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro c hsum i hi
    rw [Finset.sum_insert ha] at hsum
    have hs : ∀ j ∈ s, c j = 0 := by
      intro j hj
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      obtain ⟨g, hg⟩ := hχ j a hja
      have h1 := congrArg (A g) hsum
      rw [map_add, map_sum, map_zero, map_smul, hv] at h1
      have h2 : ∑ k ∈ s, (c k * (χ k g - χ a g)) • v k = 0 := by
        have h3 : (χ a g) • (c a • v a + ∑ k ∈ s, c k • v k) = 0 := by rw [hsum, smul_zero]
        rw [smul_add, Finset.smul_sum] at h3
        have h4 : ∑ k ∈ s, A g (c k • v k) = ∑ k ∈ s, (c k * χ k g) • v k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, hv, smul_smul]
        rw [h4] at h1
        have h5 := sub_eq_zero.mpr (h1.trans h3.symm)
        rw [← h5, smul_comm (c a) (χ a g) (v a), add_sub_add_left_eq_sub,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_sub, sub_smul, smul_smul, mul_comm (χ a g) (c k)]
      have := ih _ h2 j hj
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hg)
    have hca : c a = 0 := by
      rw [Finset.sum_eq_zero fun k hk => by rw [hs k hk, zero_smul], add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hv0 a)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hca
    · exact hs i hi

/-- **Node 4 (A2; Isaacs, *Character theory*, Lemma 2.27/Thm 2.30).**  If `H ≤ GL ι F` spans
`M_ι(F)` and `H / Z(H)` is abelian, then `|H : Z(H)| ≤ |ι|²` (equality in fact): the elements of
a transversal are linearly independent by the distinct-characters argument. -/
theorem index_center_le [Fintype F] [Nonempty ι] (H : Subgroup (GL ι F))
    (hspan : Submodule.span F (Set.range fun h : H => ((h : GL ι F) : Matrix ι ι F)) = ⊤)
    (hab : IsMulCommutative (H ⧸ Subgroup.center H)) :
    Nat.card (H ⧸ Subgroup.center H) ≤ Fintype.card ι ^ 2 := by
  classical
  have hcen : ∀ z : H, z ∈ Subgroup.center H →
      ∃ c : F, scalar ι c = ((z : GL ι F) : Matrix ι ι F) := by
    intro z hz
    have hc : ∀ X : Matrix ι ι F, Commute ((z : GL ι F) : Matrix ι ι F) X := by
      intro X
      have hX : X ∈ Submodule.span F (Set.range fun h : H => ((h : GL ι F) : Matrix ι ι F)) := by
        rw [hspan]; exact Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨h, rfl⟩
        have := Subgroup.mem_center_iff.mp hz h
        exact (congrArg (fun x : H => ((x : GL ι F) : Matrix ι ι F)) this).symm
      · exact Commute.zero_right _
      · intro x y _ _ hx hy; exact hx.add_right hy
      · intro a x _ hx; exact hx.smul_right a
    exact Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j => (hc _).symm
  have hcomm : ∀ t h : H, ⁅h, t⁆ ∈ Subgroup.center H := by
    intro t h
    have h1 : QuotientGroup.mk' (Subgroup.center H) ⁅h, t⁆ = 1 := by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (hab.is_comm.comm _ _)
    exact (QuotientGroup.eq_one_iff _).mp h1
  choose χ hχ using fun (t h : H) => hcen ⁅h, t⁆ (hcomm t h)
  let A : H → Module.End F (Matrix ι ι F) := fun h =>
    LinearMap.mulLeft F ((h : GL ι F) : Matrix ι ι F) ∘ₗ
      LinearMap.mulRight F (((h⁻¹ : H) : GL ι F) : Matrix ι ι F)
  have key : ∀ t h : H, A h ((t : GL ι F) : Matrix ι ι F) = χ t h • ((t : GL ι F) : Matrix ι ι F) := by
    intro t h
    have e : (h * t * h⁻¹ : H) = ⁅h, t⁆ * t := by simp [commutatorElement_def, mul_assoc]
    have := congrArg (fun x : H => ((x : GL ι F) : Matrix ι ι F)) e
    simp only [Subgroup.coe_mul, Units.val_mul, ← hχ t h] at this
    simp only [A, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [← Matrix.mul_assoc, this]
    simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  have hdist : ∀ t t' : H, (t : H ⧸ Subgroup.center H) ≠ t' → ∃ h, χ t h ≠ χ t' h := by
    intro t t' hne
    by_contra hcon
    push Not at hcon
    apply hne
    rw [QuotientGroup.eq]
    rw [Subgroup.mem_center_iff]
    intro g
    have h1 : ⁅g⁻¹, t⁆ = ⁅g⁻¹, t'⁆ := by
      apply Subtype.ext; apply Units.ext
      rw [← hχ t g⁻¹, ← hχ t' g⁻¹, hcon]
    simp only [commutatorElement_def, inv_inv] at h1
    have h2 : t * g * t⁻¹ = t' * g * t'⁻¹ := by
      have := mul_left_cancel (a := g⁻¹) (by simpa [mul_assoc] using h1)
      simpa [mul_assoc] using this
    calc g * (t⁻¹ * t') = t⁻¹ * (t * g * t⁻¹) * t' := by group
      _ = t⁻¹ * (t' * g * t'⁻¹) * t' := by rw [h2]
      _ = t⁻¹ * t' * g := by group
  haveI : Finite (H ⧸ Subgroup.center H) := inferInstance
  haveI := Fintype.ofFinite (H ⧸ Subgroup.center H)
  have hli : LinearIndependent F
      (fun q : H ⧸ Subgroup.center H => ((q.out : GL ι F) : Matrix ι ι F)) := by
    refine indexCenterLe_linearIndependent_of_eigen A _ (fun q h => χ q.out h)
      (fun q h => key q.out h) (fun q => (Units.ne_zero _)) ?_
    intro q q' hqq
    refine hdist _ _ ?_
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq']
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_matrix] at this
  rw [Nat.card_eq_fintype_card, sq]
  simpa using this

end NikolovSegal.MS.Forms.AbsIrr
