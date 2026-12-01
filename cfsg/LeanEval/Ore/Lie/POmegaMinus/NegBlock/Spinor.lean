module

import TauCeti.Algebra.Group.Units.Basic

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Matrix
public import CFSG.ClassicalInvolution.Orders.OrthogonalNeg
public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Index

/-!
# `-1 ∈ Ω_m` forces `(-1)^m (4c - b²)` to be a square (odd characteristic)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CliffordAlgebra CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalInvolution
  CFSG.LieType.Universal.Spin
open scoped commutatorElement

variable {m : ℕ} {K : Type} [Field K] {b c : K}

theorem toLinEquiv_neg_one : (toLinEquiv (Idx m) K (-1 : GL (Idx m) K)) = LinearEquiv.neg K := by
  ext v i
  simp [toLinEquiv_apply, Matrix.neg_mulVec]

/-- `Φ(-1) = 1` when `-1 ∈ Ω_m` (a commutator maps to `1` in the abelian target of `Φ`). -/
theorem phi_neg_of_mem_omega [Finite K] [Invertible (2 : K)]
    (hQ : (qs m K b c).Nondegenerate)
    (hnegO : (LinearEquiv.neg K : (Idx m → K) ≃ₗ[K] (Idx m → K)) ∈ orthogonalGroup (qs m K b c))
    (hneg : (-1 : GL (Idx m) K) ∈ OmegaM m K b c) :
    detSpinorNorm hQ ⟨LinearEquiv.neg K, hnegO⟩ = 1 := by
  rw [omega_eq_comap] at hneg
  have h1 : toLinEquiv (Idx m) K (-1 : GL (Idx m) K) ∈
      ⁅orthogonalGroup (qs m K b c), orthogonalGroup (qs m K b c)⁆ := hneg
  rw [toLinEquiv_neg_one] at h1
  have hle : ⁅orthogonalGroup (qs m K b c), orthogonalGroup (qs m K b c)⁆ ≤
      (detSpinorNorm hQ).ker.map (orthogonalGroup (qs m K b c)).subtype := by
    rw [Subgroup.commutator_le]
    intro a ha b' hb'
    refine ⟨⁅(⟨a, ha⟩ : orthogonalGroup (qs m K b c)), ⟨b', hb'⟩⁆, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm (detSpinorNorm hQ ⟨a, ha⟩) (detSpinorNorm hQ ⟨b', hb'⟩)
  obtain ⟨g', hg', hg'g⟩ := hle h1
  have : g' = ⟨LinearEquiv.neg K, hnegO⟩ := Subtype.ext hg'g
  rw [← this]; exact hg'

section Generic

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V} [Finite K] [Invertible (2 : K)]

/-- If `-1` has trivial `Φ`, the product of the norms along an orthogonal basis is a square. -/
theorem isSquare_prod_of_phi_neg (hQ : (polarBilin Q).Nondegenerate) {l : List V}
    (hl0 : ∀ a ∈ l, Q a ≠ 0) (hpair : l.Pairwise (fun u v => QuadraticMap.polar Q u v = 0))
    (hspan : Submodule.span K {v | v ∈ l} = ⊤)
    (hnegO : (LinearEquiv.neg K : V ≃ₗ[K] V) ∈ TauCeti.QuadraticMap.orthogonalGroup Q)
    (hΦ : detSpinorNorm (QuadraticMap.nondegenerate_polar_iff.mp hQ) ⟨LinearEquiv.neg K, hnegO⟩ = 1) :
    IsSquare (l.map Q).prod := by
  classical
  have hprod := prod_map_reflect_eq_neg hl0 hpair hspan
  have hQ' : Q.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mp hQ
  rw [detSpinorNorm_apply] at hΦ
  have hθ1 : orthogonalSpinorNorm Q hQ' ⟨LinearEquiv.neg K, hnegO⟩ = 1 :=
    congrArg Prod.snd hΦ
  let reflO : V → TauCeti.QuadraticMap.orthogonalGroup Q :=
    fun v => ⟨reflect Q v, reflect_mem_orthogonalGroup Q v⟩
  let unitQ : V → Kˣ := fun v => if h : Q v = 0 then 1 else Units.mk0 (Q v) h
  have hgprod : (⟨LinearEquiv.neg K, hnegO⟩ : TauCeti.QuadraticMap.orthogonalGroup Q) =
      (l.map reflO).prod := by
    apply Subtype.ext
    rw [Subgroup.val_list_prod, List.map_map]
    exact hprod.symm
  have hfactor : ∀ v ∈ l, orthogonalSpinorNorm Q hQ' (reflO v) = squareClassHom (unitQ v) := by
    intro v hv
    have hv0 : Q v ≠ 0 := hl0 v hv
    let _ : Invertible (Q v) := invertibleOfNonzero hv0
    have hr : reflO v = TauCeti.QuadraticMap.reflectionOrthogonal Q v :=
      Subtype.ext (coe_reflectionOrthogonal_eq_reflect v).symm
    rw [hr, orthogonalSpinorNorm_reflectionOrthogonal]
    congr 1
    apply Units.ext
    simp [unitQ, hv0]
  have hθ : orthogonalSpinorNorm Q hQ' (l.map reflO).prod =
      squareClassHom (l.map unitQ).prod := by
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun v hv => hfactor v hv
  rw [hgprod, hθ] at hθ1
  have hker : (l.map unitQ).prod ∈ (squareClassHom (K := K)).ker := hθ1
  rw [ker_squareClassHom, Subgroup.mem_square, ← isSquare_units_val_iff] at hker
  have hval : (((l.map unitQ).prod : Kˣ) : K) = (l.map Q).prod := by
    have := map_list_prod (Units.coeHom K) (l.map unitQ)
    rw [List.map_map] at this
    change (((l.map unitQ).prod : Kˣ) : K) = _ at this
    rw [this]
    congr 1
    refine List.map_congr_left fun v hv => ?_
    simp [unitQ, hl0 v hv]
  rwa [hval] at hker

end Generic

section Minus

variable [Finite K]

/-- the vector `(1,0)` of the anisotropic plane -/
@[expose] def pv0 (m : ℕ) (K : Type) [Field K] : Idx m → K := Pi.single (.inr (.inr 0)) 1

/-- the vector `(-b, 2)` of the anisotropic plane, orthogonal to `pv0` -/
@[expose] def pv1 (m : ℕ) (b : K) : Idx m → K :=
  (-b) • Pi.single (.inr (.inr 0)) 1 + (2 : K) • Pi.single (.inr (.inr 1)) 1

theorem Q_pv0 : Q m K b c (pv0 m K) = 1 := by
  unfold Q CFSG.MatrixModel.minusQuadCore pv0
  simp [Pi.single_apply]

theorem Q_pv1 : Q m K b c (pv1 m b) = 4 * c - b ^ 2 := by
  unfold Q CFSG.MatrixModel.minusQuadCore pv1
  simp [Pi.single_apply]
  ring

theorem polar_pv : QuadraticMap.polar (qs m K b c) (pv0 m K) (pv1 m b) = 0 := by
  simp only [QuadraticMap.polar, qs_apply]
  unfold Q CFSG.MatrixModel.minusQuadCore pv0 pv1
  simp [Pi.single_apply]
  ring

/-- `-1 ∈ Ω_m` forces `(-1)^m (4c - b²)` to be a square (odd characteristic). -/
theorem neg_isSquare_of_mem_omega (h2 : (2 : K) ≠ 0) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hm : 1 ≤ m) (hneg : (-1 : GL (Idx m) K) ∈ OmegaM m K b c) :
    IsSquare ((-1 : K) ^ m * (4 * c - b ^ 2)) := by
  classical
  have : Invertible (2 : K) := invertibleOfNonzero h2
  have hnd := nondegenerate_polarBilin_quadMinus_of_finite (m + 1) K hbc
  have hQ' : (qs m K b c).Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mp hnd
  have h4c : 4 * c - b ^ 2 ≠ 0 := by
    intro h
    apply hbc (-b / 2)
    field_simp
    linear_combination h
  set P : Fin m → HypPair (qs m K b c) := minusPair K b c (n := m + 1) with hPdef
  have hP : ∀ i j : Fin m, i ≠ j → (P i).Orth (P j) := fun i j hij =>
    minusPair_orth (n := m + 1) hij
  set l : List (Idx m → K) := hypList P ++ [pv0 m K, pv1 m b] with hl
  have hpv0 : ∀ i, pv0 m K (Sum.inl i) = 0 := fun i => by simp [pv0]
  have hpv0' : ∀ i, pv0 m K (Sum.inr (Sum.inl i)) = 0 := fun i => by simp [pv0]
  have hpv1 : ∀ i, pv1 m b (Sum.inl i) = 0 := fun i => by simp [pv1]
  have hpv1' : ∀ i, pv1 m b (Sum.inr (Sum.inl i)) = 0 := fun i => by simp [pv1]
  have hl0 : ∀ a ∈ l, qs m K b c a ≠ 0 := by
    intro a ha
    rw [hl, List.mem_append] at ha
    rcases ha with ha | ha
    · exact hypList_map_ne_zero a ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [qs_apply, Q_pv0]; exact one_ne_zero
      · rw [qs_apply, Q_pv1]; exact h4c
  have hpair : l.Pairwise (fun u v => QuadraticMap.polar (qs m K b c) u v = 0) := by
    rw [hl, List.pairwise_append]
    refine ⟨hypList_pairwise hP, ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      exact polar_pv
    · intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact polar_hypList_of_plane (m + 1) hpv0 hpv0' hx
      · exact polar_hypList_of_plane (m + 1) hpv1 hpv1' hx
  have hlen : l.length = Module.finrank K (Idx m → K) := by
    rw [hl, List.length_append, hypList_length, Module.finrank_fintype_fun_eq_card]
    simp [Idx]
    omega
  have hspan := span_eq_top_of_pairwise_polar h2 hl0 hpair hlen
  have hnegO : (LinearEquiv.neg K : (Idx m → K) ≃ₗ[K] (Idx m → K)) ∈
      orthogonalGroup (qs m K b c) := QuadraticMap.neg_mem_orthogonalGroup _
  have hΦ := phi_neg_of_mem_omega hQ' hnegO hneg
  have := isSquare_prod_of_phi_neg hnd hl0 hpair hspan hnegO hΦ
  rw [hl, List.map_append, List.prod_append, hypList_prod_map] at this
  simpa [qs_apply, Q_pv0, Q_pv1] using this

end Minus

end CFSG.LeanEval.Ore.OmegaMinus
