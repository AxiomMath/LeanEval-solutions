module

public import LeanEval.Ore.Lie.ExcResidue.BitStep
public import LeanEval.Ore.Lie.ExcResidue.GaussTwo
public import LeanEval.Ore.Lie.ExcResidue.WeylFlip
public import LeanEval.Ore.Lie.ExcSmall.LeviCT5
public import LeanEval.Ore.Lie.ExcSmall.LeviInst
public import LeanEval.Ore.Lie.ExcSmall.RouteP

/-!
# `q = 2` parity bit via the `A2` Levi `{α_i, α_j}` (finite check in `SL₃(𝔽₂)`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open Matrix CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.Chev
  CFSG.LeanEval.Ore.ExcSmall
open CFSG.LieType.Chevalley.EvenOddRadical hiding oppRadical

section SL3

variable {K : Type} [Field K]

/-- Lower unitriangular `3×3`. -/
def lowSL (a d e : K) : SpecialLinearGroup (Fin 3) K :=
  ⟨!![1, 0, 0; a, 1, 0; d, e, 1], by simp [Matrix.det_fin_three]⟩

/-- Upper unitriangular `3×3`. -/
def upSL (a d b : K) : SpecialLinearGroup (Fin 3) K :=
  ⟨!![1, a, d; 0, 1, b; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem lowSL_eq (a d e : K) :
    lowSL a (d + e * a) e =
      SpecialLinearGroup.transvection (show (2 : Fin 3) ≠ 1 by decide) e *
      SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 0 by decide) a *
      SpecialLinearGroup.transvection (show (2 : Fin 3) ≠ 0 by decide) d := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowSL, SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.single_apply] <;> ring

theorem upSL_eq (a d b : K) :
    upSL a (d + a * b) b =
      SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 1 by decide) a *
      SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 2 by decide) d *
      SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 2 by decide) b := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upSL, SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.single_apply] <;> ring


end SL3

section Finite

/-- Local goodness of an `SL₃` element: it has an `LU` factorisation whose `(2,1)` lower entry
equals its `(1,2)` upper entry. -/
@[expose] def goodN {K : Type} [Field K] (N : Matrix (Fin 3) (Fin 3) K) : Prop :=
  N 0 0 = 1 ∧ N 1 1 = N 1 0 * N 0 1 + 1 ∧ N 2 1 + N 2 0 * N 0 1 = N 1 2 + N 1 0 * N 0 2

instance {K : Type} [Field K] [DecidableEq K] (N : Matrix (Fin 3) (Fin 3) K) : Decidable (goodN N) := by
  unfold goodN; infer_instance

theorem good_Z2 : ∀ M : SpecialLinearGroup (Fin 3) (ZMod 2), ∃ P : SpecialLinearGroup (Fin 3) (ZMod 2),
    goodN ((P * M * P⁻¹ : SpecialLinearGroup (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
  decide +kernel

theorem factor_Z2 : ∀ N : SpecialLinearGroup (Fin 3) (ZMod 2),
    goodN (N : Matrix (Fin 3) (Fin 3) (ZMod 2)) →
      N = lowSL (N.1 1 0) (N.1 2 0)
            (N.1 2 1 + N.1 2 0 * N.1 0 1) *
          upSL (N.1 0 1) (N.1 0 2)
            (N.1 1 2 + N.1 1 0 * N.1 0 2) := by
  decide +kernel


theorem map_lowSL {R S : Type} [Field R] [Field S] (f : R →+* S) (a d e : R) :
    SpecialLinearGroup.map f (lowSL a d e) = lowSL (f a) (f d) (f e) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowSL, RingHom.mapMatrix_apply]

theorem map_upSL {R S : Type} [Field R] [Field S] (f : R →+* S) (a d e : R) :
    SpecialLinearGroup.map f (upSL a d e) = upSL (f a) (f d) (f e) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upSL, RingHom.mapMatrix_apply]

theorem exists_good_K {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2)
    (M : SpecialLinearGroup (Fin 3) K) :
    ∃ (P : SpecialLinearGroup (Fin 3) K) (a d e a' d' b : K),
      P * M * P⁻¹ = lowSL a d e * upSL a' d' b ∧ e = b := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card, hK]
  let e0 : ZMod 2 ≃+* K := ZMod.ringEquivOfPrime K Nat.prime_two hcard
  let M' : SpecialLinearGroup (Fin 3) (ZMod 2) :=
    SpecialLinearGroup.map (e0.symm : K →+* ZMod 2) M
  obtain ⟨P', hP'⟩ := good_Z2 M'
  set N' := P' * M' * P'⁻¹ with hN'
  have hfac := factor_Z2 N' hP'
  have hMM : SpecialLinearGroup.map (e0 : ZMod 2 →+* K) M' = M := by
    apply Subtype.ext; ext i j; simp [M', SpecialLinearGroup.map_apply_coe]
  refine ⟨SpecialLinearGroup.map (e0 : ZMod 2 →+* K) P', e0 (N'.1 1 0), e0 (N'.1 2 0),
    e0 (N'.1 2 1 + N'.1 2 0 * N'.1 0 1), e0 (N'.1 0 1), e0 (N'.1 0 2),
    e0 (N'.1 1 2 + N'.1 1 0 * N'.1 0 2), ?_, ?_⟩
  · have := congrArg (SpecialLinearGroup.map (e0 : ZMod 2 →+* K)) hfac
    rw [hN', map_mul, map_mul, map_inv, hMM] at this
    rw [this, map_mul, map_lowSL, map_upSL]
    rfl
  · exact congrArg e0 hP'.2.2

end Finite


section NegRadSec

variable {τ : Tag} {K : Type} [Field K]

/-- Root elements of negative roots other than `-α_j` lie in `NegRad j`. -/
theorem pinnedX_neg_mem_NegRad {j : Fin τ.rank} {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (hpos : 0 < height β) (hne : β ≠ Pi.single j 1) (c : K) :
    pinnedX τ K (-β) c ∈ NegRad τ K j := by
  have hneg : IsRoot τ (-β) := IsRoot.neg hβ
  have hht : height (-β) < 0 := by rw [height_neg]; omega
  have hsm : IsRoot τ (w0 τ • (-β)) := IsRoot.smul hneg _
  have hmemS : w0 τ • (-β) ∈ parabolicRadicalRoots τ {dlt τ j} := by
    refine ⟨⟨hsm, w0_rev.height_smul_pos hneg hht⟩, fun hP => ?_⟩
    have := parabolicPosRoots_sub_single (τ := τ) (dlt τ j) hP
    have h1 : w0 τ • (-β) = Pi.single (dlt τ j) 1 := this
    have h2 : -β = w0 τ • (Pi.single (dlt τ j) 1 : Fin τ.rank → ℤ) := by
      rw [← h1, smul_smul, w0_mul_self, one_smul]
    rw [w0_smul_single_dlt] at h2
    exact hne (neg_inj.1 h2)
  have hq : n0 τ K * pinnedX τ K (-β) c * (n0 τ K)⁻¹ ∈ Rad τ K (dlt τ j) := by
    have hT := (canonical_weyl_root_transport τ K).2.1 (w0 τ) (-β) hneg
    have hx : pinnedX τ K (-β) c ∈ rootSubgroup τ K (-β) := Subgroup.subset_closure ⟨c, rfl⟩
    have : n0 τ K * pinnedX τ K (-β) c * (n0 τ K)⁻¹ ∈ (rootSubgroup τ K (-β)).map
        (MulAut.conj (canonicalRep (coxeterSystem τ) K (w0 τ))).toMonoidHom :=
      ⟨_, hx, by simp [MulAut.conj_apply, n0]⟩
    rw [hT] at this
    exact Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem hmemS this)
  exact ⟨_, hq, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem oppRadical_le_NegRad {J : Set (Fin τ.rank)} {j : Fin τ.rank} (hj : j ∈ J) :
    oppRadical τ K J ≤ NegRad τ K j := by
  refine iSup₂_le fun γ hγ => ?_
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨c, rfl⟩
  have hγ' := mem_parabolicRadicalRoots_iff.1 hγ.2
  obtain ⟨hr, hpos, i, hi, hci⟩ := hγ'
  have hne : -γ ≠ Pi.single j 1 := by
    intro h
    apply hci
    rw [h]
    have : i ≠ j := fun e => hi (e ▸ hj)
    simp [Pi.single_apply, this]
  have := pinnedX_neg_mem_NegRad (K := K) hr hpos hne c
  simpa using this


theorem pinnedX_pos_mem_Rad {j : Fin τ.rank} {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (hpos : 0 < height β) (hne : β ≠ Pi.single j 1) (c : K) :
    pinnedX τ K β c ∈ Rad τ K j :=
  pinnedX_mem_rootSpan (S := parabolicRadicalRoots τ {j})
    ⟨⟨hβ, hpos⟩, fun h => hne (parabolicPosRoots_sub_single j h)⟩ c

theorem parabolicRadical_le_Rad {J : Set (Fin τ.rank)} {j : Fin τ.rank} (hj : j ∈ J) :
    parabolicRadical τ K J ≤ Rad τ K j := by
  refine rootSpan_mono ?_
  intro α hα
  obtain ⟨hr, hpos, i, hi, hci⟩ := mem_parabolicRadicalRoots_iff.1 hα
  exact mem_parabolicRadicalRoots_iff.2 ⟨hr, hpos, i, fun h => hi (by rw [Set.mem_singleton_iff.1 h]; exact hj), hci⟩

theorem oppRadical_le_map (J : Set (Fin τ.rank)) :
    oppRadical τ K J ≤ (parabolicRadical τ K (dlt τ '' J)).map (MulAut.conj (n0 τ K)⁻¹).toMonoidHom := by
  have hT := (canonical_weyl_root_transport τ K).1 (w0 τ) {α | IsRoot τ α ∧ -α ∈ parabolicRadicalRoots τ J}
    fun α hα => hα.1
  have hle : (oppRadical τ K J).map (MulAut.conj (n0 τ K)).toMonoidHom ≤
      parabolicRadical τ K (dlt τ '' J) := by
    rw [oppRadical, n0, hT]
    refine rootSpan_mono ?_
    rintro _ ⟨α, ⟨hr, hα⟩, rfl⟩
    obtain ⟨hr', hpos⟩ := hα.1
    have h1 := one_le_parabolicDegree_of_mem hα
    have h2 := w0_rev (-α) hr' hpos
    have h3 := parabolicDegree_longest (dlt_inj (τ := τ)) (fun i => w0_smul_single i) J α
    rw [parabolicDegree_neg] at h1
    rw [smul_neg, height_neg] at h2
    beta_reduce
    exact mem_parabolicRadicalRoots_of_degree (IsRoot.smul hr _) (by omega) (by omega)
  intro x hx
  refine ⟨n0 τ K * x * (n0 τ K)⁻¹, hle ⟨x, hx, rfl⟩, ?_⟩
  simp [MulAut.conj_apply, mul_assoc]

theorem conj_mem_oppRadical_of_levi {J : Set (Fin τ.rank)} {x q : ModGL τ K}
    (hx : x ∈ parabolicLevi τ K J) (hq : q ∈ oppRadical τ K J) :
    x * q * x⁻¹ ∈ oppRadical τ K J := by
  have hmap : (parabolicRadical τ K (dlt τ '' J)).map (MulAut.conj (n0 τ K)⁻¹).toMonoidHom ≤
      oppRadical τ K J :=
    (map_conj_longest_parabolicRadical_le (K := K) (dlt_inj (τ := τ))
      (fun i => w0_smul_single i) w0_mul_self w0_rev J).trans (by
        refine rootSpan_mono ?_
        intro α hα
        have hα' : -α ∈ parabolicRadicalRoots τ J := hα
        exact ⟨by simpa using IsRoot.neg hα'.1.1, hα'⟩)
  have heq : oppRadical τ K J =
      (parabolicRadical τ K (dlt τ '' J)).map (MulAut.conj (n0 τ K)⁻¹).toMonoidHom :=
    le_antisymm (oppRadical_le_map J) hmap
  have h := parabolicLevi_le_normalizer_opposite (k := K) (w₀ := w0 τ) (δ := dlt τ)
    (fun i => w0_smul_single i) J hx
  have h' : x ∈ Subgroup.normalizer (oppRadical τ K J : Set (ModGL τ K)) := by
    rw [heq]; exact h
  exact (Subgroup.mem_normalizer_iff.1 h' q).1 hq

theorem conj_mem_parabolicRadical_of_levi {J : Set (Fin τ.rank)} {x q : ModGL τ K}
    (hx : x ∈ parabolicLevi τ K J) (hq : q ∈ parabolicRadical τ K J) :
    x * q * x⁻¹ ∈ parabolicRadical τ K J :=
  (Subgroup.mem_normalizer_iff.1 ((parabolicLevi_le_parabolicSubgroup J |>.trans
    (parabolicSubgroup_le_normalizer_parabolicRadical J)) hx) q).1 hq

theorem charP_two_of_card (hK : Nat.card K = 2) [Finite K] : CharP K 2 := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have h := FiniteField.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card, hK] at h
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h)

section A2

variable {node : Fin 2 → Fin τ.rank}

theorem pr01 : pathRoot node 0 1 = Pi.single (node 0) 1 := by
  simpa using pathRoot_adj_pos node (0 : Fin 2)
theorem pr12 : pathRoot node 1 2 = Pi.single (node 1) 1 := by
  simpa using pathRoot_adj_pos node (1 : Fin 2)
theorem pr10 : pathRoot node 1 0 = -Pi.single (node 0) 1 := by
  simpa using pathRoot_adj_neg node (0 : Fin 2)
theorem pr21 : pathRoot node 2 1 = -Pi.single (node 1) 1 := by
  simpa using pathRoot_adj_neg node (1 : Fin 2)
theorem pr02 : pathRoot node 0 2 = Pi.single (node 0) 1 + Pi.single (node 1) 1 := by
  rw [← pathRoot_add node 0 1 2, pr01, pr12]
theorem pr20 : pathRoot node 2 0 = -(Pi.single (node 0) 1 + Pi.single (node 1) 1) := by
  rw [← pathRoot_add node 2 1 0, pr21, pr10]; abel


variable [Finite K]

theorem par_group_A2 (hK : Nat.card K = 2) (hp : IsPath τ 2 node) (hR : PathRootsOK τ node)
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    ∃ (k : adjointGroup τ K) (c b : K) (n q : ModGL τ K),
      n ∈ NegRad τ K (node 1) ∧ q ∈ Rad τ K (node 1) ∧
      ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) =
        (yUnit τ K (node 1) c * n) * (q * xUnit τ K (node 1) b) ∧ c = b := by
  classical
  haveI : CharP K 2 := charP_two_of_card hK
  obtain ⟨k1, v, hv, u, hu, e⟩ := gauss_two hK g hg
  obtain ⟨x, hx, vl, hvl, rfl⟩ := negUnipotent_split (pathSet node) hv
  obtain ⟨ul, hul, y, hy, rfl⟩ := posUnipotent_split (pathSet node) hu
  obtain ⟨ε, π, hπ⟩ := path_hom_ct (K := K) hp hR (Or.inl le_rfl)
  obtain ⟨L0, -, hL0⟩ := path_cover_lower hR hπ hvl
  obtain ⟨U0, -, hU0⟩ := path_cover_upper hR hπ hul
  obtain ⟨P, a, d, e', a', d', b, hPM, heb⟩ := exists_good_K hK (L0 * U0)
  have tvπ : ∀ (i k : Fin 3) (hik : i ≠ k) (c : K),
      π (SpecialLinearGroup.transvection hik c) = pinnedX τ K (pathRoot node i k) c := by
    intro i k hik c
    rw [hπ.2 i k hik c, cast_eq_one_of_sign (hπ.1 i k), one_mul]
  have hj : node 1 ∈ pathSet node := ⟨1, rfl⟩
  have hne : node 0 ≠ node 1 := fun h => absurd (hp.inj h) (by decide)
  have hh1 : ∀ i : Fin τ.rank, height (Pi.single i 1 : Fin τ.rank → ℤ) = 1 := fun i => CFSG.LieType.Chevalley.height_single i
  have hr0 : IsRoot τ (Pi.single (node 0) 1) := by
    have := pathRoot_isRoot hp (i := (0 : Fin 3)) (k := 1) (by decide); rwa [pr01] at this
  have hr01 : IsRoot τ (Pi.single (node 0) 1 + Pi.single (node 1) 1) := by
    have := pathRoot_isRoot hp (i := (0 : Fin 3)) (k := 2) (by decide); rwa [pr02] at this
  have hne0 : (Pi.single (node 0) 1 : Fin τ.rank → ℤ) ≠ Pi.single (node 1) 1 := by
    intro h
    have := congrFun h (node 0)
    simp [Pi.single_apply, hne] at this
  have hne01 : (Pi.single (node 0) 1 + Pi.single (node 1) 1 : Fin τ.rank → ℤ) ≠ Pi.single (node 1) 1 := by
    intro h
    have := congrFun h (node 0)
    simp [Pi.single_apply, hne] at this
  have hht01 : 0 < height (Pi.single (node 0) 1 + Pi.single (node 1) 1 : Fin τ.rank → ℤ) := by
    simp only [height, Pi.add_apply, Finset.sum_add_distrib] at hh1 ⊢
    have := hh1 (node 0); have := hh1 (node 1); simp only [height] at *; omega
  have hpos0 : 0 < height (Pi.single (node 0) 1 : Fin τ.rank → ℤ) := by rw [hh1]; omega
  -- the factors
  have hQ : π P ∈ parabolicLevi τ K (pathSet node) := path_hom_mem_levi hp hπ P
  have hQadj : π P ∈ adjointGroup τ K := parabolicLevi_le_adjointGroup τ K _ hQ
  have hmid : π P * (vl * ul) * (π P)⁻¹ = π (lowSL a d e' * upSL a' d' b) := by
    rw [← hL0, ← hU0, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hPM]
  have hlow : π (lowSL a d e') = yUnit τ K (node 1) e' *
      (pinnedX τ K (-Pi.single (node 0) 1) a *
        pinnedX τ K (-(Pi.single (node 0) 1 + Pi.single (node 1) 1)) (d - e' * a)) := by
    have h := lowSL_eq a (d - e' * a) e'
    rw [sub_add_cancel] at h
    rw [h, map_mul, map_mul, tvπ, tvπ, tvπ]
    have e1 := pr21 (node := node)
    have e2 := pr10 (node := node)
    have e3 := pr20 (node := node)
    simp only [e1, e2, e3, pinnedX_neg_single, mul_assoc]
  have hup : π (upSL a' d' b) = (pinnedX τ K (Pi.single (node 0) 1) a' *
        pinnedX τ K (Pi.single (node 0) 1 + Pi.single (node 1) 1) (d' - a' * b)) *
      xUnit τ K (node 1) b := by
    have h := upSL_eq a' (d' - a' * b) b
    rw [sub_add_cancel] at h
    rw [h, map_mul, map_mul, tvπ, tvπ, tvπ]
    have e1 := pr01 (node := node)
    have e2 := pr02 (node := node)
    have e3 := pr12 (node := node)
    simp only [e1, e2, e3, pinnedX_single, mul_assoc]
  -- memberships
  have hna : pinnedX τ K (-Pi.single (node 0) 1) a ∈ NegRad τ K (node 1) :=
    pinnedX_neg_mem_NegRad hr0 hpos0 hne0 a
  have hnd : pinnedX τ K (-(Pi.single (node 0) 1 + Pi.single (node 1) 1)) (d - e' * a) ∈
      NegRad τ K (node 1) := pinnedX_neg_mem_NegRad hr01 hht01 hne01 _
  have hua : pinnedX τ K (Pi.single (node 0) 1) a' ∈ Rad τ K (node 1) :=
    pinnedX_pos_mem_Rad hr0 hpos0 hne0 a'
  have hud : pinnedX τ K (Pi.single (node 0) 1 + Pi.single (node 1) 1) (d' - a' * b) ∈
      Rad τ K (node 1) := pinnedX_pos_mem_Rad hr01 hht01 hne01 _
  have hX : π P * x * (π P)⁻¹ ∈ NegRad τ K (node 1) :=
    oppRadical_le_NegRad hj (conj_mem_oppRadical_of_levi hQ hx)
  have hY : π P * y * (π P)⁻¹ ∈ Rad τ K (node 1) :=
    parabolicRadical_le_Rad hj (conj_mem_parabolicRadical_of_levi hQ hy)
  have hX' : (yUnit τ K (node 1) e')⁻¹ * (π P * x * (π P)⁻¹) * yUnit τ K (node 1) e' ∈
      NegRad τ K (node 1) := conj_inv_mem_NegRad (yUnit_mem_levi _ _) hX
  have hY' : xUnit τ K (node 1) b * (π P * y * (π P)⁻¹) * (xUnit τ K (node 1) b)⁻¹ ∈
      Rad τ K (node 1) := conj_mem_Rad (xUnit_mem_levi _ _) hY
  refine ⟨⟨π P, hQadj⟩ * k1, e', b,
    ((yUnit τ K (node 1) e')⁻¹ * (π P * x * (π P)⁻¹) * yUnit τ K (node 1) e') *
      (pinnedX τ K (-Pi.single (node 0) 1) a *
        pinnedX τ K (-(Pi.single (node 0) 1 + Pi.single (node 1) 1)) (d - e' * a)),
    (pinnedX τ K (Pi.single (node 0) 1) a' *
        pinnedX τ K (Pi.single (node 0) 1 + Pi.single (node 1) 1) (d' - a' * b)) *
      (xUnit τ K (node 1) b * (π P * y * (π P)⁻¹) * (xUnit τ K (node 1) b)⁻¹),
    mul_mem hX' (mul_mem hna hnd), mul_mem (mul_mem hua hud) hY', ?_, heb⟩
  have hcoe : ((((⟨π P, hQadj⟩ : adjointGroup τ K) * k1) * g * ((⟨π P, hQadj⟩ : adjointGroup τ K) * k1)⁻¹ :
      adjointGroup τ K) : ModGL τ K) = π P * ((k1 * g * k1⁻¹ : adjointGroup τ K) : ModGL τ K) * (π P)⁻¹ := by
    simp [mul_assoc]
  rw [hcoe, e]
  have h3 : π P * (x * vl * (ul * y)) * (π P)⁻¹ =
      (π P * x * (π P)⁻¹) * (π P * (vl * ul) * (π P)⁻¹) * (π P * y * (π P)⁻¹) := by group
  rw [h3, hmid, map_mul, hlow, hup]
  group

end A2

section Inst

@[expose] def nodeE6c : Fin 2 → Fin Tag.E6.rank := fun a =>
  ⟨(![4, 5] : Fin 2 → ℕ) a, by revert a; decide⟩

theorem isPath_E6c : IsPath Tag.E6 2 nodeE6c := ⟨by decide, by decide, by decide⟩

theorem pathRootsOK_E6c : PathRootsOK Tag.E6 nodeE6c := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_F4b : PathRootsOK Tag.F4 nodeF4b := by
  apply pathRootsOK_of_check
  decide +kernel

variable {K : Type} [Field K]

/-- Group-level parity bit at `q = 2`: a non-central element has a conjugate `V * U` with
`V = y_j(c) * n` (`n ∈ NegRad j`) and `U = q * x_j(b)` (`q ∈ Rad j`) with `c = b` (in `𝔽_2`:
both zero or both nonzero).  F4: `j = a4` (index `3`). -/
theorem exists_conj_par_group_F4 [Finite K] (hK : Nat.card K = 2)
    (g : adjointGroup Tag.F4 K) (hg : g ∉ Subgroup.center (adjointGroup Tag.F4 K)) :
    ∃ (k : adjointGroup Tag.F4 K) (c b : K) (n q : ModGL Tag.F4 K),
      n ∈ NegRad Tag.F4 K ⟨3, by decide⟩ ∧ q ∈ Rad Tag.F4 K ⟨3, by decide⟩ ∧
      ((k * g * k⁻¹ : adjointGroup Tag.F4 K) : ModGL Tag.F4 K) =
        (yUnit Tag.F4 K ⟨3, by decide⟩ c * n) * (q * xUnit Tag.F4 K ⟨3, by decide⟩ b) ∧ c = b :=
  par_group_A2 (node := nodeF4b) hK isPath_F4b pathRootsOK_F4b g hg

/-- Group-level parity bit at `q = 2`, E6: `j = a6` (index `5`). -/
theorem exists_conj_par_group_E6 [Finite K] (hK : Nat.card K = 2)
    (g : adjointGroup Tag.E6 K) (hg : g ∉ Subgroup.center (adjointGroup Tag.E6 K)) :
    ∃ (k : adjointGroup Tag.E6 K) (c b : K) (n q : ModGL Tag.E6 K),
      n ∈ NegRad Tag.E6 K ⟨5, by decide⟩ ∧ q ∈ Rad Tag.E6 K ⟨5, by decide⟩ ∧
      ((k * g * k⁻¹ : adjointGroup Tag.E6 K) : ModGL Tag.E6 K) =
        (yUnit Tag.E6 K ⟨5, by decide⟩ c * n) * (q * xUnit Tag.E6 K ⟨5, by decide⟩ b) ∧ c = b :=
  par_group_A2 (node := nodeE6c) hK isPath_E6c pathRootsOK_E6c g hg

end Inst

end NegRadSec

end CFSG.LeanEval.Ore.ExcResidue
