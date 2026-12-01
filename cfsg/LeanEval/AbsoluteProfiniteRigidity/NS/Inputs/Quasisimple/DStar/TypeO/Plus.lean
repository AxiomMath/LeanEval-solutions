module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.Blocks
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeC.Witness
public import CFSG.LieType.Steinberg.CentralExt.SpinPlusCenter
public import CFSG.LieType.Steinberg.CentralExt.SpinPlusCentrallyClosed
public import CFSG.LieType.Steinberg.CentralExt.SpinPlusThree
public import CFSG.LieType.Steinberg.CentralExt.OrthogonalPerfect
public import CFSG.Adapters.TauCetiLieModels
public import CFSG.LieType.Steinberg.CentralExt.OrthogonalTwoMultiplier
public import CFSG.LieType.Steinberg.CentralExt.POmegaPlusMultiplier
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Gen2

/-!
# `δ*`, type D (`PΩ⁺_{2n}(K)`, `K` odd): node `qs-dstar-typeO-plus`
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO

open CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Spin CFSG.ClassicalGroups.Orthogonal
  CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed CliffordAlgebra
open scoped commutatorElement

variable {K : Type} [Field K] {n : ℕ} (hn : 3 ≤ n)

/-- `M` acting in the `l`-th long `SL₂` of `plusFrame` (indices `2l, 2l+1`) -/
@[expose] noncomputable def pairSL2 (K : Type) [Field K] (hn : 3 ≤ n) (o : ℕ)
    (M : Matrix.SpecialLinearGroup (Fin 2) K) (l : ℕ) : spinGroup (quadPlus n K) :=
  if h : o + 2 * l + 1 < n then
    (plusFrame n K hn).longSL2 (i := ⟨o + 2 * l, by omega⟩) (j := ⟨o + 2 * l + 1, h⟩)
      (Fin.ne_of_val_ne (by simp)) true true M
  else 1

theorem pairSL2_diag (o l : ℕ) :
    pairSL2 K hn o (diagSL2 (-1)) l = pairTorus K hn o l := by
  unfold pairSL2 pairTorus
  split_ifs
  · rfl
  · rfl

theorem pairSL2_mul (o : ℕ) (M N : Matrix.SpecialLinearGroup (Fin 2) K) (l : ℕ) :
    pairSL2 K hn o (M * N) l = pairSL2 K hn o M l * pairSL2 K hn o N l := by
  unfold pairSL2
  split_ifs
  · rw [map_mul]
  · rw [mul_one]

theorem commute_pairSL2 (o : ℕ) (M N : Matrix.SpecialLinearGroup (Fin 2) K) {l m : ℕ} (h : l ≠ m) :
    Commute (pairSL2 K hn o M l) (pairSL2 K hn o N m) := by
  unfold pairSL2
  split_ifs with h1 h2 h2
  · exact commute_longSL2_disjoint _ _ _ (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      _ _ _ _ _ _
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

/-- product of the `pairSL2 M l`, `l < m` -/
@[expose] noncomputable def xProd (K : Type) [Field K] (hn : 3 ≤ n) (o : ℕ)
    (M : Matrix.SpecialLinearGroup (Fin 2) K) : ℕ → spinGroup (quadPlus n K)
  | 0 => 1
  | m + 1 => xProd K hn o M m * pairSL2 K hn o M m

theorem commute_xProd_pairSL2 (o : ℕ) (M N : Matrix.SpecialLinearGroup (Fin 2) K) {m m' : ℕ}
    (h : m ≤ m') : Commute (xProd K hn o M m) (pairSL2 K hn o N m') := by
  induction m with
  | zero => exact Commute.one_left _
  | succ m ih =>
    exact (ih (by omega)).mul_left (commute_pairSL2 hn o M N (by omega))

theorem commute_pairSL2_xProd (o : ℕ) (M N : Matrix.SpecialLinearGroup (Fin 2) K) {m m' : ℕ}
    (h : m ≤ m') : Commute (pairSL2 K hn o M m') (xProd K hn o N m) :=
  (commute_xProd_pairSL2 hn o N M h).symm

theorem commutator_pairSL2 (o : ℕ) (M N : Matrix.SpecialLinearGroup (Fin 2) K) (l : ℕ) :
    ⁅pairSL2 K hn o M l, pairSL2 K hn o N l⁆ = pairSL2 K hn o ⁅M, N⁆ l := by
  unfold pairSL2
  split_ifs
  · rw [map_commutatorElement]
  · simp

theorem commutator_xProd (o : ℕ) (Mi Mj : Matrix.SpecialLinearGroup (Fin 2) K)
    (hc : ⁅Mi, Mj⁆ = diagSL2 (-1)) (m : ℕ) :
    ⁅xProd K hn o Mi m, xProd K hn o Mj m⁆ = pairProd K hn o m := by
  induction m with
  | zero => simp [xProd, pairProd]
  | succ m ih =>
    rw [xProd, xProd, pairProd, commutator_mul_mul (commute_xProd_pairSL2 hn o Mi Mi le_rfl)
      (commute_xProd_pairSL2 hn o Mi Mj le_rfl) (commute_xProd_pairSL2 hn o Mj Mi le_rfl)
      (commute_xProd_pairSL2 hn o Mj Mj le_rfl), ih, commutator_pairSL2, hc, pairSL2_diag]

theorem exists_q8_sl2 [Finite K] (h2 : (2 : K) ≠ 0) :
    ∃ Mi Mj : Matrix.SpecialLinearGroup (Fin 2) K, ⁅Mi, Mj⁆ = diagSL2 (-1) := by
  obtain ⟨a, b, hab⟩ := TypeC.exists_sq_add_sq_neg_one h2
  refine ⟨⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩,
    ⟨!![a, b; b, -a], by simp only [Matrix.det_fin_two_of]; linear_combination -hab⟩, ?_⟩
  apply NikolovSegal.Quasisimple.DStar.TypeA.commutatorElement_eq_of_mul_eq
  apply Subtype.ext
  have hd : ((diagSL2 (-1 : Kˣ) : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      -1 := by
    change (!![(((-1 : Kˣ)) : K), 0; 0, ((((-1 : Kˣ)⁻¹) : Kˣ) : K)] : Matrix (Fin 2) (Fin 2) K) = -1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  change (!![0, -1; 1, 0] * !![a, b; b, -a] : Matrix (Fin 2) (Fin 2) K) =
    (diagSL2 (-1 : Kˣ)).1 * (!![a, b; b, -a] * !![0, -1; 1, 0])
  rw [show (diagSL2 (-1 : Kˣ)).1 = -1 from hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `ω = pairProd (n/2)` is a commutator (`n` even) -/
theorem exists_omega_commutator [Finite K] (h2 : (2 : K) ≠ 0) :
    ∃ x y : spinGroup (quadPlus n K), ⁅x, y⁆ = pairProd K hn 0 (n / 2) := by
  obtain ⟨Mi, Mj, hc⟩ := exists_q8_sl2 h2
  exact ⟨_, _, commutator_xProd hn 0 Mi Mj hc (n / 2)⟩

theorem plus_hz_even (hn : 3 ≤ n) (he : Even n) :
    ActsBy (plusFrame n K hn) (pairProd K hn 0 (n / 2)) fun _ => -1 :=
  (actsBy_pairProd hn 0 (by omega)).congr (funext fun p => by
    rw [ite_eq_left ⟨Nat.zero_le _, by obtain ⟨k, hk⟩ := he; omega⟩])

theorem typePlus_leaf0 [Finite K] (h2 : (2 : K) ≠ 0) (hn : 3 ≤ n)
    (hK : 4 ≤ Nat.card K ∨ (Nat.card K = 3 ∧ 4 ≤ n)) (hz4 : Odd n → IsSquare (-1 : K) →
      ∃ X Y : spinGroup (quadPlus n K), ActsBy (plusFrame n K hn) ⁅X, Y⁆ (fun _ => -1))
    {S : Type} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* StatedProj (StatedOmega (StatedQuadPlus n K))) :
    NikolovSegal.Quasisimple.DStar.CentralGen2 S := by
  set q := spinToStatedProj (quadPlus n K) (range_spinMatrix_quadPlus hn)
  obtain ⟨hq, hker1, hker⟩ := spinToStatedProj_quadPlus (K := K) hn
  have hQ : quadPlus n K ≠ 0 := quadPlus_ne_zero hn
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  haveI : NeZero n := ⟨by omega⟩
  haveI : Finite (spinGroup (quadPlus n K)) :=
    CFSG.LieType.Steinberg.finite_spinGroup_of_ker _ coe_ker_spinMatrix_quadPlus
  obtain ⟨x1, y1, hxy1⟩ := negOne_commutator_pairs (P1 := plusPair K (⟨0, by omega⟩ : Fin n))
    (P2 := plusPair K ⟨1, by omega⟩) (P3 := plusPair K ⟨2, by omega⟩)
    (plusPair_orth (by simp [Fin.ext_iff])) (plusPair_orth (by simp [Fin.ext_iff]))
    (plusPair_orth (by simp [Fin.ext_iff])) hQ
  have hsec : ∀ (E : Type) [Group E] [Finite E] (π : E →* spinGroup (quadPlus n K)),
      Function.Surjective π → π.ker ≤ Subgroup.center E →
        ∃ s : spinGroup (quadPlus n K) →* E, ∀ g, π (s g) = g := by
    intro E _ _ π hπ hcen
    rcases hK with h4 | ⟨h3, hn4⟩
    · exact spinPlus_exists_section_of_central hn h4 hπ hcen
    · exact spinPlus_three_exists_section_of_central hn h3 hn4 hπ hcen
  have hNcen : negOneS K hn ∈ Subgroup.center (spinGroup (quadPlus n K)) :=
    negOne_mem_center hQ
  have hNker : negOneS K hn ∈ q.ker := hker ▸ hNcen
  have fin : ∀ x2 y2 : spinGroup (quadPlus n K),
      ActsBy (plusFrame n K hn) ⁅x2, y2⁆ (fun _ => -1) →
        NikolovSegal.Quasisimple.DStar.CentralGen2 S := by
    intro x2 y2 hz
    have hωker : ⁅x2, y2⁆ ∈ q.ker := by
      rw [hker1]; exact mem_of_actsBy_neg hn hz
    refine exists_gen2_of_cover hperf q hq hker.le hsec e x1 y1 x2 y2
      (hxy1 ▸ hNcen) (hker ▸ hωker) ?_
    rw [hxy1]
    intro x hx
    have hx' : x ∈ ((scalarSpin n K : Subgroup _) : Set (spinGroup (quadPlus n K))) := by
      have h := hx
      rw [hker1] at h
      exact h
    rw [coe_scalarSpin_eq_of_actsBy_neg hn hz] at hx'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  by_cases he : Even n
  · obtain ⟨x2, y2, hxy2⟩ := exists_omega_commutator (K := K) hn h2
    have hz := plus_hz_even (K := K) hn he
    exact fin x2 y2 (hxy2 ▸ hz)
  · have ho : Odd n := Nat.not_even_iff_odd.1 he
    by_cases hsq : IsSquare (-1 : K)
    · obtain ⟨X, Y, hz⟩ := hz4 ho hsq
      exact fin X Y hz
    · have hcard := card_scalarSpin_of_not_isSquare hn h2 ho hsq
      have hNsc : negOneS K hn ∈ scalarSpin n K := by
        have h := hNker
        rw [hker1] at h
        exact h
      have hle : scalarSpin n K ≤ Subgroup.zpowers (negOneS K hn) :=
        le_zpowers_of_card_two hcard hNsc (negOneS_ne_one hn h2) (negOneS_mul_self hn)
      refine exists_gen2_of_cover hperf q hq hker.le hsec e x1 y1 x1 y1
        (hxy1 ▸ hNcen) (hxy1 ▸ hNcen) ?_
      rw [hxy1]
      intro x hx
      have hx' : x ∈ scalarSpin n K := by
        have h := hx
        rw [hker1] at h
        exact h
      have := hle hx'
      exact Subgroup.zpowers_le.2 (Subgroup.subset_closure (Set.mem_insert _ _)) this

/-- range for `PΩ⁺_{2n}(q)` -/
@[expose] def PGood (n q : ℕ) : Prop := 4 ≤ n ∧ (3 ≤ q ∨ (q = 2 ∧ 5 ≤ n))

end NikolovSegal.Quasisimple.DStar.TypeO
