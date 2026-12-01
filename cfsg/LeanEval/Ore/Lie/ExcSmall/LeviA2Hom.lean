module

public import LeanEval.Ore.Lie.ExcSmall.LeviA2Abs
public import CFSG.LieType.Chevalley.A2Commutator
public import CFSG.LieType.Chevalley.IntrinsicSimplePairs
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords
public import CFSG.LieType.Chevalley.RootCharacterConjugation
public import CFSG.LieType.Chevalley.SimpleRootSubgroups

/-!
# The `SL₃` of an adjacent pair of simple roots

For nodes `a, b` of the Dynkin diagram with `C a b = C b a = -1`, there is a homomorphism
`ρ : SL₃(K) → ModGL τ K` with `ρ (t01 c) = x_a c`, `ρ (t10 c) = y_a c`, `ρ (t12 c) = x_b c`,
`ρ (t21 c) = y_b c`.  The root elements `x₀₂`, `x₂₀` are `w_a x_b w_a⁻¹`, `w_a y_b w_a⁻¹`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped commutatorElement MatrixGroups

section Facts

variable {τ : Tag} {K : Type} [Field K]

theorem w_x (i : Fin τ.rank) (c : K) :
    weylElt τ K i 1 * xUnit τ K i c * (weylElt τ K i 1)⁻¹ = yUnit τ K i (-c) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_xUnit, coe_yUnit]
  rw [weylElt_mul_xOp_mul_inv]
  simp

theorem w_y (i : Fin τ.rank) (c : K) :
    weylElt τ K i 1 * yUnit τ K i c * (weylElt τ K i 1)⁻¹ = xUnit τ K i (-c) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_xUnit, coe_yUnit]
  rw [weylElt_mul_yOp_mul_inv]
  simp

theorem ww_eq (i : Fin τ.rank) :
    weylElt τ K i 1 * weylElt τ K i 1 =
      rootDiagUnit τ (fun l => ((-1 : Kˣ) ^ τ.cartan i l)⁻¹) := by
  have hT : (weylElt τ K i 1)⁻¹ * (weylElt τ K i 1)⁻¹ = torusElt τ K i (-1) := by
    rw [weylElt_inv]; rfl
  rw [torusElt_eq_rootDiagUnit] at hT
  have h : weylElt τ K i 1 * weylElt τ K i 1 =
      ((weylElt τ K i 1)⁻¹ * (weylElt τ K i 1)⁻¹)⁻¹ := by
    rw [mul_inv_rev, inv_inv]
  rw [h, hT, rootDiagUnit_inv]
  rfl

theorem ww_x {i j : Fin τ.rank} (hij : τ.cartan i j = -1) (c : K) :
    weylElt τ K i 1 * (weylElt τ K i 1 * xUnit τ K j c * (weylElt τ K i 1)⁻¹) *
      (weylElt τ K i 1)⁻¹ = xUnit τ K j (-c) := by
  have h : weylElt τ K i 1 * (weylElt τ K i 1 * xUnit τ K j c * (weylElt τ K i 1)⁻¹) *
      (weylElt τ K i 1)⁻¹ = (weylElt τ K i 1 * weylElt τ K i 1) * xUnit τ K j c *
        (weylElt τ K i 1 * weylElt τ K i 1)⁻¹ := by group
  rw [h, ww_eq, (root_diagonal_conjugation τ K _).1 j c]
  congr 1
  simp [hij]

theorem ww_y {i j : Fin τ.rank} (hij : τ.cartan i j = -1) (c : K) :
    weylElt τ K i 1 * (weylElt τ K i 1 * yUnit τ K j c * (weylElt τ K i 1)⁻¹) *
      (weylElt τ K i 1)⁻¹ = yUnit τ K j (-c) := by
  have h : weylElt τ K i 1 * (weylElt τ K i 1 * yUnit τ K j c * (weylElt τ K i 1)⁻¹) *
      (weylElt τ K i 1)⁻¹ = (weylElt τ K i 1 * weylElt τ K i 1) * yUnit τ K j c *
        (weylElt τ K i 1 * weylElt τ K i 1)⁻¹ := by group
  rw [h, ww_eq, (root_diagonal_conjugation τ K _).2.1 j c]
  congr 1
  simp [hij]

theorem commute_conj' {G : Type*} [Group G] (g u v : G) (h : Commute u v) :
    Commute (g * u * g⁻¹) (g * v * g⁻¹) := by
  show _ = _
  calc g * u * g⁻¹ * (g * v * g⁻¹) = g * (u * v) * g⁻¹ := by group
    _ = g * (v * u) * g⁻¹ := by rw [h.eq]
    _ = _ := by group

end Facts

section Main

variable {τ : Tag} {K : Type} [Field K]

/-- The six root elements of the `A₂` subsystem spanned by the simple roots `a`, `b`. -/
@[expose] def A2F (a b : Fin τ.rank) (i j : Fin 3) (c : K) : ModGL τ K :=
  if i = 0 ∧ j = 1 then xUnit τ K a c
  else if i = 1 ∧ j = 0 then yUnit τ K a c
  else if i = 1 ∧ j = 2 then xUnit τ K b c
  else if i = 2 ∧ j = 1 then yUnit τ K b c
  else if i = 0 ∧ j = 2 then weylElt τ K a 1 * xUnit τ K b c * (weylElt τ K a 1)⁻¹
  else if i = 2 ∧ j = 0 then weylElt τ K a 1 * yUnit τ K b c * (weylElt τ K a 1)⁻¹
  else 1

variable (a b : Fin τ.rank)

theorem A2F_01 (c : K) : A2F a b 0 1 c = xUnit τ K a c := by simp [A2F]
theorem A2F_10 (c : K) : A2F a b 1 0 c = yUnit τ K a c := by simp [A2F]
theorem A2F_12 (c : K) : A2F a b 1 2 c = xUnit τ K b c := by simp [A2F]
theorem A2F_21 (c : K) : A2F a b 2 1 c = yUnit τ K b c := by simp [A2F]
theorem A2F_02 (c : K) :
    A2F a b 0 2 c = weylElt τ K a 1 * xUnit τ K b c * (weylElt τ K a 1)⁻¹ := by simp [A2F]
theorem A2F_20 (c : K) :
    A2F a b 2 0 c = weylElt τ K a 1 * yUnit τ K b c * (weylElt τ K a 1)⁻¹ := by simp [A2F]

variable {a b}

theorem ne_of_cartan (hab : τ.cartan a b = -1) : a ≠ b := by
  rintro rfl
  rw [Tag.cartan_self] at hab
  norm_num at hab

theorem A2F_02_inv (c : K) : (A2F a b 0 2 c)⁻¹ = A2F a b 0 2 (-c) := by
  rw [A2F_02, A2F_02, xUnit_neg]; group

theorem A2F_02_add (c d : K) : A2F a b 0 2 c * A2F a b 0 2 d = A2F a b 0 2 (c + d) := by
  rw [A2F_02, A2F_02, A2F_02, xUnit_add]; group

theorem A2F_20_add (c d : K) : A2F a b 2 0 c * A2F a b 2 0 d = A2F a b 2 0 (c + d) := by
  rw [A2F_20, A2F_20, A2F_20, yUnit_add]; group

theorem hB1 (hab : τ.cartan a b = -1) (hba : τ.cartan b a = -1) (e : K) :
    weylElt τ K b 1 * xUnit τ K a e * (weylElt τ K b 1)⁻¹ = A2F a b 0 2 (-e) := by
  have h1 := (a2_simple_root_commutatorElement K hba hab 1 e).1
  have h2 := (a2_simple_root_commutatorElement K hab hba e 1).1
  rw [one_mul] at h1
  rw [mul_one] at h2
  rw [← h1, ← commutatorElement_inv, h2, ← A2F_02, A2F_02_inv]

theorem hB2 (hab : τ.cartan a b = -1) (hba : τ.cartan b a = -1) (e : K) :
    weylElt τ K b 1 * yUnit τ K a (-e) * (weylElt τ K b 1)⁻¹ = A2F a b 2 0 e := by
  have h1 := (a2_simple_root_commutatorElement K hba hab 1 e).2
  have h2 := (a2_simple_root_commutatorElement K hab hba e 1).2
  rw [one_mul] at h1
  rw [mul_one] at h2
  rw [← h1, ← commutatorElement_inv, h2, A2F_20, yUnit_neg]
  group

theorem A2F_add (i j : Fin 3) (hij : i ≠ j) (c d : K) :
    A2F a b i j c * A2F a b i j d = A2F a b i j (c + d) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact absurd rfl hij | skip
  · rw [A2F_01, A2F_01, A2F_01, xUnit_add]
  · exact A2F_02_add c d
  · rw [A2F_10, A2F_10, A2F_10, yUnit_add]
  · rw [A2F_12, A2F_12, A2F_12, xUnit_add]
  · exact A2F_20_add c d
  · rw [A2F_21, A2F_21, A2F_21, yUnit_add]

section Conj

variable (hab : τ.cartan a b = -1) (hba : τ.cartan b a = -1)
include hab hba

theorem hc₁ : ∀ i j : Fin 3, i ≠ j → ∀ c : K,
    weylElt τ K a 1 * A2F a b i j c * (weylElt τ K a 1)⁻¹ =
      A2F a b (A2Abs.sw01 i) (A2Abs.sw01 j) (![(-1 : K), 1, 1] i * ![(-1 : K), 1, 1] j * c) := by
  intro i j hij c
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact absurd rfl hij | skip
  · simp [A2Abs.sw01, A2F_01, A2F_10, w_x]
  · simp [A2Abs.sw01, A2F_02, A2F_12, ww_x hab]
  · simp [A2Abs.sw01, A2F_10, A2F_01, w_y]
  · simp [A2Abs.sw01, A2F_12, A2F_02]
  · simp [A2Abs.sw01, A2F_20, A2F_21, ww_y hab]
  · simp [A2Abs.sw01, A2F_21, A2F_20]

theorem hc₂ : ∀ i j : Fin 3, i ≠ j → ∀ c : K,
    weylElt τ K b 1 * A2F a b i j c * (weylElt τ K b 1)⁻¹ =
      A2F a b (A2Abs.sw12 i) (A2Abs.sw12 j) (![(1 : K), -1, 1] i * ![(1 : K), -1, 1] j * c) := by
  intro i j hij c
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact absurd rfl hij | skip
  all_goals simp only [A2Abs.sw12]
  all_goals simp
  · rw [A2F_01]; exact hB1 hab hba c
  · have hF : A2F a b 0 2 c = weylElt τ K b 1 * xUnit τ K a (-c) * (weylElt τ K b 1)⁻¹ := by
      have := hB1 hab hba (-c); rw [neg_neg] at this; exact this.symm
    rw [hF, ww_x hba, A2F_01, neg_neg]
  · rw [A2F_10]
    have := hB2 hab hba (-c); rw [neg_neg] at this; exact this
  · rw [A2F_12, A2F_21, w_x]
  · have hF : A2F a b 2 0 c = weylElt τ K b 1 * yUnit τ K a (-c) * (weylElt τ K b 1)⁻¹ :=
      (hB2 hab hba c).symm
    rw [hF, ww_y hba, A2F_10, neg_neg]
  · rw [A2F_21, A2F_12, w_y]

theorem cm_x (i : Fin τ.rank) (c d : K) : Commute (xUnit τ K i c) (xUnit τ K i d) := by
  unfold Commute SemiconjBy
  rw [← xUnit_add, ← xUnit_add, add_comm]

theorem cm_F02 (c d : K) : Commute (A2F a b 0 2 c) (A2F a b 0 2 d) := by
  unfold Commute SemiconjBy
  rw [A2F_02_add, A2F_02_add, add_comm]

theorem c_a_02 (c d : K) : Commute (A2F a b 0 1 c) (A2F a b 0 2 d) := by
  have h1 : A2F a b 0 1 c = weylElt τ K a 1 * yUnit τ K a (-c) * (weylElt τ K a 1)⁻¹ := by
    rw [A2F_01, w_y, neg_neg]
  rw [h1, A2F_02]
  exact commute_conj' _ _ _ (commute_xUnit_yUnit_of_ne' (ne_of_cartan hba) d (-c)).symm

theorem c_02_b (c d : K) : Commute (A2F a b 0 2 c) (A2F a b 1 2 d) := by
  have h1 : A2F a b 0 2 c = weylElt τ K b 1 * xUnit τ K a (-c) * (weylElt τ K b 1)⁻¹ := by
    have := hB1 hab hba (-c); rw [neg_neg] at this; exact this.symm
  have h2 : A2F a b 1 2 d = weylElt τ K b 1 * yUnit τ K b (-d) * (weylElt τ K b 1)⁻¹ := by
    rw [A2F_12, w_y, neg_neg]
  rw [h1, h2]
  exact commute_conj' _ _ _ (commute_xUnit_yUnit_of_ne' (ne_of_cartan hab) (-c) (-d))


theorem rel_01_12 (c d : K) : ⁅A2F a b 0 1 c, A2F a b 1 2 d⁆ = A2F a b 0 2 (c * d) := by
  rw [A2F_01, A2F_12, A2F_02]
  exact (a2_simple_root_commutatorElement K hab hba c d).1

theorem base_rel : ∀ q ∈ A2Abs.canon, A2Abs.Rel (K := K) (A2F a b) q := by
  intro q hq
  simp only [A2Abs.canon, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro c d <;>
    simp only [] <;> simp
  · exact commutatorElement_eq_one_iff_commute.2 (by rw [A2F_01, A2F_01]; exact cm_x hab hba a c d)
  · exact commutatorElement_eq_one_iff_commute.2 (c_a_02 hab hba c d)
  · exact rel_01_12 hab hba c d
  · exact commutatorElement_eq_one_iff_commute.2 (c_a_02 hab hba d c).symm
  · exact commutatorElement_eq_one_iff_commute.2 (cm_F02 hab hba c d)
  · exact commutatorElement_eq_one_iff_commute.2 (c_02_b hab hba c d)
  · rw [← commutatorElement_inv, rel_01_12 hab hba, A2F_02_inv, mul_comm]
  · exact commutatorElement_eq_one_iff_commute.2 (c_02_b hab hba d c).symm
  · exact commutatorElement_eq_one_iff_commute.2 (by rw [A2F_12, A2F_12]; exact cm_x hab hba b c d)

end Conj

theorem A2F_steinberg (hab : τ.cartan a b = -1) (hba : τ.cartan b a = -1) :
    CFSG.DesarguesianPlanes.IsSteinbergFamily (A2F (K := K) a b) := by
  refine ⟨fun i j hij c d => A2F_add i j hij c d, fun i j k l hij hkl hex c d => ?_⟩
  have hv : A2Abs.Valid (i, j, k, l) := ⟨hij, hkl, hex⟩
  exact A2Abs.rel_all (F := A2F (K := K) a b) (weylElt τ K a 1) (weylElt τ K b 1)
    ![(-1 : K), 1, 1] ![(1 : K), -1, 1] (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
    (hc₁ hab hba) (hc₂ hab hba) (base_rel hab hba) hv c d

end Main

/-- The `SL₃` generated by the root groups of an adjacent pair of simple roots. -/
theorem a2_adjacent_hom (τ : Tag) (K : Type) [Field K] [Finite K] (a b : Fin τ.rank)
    (hab : τ.cartan a b = -1) (hba : τ.cartan b a = -1) :
    ∃ ρ : Matrix.SpecialLinearGroup (Fin 3) K →* ModGL τ K,
      (∀ c, ρ (Matrix.SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 1 by decide) c) =
        xUnit τ K a c) ∧
      (∀ c, ρ (Matrix.SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 0 by decide) c) =
        yUnit τ K a c) ∧
      (∀ c, ρ (Matrix.SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 2 by decide) c) =
        xUnit τ K b c) ∧
      (∀ c, ρ (Matrix.SpecialLinearGroup.transvection (show (2 : Fin 3) ≠ 1 by decide) c) =
        yUnit τ K b c) := by
  obtain ⟨ρ, hρ⟩ := CFSG.DesarguesianPlanes.exists_hom_of_steinbergFamily
    (A2F_steinberg (K := K) hab hba)
  refine ⟨ρ, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · rw [hρ 0 1 c _ (by decide) rfl, A2F_01]
  · rw [hρ 1 0 c _ (by decide) rfl, A2F_10]
  · rw [hρ 1 2 c _ (by decide) rfl, A2F_12]
  · rw [hρ 2 1 c _ (by decide) rfl, A2F_21]

end CFSG.LeanEval.Ore.ExcSmall
