module

public import LeanEval.Ore.Lie.ExcSmall.LeviPath
public import LeanEval.Ore.Lie.ExcSmall.LeviInst
public import CFSG.LieType.Chevalley.E7SupportedBruhatTorus
public import CFSG.LocalAnalysis.ComponentInitial.RootDiagonalConjugation
public import LeanEval.Ore.Lie.ExcResidue.BitStep

/-!
# E8(3): the square-bit torus lies in `π (diagonal matrices)`

For `π : SL₈(𝔽₃) → ModGL E8 𝔽₃` extending the type-A₇ Levi path `nodeE8` (node `α₂` removed),
`rootDiagUnit E8 a = π D` for a diagonal `D ∈ SL₈` whenever `∏ aᵢ ^ eᵢ` (`e` the `ϖ₂` row) is a
square.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- An `8×8` matrix over `𝔽₃` is diagonal. -/
abbrev IsDg8 (A : Matrix (Fin 8) (Fin 8) (ZMod 3)) : Prop := ∀ i j, i ≠ j → A i j = 0

theorem isDg8_mul {A B : Matrix (Fin 8) (Fin 8) (ZMod 3)} (hA : IsDg8 A) (hB : IsDg8 B) :
    IsDg8 (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k = i
  · subst h; simp [hB k j hij]
  · simp [hA i k (Ne.symm h)]

theorem diagW8_decide : ∀ (a : Fin 7) (i j : Fin 8), i ≠ j →
    ((Matrix.transvection a.castSucc a.succ (((-1 : (ZMod 3)ˣ) : ZMod 3)) *
      Matrix.transvection a.succ a.castSucc (-((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3)) *
      Matrix.transvection a.castSucc a.succ (((-1 : (ZMod 3)ˣ) : ZMod 3))) *
     (Matrix.transvection a.castSucc a.succ (((-1 : (ZMod 3)ˣ) : ZMod 3)) *
      Matrix.transvection a.succ a.castSucc (-((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3)) *
      Matrix.transvection a.castSucc a.succ (((-1 : (ZMod 3)ˣ) : ZMod 3))) :
      Matrix (Fin 8) (Fin 8) (ZMod 3)) i j = 0 := by
  decide +kernel

theorem weylElt_eq_xyx' {τ : Tag} {K : Type} [Field K] (i : Fin τ.rank) (t : Kˣ) :
    weylElt τ K i t = xUnit τ K i (t : K) * yUnit τ K i (-((t⁻¹ : Kˣ) : K)) * xUnit τ K i (t : K) :=
  Units.ext rfl

theorem levi_diag8
    {π : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3) →* ModGL Tag.E8 (ZMod 3)}
    (hx : ∀ (i : Fin 7) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) = xUnit Tag.E8 (ZMod 3) (nodeE8 i) c)
    (hy : ∀ (i : Fin 7) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) = yUnit Tag.E8 (ZMod 3) (nodeE8 i) c)
    (a : Fin 7) :
    ∃ D : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3), IsDg8 (D : Matrix (Fin 8) (Fin 8) (ZMod 3)) ∧
      π D = torusElt Tag.E8 (ZMod 3) (nodeE8 a) (-1) := by
  set X := Matrix.SpecialLinearGroup.transvection
    (show a.castSucc ≠ a.succ from Fin.castSucc_lt_succ.ne) (((-1 : (ZMod 3)ˣ) : ZMod 3)) with hX
  set Y := Matrix.SpecialLinearGroup.transvection
    (show a.succ ≠ a.castSucc from Fin.castSucc_lt_succ.ne')
      (-((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3)) with hY
  have hW : π (X * Y * X) = weylElt Tag.E8 (ZMod 3) (nodeE8 a) (-1) := by
    rw [map_mul, map_mul, hX, hY, hx, hy]
    exact (weylElt_eq_xyx' _ _).symm
  refine ⟨(X * Y * X) * (X * Y * X), fun i j hij => ?_, ?_⟩
  · exact diagW8_decide a i j hij
  · rw [map_mul, hW]; rfl

/-- The coroot torus element is the root-diagonal element with characters `t ^ C(i,k)`. -/
theorem torusElt_eq_rootDiagUnit (τ : Tag) (K : Type) [Field K] (i : Fin τ.rank) (t : Kˣ) :
    torusElt τ K i t = rootDiagUnit τ (fun k => t ^ τ.cartan i k) := by
  apply Units.ext
  refine Finsupp.lhom_ext (fun a b => ?_)
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  congr 1
  rcases a with j | ⟨α, hα⟩
  · have h : Finsupp.single (Sum.inl j) (1 : K) = hVec τ K j := rfl
    rw [h, torusElt_hVec]
    show _ = rootDiag _ (Finsupp.single _ 1)
    rw [rootDiag_single]
    simp [labelWt, rootChar_zero]
    exact h.symm
  · have h2 : rootVec τ K α = Finsupp.single (Sum.inr ⟨α, hα⟩) 1 := rootVec_eq_single_of_isRoot hα
    rw [← h2, torusElt_rootVec _ _ hα]
    show _ = rootDiag _ (rootVec τ K α)
    rw [h2, rootDiag_single, ← h2]
    congr 2
    show _ = ∏ k, (t ^ τ.cartan i k) ^ α k
    simp only [← zpow_mul]
    exact (Finset.prod_zpow_eq_zpow_sum _ _ _).symm

@[expose] def e8Row : Fin Tag.E8.rank → ℤ := ![5, 8, 10, 15, 12, 9, 6, 3]

theorem rootDiagUnit_mul {τ : Tag} {K : Type} [Field K] (a b : Fin τ.rank → Kˣ) :
    rootDiagUnit τ a * rootDiagUnit τ b = (rootDiagUnit τ (a * b) : ModGL τ K) :=
  Units.ext (rootDiag_mul_rootDiag a b)

theorem rootDiagUnit_one {τ : Tag} {K : Type} [Field K] :
    (rootDiagUnit τ (1 : Fin τ.rank → Kˣ) : ModGL τ K) = 1 :=
  Units.ext rootDiag_one

theorem sq_unit_eq_one : ∀ x : (ZMod 3)ˣ, IsSquare x → x = 1 := by decide

/-- The torus elements with `ϖ₂`-bit trivial are products of Levi coroot elements. -/
theorem bit_cover : ∀ a : Fin Tag.E8.rank → (ZMod 3)ˣ, ∏ i, a i ^ e8Row i = 1 →
    ∃ c : Fin 7 → Bool, a = ∏ j, (if c j then (fun k => (-1 : (ZMod 3)ˣ) ^ Tag.E8.cartan (nodeE8 j) k)
      else 1) := by
  decide +kernel

theorem rootDiagUnit_E8_sq_le_pi_diag
    {π : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3) →* ModGL Tag.E8 (ZMod 3)}
    (hx : ∀ (i : Fin 7) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) = xUnit Tag.E8 (ZMod 3) (nodeE8 i) c)
    (hy : ∀ (i : Fin 7) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) = yUnit Tag.E8 (ZMod 3) (nodeE8 i) c)
    (a : Fin 8 → (ZMod 3)ˣ) (hsq : IsSquare (∏ i, a i ^ e8Row i)) :
    ∃ D : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3),
      (∀ i j, i ≠ j → (D : Matrix (Fin 8) (Fin 8) (ZMod 3)) i j = 0) ∧
        π D = rootDiagUnit Tag.E8 a := by
  obtain ⟨c, rfl⟩ := bit_cover a (sq_unit_eq_one _ hsq)
  have key : ∀ (S : Finset (Fin 7)), ∃ D : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3),
      IsDg8 (D : Matrix (Fin 8) (Fin 8) (ZMod 3)) ∧ π D = rootDiagUnit Tag.E8 (∏ j ∈ S,
        (if c j then (fun k => (-1 : (ZMod 3)ˣ) ^ Tag.E8.cartan (nodeE8 j) k) else 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨1, fun i j hij => by simp [Matrix.one_apply_ne hij], by
        rw [Finset.prod_empty, rootDiagUnit_one, map_one]⟩
    | insert j S hj ih =>
      obtain ⟨D, hD, e⟩ := ih
      rw [Finset.prod_insert hj]
      by_cases hc : c j
      · obtain ⟨D', hD', e'⟩ := levi_diag8 hx hy j
        refine ⟨D' * D, isDg8_mul hD' hD, ?_⟩
        rw [map_mul, e, e', if_pos hc, ← rootDiagUnit_mul, ← torusElt_eq_rootDiagUnit]
      · refine ⟨D, hD, ?_⟩
        rw [e, if_neg hc, one_mul]
  obtain ⟨D, hD, e⟩ := key Finset.univ
  exact ⟨D, hD, e⟩

/-- Inverse Cartan matrix of E8. -/
def e8Inv : Matrix (Fin Tag.E8.rank) (Fin Tag.E8.rank) ℤ :=
  !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4;
    10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4;
    4, 6, 8, 12, 10, 8, 6, 3; 2, 3, 4, 6, 5, 4, 3, 2]

theorem e8Inv_mul : ∀ l m : Fin Tag.E8.rank, ∑ i, e8Inv l i * Tag.E8.cartan i m = if l = m then 1 else 0 := by
  decide +kernel

theorem e8Row_cartan : ∀ i : Fin Tag.E8.rank, ∑ l, e8Row l * Tag.E8.cartan i l = if i = ⟨1, by decide⟩ then 1 else 0 := by
  decide +kernel

theorem invCartanRow_E8 {e : Fin Tag.E8.rank → ℤ} (he : InvCartanRow Tag.E8 ⟨1, by decide⟩ e) :
    e = e8Row := by
  funext l
  have h : ∀ i : Fin Tag.E8.rank, ∑ m, Tag.E8.cartan i m * (e m - e8Row m) = 0 := by
    intro i
    have h1 := he i
    have h2 := e8Row_cartan i
    simp only [mul_sub, Finset.sum_sub_distrib]
    simp only [mul_comm (Tag.E8.cartan i _)]
    rw [h1, h2]; simp
  have : e l - e8Row l = 0 := by
    calc e l - e8Row l = ∑ m, (if l = m then (1 : ℤ) else 0) * (e m - e8Row m) := by simp
      _ = ∑ m, (∑ i, e8Inv l i * Tag.E8.cartan i m) * (e m - e8Row m) :=
        Finset.sum_congr rfl fun m _ => by rw [e8Inv_mul]
      _ = ∑ i, e8Inv l i * ∑ m, Tag.E8.cartan i m * (e m - e8Row m) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
      _ = 0 := by simp [h]
  omega

/-- E8(3): the square-bit torus element lies in `π (diagonal)`. -/
theorem torus_sq_le_pi_diag_E8 {ε : Fin 8 → Fin 8 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3) →* ModGL Tag.E8 (ZMod 3)}
    (_hπ : PathHomSpec nodeE8 ε π)
    (hx : ∀ (i : Fin 7) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) = xUnit Tag.E8 (ZMod 3) (nodeE8 i) c)
    (hy : ∀ (i : Fin 7) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) = yUnit Tag.E8 (ZMod 3) (nodeE8 i) c)
    {e : Fin Tag.E8.rank → ℤ} (he : InvCartanRow Tag.E8 ⟨1, by decide⟩ e)
    (a : Fin Tag.E8.rank → (ZMod 3)ˣ) (hsq : SqBit Tag.E8 (ZMod 3) e a) :
    ∃ D : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3),
      (∀ i j, i ≠ j → (D : Matrix (Fin 8) (Fin 8) (ZMod 3)) i j = 0) ∧
        π D = rootDiagUnit Tag.E8 a := by
  obtain rfl := invCartanRow_E8 he
  exact rootDiagUnit_E8_sq_le_pi_diag hx hy a hsq

end CFSG.LeanEval.Ore.ExcResidue
