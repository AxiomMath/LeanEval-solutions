module

public import LeanEval.Ore.Lie.ExcSmall.LeviDefs
public import LeanEval.Ore.Lie.ExcSmall.LeviTransport
public import CFSG.LieType.Chevalley.LangRootRankOne
public import CFSG.LieType.Chevalley.RootCharacterConjugation
public import CFSG.ClassicalInvolution.ModelFacts.G2D4G2TorusGen

/-!
# `levi_unip_factor` for a rank-one Levi `J = {i}` (G2 case), via `simpleRootSL2`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley Matrix

variable {τ : Tag} {K : Type} [Field K]

section SL2

open CFSG.LieType.Chevalley

theorem two_le_two : 2 ≤ 2 := le_rfl

theorem lowerUni2_iff (g : Matrix (Fin 2) (Fin 2) K) :
    LowerUni g ↔ g 0 1 = 0 ∧ g 0 0 = 1 ∧ g 1 1 = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 0 1 (by decide), h2 0, h2 1⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all <;> exact absurd hij (by decide)
    · fin_cases i <;> simp_all

theorem upperUni2_iff (g : Matrix (Fin 2) (Fin 2) K) :
    UpperUni g ↔ g 1 0 = 0 ∧ g 0 0 = 1 ∧ g 1 1 = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 1 0 (by decide), h2 0, h2 1⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all <;> exact absurd hij (by decide)
    · fin_cases i <;> simp_all

/-- lower unitriangular subgroup of `SL₂` -/
@[expose] def lowSL (K : Type) [Field K] : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K) where
  carrier := {g | LowerUni (g : Matrix (Fin 2) (Fin 2) K)}
  one_mem' := by
    rw [Set.mem_setOf_eq, lowerUni2_iff]; simp
  mul_mem' {a b} ha hb := by
    rw [Set.mem_setOf_eq, lowerUni2_iff] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  inv_mem' {a} ha := by
    rw [Set.mem_setOf_eq, lowerUni2_iff] at *
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, ha.1, ha.2.1, ha.2.2]

/-- upper unitriangular subgroup of `SL₂` -/
@[expose] def upSL (K : Type) [Field K] : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K) where
  carrier := {g | UpperUni (g : Matrix (Fin 2) (Fin 2) K)}
  one_mem' := by
    rw [Set.mem_setOf_eq, upperUni2_iff]; simp
  mul_mem' {a b} ha hb := by
    rw [Set.mem_setOf_eq, upperUni2_iff] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  inv_mem' {a} ha := by
    rw [Set.mem_setOf_eq, upperUni2_iff] at *
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, ha.1, ha.2.1, ha.2.2]

theorem dg2_eq (d : K) : dg two_le_two d = !![d, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, Matrix.diagonal, Function.update]


theorem sl2_regunip (B : Matrix.SpecialLinearGroup (Fin 2) K)
    (h : IsRegUnip (B : Matrix (Fin 2) (Fin 2) K)) :
    ∃ (S : Matrix.SpecialLinearGroup (Fin 2) K) (c : K), B = S * vSL c * S⁻¹ := by
  obtain ⟨S0, hS0, eq⟩ := regUnip_exists h
  obtain ⟨w, hw⟩ := (Matrix.isUnit_iff_isUnit_det S0).1 hS0
  have hwi : (w : K) * ((w⁻¹ : Kˣ) : K) = 1 := Units.mul_inv w
  let S : Matrix.SpecialLinearGroup (Fin 2) K := ⟨S0 * dg two_le_two ((w⁻¹ : Kˣ) : K), by
    rw [Matrix.det_mul, det_dg, ← hw, hwi]⟩
  refine ⟨S, ((w⁻¹ : Kˣ) : K), ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  show (B : Matrix (Fin 2) (Fin 2) K) * (S0 * dg two_le_two ((w⁻¹ : Kˣ) : K)) =
    S0 * dg two_le_two ((w⁻¹ : Kˣ) : K) * (vSL ((w⁻¹ : Kˣ) : K) : Matrix (Fin 2) (Fin 2) K)
  rw [← mul_assoc, eq, dg2_eq]
  have hs : shiftMat 2 K = !![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [shiftMat]
  rw [hs]
  have hv : (vSL ((w⁻¹ : Kˣ) : K) : Matrix (Fin 2) (Fin 2) K) = !![1, 0; ((w⁻¹ : Kˣ) : K), 1] := rfl
  rw [hv, mul_assoc, mul_assoc]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end SL2


section Main

open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.LocalAnalysis.ComponentInitial
  CFSG.ClassicalInvolution.G2D4Models

theorem rootChar_single_gen (b : Fin τ.rank → Kˣ) (j : Fin τ.rank) :
    rootChar b (Pi.single j (1 : ℤ)) = b j := by
  rw [rootChar, Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zpow_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, zpow_one]

theorem rankOne_hP (i : Fin τ.rank) (A : SL2 K) :
    simpleRootSL2 τ K i A ∈ parabolicLevi τ K {i} := by
  have h : simpleRootSL2 τ K i A ∈ (simpleRootSL2 τ K i).range := ⟨A, rfl⟩
  rw [range_simpleRootSL2] at h
  have hle : Subgroup.closure (Set.range (xUnit τ K i) ∪ Set.range (yUnit τ K i)) ≤
      parabolicLevi τ K {i} := by
    rw [Subgroup.closure_le]
    intro g hg
    refine le_sup_right (a := torusGroup τ K) ?_
    refine Subgroup.subset_closure ⟨i, rfl, ?_⟩
    rcases hg with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨c, Or.inl rfl⟩
    · exact ⟨c, Or.inr rfl⟩
  exact hle h


theorem rankOne_hd (hT : ∀ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K)
    (i : Fin τ.rank) (d : Kˣ) :
    ∃ t ∈ parabolicLevi τ K {i}, ∀ A S : SL2 K,
      (S : Matrix (Fin 2) (Fin 2) K) * dg two_le_two (d : K) = dg two_le_two (d : K) * A →
        simpleRootSL2 τ K i S = t * simpleRootSL2 τ K i A * t⁻¹ := by
  classical
  let b : Fin τ.rank → Kˣ := Function.update 1 i d
  refine ⟨rootDiagUnit τ b, le_sup_left (b := Subgroup.closure _) (hT b),
    fun A S hS => ?_⟩
  have hb : rootChar b ((1 : WeylGroup τ) • (Pi.single i 1 : Fin τ.rank → ℤ)) = d := by
    rw [one_smul, rootChar_single_gen]; simp [b]
  have h1 := rootDiagUnit_conj_rootChart (K := K) (1 : WeylGroup τ) i b A
  rw [hb, rootChart_one] at h1
  rw [h1]
  congr 1
  apply Subtype.ext
  rw [glConjSL_coe]
  have hD : dg two_le_two (d : K) = ((diagGL d : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
    rw [dg2_eq]; rfl
  rw [hD] at hS
  calc (S : Matrix (Fin 2) (Fin 2) K) = S * (diagGL d * ((diagGL d)⁻¹ : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) := by rw [gl_mul_inv, mul_one]
    _ = _ := by rw [← mul_assoc, hS]


theorem root_of_support {i : Fin τ.rank} {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (h : ∀ j, j ≠ i → β j = 0) (hpos : 0 < height β) : β = Pi.single i 1 := by
  have e : β = (β i) • (Pi.single i 1 : Fin τ.rank → ℤ) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [h j hj, Pi.single_eq_of_ne hj]
  have hh : height β = β i := by
    rw [height, Finset.sum_eq_single i (fun j _ hj => h j hj) (fun h => absurd (Finset.mem_univ i) h)]
  rw [e] at hβ
  rcases (isRoot_smul_single_iff i (β i)).1 hβ with h1 | h1
  · rw [e, h1, one_smul]
  · exfalso; rw [hh] at hpos; omega

theorem rankOne_hQ (B : SL2 K) (h : IsRegUnip (B : Matrix (Fin 2) (Fin 2) K)) (i : Fin τ.rank) :
    ∃ N : ℕ, (((simpleRootSL2 τ K i B : ModGL τ K) : Module.End K (RootModule τ K)) - 1) ^ N = 0 := by
  obtain ⟨S, c, rfl⟩ := sl2_regunip B h
  rw [map_mul, map_mul, map_inv, simpleRootSL2_vSL]
  obtain ⟨N, hN⟩ := nil_conj (simpleRootSL2 τ K i S) (isNilpotent_yOp_sub_one (τ := τ) (R := K) i c)
  refine ⟨N, ?_⟩
  have hu : ((simpleRootSL2 τ K i S : ModGL τ K) : Module.End K (RootModule τ K)) *
      (((simpleRootSL2 τ K i S)⁻¹ : ModGL τ K) : Module.End K (RootModule τ K)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : (((simpleRootSL2 τ K i S * yUnit τ K i c * (simpleRootSL2 τ K i S)⁻¹ : ModGL τ K) :
      Module.End K (RootModule τ K)) - 1) =
      ((simpleRootSL2 τ K i S : ModGL τ K) : Module.End K (RootModule τ K)) * (yOp τ K i c - 1) *
        (((simpleRootSL2 τ K i S)⁻¹ : ModGL τ K) : Module.End K (RootModule τ K)) := by
    rw [mul_sub, sub_mul, mul_one, hu, Units.val_mul, Units.val_mul]
    rfl
  rw [e]; exact hN


theorem rankOne_hV (i : Fin τ.rank) {v : ModGL τ K} (hv : v ∈ negLeviUnipotent τ K {i}) :
    ∃ L : SL2 K, LowerUni (L : Matrix (Fin 2) (Fin 2) K) ∧ simpleRootSL2 τ K i L = v := by
  have hle : negLeviUnipotent τ K {i} ≤ (lowSL K).map (simpleRootSL2 τ K i) := by
    unfold negLeviUnipotent rootSpan
    refine iSup₂_le fun α hα => ?_
    obtain ⟨hr, hpos⟩ := hα
    obtain ⟨⟨hr', hsupp⟩, -, hh⟩ := hpos
    have hα' : -α = Pi.single i 1 :=
      root_of_support hr' (fun j hj => hsupp j hj) hh
    have hα'' : α = -Pi.single i 1 := by rw [← hα']; simp
    rw [hα'']
    unfold rootSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    rw [pinnedX_neg_single]
    exact ⟨vSL c, (lowerUni2_iff _).2 (by simp [vSL]),
      simpleRootSL2_vSL i c⟩
  obtain ⟨L, hL, hLv⟩ := hle hv
  exact ⟨L, hL, hLv⟩

theorem rankOne_hW (i : Fin τ.rank) {u : ModGL τ K} (hu : u ∈ parabolicLeviUnipotent τ K {i}) :
    ∃ L : SL2 K, UpperUni (L : Matrix (Fin 2) (Fin 2) K) ∧ simpleRootSL2 τ K i L = u := by
  have hle : parabolicLeviUnipotent τ K {i} ≤ (upSL K).map (simpleRootSL2 τ K i) := by
    unfold parabolicLeviUnipotent rootSpan
    refine iSup₂_le fun α hα => ?_
    obtain ⟨⟨hr', hsupp⟩, -, hh⟩ := hα
    have hα' : α = Pi.single i 1 := root_of_support hr' (fun j hj => hsupp j hj) hh
    rw [hα']
    unfold rootSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    rw [pinnedX_single]
    exact ⟨uSL c, (upperUni2_iff _).2 (by simp [uSL]),
      simpleRootSL2_uSL i c⟩
  obtain ⟨L, hL, hLv⟩ := hle hu
  exact ⟨L, hL, hLv⟩


/-- `levi_unip_factor` for the rank-one Levi `J = {i}`, when the adjoint torus lies in
`torusGroup` (true for G2, F4, E8). -/
theorem levi_unip_factor_rankOne (hT : ∀ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K)
    (i : Fin τ.rank) [Finite K] (hK : 4 ≤ Nat.card K) {v u : ModGL τ K}
    (hv : v ∈ negLeviUnipotent τ K {i}) (hu : u ∈ parabolicLeviUnipotent τ K {i}) :
    ∃ b₁ n : ModGL τ K, b₁ ∈ parabolicLevi τ K {i} ∧ n ∈ parabolicLevi τ K {i} ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule τ K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) :=
  levi_transport (parabolicLevi τ K {i})
    (fun b => ∃ N : ℕ, ((b : Module.End K (RootModule τ K)) - 1) ^ N = 0) two_le_two hK
    (simpleRootSL2 τ K i) (rankOne_hP i) ⟨1, by simp⟩
    (fun B hB => rankOne_hQ B hB i) (rankOne_hd hT i)
    (V := {v | v ∈ negLeviUnipotent τ K {i}}) (W := {u | u ∈ parabolicLeviUnipotent τ K {i}})
    (fun v hv => rankOne_hV i hv) (fun u hu => rankOne_hW i hu) hv hu

end Main

end CFSG.LeanEval.Ore.ExcSmall
