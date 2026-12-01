module

public import LeanEval.Ore.Lie.F4.GaussLevi
public import LeanEval.Ore.Lie.F4.GaussPoly
public import CFSG.Adapters.TauCetiExceptional.BigCellTail
public import LeanEval.Ore.Lie.F4.GaussTorus

/-!
# The `U⁺` coordinate `E_k` along `α_k`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley.EvenOddRadical

variable {τ : Tag} {K : Type} [Field K]

variable (τ) in
@[expose] def eRow (k : Fin τ.rank) : Fin (nLab τ) := posEquiv τ (Sum.inl k)

variable (τ) in
@[expose] def eCol (k : Fin τ.rank) : Fin (nLab τ) :=
  posEquiv τ (Sum.inr ⟨-Pi.single k 1, isRoot_neg_single τ k⟩)

variable (τ K) in
/-- The `E_k` coordinate of a group element. -/
@[expose] def Ecoord (k : Fin τ.rank) (U : ModGL τ K) : K :=
  natMat τ K (U : Module.End K (RootModule τ K)) (eRow τ k) (eCol τ k)

theorem Rad_raises (k : Fin τ.rank) {q : ModGL τ K} (hq : q ∈ Rad τ K k) :
    ∀ a c : Label τ, gradeBy (degreeHom τ {k}) a ≤ gradeBy (degreeHom τ {k}) c →
      (q : Module.End K (RootModule τ K)) (Finsupp.single c 1) a = Finsupp.single c 1 a := by
  have h : q ∈ labelRaisingSubgroup τ K (gradeBy (degreeHom τ {k})) 1 zero_le_one :=
    rootSpan_le_labelRaisingSubgroup (degreeHom τ {k}) zero_le_one
      (X := parabolicRadicalRoots τ {k})
      (fun α hα => ⟨hα.1.1, by
        rw [degreeHom_apply]; exact_mod_cast one_le_parabolicDegree_of_mem hα⟩) hq
  intro a c hac
  by_contra hne
  have h1 : ((q : Module.End K (RootModule τ K)) - 1) (Finsupp.single c 1) a ≠ 0 := by
    simpa [LinearMap.sub_apply, Finsupp.sub_apply, sub_ne_zero] using hne
  have := h.1 a c h1
  linarith

theorem grade_inl (k j : Fin τ.rank) :
    gradeBy (degreeHom τ {k}) (Sum.inl j : Label τ) = 0 := by
  simp [gradeBy, degreeHom_apply, Label.latticeWeight, parabolicDegree_zero]

theorem grade_pm (k : Fin τ.rank) (h : IsRoot τ (Pi.single k 1)) :
    gradeBy (degreeHom τ {k}) (Sum.inr ⟨Pi.single k 1, h⟩ : Label τ) = 0 := by
  simp [gradeBy, degreeHom_apply, Label.latticeWeight, parabolicDegree_single_of_mem (Set.mem_singleton k)]

theorem grade_neg (k : Fin τ.rank) (h : IsRoot τ (-Pi.single k 1)) :
    gradeBy (degreeHom τ {k}) (Sum.inr ⟨-Pi.single k 1, h⟩ : Label τ) = 0 := by
  simp [gradeBy, degreeHom_apply, Label.latticeWeight, parabolicDegree_neg,
    parabolicDegree_single_of_mem (Set.mem_singleton k)]

theorem Ecoord_decomp (k : Fin τ.rank) {q : ModGL τ K} (hq : q ∈ Rad τ K k) (b : K) :
    Ecoord τ K k (q * xUnit τ K k b) = b := by
  have hR := Rad_raises k hq
  unfold Ecoord eRow eCol
  rw [natMat_apply_posEquiv]
  have hx : xOp τ K k b
      (Finsupp.single (Sum.inr ⟨-Pi.single k 1, isRoot_neg_single τ k⟩) 1) =
      Finsupp.single (Sum.inr ⟨-Pi.single k 1, isRoot_neg_single τ k⟩) 1 +
        b • Finsupp.single (Sum.inl k) 1 +
        b ^ 2 • Finsupp.single (Sum.inr ⟨Pi.single k 1, isRoot_single τ k⟩) 1 := by
    have := xOp_rootVec_neg_single' (τ := τ) (L := K) k b
    rw [rootVec_eq_single_of_isRoot (isRoot_neg_single τ k),
      rootVec_eq_single_of_isRoot (isRoot_single τ k)] at this
    exact this
  have h1 := hR (Sum.inl k) (Sum.inr ⟨-Pi.single k 1, isRoot_neg_single τ k⟩)
    (by rw [grade_inl, grade_neg])
  have h2 := hR (Sum.inl k) (Sum.inl k) (by rw [grade_inl])
  have h3 := hR (Sum.inl k) (Sum.inr ⟨Pi.single k 1, isRoot_single τ k⟩)
    (by rw [grade_inl, grade_pm])
  rw [Units.val_mul, Module.End.mul_apply, coe_xUnit, hx, map_add, map_add, map_smul, map_smul,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h1, h2, h3]
  simp


variable (τ K) in
/-- `U = q * x_k(b)` with `q` in the radical of `P_k`. -/
@[expose] def Coord (k : Fin τ.rank) (U : ModGL τ K) (b : K) : Prop :=
  ∃ q ∈ Rad τ K k, U = q * xUnit τ K k b

theorem Coord.E {k : Fin τ.rank} {U : ModGL τ K} {b : K} (h : Coord τ K k U b) :
    Ecoord τ K k U = b := by
  obtain ⟨q, hq, rfl⟩ := h
  exact Ecoord_decomp k hq b

theorem Coord.mul_x {k j : Fin τ.rank} (hkj : j ≠ k) {U : ModGL τ K} {b : K}
    (h : Coord τ K k U b) (c : K) : Coord τ K k (U * xUnit τ K j c) b := by
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨q * (xUnit τ K k b * xUnit τ K j c * (xUnit τ K k b)⁻¹),
    mul_mem hq (conj_mem_Rad (xUnit_mem_levi k b) (xUnit_mem_Rad hkj c)), ?_⟩
  group

theorem Coord.x_mul {k j : Fin τ.rank} (hkj : j ≠ k) {U : ModGL τ K} {b : K}
    (h : Coord τ K k U b) (c : K) : Coord τ K k (xUnit τ K j c * U) b := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨xUnit τ K j c * q, mul_mem (xUnit_mem_Rad hkj c) hq, by group⟩

theorem Coord.mul {k : Fin τ.rank} {U U' : ModGL τ K} {b b' : K}
    (h : Coord τ K k U b) (h' : Coord τ K k U' b') : Coord τ K k (U * U') (b + b') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  refine ⟨q * (xUnit τ K k b * q' * (xUnit τ K k b)⁻¹), mul_mem hq
    (conj_mem_Rad (xUnit_mem_levi k b) hq'), ?_⟩
  rw [xUnit_add]
  group

theorem Coord.torus {k : Fin τ.rank} {T : ModGL τ K} (hT : T ∈ torusGroup τ K) :
    ∃ ε : Kˣ, ∀ (U : ModGL τ K) (b : K), Coord τ K k U b →
      Coord τ K k (T * U * T⁻¹) ((ε : K) * b) := by
  obtain ⟨ε, hε⟩ := (torus_conj_xy k hT).1
  refine ⟨ε, fun U b ⟨q, hq, hU⟩ => ⟨T * q * T⁻¹, conj_mem_Rad (torus_mem_levi hT) hq, ?_⟩⟩
  rw [hU, ← hε b]
  group

theorem Coord.exists {k : Fin τ.rank} {U : ModGL τ K} (hU : U ∈ posUnipotent τ K) :
    ∃ b, Coord τ K k U b := by
  obtain ⟨q, hq, b, h⟩ := posUnipotent_decomp k hU
  exact ⟨b, q, hq, h⟩

end CFSG.LeanEval.Ore.Chev
