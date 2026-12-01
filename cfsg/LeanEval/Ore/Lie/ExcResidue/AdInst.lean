module

public import LeanEval.Ore.Lie.ExcResidue.AdWord
public import LeanEval.Ore.Lie.ExcResidue.AdBits
public import LeanEval.Ore.Lie.ExcResidue.AdData
public import LeanEval.Ore.Lie.ExcResidue.TwoData
public import LeanEval.Ore.Lie.ExcSmall.LeviInst

/-!
# Concrete layers and the graded-fpf criterion for `π S` (E7(2), E8(2))
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.TwoData

/-- The roots of `τ`, in certificate order. -/
@[expose] def rootList (τ : Tag) : List (Fin τ.rank → ℤ) :=
  (List.range τ.rootCertificate.roots.length).map τ.rootCertificate.root

/-- Roots whose `nd`-coordinate is `d`. -/
@[expose] def lay (τ : Tag) (nd : Fin τ.rank) (d : ℤ) : List (Fin τ.rank → ℤ) :=
  (rootList τ).filter fun α => decide (α nd = d)

theorem mem_rootList {τ : Tag} {α : Fin τ.rank → ℤ} : α ∈ rootList τ ↔ IsRoot τ α := by
  rw [← mem_rootFinset, rootFinset, List.mem_toFinset]
  rfl

theorem mem_lay_iff {τ : Tag} {nd : Fin τ.rank} {d : ℤ} {α : Fin τ.rank → ℤ} :
    α ∈ lay τ nd d ↔ IsRoot τ α ∧ α nd = d := by
  simp only [lay, List.mem_filter, mem_rootList, decide_eq_true_eq]

theorem parabolicDegree_routePJ (τ : Tag) (α : Fin τ.rank → ℤ) :
    parabolicDegree τ (routePJ τ) α = α (routePNode τ) := by
  classical
  unfold parabolicDegree routePJ
  rw [Finset.sum_eq_single (routePNode τ)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem lay_closure {τ : Tag} {nd : Fin τ.rank} {d : ℤ} {δ α : Fin τ.rank → ℤ}
    (hδ : IsRoot τ δ) (hδ0 : δ nd = 0) (hα : α ∈ lay τ nd d) :
    IsRoot τ (δ + α) ↔ δ + α ∈ lay τ nd d := by
  rw [mem_lay_iff]
  have := (mem_lay_iff.1 hα).2
  simp [Pi.add_apply, hδ0, this]

@[expose] def dsE7 : List (Fin Tag.E7.rank → ℤ) := SE7.map fun p => pathRoot nodeE7 p.1 p.2
@[expose] def dsE8 : List (Fin Tag.E8.rank → ℤ) := SE8.map fun p => pathRoot nodeE8 p.1 p.2

theorem dsE7_nd : ∀ p ∈ SE7, p.1 ≠ p.2 ∧ pathRoot nodeE7 p.1 p.2 (routePNode Tag.E7) = 0 := by
  decide +kernel
theorem dsE8_nd : ∀ p ∈ SE8, p.1 ≠ p.2 ∧ pathRoot nodeE8 p.1 p.2 (routePNode Tag.E8) = 0 := by
  decide +kernel

theorem dsE7_ok (d : ℤ) : ∀ δ ∈ dsE7, IsRoot Tag.E7 δ ∧ parabolicDegree Tag.E7 (routePJ Tag.E7) δ = 0 ∧
    ∀ α ∈ lay Tag.E7 (routePNode Tag.E7) d, (IsRoot Tag.E7 (δ + α) ↔ δ + α ∈ lay Tag.E7 (routePNode Tag.E7) d) := by
  intro δ hδ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hδ
  obtain ⟨h1, h2⟩ := dsE7_nd p hp
  have hr := pathRoot_isRoot isPath_E7 h1
  exact ⟨hr, by rw [parabolicDegree_routePJ]; exact h2, fun α hα => lay_closure hr h2 hα⟩

theorem dsE8_ok (d : ℤ) : ∀ δ ∈ dsE8, IsRoot Tag.E8 δ ∧ parabolicDegree Tag.E8 (routePJ Tag.E8) δ = 0 ∧
    ∀ α ∈ lay Tag.E8 (routePNode Tag.E8) d, (IsRoot Tag.E8 (δ + α) ↔ δ + α ∈ lay Tag.E8 (routePNode Tag.E8) d) := by
  intro δ hδ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hδ
  obtain ⟨h1, h2⟩ := dsE8_nd p hp
  have hr := pathRoot_isRoot isPath_E8 h1
  exact ⟨hr, by rw [parabolicDegree_routePJ]; exact h2, fun α hα => lay_closure hr h2 hα⟩

theorem hgrW_bits {τ : Tag} {K : Type} [Field K] [CharP K 2]
    (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (J : Set (Fin τ.rank))
    (d : ℤ) (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup)
    (hLay : ∀ α, (IsRoot τ α ∧ parabolicDegree τ J α = d) ↔ α ∈ L) (hd : 1 ≤ d ∨ d ≤ -1)
    (ds : List (Fin τ.rank → ℤ))
    (hds : ∀ δ ∈ ds, IsRoot τ δ ∧ parabolicDegree τ J δ = 0 ∧
      ∀ α ∈ L, (IsRoot τ (δ + α) ↔ δ + α ∈ L))
    (pLit lft : List Nat) (hfold : foldBits τ L ds = pLit)
    (hchk : adBitMat L.length lft * (adBitMat L.length pLit - 1) = 1) :
    ∀ A ∈ adGraded τ K J d,
      (pinnedWord τ K ds : Module.End K (RootModule τ K)) * A =
        A * (pinnedWord τ K ds : Module.End K (RootModule τ K)) → A = 0 :=
  hgrW_of_layer hτ J d L hnd hLay hd ds hds (adBitMat L.length lft)
    (by rw [layProd_eq_bitMat, hfold]; exact hchk)

theorem hLay_routePJ (τ : Tag) (d : ℤ) (α : Fin τ.rank → ℤ) :
    (IsRoot τ α ∧ parabolicDegree τ (routePJ τ) α = d) ↔ α ∈ lay τ (routePNode τ) d := by
  rw [mem_lay_iff, parabolicDegree_routePJ]


set_option maxRecDepth 100000 in
theorem E7_1_nodup : (lay Tag.E7 (routePNode Tag.E7) 1).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_1_fold : foldBits Tag.E7 (lay Tag.E7 (routePNode Tag.E7) 1) dsE7 = AdData.p_E7_1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_1_chk : adBitMat (lay Tag.E7 (routePNode Tag.E7) 1).length AdData.lft_E7_1 *
    (adBitMat (lay Tag.E7 (routePNode Tag.E7) 1).length AdData.p_E7_1 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_2_nodup : (lay Tag.E7 (routePNode Tag.E7) 2).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_2_fold : foldBits Tag.E7 (lay Tag.E7 (routePNode Tag.E7) 2) dsE7 = AdData.p_E7_2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_2_chk : adBitMat (lay Tag.E7 (routePNode Tag.E7) 2).length AdData.lft_E7_2 *
    (adBitMat (lay Tag.E7 (routePNode Tag.E7) 2).length AdData.p_E7_2 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_m1_nodup : (lay Tag.E7 (routePNode Tag.E7) (-1)).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_m1_fold : foldBits Tag.E7 (lay Tag.E7 (routePNode Tag.E7) (-1)) dsE7 = AdData.p_E7_m1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_m1_chk : adBitMat (lay Tag.E7 (routePNode Tag.E7) (-1)).length AdData.lft_E7_m1 *
    (adBitMat (lay Tag.E7 (routePNode Tag.E7) (-1)).length AdData.p_E7_m1 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_m2_nodup : (lay Tag.E7 (routePNode Tag.E7) (-2)).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_m2_fold : foldBits Tag.E7 (lay Tag.E7 (routePNode Tag.E7) (-2)) dsE7 = AdData.p_E7_m2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E7_m2_chk : adBitMat (lay Tag.E7 (routePNode Tag.E7) (-2)).length AdData.lft_E7_m2 *
    (adBitMat (lay Tag.E7 (routePNode Tag.E7) (-2)).length AdData.p_E7_m2 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_1_nodup : (lay Tag.E8 (routePNode Tag.E8) 1).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_1_fold : foldBits Tag.E8 (lay Tag.E8 (routePNode Tag.E8) 1) dsE8 = AdData.p_E8_1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_1_chk : adBitMat (lay Tag.E8 (routePNode Tag.E8) 1).length AdData.lft_E8_1 *
    (adBitMat (lay Tag.E8 (routePNode Tag.E8) 1).length AdData.p_E8_1 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_2_nodup : (lay Tag.E8 (routePNode Tag.E8) 2).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_2_fold : foldBits Tag.E8 (lay Tag.E8 (routePNode Tag.E8) 2) dsE8 = AdData.p_E8_2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_2_chk : adBitMat (lay Tag.E8 (routePNode Tag.E8) 2).length AdData.lft_E8_2 *
    (adBitMat (lay Tag.E8 (routePNode Tag.E8) 2).length AdData.p_E8_2 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_3_nodup : (lay Tag.E8 (routePNode Tag.E8) 3).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_3_fold : foldBits Tag.E8 (lay Tag.E8 (routePNode Tag.E8) 3) dsE8 = AdData.p_E8_3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_3_chk : adBitMat (lay Tag.E8 (routePNode Tag.E8) 3).length AdData.lft_E8_3 *
    (adBitMat (lay Tag.E8 (routePNode Tag.E8) 3).length AdData.p_E8_3 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_m1_nodup : (lay Tag.E8 (routePNode Tag.E8) (-1)).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_m1_fold : foldBits Tag.E8 (lay Tag.E8 (routePNode Tag.E8) (-1)) dsE8 = AdData.p_E8_m1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_m1_chk : adBitMat (lay Tag.E8 (routePNode Tag.E8) (-1)).length AdData.lft_E8_m1 *
    (adBitMat (lay Tag.E8 (routePNode Tag.E8) (-1)).length AdData.p_E8_m1 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_m2_nodup : (lay Tag.E8 (routePNode Tag.E8) (-2)).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_m2_fold : foldBits Tag.E8 (lay Tag.E8 (routePNode Tag.E8) (-2)) dsE8 = AdData.p_E8_m2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_m2_chk : adBitMat (lay Tag.E8 (routePNode Tag.E8) (-2)).length AdData.lft_E8_m2 *
    (adBitMat (lay Tag.E8 (routePNode Tag.E8) (-2)).length AdData.p_E8_m2 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_m3_nodup : (lay Tag.E8 (routePNode Tag.E8) (-3)).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_m3_fold : foldBits Tag.E8 (lay Tag.E8 (routePNode Tag.E8) (-3)) dsE8 = AdData.p_E8_m3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E8_m3_chk : adBitMat (lay Tag.E8 (routePNode Tag.E8) (-3)).length AdData.lft_E8_m3 *
    (adBitMat (lay Tag.E8 (routePNode Tag.E8) (-3)).length AdData.p_E8_m3 - 1) = 1 := by decide +kernel

theorem hgrW_E7 {K : Type} [Field K] [CharP K 2] (d : ℤ)
    (hd : d = 1 ∨ d = 2 ∨ d = -1 ∨ d = -2) :
    ∀ A ∈ adGraded Tag.E7 K (routePJ Tag.E7) d,
      (pinnedWord Tag.E7 K dsE7 : Module.End K (RootModule Tag.E7 K)) * A =
        A * (pinnedWord Tag.E7 K dsE7 : Module.End K (RootModule Tag.E7 K)) → A = 0 := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact hgrW_bits (K := K) (Or.inr (Or.inr (Or.inl rfl))) (routePJ Tag.E7) 1 (lay Tag.E7 (routePNode Tag.E7) 1) E7_1_nodup (hLay_routePJ Tag.E7 1)
      (Or.inl (by norm_num)) dsE7 (dsE7_ok 1) AdData.p_E7_1 AdData.lft_E7_1 E7_1_fold E7_1_chk
  · exact hgrW_bits (K := K) (Or.inr (Or.inr (Or.inl rfl))) (routePJ Tag.E7) 2 (lay Tag.E7 (routePNode Tag.E7) 2) E7_2_nodup (hLay_routePJ Tag.E7 2)
      (Or.inl (by norm_num)) dsE7 (dsE7_ok 2) AdData.p_E7_2 AdData.lft_E7_2 E7_2_fold E7_2_chk
  · exact hgrW_bits (K := K) (Or.inr (Or.inr (Or.inl rfl))) (routePJ Tag.E7) (-1) (lay Tag.E7 (routePNode Tag.E7) (-1)) E7_m1_nodup (hLay_routePJ Tag.E7 (-1))
      (Or.inr (by norm_num)) dsE7 (dsE7_ok (-1)) AdData.p_E7_m1 AdData.lft_E7_m1 E7_m1_fold E7_m1_chk
  · exact hgrW_bits (K := K) (Or.inr (Or.inr (Or.inl rfl))) (routePJ Tag.E7) (-2) (lay Tag.E7 (routePNode Tag.E7) (-2)) E7_m2_nodup (hLay_routePJ Tag.E7 (-2))
      (Or.inr (by norm_num)) dsE7 (dsE7_ok (-2)) AdData.p_E7_m2 AdData.lft_E7_m2 E7_m2_fold E7_m2_chk

theorem hgrW_E8 {K : Type} [Field K] [CharP K 2] (d : ℤ)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = -1 ∨ d = -2 ∨ d = -3) :
    ∀ A ∈ adGraded Tag.E8 K (routePJ Tag.E8) d,
      (pinnedWord Tag.E8 K dsE8 : Module.End K (RootModule Tag.E8 K)) * A =
        A * (pinnedWord Tag.E8 K dsE8 : Module.End K (RootModule Tag.E8 K)) → A = 0 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hgrW_bits (K := K) (Or.inr (Or.inr (Or.inr rfl))) (routePJ Tag.E8) 1 (lay Tag.E8 (routePNode Tag.E8) 1) E8_1_nodup (hLay_routePJ Tag.E8 1)
      (Or.inl (by norm_num)) dsE8 (dsE8_ok 1) AdData.p_E8_1 AdData.lft_E8_1 E8_1_fold E8_1_chk
  · exact hgrW_bits (K := K) (Or.inr (Or.inr (Or.inr rfl))) (routePJ Tag.E8) 2 (lay Tag.E8 (routePNode Tag.E8) 2) E8_2_nodup (hLay_routePJ Tag.E8 2)
      (Or.inl (by norm_num)) dsE8 (dsE8_ok 2) AdData.p_E8_2 AdData.lft_E8_2 E8_2_fold E8_2_chk
  · exact hgrW_bits (K := K) (Or.inr (Or.inr (Or.inr rfl))) (routePJ Tag.E8) 3 (lay Tag.E8 (routePNode Tag.E8) 3) E8_3_nodup (hLay_routePJ Tag.E8 3)
      (Or.inl (by norm_num)) dsE8 (dsE8_ok 3) AdData.p_E8_3 AdData.lft_E8_3 E8_3_fold E8_3_chk
  · exact hgrW_bits (K := K) (Or.inr (Or.inr (Or.inr rfl))) (routePJ Tag.E8) (-1) (lay Tag.E8 (routePNode Tag.E8) (-1)) E8_m1_nodup (hLay_routePJ Tag.E8 (-1))
      (Or.inr (by norm_num)) dsE8 (dsE8_ok (-1)) AdData.p_E8_m1 AdData.lft_E8_m1 E8_m1_fold E8_m1_chk
  · exact hgrW_bits (K := K) (Or.inr (Or.inr (Or.inr rfl))) (routePJ Tag.E8) (-2) (lay Tag.E8 (routePNode Tag.E8) (-2)) E8_m2_nodup (hLay_routePJ Tag.E8 (-2))
      (Or.inr (by norm_num)) dsE8 (dsE8_ok (-2)) AdData.p_E8_m2 AdData.lft_E8_m2 E8_m2_fold E8_m2_chk
  · exact hgrW_bits (K := K) (Or.inr (Or.inr (Or.inr rfl))) (routePJ Tag.E8) (-3) (lay Tag.E8 (routePNode Tag.E8) (-3)) E8_m3_nodup (hLay_routePJ Tag.E8 (-3))
      (Or.inr (by norm_num)) dsE8 (dsE8_ok (-3)) AdData.p_E8_m3 AdData.lft_E8_m3 E8_m3_fold E8_m3_chk

end CFSG.LeanEval.Ore.ExcResidue
