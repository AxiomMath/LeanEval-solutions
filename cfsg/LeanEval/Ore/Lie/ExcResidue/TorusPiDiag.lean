module

public import LeanEval.Ore.Lie.ExcSmall.LeviPath
public import LeanEval.Ore.Lie.ExcSmall.LeviInst
public import CFSG.LieType.Chevalley.E7SupportedBruhatTorus

/-!
# E7(3): the torus lies in `π (diagonal matrices)`

For `π : SL₇(𝔽₃) → ModGL E7 𝔽₃` extending the type-A₆ Levi path `nodeE7` (node `α₂` removed), every
element of `torusGroup E7 𝔽₃` is `π D` for a diagonal `D ∈ SL₇`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

/-- A `7×7` matrix over `𝔽₃` is diagonal. -/
abbrev IsDg (A : Matrix (Fin 7) (Fin 7) (ZMod 3)) : Prop := ∀ i j, i ≠ j → A i j = 0

theorem isDg_mul {A B : Matrix (Fin 7) (Fin 7) (ZMod 3)} (hA : IsDg A) (hB : IsDg B) :
    IsDg (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k = i
  · subst h; simp [hB k j hij]
  · simp [hA i k (Ne.symm h)]

theorem diagW_decide : ∀ (a : Fin 6) (i j : Fin 7), i ≠ j →
    ((Matrix.transvection a.castSucc a.succ (((-1 : (ZMod 3)ˣ) : ZMod 3)) *
      Matrix.transvection a.succ a.castSucc (-((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3)) *
      Matrix.transvection a.castSucc a.succ (((-1 : (ZMod 3)ˣ) : ZMod 3))) *
     (Matrix.transvection a.castSucc a.succ (((-1 : (ZMod 3)ˣ) : ZMod 3)) *
      Matrix.transvection a.succ a.castSucc (-((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3)) *
      Matrix.transvection a.castSucc a.succ (((-1 : (ZMod 3)ˣ) : ZMod 3))) :
      Matrix (Fin 7) (Fin 7) (ZMod 3)) i j = 0 := by
  decide +kernel

theorem weylElt_eq_xyx {τ : Tag} {K : Type} [Field K] (i : Fin τ.rank) (t : Kˣ) :
    weylElt τ K i t = xUnit τ K i (t : K) * yUnit τ K i (-((t⁻¹ : Kˣ) : K)) * xUnit τ K i (t : K) :=
  Units.ext rfl

theorem levi_diag
    {π : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3) →* ModGL Tag.E7 (ZMod 3)}
    (hx : ∀ (i : Fin 6) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) = xUnit Tag.E7 (ZMod 3) (nodeE7 i) c)
    (hy : ∀ (i : Fin 6) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) = yUnit Tag.E7 (ZMod 3) (nodeE7 i) c)
    (a : Fin 6) :
    ∃ D : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3), IsDg (D : Matrix (Fin 7) (Fin 7) (ZMod 3)) ∧
      π D = torusElt Tag.E7 (ZMod 3) (nodeE7 a) (-1) := by
  set X := Matrix.SpecialLinearGroup.transvection
    (show a.castSucc ≠ a.succ from Fin.castSucc_lt_succ.ne) (((-1 : (ZMod 3)ˣ) : ZMod 3)) with hX
  set Y := Matrix.SpecialLinearGroup.transvection
    (show a.succ ≠ a.castSucc from Fin.castSucc_lt_succ.ne')
      (-((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3)) with hY
  have hW : π (X * Y * X) = weylElt Tag.E7 (ZMod 3) (nodeE7 a) (-1) := by
    rw [map_mul, map_mul, hX, hY, hx, hy]
    exact (weylElt_eq_xyx _ _).symm
  refine ⟨(X * Y * X) * (X * Y * X), fun i j hij => ?_, ?_⟩
  · exact diagW_decide a i j hij
  · rw [map_mul, hW]; rfl

theorem torus_one_eq (K : Type) [Field K] :
    torusElt Tag.E7 K 1 (-1) = torusElt Tag.E7 K 4 (-1) * torusElt Tag.E7 K 6 (-1) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin Tag.E7.rank → ℤ, ∀ j, Tag.E7.cartan 1 j =
      Tag.E7.cartan 4 j + Tag.E7.cartan 6 j + 2 * d j :=
    ⟨fun j => (Tag.E7.cartan 1 j - Tag.E7.cartan 4 j - Tag.E7.cartan 6 j) / 2, by decide⟩
  have key : ∀ α : Fin Tag.E7.rank → ℤ, ∑ j, Tag.E7.cartan 1 j * α j = ∑ j, Tag.E7.cartan 4 j * α j +
      ∑ j, Tag.E7.cartan 6 j * α j + (2 : ℤ) * ∑ j, d j * α j := by
    intro α
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd j]; ring
  have hbasis : ∀ a : Label Tag.E7,
      (torusElt Tag.E7 K 1 (-1) : Module.End K (RootModule Tag.E7 K)) (Finsupp.single a 1) =
      ((torusElt Tag.E7 K 4 (-1) : Module.End K (RootModule Tag.E7 K)) *
        (torusElt Tag.E7 K 6 (-1) : Module.End K (RootModule Tag.E7 K))) (Finsupp.single a 1) := by
    intro a
    rcases a with j | ⟨α, hα⟩
    · have h : Finsupp.single (Sum.inl j) (1 : K) = hVec Tag.E7 K j := rfl
      rw [h, Module.End.mul_apply, torusElt_hVec, torusElt_hVec, torusElt_hVec]
    · rw [← rootVec_eq_single_of_isRoot hα, Module.End.mul_apply, torusElt_rootVec _ _ hα,
        torusElt_rootVec _ _ hα, map_smul, torusElt_rootVec _ _ hα, smul_smul]
      congr 1
      rw [key α, zpow_add, zpow_add, zpow_mul]
      simp [mul_comm]
  apply Units.ext
  refine Finsupp.lhom_ext (fun a b => ?_)
  rw [← Finsupp.smul_single_one, map_smul, Units.val_mul, map_smul, hbasis]

theorem torus_le_pi_diag_E7 {ε : Fin 7 → Fin 7 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3) →* ModGL Tag.E7 (ZMod 3)}
    (hπ : PathHomSpec nodeE7 ε π)
    (hx : ∀ (i : Fin 6) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) = xUnit Tag.E7 (ZMod 3) (nodeE7 i) c)
    (hy : ∀ (i : Fin 6) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) = yUnit Tag.E7 (ZMod 3) (nodeE7 i) c) :
    ∀ t ∈ torusGroup Tag.E7 (ZMod 3), ∃ D : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3),
      (∀ i j, i ≠ j → (D : Matrix (Fin 7) (Fin 7) (ZMod 3)) i j = 0) ∧ π D = t := by
  have hgen : ∀ (i : Fin Tag.E7.rank) (t : (ZMod 3)ˣ), ∃ D : Matrix.SpecialLinearGroup (Fin 7)
      (ZMod 3), IsDg (D : Matrix (Fin 7) (Fin 7) (ZMod 3)) ∧
        π D = torusElt Tag.E7 (ZMod 3) i t := by
    intro i t
    have ht : t = 1 ∨ t = -1 := by revert t; decide
    rcases ht with rfl | rfl
    · exact ⟨1, fun i j hij => by simp [Matrix.one_apply_ne hij], by simp [torusElt_one]⟩
    · fin_cases i
      · exact levi_diag hx hy 0
      · obtain ⟨D4, h4, e4⟩ := levi_diag hx hy 3
        obtain ⟨D6, h6, e6⟩ := levi_diag hx hy 5
        refine ⟨D4 * D6, isDg_mul h4 h6, ?_⟩
        rw [map_mul, e4, e6]
        exact (torus_one_eq (ZMod 3)).symm
      · exact levi_diag hx hy 1
      · exact levi_diag hx hy 2
      · exact levi_diag hx hy 3
      · exact levi_diag hx hy 4
      · exact levi_diag hx hy 5
  intro t ht
  unfold torusGroup at ht
  induction ht using Subgroup.closure_induction with
  | mem x hx' =>
    obtain ⟨⟨i, t⟩, rfl⟩ := hx'
    obtain ⟨D, hD, e⟩ := hgen i t
    exact ⟨D, hD, e⟩
  | one => exact ⟨1, fun i j hij => by simp [Matrix.one_apply_ne hij], map_one _⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨D, hD, rfl⟩ := ihx
    obtain ⟨D', hD', rfl⟩ := ihy
    exact ⟨D * D', isDg_mul hD hD', map_mul _ _ _⟩
  | inv x _ ih =>
    obtain ⟨D, hD, rfl⟩ := ih
    have hpos : 0 < orderOf D := orderOf_pos D
    have hinv : D⁻¹ = D ^ (orderOf D - 1) := by
      refine (eq_inv_of_mul_eq_one_right ?_).symm
      rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    have hpow : ∀ n : ℕ, IsDg ((D ^ n : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3)) :
        Matrix (Fin 7) (Fin 7) (ZMod 3)) := by
      intro n
      induction n with
      | zero => exact fun i j hij => by simp [Matrix.one_apply_ne hij]
      | succ n ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul]
        exact isDg_mul ih hD
    exact ⟨D⁻¹, by rw [hinv]; exact hpow _, map_inv _ _⟩

end CFSG.LeanEval.Ore.ExcResidue
