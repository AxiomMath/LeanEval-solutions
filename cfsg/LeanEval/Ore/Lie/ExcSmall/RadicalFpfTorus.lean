module

public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfGen
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfEquiv

/-!
# Fixed-point-freeness for `c = a * w`, `a` a level torus element

`Ad(a)` acts on a degree-`k` operator by the scalar `λ ^ k`, so the hypothesis of
`radical_fpf_of_graded` for `c = a * w` becomes a twisted eigenvector condition for `Ad(w)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall.Fpf

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

theorem diag_apply (ψ : Label τ → ℤ) (a : Module.End K (RootModule τ K)) (lam : Kˣ)
    (hz : ∀ i, a (Finsupp.single i 1) = ((lam ^ ψ i : Kˣ) : K) • Finsupp.single i 1)
    (x : RootModule τ K) (a' : Label τ) : a x a' = ((lam ^ ψ a' : Kˣ) : K) * x a' := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single b r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, hz, smul_comm,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : a' = b
    · subst h; simp [mul_comm]
    · simp [Finsupp.single_apply, Ne.symm h]

theorem torus_mul_hom (ψ : Label τ → ℤ) (a : Module.End K (RootModule τ K)) (lam : Kˣ)
    (hz : ∀ i, a (Finsupp.single i 1) = ((lam ^ ψ i : Kˣ) : K) • Finsupp.single i 1)
    {k : ℤ} {f : Module.End K (RootModule τ K)} (hf : HomDeg ψ k f) :
    a * f = ((lam ^ k : Kˣ) : K) • (f * a) := by
  refine lin_ext fun i => ?_
  ext a'
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, diag_apply ψ a lam hz,
    hz, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases h : f (Finsupp.single i 1) a' = 0
  · simp [h]
  · rw [hf a' i h, zpow_add, Units.val_mul]; ring

end CFSG.LeanEval.Ore.ExcSmall.Fpf

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- `Ad(a)` scales `pinnedE α` by `λ ^ (level α)`, for a level torus element `a`. -/
theorem levelTorus_pinnedE (J : Set (Fin τ.rank)) (a : ModGL τ K) (lam : Kˣ)
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (a : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x)
    {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    (a : Module.End K (RootModule τ K)) * pinnedE τ K α * ((a⁻¹ : ModGL τ K) : Module.End K _) =
      ((lam ^ parabolicDegree τ J α : Kˣ) : K) • pinnedE τ K α := by
  have hz' : ∀ i : Label τ, (a : Module.End K (RootModule τ K)) (Finsupp.single i 1) =
      ((lam ^ (fun l : Label τ => parabolicDegree τ J (labelWt τ l)) i : Kˣ) : K) •
        Finsupp.single i 1 := fun i => hz _ _ (Fpf.single_mem_graded J i)
  have hE := Fpf.homDeg_pinnedE (K := K) (fun w => parabolicDegree τ J w)
    (fun u v => parabolicDegree_add J u v) hα
  have := Fpf.torus_mul_hom _ _ lam hz' hE
  rw [this, smul_mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

section Twisted

variable (J : Set (Fin τ.rank)) (a w : ModGL τ K) (lam : Kˣ)

private theorem twisted_aux {d : ℤ}
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (a : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x)
    {A : Module.End K (RootModule τ K)} (hA : A ∈ adGraded τ K J d) :
    (a : Module.End K (RootModule τ K)) * A =
      ((lam ^ d : Kˣ) : K) • (A * (a : Module.End K (RootModule τ K))) := by
  have hz' : ∀ i : Label τ, (a : Module.End K (RootModule τ K)) (Finsupp.single i 1) =
      ((lam ^ (fun l : Label τ => parabolicDegree τ J (labelWt τ l)) i : Kˣ) : K) •
        Finsupp.single i 1 := fun i => hz _ _ (Fpf.single_mem_graded J i)
  exact Fpf.torus_mul_hom _ _ lam hz' (Fpf.homDeg_of_mem_span (fun w => parabolicDegree τ J w)
    (fun u v => parabolicDegree_add J u v) d hA)

private theorem twisted_comm {d : ℤ}
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (a : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x)
    {A : Module.End K (RootModule τ K)} (hA : A ∈ adGraded τ K J d) :
    (((a * w : ModGL τ K)) : Module.End K (RootModule τ K)) * A =
        A * ((a * w : ModGL τ K) : Module.End K (RootModule τ K)) ↔
      (w : Module.End K (RootModule τ K)) * A =
        (((lam ^ (-d) : Kˣ) : K)) • (A * (w : Module.End K (RootModule τ K))) := by
  have h1 := twisted_aux J a lam hz hA
  have hμ : ((lam ^ d : Kˣ) : K) * ((lam ^ (-d) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  have hμ2 : ((lam ^ (-d) : Kˣ) : K) * ((lam ^ d : Kˣ) : K) = 1 := by rw [mul_comm]; exact hμ
  rw [Units.val_mul]
  have ha : IsUnit (a : Module.End K (RootModule τ K)) := Units.isUnit a
  have e1 : (a : Module.End K (RootModule τ K)) *
      (((lam ^ (-d) : Kˣ) : K) • (A * (w : Module.End K (RootModule τ K)))) =
      A * ((a : Module.End K (RootModule τ K)) * (w : Module.End K (RootModule τ K))) := by
    rw [mul_smul_comm, ← mul_assoc, h1, smul_mul_assoc, smul_smul, hμ2, one_smul, mul_assoc]
  constructor
  · intro h
    rw [← ha.mul_right_inj, e1, ← mul_assoc]
    exact h
  · intro h
    rw [mul_assoc, h, e1]

/-- Twisted criterion: for `c = a * w` with `a` a level torus element and `w ∈ Levi`, it suffices
that no non-zero `A ∈ W_d` satisfies `Ad(w) A = λ ^ (-d) • A`. -/
theorem radical_fpf_of_graded_twisted (m : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ J, parabolicDegree τ J α ≤ m)
    (ha : a ∈ parabolicLevi τ K J) (hw : w ∈ parabolicLevi τ K J)
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (a : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x)
    (hgr : ∀ d : ℤ, 1 ≤ d → d ≤ m → ∀ A ∈ adGraded τ K J d,
      (w : Module.End K (RootModule τ K)) * A =
        ((lam ^ (-d) : Kˣ) : K) • (A * (w : Module.End K (RootModule τ K))) → A = 0) :
    ∀ y ∈ parabolicRadical τ K J, (a * w) * y = y * (a * w) → y = 1 := by
  refine radical_fpf_of_graded J m hm (a * w) (Subgroup.mul_mem _ ha hw) ?_
  intro d hd1 hdm A hA hcomm
  exact hgr d hd1 hdm A hA ((twisted_comm J a w lam hz hA).1 hcomm)

theorem oppRadical_fpf_of_graded_twisted (m : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ J, parabolicDegree τ J α ≤ m)
    (ha : a ∈ parabolicLevi τ K J) (hw : w ∈ parabolicLevi τ K J)
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (a : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x)
    (hgr : ∀ d : ℤ, 1 ≤ d → d ≤ m → ∀ A ∈ adGraded τ K J (-d),
      (w : Module.End K (RootModule τ K)) * A =
        ((lam ^ d : Kˣ) : K) • (A * (w : Module.End K (RootModule τ K))) → A = 0) :
    ∀ y ∈ oppRadical τ K J, (a * w) * y = y * (a * w) → y = 1 := by
  refine oppRadical_fpf_of_graded J m hm (a * w) (Subgroup.mul_mem _ ha hw) ?_
  intro d hd1 hdm A hA hcomm
  refine hgr d hd1 hdm A hA ?_
  have := (twisted_comm J a w lam hz hA).1 hcomm
  rwa [neg_neg] at this

end Twisted

end CFSG.LeanEval.Ore.ExcSmall
