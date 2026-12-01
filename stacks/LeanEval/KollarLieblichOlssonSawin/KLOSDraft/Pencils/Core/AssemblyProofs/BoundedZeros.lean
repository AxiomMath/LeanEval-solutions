module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.PencilOrd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.External

set_option maxSynthPendingDepth 3

/-!
# Zeros and poles of `t - a` (for `Core/Bounded.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- `t - a` has a zero somewhere if `t` is not constant. -/
theorem exists_ord_pos (hX : NPVar X k f) {t : X.functionField}
    (ht : letI := functionFieldAlgebra f; t ∉ Set.range (algebraMap k X.functionField)) (a : k) :
    letI := functionFieldAlgebra f
    ∃ y : CodimOne X, 0 < X.ord (t - algebraMap k X.functionField a) y.1 := by
  letI := functionFieldAlgebra f
  by_contra hcon
  push Not at hcon
  have hg : t - algebraMap k X.functionField a ≠ 0 := by
    intro h
    exact ht ⟨a, (sub_eq_zero.mp h).symm⟩
  have := mem_range_of_forall_ord_nonneg hX (g := (t - algebraMap k X.functionField a)⁻¹)
    (fun y => by rw [ord_inv' hg]; have := hcon y; omega)
  obtain ⟨b, hb⟩ := this
  apply ht
  have hb' : t - algebraMap k X.functionField a = algebraMap k X.functionField b⁻¹ := by
    rw [map_inv₀, hb, inv_inv]
  exact ⟨b⁻¹ + a, by rw [map_add, ← hb']; ring⟩

/-- The pole part of `t - a` does not depend on `a ∈ k`. -/
theorem neg_ord_sub_const (hX : NPVar X k f) {t : X.functionField}
    (ht : letI := functionFieldAlgebra f; t ∉ Set.range (algebraMap k X.functionField)) (a : k)
    (y : CodimOne X) :
    letI := functionFieldAlgebra f
    max 0 (- X.ord (t - algebraMap k X.functionField a) y.1) = max 0 (- X.ord t y.1) := by
  letI := functionFieldAlgebra f
  haveI := dvr_stalk hX y
  have ht0 : t ≠ 0 := fun h => ht ⟨0, by simp [h]⟩
  have hg : t - algebraMap k X.functionField a ≠ 0 := by
    intro h
    exact ht ⟨a, (sub_eq_zero.mp h).symm⟩
  have hc : X.ord (algebraMap k X.functionField a) y.1 = 0 := ord_algebraMap_k hX a y.1
  have hnc : X.ord (-algebraMap k X.functionField a) y.1 = 0 := by
    by_cases h0 : algebraMap k X.functionField a = 0
    · simp [h0]
    · rw [ord_neg' h0, hc]
  have h1 := Scheme.ord_add (x := y.1) (f := t) (g := -algebraMap k X.functionField a)
    (by rwa [← sub_eq_add_neg])
  have h2 := Scheme.ord_add (x := y.1) (f := t - algebraMap k X.functionField a)
    (g := algebraMap k X.functionField a) (by simpa using ht0)
  rw [← sub_eq_add_neg, hnc] at h1
  rw [sub_add_cancel, hc] at h2
  omega

/-- Zeros of `t - a` and `t - b` lie over different places of `F` (`a ≠ b`). -/
theorem pRing_ne_of_ne (hX : NPVar X k f) (F : PencilField f) {t : X.functionField}
    (htF : t ∈ F)
    (ht : letI := functionFieldAlgebra f; t ∉ Set.range (algebraMap k X.functionField))
    {a b : k} (hab : a ≠ b) {ya yb : CodimOne X}
    (hya : letI := functionFieldAlgebra f; 0 < X.ord (t - algebraMap k X.functionField a) ya.1)
    (hyb : letI := functionFieldAlgebra f; 0 < X.ord (t - algebraMap k X.functionField b) yb.1) :
    pRing f F ya.1 ≠ pRing f F yb.1 := by
  letI := functionFieldAlgebra f
  intro heq
  haveI := dvr_stalk hX yb
  have hga : t - algebraMap k X.functionField a ≠ 0 := by
    intro h; exact ht ⟨a, (sub_eq_zero.mp h).symm⟩
  have hgb : t - algebraMap k X.functionField b ≠ 0 := by
    intro h; exact ht ⟨b, (sub_eq_zero.mp h).symm⟩
  have hgaF : t - algebraMap k X.functionField a ∈ F := F.sub_mem htF (F.algebraMap_mem a)
  have h1 : 0 < X.ord (t - algebraMap k X.functionField a) yb.1 :=
    (ord_pos_iff_of_pRing_eq hX F heq hgaF hga).mp hya
  have hsum : (t - algebraMap k X.functionField a) + -(t - algebraMap k X.functionField b) =
      algebraMap k X.functionField (b - a) := by
    rw [map_sub]; ring
  have hne : algebraMap k X.functionField (b - a) ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap k X.functionField).injective, sub_ne_zero]
    exact fun h => hab h.symm
  have h2 := Scheme.ord_add (x := yb.1) (f := t - algebraMap k X.functionField a)
    (g := -(t - algebraMap k X.functionField b)) (by rw [hsum]; exact hne)
  rw [hsum, ord_algebraMap_k hX, ord_neg' hgb] at h2
  omega

/-- The total `L`-degree of the pole part of `t`. -/
def poleDeg (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f] (d : ℕ)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (t : X.functionField) : ℤ :=
  ∑ᶠ y : CodimOne X, max 0 (- X.ord t y.1) * degree k f d L y

theorem degree_le_poleDeg (hX : NPVar X k f) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) {t : X.functionField}
    (ht : letI := functionFieldAlgebra f; t ∉ Set.range (algebraMap k X.functionField)) (a : k)
    {y0 : CodimOne X}
    (hy0 : letI := functionFieldAlgebra f; 0 < X.ord (t - algebraMap k X.functionField a) y0.1) :
    degree k f d L y0 ≤ poleDeg k f d L t := by
  letI := functionFieldAlgebra f
  haveI : CompactSpace X := compactSpace_of_npVar hX
  set g := t - algebraMap k X.functionField a with hgdef
  have hg : g ≠ 0 := by
    intro h; exact ht ⟨a, (sub_eq_zero.mp h).symm⟩
  have hdeg : ∀ y, 0 < degree k f d L y := fun y => degree_pos hX d hdX L hL y
  have hS : {y : CodimOne X | X.ord g y.1 ≠ 0}.Finite :=
    IsPrincipal.finite_support (D := fun y => X.ord g y.1) ⟨g, hg, fun _ => rfl⟩
  let P : CodimOne X → ℤ := fun y => max (X.ord g y.1) 0 * degree k f d L y
  let Q : CodimOne X → ℤ := fun y => max (- X.ord g y.1) 0 * degree k f d L y
  have hPQ : ∀ y, X.ord g y.1 * degree k f d L y = P y - Q y := by
    intro y
    simp only [P, Q]
    rcases le_total (X.ord g y.1) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by omega)]; ring
    · rw [max_eq_left h, max_eq_right (by omega)]; ring
  have hPs : (Function.support P).Finite := hS.subset fun y hy => by
    intro h; apply hy; simp [P, h]
  have hQs : (Function.support Q).Finite := hS.subset fun y hy => by
    intro h; apply hy; simp [Q, h]
  have hsum := sum_ord_mul_degree_eq_zero hX d hdX L g
  simp only [hPQ] at hsum
  rw [finsum_sub_distrib hPs hQs, sub_eq_zero] at hsum
  have hQeq : ∑ᶠ y, Q y = poleDeg k f d L t := by
    unfold poleDeg
    refine finsum_congr fun y => ?_
    simp only [Q]
    rw [max_comm, hgdef, ← neg_ord_sub_const hX ht a y, max_comm]
  have hPnn : ∀ y, 0 ≤ P y := fun y => mul_nonneg (le_max_right _ _) (hdeg y).le
  have hsingle := single_le_finsum y0 hPs hPnn
  have hP0 : degree k f d L y0 ≤ P y0 := by
    simp only [P]
    rw [max_eq_left hy0.le]
    have := hdeg y0
    nlinarith
  rw [← hQeq, ← hsum]
  exact hP0.trans hsingle

end KLOS.Pcore

end
