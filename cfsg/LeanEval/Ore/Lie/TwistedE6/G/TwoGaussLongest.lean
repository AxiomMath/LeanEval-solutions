module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoGaussHecke

/-!
# `R(w) ⊆ R(w₀) R(w₀)` for every Weyl element (generic datum, field-free)

Given a longest element `w₀` (hypotheses `hmax`, `hsq`, `hlen`).  Hecke-style induction, as in the
untwisted `R_sub_longest_mul_longest`.
-/

public section

namespace CFSG.LeanEval.Ore.TwoGauss

open CFSG.LieType.Universal CFSG.LieType.CurtisTits CFSG.LieType.RootSystem CFSG.LieType.Steinberg
open scoped Pointwise

variable {K : Type*} [Group K]

section Longest

variable {D : UniversalRootDatum K} {n : Fin D.rank → K} {H : Fin D.rank → Subgroup K}

set_option hygiene false in
local notation "W" => (coxeterMatrix D.isFiniteType).Group
set_option hygiene false in
local notation "cs" => (coxeterMatrix D.isFiniteType).toCoxeterSystem
set_option hygiene false in
local notation "ρ" => weylAction D.isFiniteType

variable (hct : IsCTGroupDatum cs ρ D.roots D.rootGroup n H) (hext : SteinbergExtras D n H)
include hct hext

theorem cell_up {w : W} {i : Fin D.rank} (h : (cs).length ((cs).simple i * w) = (cs).length w + 1) :
    bruhatCell hct ((cs).simple i) * bruhatCell hct w = bruhatCell hct ((cs).simple i * w) := by
  refine (cell_mul_cell_up hct hext ?_).symm
  rw [(cs).isLeftDescent_iff]; omega

theorem cell_one_mul (z : W) :
    bruhatCell hct 1 * bruhatCell hct z ⊆ bruhatCell hct z := by
  rintro _ ⟨a, ha, x, hx, rfl⟩
  rw [bruhatCell_one] at ha
  exact mul_mem_bruhatCell hct ha hx

theorem cell_sub_mul_cell (i : Fin D.rank) (v : W) :
    bruhatCell hct ((cs).simple i * v) ⊆ bruhatCell hct ((cs).simple i) * bruhatCell hct v := by
  rcases (cs).length_simple_mul v i with h | h
  · rw [← cell_up hct hext h]
  · exact cell_sub_mul_of_down hct hext (by omega)

theorem exists_simple_mul_length' {y : W} (hy : y ≠ 1) :
    ∃ i, (cs).length ((cs).simple i * y) + 1 = (cs).length y := by
  obtain ⟨i, hi⟩ := (cs).exists_leftDescent_of_ne_one hy
  refine ⟨i, ?_⟩
  rw [(cs).isLeftDescent_iff] at hi
  rcases (cs).length_simple_mul y i with h | h <;> omega

theorem cell_mul_sub_of_add : ∀ (m : ℕ) (z z' : W), (cs).length z = m →
    (cs).length (z * z') = (cs).length z + (cs).length z' →
    bruhatCell hct z * bruhatCell hct z' ⊆ bruhatCell hct (z * z') := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro z z' hz hl
  by_cases h1 : z = 1
  · subst h1
    rw [one_mul]
    exact cell_one_mul hct hext z'
  · obtain ⟨i, hi⟩ := exists_simple_mul_length' hct hext h1
    set z₀ := (cs).simple i * z with hz₀
    have hzz : z = (cs).simple i * z₀ := by rw [hz₀, (cs).simple_mul_simple_cancel_left]
    have hadd : (cs).length ((cs).simple i * z₀) = (cs).length z₀ + 1 := by
      rw [← hzz]; omega
    have hle := (cs).length_mul_le z₀ z'
    have hcases := (cs).length_simple_mul (z₀ * z') i
    have hzz' : z * z' = (cs).simple i * (z₀ * z') := by rw [hzz, mul_assoc]
    have hlen' : (cs).length ((cs).simple i * (z₀ * z')) = (cs).length z + (cs).length z' := by
      rw [← hzz']; exact hl
    have hlz : (cs).length z = (cs).length z₀ + 1 := by
      have := hadd; rwa [← hzz] at this
    have hl₀ : (cs).length (z₀ * z') = (cs).length z₀ + (cs).length z' := by omega
    have IH := ih _ (by omega) z₀ z' rfl hl₀
    have hadd2 : (cs).length ((cs).simple i * (z₀ * z')) = (cs).length (z₀ * z') + 1 := by omega
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [hzz, ← cell_up hct hext hadd] at ha
    obtain ⟨a1, ha1, a2, ha2, rfl⟩ := ha
    have h2 : a2 * b ∈ bruhatCell hct (z₀ * z') := IH (Set.mul_mem_mul ha2 hb)
    rw [hzz', ← cell_up hct hext hadd2]
    have := Set.mul_mem_mul ha1 h2
    simpa [mul_assoc] using this

variable (w0 : W) (hmax : ∀ u, (cs).length u ≤ (cs).length w0) (hsq : w0 * w0 = 1)
  (hlen : ∀ w, (cs).length w + (cs).length (w * w0) = (cs).length w0)
include hmax hsq hlen

theorem length_simple_mul_w0 (i : Fin D.rank) :
    (cs).length ((cs).simple i * w0) + 1 = (cs).length w0 := by
  rcases (cs).length_simple_mul w0 i with h | h
  · have := hmax ((cs).simple i * w0); omega
  · exact h

theorem cell_w0_sub_mul : ∀ (m : ℕ) (y : W), (cs).length y = m →
    bruhatCell hct w0 ⊆ bruhatCell hct y * bruhatCell hct w0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro y hy
  by_cases h1 : y = 1
  · subst h1
    intro x hx
    exact Set.mem_mul.2 ⟨1, by rw [bruhatCell_one]; exact one_mem _, x, hx, one_mul x⟩
  · obtain ⟨i, hi⟩ := exists_simple_mul_length' hct hext h1
    set y' := (cs).simple i * y with hy'
    have hyy : y = (cs).simple i * y' := by rw [hy', (cs).simple_mul_simple_cancel_left]
    have hadd : (cs).length ((cs).simple i * y') = (cs).length y' + 1 := by
      rw [← hyy]; omega
    have IH := ih _ (by omega) y' rfl
    intro x hx
    have hx2 := cell_sub_cell_mul_self hct hext (length_simple_mul_w0 hct hext w0 hmax hsq hlen i) hx
    obtain ⟨a, ha, x', hx', rfl⟩ := hx2
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.1 (IH hx')
    refine Set.mem_mul.2 ⟨a * c, ?_, d, hd, by group⟩
    rw [hyy, ← cell_up hct hext hadd]
    exact Set.mul_mem_mul ha hc

theorem cell_mul_w0_sub : ∀ (m : ℕ) (y : W), (cs).length y = m →
    bruhatCell hct (y * w0) ⊆ bruhatCell hct y * bruhatCell hct w0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro y hy
  by_cases h1 : y = 1
  · subst h1
    intro x hx
    rw [one_mul] at hx
    exact Set.mem_mul.2 ⟨1, by rw [bruhatCell_one]; exact one_mem _, x, hx, one_mul x⟩
  · obtain ⟨i, hi⟩ := exists_simple_mul_length' hct hext h1
    set y' := (cs).simple i * y with hy'
    have hyy : y = (cs).simple i * y' := by rw [hy', (cs).simple_mul_simple_cancel_left]
    have hadd : (cs).length ((cs).simple i * y') = (cs).length y' + 1 := by
      rw [← hyy]; omega
    have IH := ih _ (by omega) y' rfl
    intro x hx
    rw [hyy, mul_assoc] at hx
    obtain ⟨a, ha, x', hx', rfl⟩ := Set.mem_mul.1 (cell_sub_mul_cell hct hext i (y' * w0) hx)
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.1 (IH hx')
    refine Set.mem_mul.2 ⟨a * c, ?_, d, hd, by group⟩
    rw [hyy, ← cell_up hct hext hadd]
    exact Set.mul_mem_mul ha hc

theorem cell_mul_w0_sub_w0_mul (z : W) :
    bruhatCell hct z * bruhatCell hct w0 ⊆ bruhatCell hct w0 * bruhatCell hct w0 := by
  set z' := z⁻¹ * w0 with hz'
  have hzz : z * z' = w0 := by rw [hz']; group
  have hl : (cs).length (z * z') = (cs).length z + (cs).length z' := by
    have := hlen z⁻¹
    rw [(cs).length_inv, ← hz'] at this
    rw [hzz]; omega
  have h1 := cell_mul_sub_of_add hct hext _ z z' rfl hl
  rw [hzz] at h1
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have hb' := cell_w0_sub_mul hct hext w0 hmax hsq hlen _ z' rfl hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.1 hb'
  have : a * c ∈ bruhatCell hct w0 := h1 (Set.mul_mem_mul ha hc)
  simpa [mul_assoc] using Set.mul_mem_mul this hd

/-- Every Bruhat cell lies in `R w₀ * R w₀`. -/
theorem cell_sub_w0_mul_w0 (x : W) :
    bruhatCell hct x ⊆ bruhatCell hct w0 * bruhatCell hct w0 := by
  have hx : x = (x * w0) * w0 := by rw [mul_assoc, hsq, mul_one]
  intro g hg
  have h1 := cell_mul_w0_sub hct hext w0 hmax hsq hlen _ (x * w0) rfl (hx ▸ hg)
  exact cell_mul_w0_sub_w0_mul hct hext w0 hmax hsq hlen _ h1

end Longest

end CFSG.LeanEval.Ore.TwoGauss
