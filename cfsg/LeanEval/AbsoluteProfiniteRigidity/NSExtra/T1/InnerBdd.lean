module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.CollisionProd

/-!
# T1: inner automorphisms, bounded version (replaces NS12 Prop. 4.16)

If `prodCommCollisions S D ≤ C |S|^(4D-1)` (i.e. `ζ_S(4D-2) ≤ C`), then by `twistProd_conj_eq`
and Cauchy–Schwarz `P(Inn S; D, ε)` holds with `λ = (1-ε)²/C`.  `CollisionBounded` (uniform over
all finite quasisimple groups) is proved from the classification in `Zeta.lean`.  In `Main.lean`
the constant `λ` is then beaten by `twistLam m = m^(-3/5)` by taking `m` large
(`exists_isQuasirandom_of_card_quot_center`).

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Inner`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Prop. 4.16 (bounded variant; our adaptation).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

/-- **Bounded inner case.** -/
theorem robust_inner_of_collisions {S : Type u} [Group S] [Finite S] {D : ℕ} (hD : 1 ≤ D)
    {C ε : ℝ} (hC0 : 0 < C) (hε : ε ≤ 1)
    (hC : (prodCommCollisions S D : ℝ) ≤ C * (Nat.card S : ℝ) ^ (4 * D - 1)) :
    Robust (MulAut.conj (G := S)).range D ε ((1 - ε) ^ 2 / C) := by
  intro α β hα hβ X hX
  choose a ha using hα
  choose b hb using hβ
  have hαe : α = fun i => MulAut.conj (a i) := funext fun i => (ha i).symm
  have hβe : β = fun i => MulAut.conj (b i) := funext fun i => (hb i).symm
  subst hαe hβe
  obtain ⟨e, t, he⟩ := twistProd_conj_eq a b
  have hf : twistProd (fun i => MulAut.conj (a i)) (fun i => MulAut.conj (b i))
      = (fun z : S => z * t) ∘ commProd ∘ e := funext he
  have himg : Nat.card (twistProd (fun i => MulAut.conj (a i)) (fun i => MulAut.conj (b i)) '' X)
      = Nat.card (commProd '' (e '' X)) := by
    rw [hf, Set.image_comp, Set.image_comp]
    exact Nat.card_image_of_injective (mul_left_injective t) _
  have hW : Nat.card (e '' X) = Nat.card X := Nat.card_image_of_injective e.injective X
  have hcard : Nat.card (Fin D → S × S) = Nat.card S ^ (2 * D) := by
    simp [Nat.card_fun, Nat.card_prod, mul_pow, two_mul, pow_add]
  have hpos : (0 : ℝ) < Nat.card S := by exact_mod_cast Nat.card_pos
  have hcs := card_sq_le_card_commProdImage_mul (e '' X)
  rw [himg, hW] at *
  rw [hcard] at hX
  push_cast at hX
  set n : ℝ := (Nat.card S : ℝ)
  set m : ℝ := (Nat.card (commProd '' (e '' X)) : ℝ)
  set x : ℝ := (Nat.card X : ℝ)
  have h1ε : 0 ≤ 1 - ε := by linarith
  have hx : (1 - ε) * n ^ (2 * D) ≤ x := hX
  have hx2 : ((1 - ε) * n ^ (2 * D)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hK := mul_le_mul_of_nonneg_left hC hm0
  have hpow : n ^ (4 * D) = n ^ (4 * D - 1) * n := by
    rw [← pow_succ]; congr 1; omega
  have hpow2 : (n ^ (2 * D)) ^ 2 = n ^ (4 * D) := by rw [← pow_mul]; congr 1; ring
  have hq : 0 < n ^ (4 * D - 1) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hC0]
  have : (1 - ε) ^ 2 * n * n ^ (4 * D - 1) ≤ m * C * n ^ (4 * D - 1) := by
    calc (1 - ε) ^ 2 * n * n ^ (4 * D - 1) = ((1 - ε) * n ^ (2 * D)) ^ 2 := by
          rw [mul_pow, hpow2, hpow]; ring
      _ ≤ x ^ 2 := hx2
      _ ≤ m * _ := hcs
      _ ≤ m * (C * n ^ (4 * D - 1)) := hK
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hq

/-- Uniformly bounded `ζ_S(4D-2)` over finite quasisimple groups (true for `D` large by
Liebeck–Shalev; here it is proved family by family in `Zeta.lean`). -/
@[expose] def CollisionBounded : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∃ C : ℝ, 0 < C ∧ ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
    (prodCommCollisions S D : ℝ) ≤ C * (Nat.card S : ℝ) ^ (4 * D - 1)

/-- The inner case for all finite quasisimple groups, with `ε = 1/2`. -/
theorem robust_inner_bdd (h : CollisionBounded.{u}) : ∃ D : ℕ, 1 ≤ D ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      Robust (MulAut.conj (G := S)).range D (1 / 2) c := by
  obtain ⟨D, hD, C, hC0, hC⟩ := h
  refine ⟨D, hD, (1 - 1 / 2) ^ 2 / C, by positivity, fun S _ _ hS => ?_⟩
  exact robust_inner_of_collisions hD hC0 (by norm_num) (hC S hS)

end NikolovSegal.KeyThm.T1
