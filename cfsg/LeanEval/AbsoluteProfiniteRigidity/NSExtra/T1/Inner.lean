module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Collision

/-!
# T1: inner automorphisms (NS12 Prop. 4.16)

Input (deep, Liebeck–Shalev): `commCollisions S / |S|³ = ζ_S(2) → 1` over finite quasisimple `S`
(NS12 cites [LiSh2] Thm 1.1; see `Deep.lean`).

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Inner`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Prop. 4.16; Liebeck–Shalev, *Fuchsian groups, finite simple groups and representation varieties*, Invent. Math. 159 (2005), Thm. 1.1.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

open scoped commutatorElement

variable {G : Type u} [Group G]

/-- Liebeck–Shalev, combinatorial form: `commCollisions S ≤ (1 + δ) |S|³` for large quasisimple
`S` (equivalently `ζ_S(2) → 1`). -/
@[expose] def CommCollisionBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
    N ≤ Nat.card S → (commCollisions S : ℝ) ≤ (1 + δ) * (Nat.card S : ℝ) ^ 3

/-- Arithmetic core of Prop. 4.16: from `w² ≤ m K`, `K ≤ (51/50) n³`, `(7/8) n² ≤ w` get
`(3/4) n ≤ m`. -/
lemma three_quarters_of_cauchy_schwarz {n w m K : ℝ} (hn : 0 < n) (hm : 0 ≤ m)
    (hcs : w ^ 2 ≤ m * K) (hK : K ≤ (1 + 1 / 50) * n ^ 3) (hw : (1 - 1 / 8) * n ^ 2 ≤ w) :
    3 / 4 * n ≤ m := by
  by_contra h
  push Not at h
  have h1 : (49 / 64) * n ^ 4 ≤ w ^ 2 := by nlinarith [sq_nonneg n, pow_pos hn 2]
  have hn3 : 0 < n ^ 3 := pow_pos hn 3
  have h2 : m * K ≤ m * ((1 + 1 / 50) * n ^ 3) := mul_le_mul_of_nonneg_left hK hm
  have h3 : m * ((1 + 1 / 50) * n ^ 3) < 3 / 4 * n * ((1 + 1 / 50) * n ^ 3) := by
    apply mul_lt_mul_of_pos_right h; positivity
  nlinarith [pow_pos hn 4]

/-- For inner `α = conj a`, `β = conj b` over `Fin 1`, the image of `X` under `twistProd` has the
cardinality of the commutator image of a set `W` with `|W| = |X|`. -/
lemma exists_comm_image_card_eq (a b : G) (X : Set (Fin 1 → G × G)) :
    ∃ W : Set (G × G), Nat.card W = Nat.card X ∧
      Nat.card (twistProd (fun _ : Fin 1 => MulAut.conj a) (fun _ : Fin 1 => MulAut.conj b) '' X)
        = Nat.card ((fun p : G × G => ⁅p.1, p.2⁆) '' W) := by
  obtain ⟨e, t, he⟩ := twistComm_conj_eq a b
  let g : (Fin 1 → G × G) → G × G := fun x => e (x 0)
  have hg : Function.Injective g := fun x y h => by
    ext i : 1
    rw [Subsingleton.elim i 0]
    exact e.injective h
  refine ⟨g '' X, Nat.card_image_of_injective hg X, ?_⟩
  have hf : twistProd (fun _ : Fin 1 => MulAut.conj a) (fun _ : Fin 1 => MulAut.conj b)
      = (fun z : G => z * t) ∘ (fun p : G × G => ⁅p.1, p.2⁆) ∘ g := by
    funext x
    simp [twistProd, prodFin, List.ofFn_succ, g, he]
  rw [hf, Set.image_comp, Set.image_comp]
  exact Nat.card_image_of_injective (mul_left_injective t) _

/-- **NS12 Prop. 4.16** (with `λ = 3/4`): `P(Inn S; 1, 1/8)` for large quasisimple `S`.
Proof: Lemma 4.13 turns `T(X)` into a translate of `{⁅x, y⁆ : (x, y) ∈ W}`, `|W| = |X|`;
then `|[W]| ≥ |W|²/commCollisions S ≥ (7/8)²|S|/(1 + δ) ≥ (3/4)|S|` for `δ = 1/50`. -/
theorem robust_inner (hLS : CommCollisionBound.{u}) : ∃ N : ℕ,
    ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S → N ≤ Nat.card S →
      Robust (MulAut.conj (G := S)).range 1 (1 / 8) (3 / 4) := by
  obtain ⟨N, hN⟩ := hLS (1 / 50) (by norm_num)
  refine ⟨N, fun S _ _ hS hNS => ?_⟩
  intro α β hα hβ X hX
  obtain ⟨a, ha⟩ := hα 0
  obtain ⟨b, hb⟩ := hβ 0
  have hαe : α = fun _ => MulAut.conj a := funext fun i => by
    rw [Subsingleton.elim i 0]; exact ha.symm
  have hβe : β = fun _ => MulAut.conj b := funext fun i => by
    rw [Subsingleton.elim i 0]; exact hb.symm
  subst hαe hβe
  obtain ⟨W, hW, himg⟩ := exists_comm_image_card_eq a b X
  rw [himg]
  have hcard : Nat.card (Fin 1 → S × S) = Nat.card S ^ 2 := by
    simp [Nat.card_fun, Nat.card_prod, sq]
  have hpos : 0 < Nat.card S := Nat.card_pos
  apply three_quarters_of_cauchy_schwarz (n := (Nat.card S : ℝ)) (w := (Nat.card W : ℝ))
    (by exact_mod_cast hpos) (by positivity) (card_sq_le_card_commImage_mul W) (hN S hS hNS)
  rw [hW]
  rw [hcard] at hX
  simpa using hX

end NikolovSegal.KeyThm.T1
