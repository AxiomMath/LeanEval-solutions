module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Character.Schur
public import TauCeti.RepresentationTheory.CharacterTable.Completeness

/-!
# T1: the number of `D`-tuples of commutators with a given product

`commCount D g = #{p : Fin D → G × G | commProd p = g}` is a class function on `G`, and for an
irreducible character `χ` of degree `d`, `Σ_g commCount D g · χ(g) = d (|G|/d)^(2D)`
(from `Character/Schur.lean`).  Expanding the class function in the irreducible characters gives
`commCount D g = Σ_χ (|G|^(2D-1) / χ(1)^(2D-1)) χ(g)`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), leaf `Character`.

Reference: Frobenius–Schur counting, Isaacs, *Character theory of finite groups*, Problem 3.9.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open scoped commutatorElement

universe u

variable {G : Type u} [Group G]

/-- The number of `D`-tuples of pairs whose ordered product of commutators is `g`. -/
noncomputable def commCount (G : Type u) [Group G] (D : ℕ) (g : G) : ℕ :=
  Nat.card {p : Fin D → G × G // commProd p = g}

/-- Peeling off the first commutator from `commProd`. -/
theorem commProd_succ {D : ℕ} (p : Fin (D + 1) → G × G) :
    commProd p = ⁅(p 0).1, (p 0).2⁆ * commProd (fun i : Fin D => p i.succ) := by
  unfold commProd prodFin
  rw [List.ofFn_succ, List.prod_cons]

/-- Conjugating all entries conjugates `commProd`. -/
theorem commProd_conj {D : ℕ} (h : G) (p : Fin D → G × G) :
    commProd (fun i => (h * (p i).1 * h⁻¹, h * (p i).2 * h⁻¹)) = h * commProd p * h⁻¹ := by
  induction D with
  | zero => simp [commProd, prodFin]
  | succ D ih =>
    rw [commProd_succ, commProd_succ p, ih (fun i => p i.succ)]
    simp only [commutatorElement_def]
    group

/-- `commCount G D` is a class function: it is invariant under conjugation. -/
theorem commCount_conj (D : ℕ) (g h : G) : commCount G D (h * g * h⁻¹) = commCount G D g := by
  unfold commCount
  refine Nat.card_congr
    { toFun := fun p => ⟨fun i => (h⁻¹ * (p.1 i).1 * h, h⁻¹ * (p.1 i).2 * h), ?_⟩
      invFun := fun p => ⟨fun i => (h * (p.1 i).1 * h⁻¹, h * (p.1 i).2 * h⁻¹), ?_⟩
      left_inv := fun p => by ext <;> simp [mul_assoc]
      right_inv := fun p => by ext <;> simp [mul_assoc] }
  · have := commProd_conj h⁻¹ p.1
    simp only [inv_inv] at this
    rw [this, p.2]; group
  · rw [commProd_conj, p.2]

variable [Fintype G]

/-- Summing over tuples is summing over fibres of `commProd`. -/
theorem sum_commProd_eq_sum_commCount {M : Type*} [AddCommMonoid M] (D : ℕ) (f : G → M) :
    ∑ p : Fin D → G × G, f (commProd p) = ∑ g : G, commCount G D g • f g := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ commProd (fun p => f (commProd p))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const]
  congr 1
  unfold commCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

section Characters

open TauCeti Module

/-- The `i`-th irreducible character summed against `commCount`. -/
theorem sum_commCount_mul_character (D : ℕ) (i : Fin (Nat.card (ConjClasses G))) :
    ∑ g : G, (commCount G D g : ℂ) * irreducibleCharacter ℂ i g =
      (characterDegree ℂ i : ℂ) * ((Fintype.card G : ℂ) / characterDegree ℂ i) ^ (2 * D) := by
  classical
  have hd : (finrank ℂ (Fin (characterDegree ℂ i) → ℂ) : ℂ) ≠ 0 := by
    simpa using (characterDegree_pos ℂ i).ne'
  have h := congrArg (LinearMap.trace ℂ (Fin (characterDegree ℂ i) → ℂ))
    (sum_commProd_rep (irreducibleRepresentation ℂ i) hd D)
  rw [map_sum, map_smul, LinearMap.trace_id, smul_eq_mul] at h
  simp only [finrank_fin_fun] at h
  have h2 := sum_commProd_eq_sum_commCount D (irreducibleCharacter ℂ i)
  have h3 : ∀ p : Fin D → G × G, LinearMap.trace ℂ (Fin (characterDegree ℂ i) → ℂ)
      (irreducibleRepresentation ℂ i (commProd p)) = irreducibleCharacter ℂ i (commProd p) := by
    intro p
    rw [← character_irreducibleRepresentation ℂ i]
    rfl
  simp only [h3] at h
  rw [h2] at h
  simp only [nsmul_eq_mul] at h
  rw [h, mul_comm]

/-- The pairing of `χ_i` with `commCount` (reindexed by inversion, using realness). -/
theorem sum_character_mul_commCount_inv (D : ℕ) (i : Fin (Nat.card (ConjClasses G))) :
    ∑ x : G, irreducibleCharacter ℂ i x * (commCount G D x⁻¹ : ℂ) =
      (characterDegree ℂ i : ℂ) * ((Fintype.card G : ℂ) / characterDegree ℂ i) ^ (2 * D) := by
  calc ∑ x : G, irreducibleCharacter ℂ i x * (commCount G D x⁻¹ : ℂ)
      = ∑ x : G, irreducibleCharacter ℂ i x⁻¹ * (commCount G D x : ℂ) :=
        Fintype.sum_equiv (Equiv.inv G) _ _ fun x => by simp
    _ = ∑ x : G, (starRingEnd ℂ) ((commCount G D x : ℂ) * irreducibleCharacter ℂ i x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul, conj_irreducibleCharacter, Complex.conj_natCast, mul_comm]
    _ = (starRingEnd ℂ) (∑ x : G, (commCount G D x : ℂ) * irreducibleCharacter ℂ i x) :=
        (map_sum _ _ _).symm
    _ = _ := by
        rw [sum_commCount_mul_character]
        simp [map_mul, map_pow, map_div₀]

/-- **Expansion of `commCount` in irreducible characters.** -/
theorem commCount_eq_sum_character (D : ℕ) (g : G) :
    (commCount G D g : ℂ) = ∑ i : Fin (Nat.card (ConjClasses G)),
      ((Fintype.card G : ℂ)⁻¹ * ((characterDegree ℂ i : ℂ) *
        ((Fintype.card G : ℂ) / characterDegree ℂ i) ^ (2 * D))) * irreducibleCharacter ℂ i g := by
  classical
  let f : ClassFunction ℂ G :=
    ⟨fun g => (commCount G D g : ℂ), ClassFunction.mem_iff.2 fun g h => by simp [commCount_conj]⟩
  have h := ClassFunction.apply_eq_sum_characterPairing_mul_character
    (fun i => irreducibleRepresentation ℂ i) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
    (by simp) f g
  have h2 : ∀ i : Fin (Nat.card (ConjClasses G)),
      ClassFunction.characterPairing (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i)) f
        = (Fintype.card G : ℂ)⁻¹ * ((characterDegree ℂ i : ℂ) *
          ((Fintype.card G : ℂ) / characterDegree ℂ i) ^ (2 * D)) := by
    intro i
    have hc : (Nat.card G : ℂ) = Fintype.card G := by simp [Nat.card_eq_fintype_card]
    rw [ClassFunction.characterPairing_apply, hc,
      ← sum_character_mul_commCount_inv D i]
    simp only [ClassFunction.ofCharacter_apply, character_irreducibleRepresentation]
    rfl
  simp only [h2] at h
  simpa [character_irreducibleRepresentation] using h

end Characters

end NikolovSegal.KeyThm.T1
