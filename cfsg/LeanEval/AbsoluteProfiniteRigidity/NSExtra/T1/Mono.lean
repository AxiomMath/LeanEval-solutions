module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs

/-!
# T1: monotonicity and blocks (NS12 Prop. 4.3)

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Mono`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Prop. 4.3.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

variable {S : Type u} [Group S]

/-- Weakening `ε` and `lam`. -/
theorem RobustAt.mono {D : ℕ} {α β : Fin D → MulAut S} {ε ε' lam lam' : ℝ}
    (h : RobustAt α β ε lam) (hε : ε' ≤ ε) (hlam : lam' ≤ lam) : RobustAt α β ε' lam' := by
  intro X hX
  refine le_trans ?_ (h X (le_trans ?_ hX))
  · exact mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- The twisted product of an appended tuple is the product of the two twisted products. -/
theorem twistProd_append {D₁ D₂ : ℕ} (α₁ β₁ : Fin D₁ → MulAut S) (α₂ β₂ : Fin D₂ → MulAut S)
    (p : Fin D₁ → S × S) (q : Fin D₂ → S × S) :
    twistProd (Fin.append α₁ α₂) (Fin.append β₁ β₂) (Fin.append p q) =
      twistProd α₁ β₁ p * twistProd α₂ β₂ q := by
  simp [twistProd, prodFin, List.ofFn_add, List.prod_append]

/-- Averaging: a subset of `A × B` of relative size `≥ r` has a fibre over some `q : B` of
relative size `≥ r`. -/
theorem exists_fibre_right {A B : Type*} [Finite A] [Finite B] [Nonempty B] (X : Set (A × B))
    (r : ℝ) (h : r * (Nat.card A * Nat.card B : ℕ) ≤ Nat.card X) :
    ∃ q : B, r * Nat.card A ≤ Nat.card {p : A | (p, q) ∈ X} := by
  classical
  have := Fintype.ofFinite B
  by_contra hcon
  push Not at hcon
  have e : X ≃ Σ q : B, {p : A | (p, q) ∈ X} :=
    { toFun := fun x => ⟨x.1.2, ⟨x.1.1, by simpa using x.2⟩⟩
      invFun := fun y => ⟨(y.2.1, y.1), y.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hc : Nat.card X = ∑ q : B, Nat.card {p : A | (p, q) ∈ X} := by
    rw [Nat.card_congr e, Nat.card_sigma]
  have hsum : ∑ q : B, (Nat.card {p : A | (p, q) ∈ X} : ℝ) < ∑ _q : B, r * Nat.card A :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun q _ => hcon q)
  rw [hc] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hsum
  push_cast at h
  nlinarith

/-- Averaging over the other side. -/
theorem exists_fibre_left {A B : Type*} [Finite A] [Finite B] [Nonempty A] (X : Set (A × B))
    (r : ℝ) (h : r * (Nat.card A * Nat.card B : ℕ) ≤ Nat.card X) :
    ∃ p : A, r * Nat.card B ≤ Nat.card {q : B | (p, q) ∈ X} := by
  classical
  have := Fintype.ofFinite A
  by_contra hcon
  push Not at hcon
  have e : X ≃ Σ p : A, {q : B | (p, q) ∈ X} :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2, by simpa using x.2⟩⟩
      invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hc : Nat.card X = ∑ p : A, Nat.card {q : B | (p, q) ∈ X} := by
    rw [Nat.card_congr e, Nat.card_sigma]
  have hsum : ∑ p : A, (Nat.card {q : B | (p, q) ∈ X} : ℝ) < ∑ _p : A, r * Nat.card B :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun q _ => hcon q)
  rw [hc] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hsum
  push_cast at h
  nlinarith

/-- Pull a set of `(Fin (D₁ + D₂) → S × S)` back to the product of the two blocks; the density is
unchanged. -/
theorem card_preimage_appendEquiv {α : Type*} {m n : ℕ} (X : Set (Fin (m + n) → α)) :
    Nat.card (Fin.appendEquiv m n ⁻¹' X) = Nat.card X := by
  rw [← Nat.card_image_of_injective (Fin.appendEquiv m n).injective, Equiv.image_preimage]

/-- A robust first block makes the whole product robust (NS12 Prop. 4.3: fix a large fibre over
the second block; the image contains a right translate of the first block's image). -/
theorem RobustAt.append_left [Finite S] {D₁ D₂ : ℕ} {α₁ β₁ : Fin D₁ → MulAut S}
    (α₂ β₂ : Fin D₂ → MulAut S) {ε lam : ℝ} (h : RobustAt α₁ β₁ ε lam) :
    RobustAt (Fin.append α₁ α₂) (Fin.append β₁ β₂) ε lam := by
  intro X hX
  set Y : Set ((Fin D₁ → S × S) × (Fin D₂ → S × S)) := Fin.appendEquiv D₁ D₂ ⁻¹' X with hY
  have hcardAB : Nat.card (Fin (D₁ + D₂) → S × S) =
      Nat.card (Fin D₁ → S × S) * Nat.card (Fin D₂ → S × S) := by
    rw [← Nat.card_prod]; exact (Nat.card_congr (Fin.appendEquiv D₁ D₂).symm)
  obtain ⟨q, hq⟩ := exists_fibre_right Y (1 - ε) (by
    rw [← hcardAB, hY, card_preimage_appendEquiv]; exact hX)
  have h1 := h _ hq
  have hsub : (fun s => s * twistProd α₂ β₂ q) ''
      (twistProd α₁ β₁ '' {p : Fin D₁ → S × S | (p, q) ∈ Y}) ⊆
      twistProd (Fin.append α₁ α₂) (Fin.append β₁ β₂) '' X := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨Fin.append p q, hp, (twistProd_append α₁ β₁ α₂ β₂ p q)⟩
  refine h1.trans ?_
  have hc := Nat.card_image_of_injective
    (f := fun s : S => s * twistProd α₂ β₂ q) (mul_left_injective _)
    (twistProd α₁ β₁ '' {p : Fin D₁ → S × S | (p, q) ∈ Y})
  exact_mod_cast hc.symm.le.trans (Nat.card_mono (Set.toFinite _) hsub)

/-- A robust second block makes the whole product robust (left translate). -/
theorem RobustAt.append_right [Finite S] {D₁ D₂ : ℕ} (α₁ β₁ : Fin D₁ → MulAut S)
    {α₂ β₂ : Fin D₂ → MulAut S} {ε lam : ℝ} (h : RobustAt α₂ β₂ ε lam) :
    RobustAt (Fin.append α₁ α₂) (Fin.append β₁ β₂) ε lam := by
  intro X hX
  set Y : Set ((Fin D₁ → S × S) × (Fin D₂ → S × S)) := Fin.appendEquiv D₁ D₂ ⁻¹' X with hY
  have hcardAB : Nat.card (Fin (D₁ + D₂) → S × S) =
      Nat.card (Fin D₁ → S × S) * Nat.card (Fin D₂ → S × S) := by
    rw [← Nat.card_prod]; exact (Nat.card_congr (Fin.appendEquiv D₁ D₂).symm)
  obtain ⟨p, hp⟩ := exists_fibre_left Y (1 - ε) (by
    rw [← hcardAB, hY, card_preimage_appendEquiv]; exact hX)
  have h1 := h _ hp
  have hsub : (fun s => twistProd α₁ β₁ p * s) ''
      (twistProd α₂ β₂ '' {q : Fin D₂ → S × S | (p, q) ∈ Y}) ⊆
      twistProd (Fin.append α₁ α₂) (Fin.append β₁ β₂) '' X := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨Fin.append p q, hq, (twistProd_append α₁ β₁ α₂ β₂ p q)⟩
  refine h1.trans ?_
  have hc := Nat.card_image_of_injective
    (f := fun s : S => twistProd α₁ β₁ p * s) (mul_right_injective _)
    (twistProd α₂ β₂ '' {q : Fin D₂ → S × S | (p, q) ∈ Y})
  exact_mod_cast hc.symm.le.trans (Nat.card_mono (Set.toFinite _) hsub)

/-- **NS12 Prop. 4.3.** `P(Γ; D₁, ε₁)` implies `P(Γ; D, ε)` for `D₁ ≤ D`, `ε ≤ ε₁`. -/
theorem Robust.mono [Finite S] {Γ : Subgroup (MulAut S)} {D₁ D : ℕ} {ε₁ ε lam : ℝ}
    (h : Robust Γ D₁ ε₁ lam) (hD : D₁ ≤ D) (hε : ε ≤ ε₁) : Robust Γ D ε lam := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  intro α β hα hβ
  rw [← Fin.append_castAdd_natAdd (f := α), ← Fin.append_castAdd_natAdd (f := β)]
  exact ((h _ _ (fun i => hα _) (fun i => hβ _)).append_left _ _).mono hε le_rfl

/-- Weakening `lam` in `Robust`. -/
theorem Robust.mono_lam {Γ : Subgroup (MulAut S)} {D : ℕ} {ε lam lam' : ℝ}
    (h : Robust Γ D ε lam) (hlam : lam' ≤ lam) : Robust Γ D ε lam' :=
  fun α β hα hβ => (h α β hα hβ).mono le_rfl hlam

end NikolovSegal.KeyThm.T1
