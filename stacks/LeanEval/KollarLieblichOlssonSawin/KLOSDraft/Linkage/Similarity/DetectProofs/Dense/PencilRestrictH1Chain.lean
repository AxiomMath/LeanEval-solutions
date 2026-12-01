module

public import StacksFrontier.Homology.DerivedIndexing.Basic

set_option maxSynthPendingDepth 3

/-!
# The cohomological induction of the Koszul filtration (abstract form)

`chain_vanishing`: if `J_i ⊗ A^m ↪ A^m ↠ Q_i ⊗ A^m` and
`J_i ⊗ A^m ↪ J_{i+1} ⊗ A^m ↠ Q_i ⊗ A^{m - m'_i}` are short exact, `J_0 = 0`, and the middle term
`A^m` has no `H^j` for `1 ≤ j ≤ c + 1`, `m ≥ N`, then `J_i ⊗ A^m` has no `H^j`
for `1 ≤ j ≤ c + 1 - i` and `m ≥ N + m'_0 + ⋯ + m'_{i-1}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KLOS.Lsim.Dense

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

theorem chain_vanishing (c N : ℕ) (m' : ℕ → ℕ)
    (U : ℕ → C) (J : ℕ → ℕ → C) (Q : ℕ → ℕ → C)
    (hU : ∀ m, N ≤ m → ∀ j, 1 ≤ j → j ≤ c + 1 → IsZero ((F.rightDerived j).obj (U m)))
    (hJ0 : ∀ m, IsZero (J 0 m))
    (S2 : ∀ i, i < c → ∀ m, ∃ S : ShortComplex C, S.ShortExact ∧
      Nonempty (S.X₁ ≅ J i m) ∧ Nonempty (S.X₂ ≅ U m) ∧ Nonempty (S.X₃ ≅ Q i m))
    (S1 : ∀ i, i < c → ∀ m, m' i ≤ m → ∃ S : ShortComplex C, S.ShortExact ∧
      Nonempty (S.X₁ ≅ J i m) ∧ Nonempty (S.X₂ ≅ J (i + 1) m) ∧
        Nonempty (S.X₃ ≅ Q i (m - m' i))) :
    ∀ i, i ≤ c → ∀ m, N + ∑ l ∈ Finset.range i, m' l ≤ m → ∀ j, 1 ≤ j → j + i ≤ c + 1 →
      IsZero ((F.rightDerived j).obj (J i m)) := by
  intro i
  induction i with
  | zero =>
    intro _ m _ j _ _
    have : (F.rightDerived j).Additive :=
      (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F).additive j
    exact Functor.map_isZero _ (hJ0 m)
  | succ i ih =>
    intro hi m hm j hj hji
    have hm' : m' i ≤ m := by
      have : m' i ≤ ∑ l ∈ Finset.range (i + 1), m' l :=
        Finset.single_le_sum (f := m') (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      omega
    have hm2 : N + ∑ l ∈ Finset.range i, m' l ≤ m - m' i := by
      rw [Finset.sum_range_succ] at hm; omega
    have hm3 : N + ∑ l ∈ Finset.range i, m' l ≤ m := by
      rw [Finset.sum_range_succ] at hm; omega
    -- vanishing of H^j on the quotient `Q i (m - m' i)`
    have hQ : IsZero ((F.rightDerived j).obj (Q i (m - m' i))) := by
      obtain ⟨S, hS, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := S2 i (by omega) (m - m' i)
      have h2 : IsZero ((F.rightDerived j).obj S.X₂) :=
        (hU _ (by omega) j hj (by omega)).of_iso
          ((F.rightDerived j).mapIso e2)
      have h1 : IsZero ((F.rightDerived (j + 1)).obj S.X₁) :=
        (ih (by omega) (m - m' i) hm2 (j + 1) (by omega) (by omega)).of_iso
          ((F.rightDerived (j + 1)).mapIso e1)
      have := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F).exact_δ₁ hS j
        |>.isZero_X₂ (h2.eq_of_src _ _) (h1.eq_of_tgt _ _)
      exact this.of_iso ((F.rightDerived j).mapIso e3).symm
    obtain ⟨S, hS, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := S1 i (by omega) m hm'
    have h1 : IsZero ((F.rightDerived j).obj S.X₁) :=
      (ih (by omega) m hm3 j hj (by omega)).of_iso ((F.rightDerived j).mapIso e1)
    have h3 : IsZero ((F.rightDerived j).obj S.X₃) := hQ.of_iso ((F.rightDerived j).mapIso e3)
    have := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F).exact_map hS j
      |>.isZero_X₂ (h1.eq_of_src _ _) (h3.eq_of_tgt _ _)
    exact this.of_iso ((F.rightDerived j).mapIso e2).symm


/-- Higher derived functors of a finite biproduct vanish if they vanish on each summand. -/
theorem isZero_rightDerived_biproduct [HasFiniteBiproducts C] {ι : Type} [Fintype ι]
    (f : ι → C) (j : ℕ)
    (h : ∀ i, IsZero ((F.rightDerived j).obj (f i))) :
    IsZero ((F.rightDerived j).obj (⨁ f)) := by
  have : (F.rightDerived j).Additive :=
    (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F).additive j
  refine IsZero.of_iso ?_ ((F.rightDerived j).mapBiproduct f)
  rw [IsZero.iff_id_eq_zero]
  ext a b
  exact (h b).eq_of_src _ _

/-- Downward induction along the sequences `0 → Z_{p+1} → P_p → Z_p → 0`, `1 ≤ p ≤ c`. -/
theorem chain_vanishing_down (c M : ℕ)
    (Z : ℕ → ℕ → C) (P : ℕ → ℕ → C)
    (hZ : ∀ m, IsZero (Z (c + 1) m))
    (hP : ∀ p, 1 ≤ p → p ≤ c → ∀ m, M ≤ m → ∀ j, 1 ≤ j → IsZero ((F.rightDerived j).obj (P p m)))
    (S : ∀ p, 1 ≤ p → p ≤ c → ∀ m, M ≤ m → ∃ S : ShortComplex C, S.ShortExact ∧
      Nonempty (S.X₁ ≅ Z (p + 1) m) ∧ Nonempty (S.X₂ ≅ P p m) ∧ Nonempty (S.X₃ ≅ Z p m)) :
    ∀ p, 1 ≤ p → p ≤ c + 1 → ∀ m, M ≤ m → ∀ j, 1 ≤ j → IsZero ((F.rightDerived j).obj (Z p m)) := by
  have key : ∀ k, k ≤ c → ∀ m, M ≤ m → ∀ j, 1 ≤ j →
      IsZero ((F.rightDerived j).obj (Z (c + 1 - k) m)) := by
    intro k
    induction k with
    | zero =>
      intro _ m _ j _
      have : (F.rightDerived j).Additive :=
        (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F).additive j
      exact Functor.map_isZero _ (hZ m)
    | succ k ih =>
      intro hk m hm j hj
      have hp : c + 1 - (k + 1) + 1 = c + 1 - k := by omega
      obtain ⟨S, hS, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := S (c + 1 - (k + 1)) (by omega) (by omega) m hm
      have h1 : IsZero ((F.rightDerived (j + 1)).obj S.X₁) :=
        (hp ▸ ih (by omega) m hm (j + 1) (by omega) : IsZero ((F.rightDerived (j + 1)).obj
          (Z (c + 1 - (k + 1) + 1) m))).of_iso ((F.rightDerived (j + 1)).mapIso e1)
      have h2 : IsZero ((F.rightDerived j).obj S.X₂) :=
        (hP _ (by omega) (by omega) m hm j hj).of_iso ((F.rightDerived j).mapIso e2)
      have := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F).exact_δ₁ hS j
        |>.isZero_X₂ (h2.eq_of_src _ _) (h1.eq_of_tgt _ _)
      exact this.of_iso ((F.rightDerived j).mapIso e3).symm
  intro p hp1 hp2 m hm j hj
  have := key (c + 1 - p) (by omega) m hm j hj
  have e : c + 1 - (c + 1 - p) = p := by omega
  rwa [e] at this

end

end KLOS.Lsim.Dense

end
