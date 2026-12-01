module

public import LeanEval.Ore.Lie.ExcResidue.BitAssembly
public import LeanEval.Ore.Lie.ExcResidue.BitTransfer

/-!
# Pivot existence at a given node (E6, E8, `q = 3`) and the square bit

`pivot_exists_E6E8` = `pivot_some` + `pivot_transfer` along the (connected) Dynkin diagram.
Single sorried input: `pivot_transfer` (BitTransfer.lean).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev

variable {τ : Tag} {K : Type} [Field K]

/-- Adjacency in the Dynkin diagram (decidable form). -/
@[expose] def adjB (τ : Tag) (m j : Fin τ.rank) : Prop :=
  m ≠ j ∧ ((Pi.single m 1 + Pi.single j 1 : Fin τ.rank → ℤ) ∈ rootFinset τ)

instance (τ : Tag) (m j : Fin τ.rank) : Decidable (adjB τ m j) := by
  unfold adjB; infer_instance

@[expose] def reachB (τ : Tag) : ℕ → Fin τ.rank → Fin τ.rank → Bool
  | 0, k, j => decide (k = j)
  | n + 1, k, j => reachB τ n k j ||
      (List.finRange τ.rank).any fun m => reachB τ n k m && decide (adjB τ m j)

theorem reachB_sound (τ : Tag) : ∀ (n : ℕ) (k j : Fin τ.rank), reachB τ n k j = true →
    Relation.ReflTransGen (adjB τ) k j := by
  intro n
  induction n with
  | zero => intro k j h; simp [reachB] at h; subst h; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro k j h
    simp only [reachB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨m, -, hm, hadj⟩
    · exact ih k j h
    · exact (ih k m hm).tail hadj

theorem connected_E6E8 (hτ : τ = .E6 ∨ τ = .E8) (k j : Fin τ.rank) :
    Relation.ReflTransGen (adjB τ) k j := by
  refine reachB_sound τ 8 k j ?_
  rcases hτ with rfl | rfl
  · revert k j; decide +kernel
  · revert k j; decide +kernel

theorem pivot_exists_E6E8 (hτ : τ = .E6 ∨ τ = .E8) [Finite K] (hK : Nat.card K = 3)
    (j : Fin τ.rank) (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    ∃ (k0 : adjointGroup τ K) (V T U : ModGL τ K), V ∈ negUnipotent τ K ∧ T ∈ torusGroup τ K ∧
      U ∈ posUnipotent τ K ∧ ((k0 * g * k0⁻¹ : adjointGroup τ K) : ModGL τ K) = V * T * U ∧
      PivotAt τ K j V U := by
  have hτ' : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8 := by
    rcases hτ with h | h <;> simp [h]
  obtain ⟨k0, V, T, U, k, hV, hT, hU, e, hpiv⟩ := pivot_some hτ' g hg
  have hU' : UnitStr τ K := unitStr_simplyLaced hτ' K
  have key : ∀ j', Relation.ReflTransGen (adjB τ) k j' →
      ∃ (k0 : adjointGroup τ K) (V T U : ModGL τ K), V ∈ negUnipotent τ K ∧ T ∈ torusGroup τ K ∧
        U ∈ posUnipotent τ K ∧ ((k0 * g * k0⁻¹ : adjointGroup τ K) : ModGL τ K) = V * T * U ∧
        PivotAt τ K j' V U := by
    intro j' hr
    induction hr with
    | refl => exact ⟨k0, V, T, U, hV, hT, hU, e, hpiv⟩
    | tail _ hadj ih =>
      obtain ⟨k1, V1, T1, U1, hV1, hT1, hU1, e1, hp1⟩ := ih
      obtain ⟨hne, hroot⟩ := hadj
      obtain ⟨kk, hkk, V2, T2, U2, hV2, hT2, hU2, e2, hp2⟩ :=
        pivot_transfer hτ hU' hK hne (mem_rootFinset.1 hroot) hV1 hT1 hU1 hp1
      refine ⟨⟨kk, hkk⟩ * k1, V2, T2, U2, hV2, hT2, hU2, ?_, hp2⟩
      have : ((⟨kk, hkk⟩ * k1 * g * (⟨kk, hkk⟩ * k1)⁻¹ : adjointGroup τ K) : ModGL τ K) =
          kk * (((k1 * g * k1⁻¹ : adjointGroup τ K)) : ModGL τ K) * kk⁻¹ := by
        simp [mul_assoc]
      rw [this, e1, e2]
  exact key j (connected_E6E8 hτ k j)

/-- **The `q = 3` square bit for E6 and E8** (modulo `pivot_transfer`). -/
theorem exists_conj_cell_sq_E6E8 (hτ : τ = .E6 ∨ τ = .E8) [Finite K] (hK : Nat.card K = 3)
    (j : Fin τ.rank) (e : Fin τ.rank → ℤ) (he : InvCartanRow τ j e)
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
      bigCellMat cm a cp =
        natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) ∧
      SqBit τ K e a := by
  obtain ⟨k0, V, T, U, hV, hT, hU, hg', hpiv⟩ := pivot_exists_E6E8 hτ hK j g hg
  exact sq_of_pivot hK he g k0 hV hT hU hg' hpiv

end CFSG.LeanEval.Ore.ExcResidue
