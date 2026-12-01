module

public import LeanEval.Ore.Lie.ExcResidue.BitF4Claim
public import LeanEval.Ore.Lie.ExcResidue.BitF4Base

/-!
# F4(3): the square bit from the kernel table

`exists_conj_cell_sq_F4_of_tab`: the `F4` square bit at node `⟨2⟩`, given the finite table
`TabStmt` at the levels `2 ≤ m ≤ 11` (three layer lists per level).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley.EvenOddRadical CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.ExcSmall

variable {K : Type} [Field K]

theorem F4_height_le : ∀ γ ∈ rootFinset Tag.F4, height γ ≤ 11 := by decide +kernel

theorem Sp_F4_top {m : ℕ} (hm : 11 < m) : ∀ U ∈ Sp Tag.F4 K 1 m, U = 1 := by
  intro U hU
  refine rootSpan_ind (S := {γ | IsRoot Tag.F4 γ ∧ (m : ℝ) ≤ phiS Tag.F4 1 γ}) (fun U => U = 1)
    rfl (fun U V hU hV => by rw [hU, hV, one_mul]) (fun U hU => by rw [hU, inv_one]) ?_ U hU
  rintro γ ⟨hγ, hφ⟩ c
  exfalso
  have h1 := (phiS_one_le_iff m γ).1 hφ
  have h2 := F4_height_le γ (mem_rootFinset.2 hγ)
  omega

theorem hdegU_F4 [Finite K]
    (hTab : ∀ m : ℕ, 2 ≤ m → m ≤ 11 → ∃ L0 L1 L2 : List (Fin Tag.F4.rank → ℤ),
      L0.Nodup ∧ L1.Nodup ∧ L2.Nodup ∧
      (∀ α, α ∈ L0 ↔ IsRoot Tag.F4 α ∧ height α = m) ∧
      (∀ α, α ∈ L1 ↔ IsRoot Tag.F4 α ∧ height α = (m + 1 : ℕ)) ∧
      (∀ α, α ∈ L2 ↔ IsRoot Tag.F4 α ∧ height α = (m + 2 : ℕ)) ∧ TabStmt Tag.F4 K m L0 L1 L2)
    {U : ModGL Tag.F4 K} (hU : U ∈ posUnipotent Tag.F4 K)
    (hrad : ∀ k : Fin Tag.F4.rank, U ∈ Rad Tag.F4 K k) (hU1 : U ≠ 1) :
    ∃ Z ∈ negUnipotent Tag.F4 K, Z * U * Z⁻¹ ∈ posUnipotent Tag.F4 K ∧
      ∃ (j : Fin Tag.F4.rank) (b' : K), b' ≠ 0 ∧ Coord Tag.F4 K j (Z * U * Z⁻¹) b' := by
  have hC : ClaimC Tag.F4 K :=
    claimC_of_tab ConjBound_F4 11 (fun m hm => Sp_F4_top hm) hTab
  have hdesc := descent_gen ConjBound_F4 hC
    (fun U hU a b hab hne => pivot_of_level1_F4 hU hab hne)
  exact exists_pivot_of_Sp_gen hdesc (Sp2_of_rad_F4 hU hrad) hU1

theorem exists_conj_cell_sq_F4_of_tab [Finite K] (hK : Nat.card K = 3)
    (hTab : ∀ m : ℕ, 2 ≤ m → m ≤ 11 → ∃ L0 L1 L2 : List (Fin Tag.F4.rank → ℤ),
      L0.Nodup ∧ L1.Nodup ∧ L2.Nodup ∧
      (∀ α, α ∈ L0 ↔ IsRoot Tag.F4 α ∧ height α = m) ∧
      (∀ α, α ∈ L1 ↔ IsRoot Tag.F4 α ∧ height α = (m + 1 : ℕ)) ∧
      (∀ α, α ∈ L2 ↔ IsRoot Tag.F4 α ∧ height α = (m + 2 : ℕ)) ∧ TabStmt Tag.F4 K m L0 L1 L2)
    (e : Fin Tag.F4.rank → ℤ) (he : InvCartanRow Tag.F4 ⟨2, by decide⟩ e)
    (g : adjointGroup Tag.F4 K) (hg : g ∉ Subgroup.center (adjointGroup Tag.F4 K)) :
    ∃ (k : adjointGroup Tag.F4 K) (cm cp : Fin (nPos Tag.F4) → K) (a : Fin Tag.F4.rank → Kˣ),
      bigCellMat cm a cp =
        natMat Tag.F4 K ((k * g * k⁻¹ : adjointGroup Tag.F4 K).1 :
          Module.End K (RootModule Tag.F4 K)) ∧
      SqBit Tag.F4 K e a :=
  exists_conj_cell_sq_F4_of hK (fun hU hr hu => hdegU_F4 hTab hU hr hu) e he g hg

end CFSG.LeanEval.Ore.ExcResidue
