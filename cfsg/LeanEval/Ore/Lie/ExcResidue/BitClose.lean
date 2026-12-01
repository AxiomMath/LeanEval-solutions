module

public import LeanEval.Ore.Lie.ExcResidue.BitF4Final
public import LeanEval.Ore.Lie.ExcResidue.BitF4Transport
public import LeanEval.Ore.Lie.ExcResidue.BitFinal
public import LeanEval.Ore.Lie.ExcResidue.BitF4Tab

/-!
# The q = 3 square bit for `F4`, `E6`, `E8` (closing the legacy statement)

All pieces proved; the F4 table is `BitF4Tab.tabF4_ZMod3`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev

/-- **The F4(3) descent table** (kernel-checked in `BitF4Tab`). -/
theorem tabF4_Z3 : ∀ m : ℕ, 2 ≤ m → m ≤ 11 → ∃ L0 L1 L2 : List (Fin Tag.F4.rank → ℤ),
    L0.Nodup ∧ L1.Nodup ∧ L2.Nodup ∧
    (∀ α, α ∈ L0 ↔ IsRoot Tag.F4 α ∧ height α = m) ∧
    (∀ α, α ∈ L1 ↔ IsRoot Tag.F4 α ∧ height α = (m + 1 : ℕ)) ∧
    (∀ α, α ∈ L2 ↔ IsRoot Tag.F4 α ∧ height α = (m + 2 : ℕ)) ∧
    TabStmt Tag.F4 (ZMod 3) m L0 L1 L2 := tabF4_ZMod3

theorem tabF4 {K : Type} [Field K] [Finite K] (hK : Nat.card K = 3) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 11 → ∃ L0 L1 L2 : List (Fin Tag.F4.rank → ℤ),
    L0.Nodup ∧ L1.Nodup ∧ L2.Nodup ∧
    (∀ α, α ∈ L0 ↔ IsRoot Tag.F4 α ∧ height α = m) ∧
    (∀ α, α ∈ L1 ↔ IsRoot Tag.F4 α ∧ height α = (m + 1 : ℕ)) ∧
    (∀ α, α ∈ L2 ↔ IsRoot Tag.F4 α ∧ height α = (m + 2 : ℕ)) ∧
    TabStmt Tag.F4 K m L0 L1 L2 := by
  classical
  intro m hm2 hm11
  haveI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card, hK]
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : ZMod 3 ≃+* K := ZMod.ringEquivOfPrime K Nat.prime_three hcard
  obtain ⟨L0, L1, L2, h0, h1, h2, h3, h4, h5, hT⟩ := tabF4_Z3 m hm2 hm11
  exact ⟨L0, L1, L2, h0, h1, h2, h3, h4, h5, TabStmt.transport e.symm hT⟩

/-- Flip lemma at `q = 3`: a non-central element of `adjointGroup τ K`, `|K| = 3`, has a conjugate
in the cell with `ϖ_j(t)` a square.  For `F4` the node is `⟨2⟩` (the Levi `a`). -/
theorem exists_conj_cell_sq {τ : Tag} {K : Type} [Field K]
    (hτ : τ = .F4 ∨ τ = .E6 ∨ τ = .E8) [Finite K] (hK : Nat.card K = 3)
    (j : Fin τ.rank) (hj : τ = .F4 → (j : ℕ) = 2) (e : Fin τ.rank → ℤ) (he : InvCartanRow τ j e)
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
      bigCellMat cm a cp =
        natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) ∧
      SqBit τ K e a := by
  rcases hτ with rfl | rfl | rfl
  · have hj' : j = ⟨2, by decide⟩ := Fin.ext (hj rfl)
    subst hj'
    exact exists_conj_cell_sq_F4_of_tab hK (tabF4 hK) e he g hg
  · exact exists_conj_cell_sq_E6E8 (Or.inl rfl) hK j e he g hg
  · exact exists_conj_cell_sq_E6E8 (Or.inr rfl) hK j e he g hg

end CFSG.LeanEval.Ore.ExcResidue
