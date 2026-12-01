module

public import LeanEval.Ore.Lie.ExcResidue.BitSq
public import LeanEval.Ore.Lie.ExcResidue.BitFinal

/-!
# Square bit at `q = 3` from a pivot (exceptional residue, wave 2)

If a cell element `v t u` has a nonzero simple coordinate at the node `j` (either side), then one
root conjugation `x_j(c⁻¹)` / `y_j(-b⁻¹)` multiplies the torus part by `α_j^∨(-1)`; as
`ϖ_j(α_j^∨(-1)) = -1` is a non-square in `𝔽_3`, one of the two cell conjugates has `ϖ_j(t)` a square.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

theorem sq_of_pivot_vtu [Finite K] (hK : Nat.card K = 3) {j : Fin τ.rank} {e : Fin τ.rank → ℤ}
    (he : InvCartanRow τ j e) (g k0 : adjointGroup τ K) {V T U : ModGL τ K}
    (hV : V ∈ negUnipotent τ K) (hT : T ∈ torusGroup τ K) (hU : U ∈ posUnipotent τ K)
    (hg : ((k0 * g * k0⁻¹ : adjointGroup τ K) : ModGL τ K) = V * T * U)
    (hpiv : (∃ (c : K) (n : ModGL τ K), n ∈ NegRad τ K j ∧ V = yUnit τ K j c * n ∧ c ≠ 0) ∨
      (∃ (q : ModGL τ K) (b : K), q ∈ Rad τ K j ∧ U = q * xUnit τ K j b ∧ b ≠ 0)) :
    ∃ (k : adjointGroup τ K) (v u : ModGL τ K) (a : Fin τ.rank → Kˣ), v ∈ negUnipotent τ K ∧
      u ∈ posUnipotent τ K ∧
      ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) = v * rootDiagUnit τ a * u ∧ SqBit τ K e a := by
  classical
  obtain ⟨a0, ha0⟩ := exists_rootDiagUnit_eq_of_mem_torusGroup hT
  by_cases hs : SqBit τ K e a0
  · exact ⟨k0, V, U, a0, hV, hU, by rw [← ha0, hg], hs⟩
  · have hs' := (sq_flip_alt hK he a0).resolve_left hs
    have hneg : (Units.mk0 (2 : K) (by
        rw [two_eq_neg_one hK]; exact neg_ne_zero.2 one_ne_zero) : Kˣ) = -1 :=
      Units.ext (by simpa using two_eq_neg_one hK)
    have hf : torusElt τ K j (-1 : Kˣ) = rootDiagUnit τ (fun l => (-1 : Kˣ) ^ τ.cartan j l) :=
      torusElt_eq_rootDiagUnit j (-1)
    rcases hpiv with ⟨c, n, hn, hVn, hc⟩ | ⟨q, b, hq, hUq, hb⟩
    · -- conjugate by x_j(c⁻¹)
      have hν : 1 + c⁻¹ * c ≠ 0 := by
        rw [inv_mul_cancel₀ hc, one_add_one_eq_two, two_eq_neg_one hK]
        exact neg_ne_zero.2 one_ne_zero
      obtain ⟨v', hv', u', hu', hconj⟩ := flip_conj j hν hn hT hU
      have hxA : xUnit τ K j c⁻¹ ∈ adjointGroup τ K :=
        posUnipotent_le_adjointGroup (xUnit_mem_pos j _)
      have hh : torusElt τ K j (Units.mk0 (1 + c⁻¹ * c) hν) = rootDiagUnit τ
          (fun l => (-1 : Kˣ) ^ τ.cartan j l) := by
        rw [← hf]; congr 1
        have hval : (1 + c⁻¹ * c : K) = -1 := by
          rw [inv_mul_cancel₀ hc, one_add_one_eq_two, two_eq_neg_one hK]
        exact Units.ext (by simpa using hval)
      refine ⟨⟨xUnit τ K j c⁻¹, hxA⟩ * k0, v', u', a0 * fun l => (-1 : Kˣ) ^ τ.cartan j l,
        hv', hu', ?_, hs'⟩
      rw [rootDiagUnit_mul, ← ha0, ← hh, ← hconj]
      have : ((⟨xUnit τ K j c⁻¹, hxA⟩ * k0 * g * (⟨xUnit τ K j c⁻¹, hxA⟩ * k0)⁻¹ : adjointGroup τ K) :
          ModGL τ K) = xUnit τ K j c⁻¹ * (((k0 * g * k0⁻¹ : adjointGroup τ K)) : ModGL τ K) *
            (xUnit τ K j c⁻¹)⁻¹ := by
        simp [mul_assoc]
      rw [this, hg, hVn]
    · -- conjugate by y_j(-b⁻¹)
      have hν : 1 + b * b⁻¹ ≠ 0 := by
        rw [mul_inv_cancel₀ hb, one_add_one_eq_two, two_eq_neg_one hK]
        exact neg_ne_zero.2 one_ne_zero
      obtain ⟨v', hv', u', hu', hconj⟩ := flip_conj' (c0 := b⁻¹) j hν hV hT hq
      have hyA : yUnit τ K j (-b⁻¹) ∈ adjointGroup τ K :=
        negUnipotent_le_adjointGroup (yUnit_mem_neg j _)
      have hh : torusElt τ K j (Units.mk0 (1 + b * b⁻¹) hν) = rootDiagUnit τ
          (fun l => (-1 : Kˣ) ^ τ.cartan j l) := by
        rw [← hf]; congr 1
        have hval : (1 + b * b⁻¹ : K) = -1 := by
          rw [mul_inv_cancel₀ hb, one_add_one_eq_two, two_eq_neg_one hK]
        exact Units.ext (by simpa using hval)
      refine ⟨⟨yUnit τ K j (-b⁻¹), hyA⟩ * k0, v', u', a0 * fun l => (-1 : Kˣ) ^ τ.cartan j l, hv', hu', ?_, hs'⟩
      rw [rootDiagUnit_mul, ← ha0, ← hh, ← hconj]
      have : ((⟨yUnit τ K j (-b⁻¹), hyA⟩ * k0 * g * (⟨yUnit τ K j (-b⁻¹), hyA⟩ * k0)⁻¹ :
          adjointGroup τ K) : ModGL τ K) = yUnit τ K j (-b⁻¹) *
            (((k0 * g * k0⁻¹ : adjointGroup τ K)) : ModGL τ K) * (yUnit τ K j (-b⁻¹))⁻¹ := by
        simp [mul_assoc]
      rw [this, hg, hUq]

/-- **Square bit, group form** (E6, E8; `q = 3`; modulo `pivot_transfer`): a non-central element has
a conjugate `v * rootDiagUnit a * u` with `ϖ_j(a)` a square. -/
theorem exists_conj_vtu_sq_E6E8 (hτ : τ = .E6 ∨ τ = .E8) [Finite K] (hK : Nat.card K = 3)
    (j : Fin τ.rank) (e : Fin τ.rank → ℤ) (he : InvCartanRow τ j e)
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    ∃ (k : adjointGroup τ K) (v u : ModGL τ K) (a : Fin τ.rank → Kˣ), v ∈ negUnipotent τ K ∧
      u ∈ posUnipotent τ K ∧
      ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) = v * rootDiagUnit τ a * u ∧ SqBit τ K e a := by
  obtain ⟨k0, V, T, U, hV, hT, hU, hg', hpiv⟩ := pivot_exists_E6E8 hτ hK j g hg
  exact sq_of_pivot_vtu hK he g k0 hV hT hU hg' hpiv

end CFSG.LeanEval.Ore.ExcResidue
