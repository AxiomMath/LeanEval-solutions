module

public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.StepT
public import LeanEval.Ore.Sporadic.M3B.MatBridge
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBCQ

/-!
# M-3B P15: Step T for the Monster

`stepT_index`: `2⁹ ∣ [C(tbw) : H0] - 1`. It needs three inputs:
* `ker ρ = Q` (P11);
* `2¹⁴ ∣ |H0|` (P9/P11);
* `FixUnique` for involutions of `H0` whose `ρ`-fixed space does not have dimension 8 (P14).

The 2-subgroup `R` of `H0` of order `2¹⁴` meets `Q` trivially, so `ρ` is faithful on it. `R` acts by
`v ↦ ρ(r) v` on `𝔽₃¹²` and preserves the form with matrix `tbM⁻¹`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned Module UPure

/-- Dimension of the fixed space of `A` acting on column vectors. -/
noncomputable def mfix (A : GL (Fin 12) (ZMod 3)) : ℕ :=
  finrank K (fixS (Matrix.GeneralLinearGroup.toLin A : (Fin 12 → K) →ₗ[K] (Fin 12 → K)))

theorem tbMi_antisymm : (rowsMat 3 12 tbMiRows).transpose = -rowsMat 3 12 tbMiRows := by
  decide +kernel

theorem tbMi_mul : rowsMat 3 12 tbMiRows * tbM = 1 := by decide +kernel

theorem tbMi_nondeg : NondegOn (matForm (rowsMat 3 12 tbMiRows)) ⊤ := matForm_nondeg tbMi_mul

theorem orderOf_dvd_of_QQ {g : Gmat} (hg : g ∈ QQ) : orderOf g ∣ 3 ^ 13 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have := Subgroup.orderOf_dvd_natCard QQ hg
  rwa [card_QQ] at this

theorem H0_le_C : H0 ≤ Subgroup.centralizer {tbw} := inf_le_right

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000 in
/-- **Step T** (P15). -/
theorem stepT_index (hker : rhoH0.ker = QQ.subgroupOf H0) (h2 : 2 ^ 14 ∣ Nat.card H0)
    (htype : ∀ g : H0, orderOf g = 2 → mfix (rhoH0 g) ≠ 8 →
      ∀ a ∈ Subgroup.centralizer {tbw}, a⁻¹ * (g : Gmat) * a ∈ H0 → a ∈ H0) :
    2 ^ 9 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set C := Subgroup.centralizer ({tbw} : Set Gmat) with hC
  obtain ⟨R0, hR0⟩ := Sylow.exists_subgroup_card_pow_prime 2 h2
  set R : Subgroup C := (R0.map H0.subtype).subgroupOf C with hR
  have memH0 : ∀ r : R, ((r : C) : Gmat) ∈ H0 := by
    rintro ⟨r, hr⟩
    obtain ⟨g, -, hg⟩ := Subgroup.mem_subgroupOf.mp hr
    rw [← hg]; exact g.2
  have hRH : R ≤ H0.subgroupOf C := fun r hr => Subgroup.mem_subgroupOf.mpr (memH0 ⟨r, hr⟩)
  have hRk : Nat.card R = 2 ^ 14 := by
    rw [hR, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (by
      rintro _ ⟨g, -, rfl⟩; exact H0_le_C g.2)).toEquiv,
      Subgroup.card_map_of_injective H0.subtype_injective, hR0]
  obtain ⟨ψ, hψv⟩ : ∃ ψ : R →* H0, ∀ r, ((ψ r : H0) : Gmat) = ((r : C) : Gmat) :=
    ⟨MonoidHom.mk' (fun r => ⟨r, memH0 r⟩) (fun _ _ => rfl), fun _ => rfl⟩
  have hψ : Function.Injective ψ := fun a b h => by
    have h' : ((ψ a : H0) : Gmat) = ψ b := by rw [h]
    rw [hψv, hψv] at h'
    exact Subtype.ext (Subtype.ext h')
  let ρ : R →* (Module.End K (Fin 12 → K))ˣ :=
    (Matrix.GeneralLinearGroup.toLin : GL (Fin 12) K ≃* _).toMonoidHom.comp (rhoH0.comp ψ)
  have hρ : Function.Injective ρ := by
    refine (injective_iff_map_eq_one ρ).mpr fun r hr => ?_
    have h1 : rhoH0 (ψ r) = 1 :=
      (Matrix.GeneralLinearGroup.toLin : GL (Fin 12) K ≃* _).injective (by simpa [ρ] using hr)
    have hq : ((ψ r : H0) : Gmat) ∈ QQ := by
      have : ψ r ∈ rhoH0.ker := h1
      rw [hker] at this; exact this
    have hRm : ((r : C) : Gmat) ∈ R0.map H0.subtype := Subgroup.mem_subgroupOf.mp r.2
    have o1 : orderOf ((r : C) : Gmat) ∣ 2 ^ 14 := by
      have := Subgroup.orderOf_dvd_natCard _ hRm
      rwa [Subgroup.card_map_of_injective H0.subtype_injective, hR0] at this
    have o2 : orderOf ((r : C) : Gmat) ∣ 3 ^ 13 := by
      rw [← hψv]; exact orderOf_dvd_of_QQ hq
    have hcop : Nat.Coprime (2 ^ 14) (3 ^ 13) := Nat.Coprime.pow 14 13 (by norm_num)
    have h1' := (Nat.coprime_self _).mp
      (Nat.Coprime.coprime_dvd_left o1 (Nat.Coprime.coprime_dvd_right o2 hcop))
    exact Subtype.ext (Subtype.ext (orderOf_eq_one_iff.mp h1'))
  have hpres : ∀ r, Pres (matForm (rowsMat 3 12 tbMiRows))
      (ρ r : (Fin 12 → K) →ₗ[K] (Fin 12 → K)) :=
    fun r => matForm_pres tbM_mul_inv (rhoH0 (ψ r)) (rhoH0_mult _)
  refine two_pow_nine_dvd (V := Fin 12 → K) (B := matForm (rowsMat 3 12 tbMiRows))
    (H0.subgroupOf C) R hRH hRk ρ hρ (matForm_alt tbMi_antisymm) tbMi_nondeg
    (Module.finrank_fin_fun K) hpres ?_
  intro r hr2 h8
  unfold FixUnique
  intro a ha
  have o : orderOf (ψ r) = 2 := by rw [orderOf_injective ψ hψ r]; exact hr2
  have h8' : mfix (rhoH0 (ψ r)) ≠ 8 := h8
  have ha' : (a : Gmat)⁻¹ * ((ψ r : H0) : Gmat) * a ∈ H0 := by
    rw [hψv]
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using ha
  exact Subgroup.mem_subgroupOf.mpr (htype (ψ r) o h8' a a.2 ha')

end CFSG.LeanEval.Ore.M3B
