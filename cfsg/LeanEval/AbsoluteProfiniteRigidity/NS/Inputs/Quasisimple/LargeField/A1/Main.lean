module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A1.Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import CFSG.Adapters.LinearCatalog

/-!
# Node `lf-A1-main`: `lie_autCover_A1`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.A1

open CFSG.GorensteinWalter CFSG.ComponentClassification.CatalogueSchreierLinearTwo
  CFSG.LocalAnalysis.ComponentInitial NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.A NikolovSegal.Quasisimple.LargeField.E
  NikolovSegal.Quasisimple.LargeField.AutForm

variable {K : Type} [Field K]

theorem a1_diag_mul_lower (u : Kˣ) (c : K) :
    sl2Diag K u * sl2Lower K c = sl2Lower K (((u⁻¹ : Kˣ) : K) ^ 2 * c) * sl2Diag K u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  field_simp

theorem a1_torus (sg : Bool) (lam : Kˣ) : ∃ h : PSL2 K, ∀ c : K,
    h * a1Root K sg c * h⁻¹ = a1Root K sg ((lam : K) ^ 2 * c) := by
  cases sg
  · refine ⟨pr K (sl2Diag K lam), fun c => ?_⟩
    simp only [a1Root, Bool.false_eq_true, if_false]
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    rw [mul_inv_eq_iff_eq_mul, sl2Diag_mul_upper]
  · refine ⟨pr K (sl2Diag K lam⁻¹), fun c => ?_⟩
    simp only [a1Root, if_true]
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    rw [mul_inv_eq_iff_eq_mul, a1_diag_mul_lower, inv_inv]

theorem a1_block [Finite K] (sg : Bool) (hK : 2 * (2 + 1) < Nat.card K) :
    StdCover (Set.range (a1Root K sg)) (psl2Std K) (2 + 2) := by
  intro γ hγ
  have hact := fun l : Fin (2 + 2) => a1_act (γ l) (hγ l) sg
  choose μ hμ φ hφ using hact
  obtain ⟨lam, hne, hsur⟩ := sur_a (M := 2 + 2) (c := 2) (by omega) hK φ μ hμ
    (fun _ => 2) (fun _ => ⟨by norm_num, le_rfl⟩)
  choose h hh using fun l => a1_torus (K := K) sg (Units.mk0 (lam l) (hne l))
  refine ⟨h, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨s, hs⟩ := hsur y
  refine ⟨fun l => a1Root K sg (s l), fun _ => Set.mem_univ _, ?_⟩
  have key : ∀ l, twComm (MulAut.conj (h l) * γ l) (a1Root K sg (s l)) =
      a1Root K sg (μ l * (lam l) ^ 2 * φ l (s l) - s l) := by
    intro l
    unfold twComm
    rw [MulAut.mul_apply, hφ, MulAut.conj_apply, hh, a1Root_neg, ← a1Root_add]
    congr 1
    simp only [Units.val_mk0]
    ring
  simp only [key]
  rw [a1Root_prod]
  congr 1

theorem a1_stdCover [Finite K] (hK : 2 * (2 + 1) < Nat.card K) :
    StdCover (Set.univ : Set (PSL2 K)) (psl2Std K) (4 * (2 + 2)) := by
  have h1 := StdCover.prod (𝒜 := psl2Std K) (N := 4) (L := 2 + 2)
    (fun j : Fin 4 => Set.range (a1Root K (decide (j.val % 2 = 1))))
    (fun j => a1_block _ hK)
  refine h1.mono_set ?_
  intro x _
  obtain ⟨G, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, b, c, d, hG⟩ := sl2_ULUL G
  refine ⟨![a1Root K false a, a1Root K true b, a1Root K false c, a1Root K true d], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
    · exact ⟨c, rfl⟩
    · exact ⟨d, rfl⟩
  · change pr K G = _
    rw [hG]
    simp [prodFin, List.ofFn_succ, a1Root, map_mul, mul_assoc]

theorem a1_autCover : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
    AutCover (PSL2 K) M := by
  refine ⟨6, 4 * (2 + 2), fun K _ _ hK => ?_⟩
  exact autCover_of_stdCover (fun β => by
    obtain ⟨γ, hγ, g, hg⟩ := af_psl2_std_form K β
    exact ⟨g, γ, hγ, hg⟩) (a1_stdCover hK)

open TauCeti in
theorem a1_bridge (d : ValidLieTypeIndex) (hd : ∃ q, d.1 = .A 1 q) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = d.fieldOrder ∧
      Nonempty (d.Group ≃* PSL2 K) := by
  obtain ⟨d, hv⟩ := d
  obtain ⟨q, rfl⟩ := hd
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  refine ⟨GaloisField q.p q.exponent, inferInstance, inferInstance, ?_,
    ⟨CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 q hv⟩⟩
  rw [GaloisField.card _ _ q.exponent_pos.ne']
  simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A, PrimePower.card_def]

open TauCeti in
/-- (`lf-A1`) `AutCover` for the catalogue carriers `A 1 q = PSL_2(q)` over large fields. -/
theorem lie_autCover_A1 : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex,
    (∃ q, d.1 = .A 1 q) → K₀ < d.fieldOrder → AutCover d.Group M := by
  obtain ⟨K₀, M, h⟩ := a1_autCover
  refine ⟨K₀, M, fun d hd hK => ?_⟩
  obtain ⟨K, _, _, hcard, ⟨e⟩⟩ := a1_bridge d hd
  exact AutCover.of_mulEquiv e.symm (h K (hcard ▸ hK))

end NikolovSegal.Quasisimple.LargeField.A1
