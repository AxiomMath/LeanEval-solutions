module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabUnif
public import CFSG.ClassicalInvolution.ModelFacts.ClassicalIsFundamentalSpinBridge
public import CFSG.ClassicalInvolution.SL2Facts

/-!
# Stability of `longSL2` ranges (node `om_lf_spinstab`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open scoped MatrixGroups
open CFSG.LieType.Universal.Spin

variable {K : Type} [Field K]

/-- **Stability of the range of an `SL₂`-homomorphism.** -/
theorem stab_range_of_roots {G P : Type} [Group G] [Finite G] [Group P] (π : G →* P)
    (hker : π.ker ≤ Subgroup.center G) (D : MulAut P) (φ : MulAut G)
    (hφ : ∀ x, π (φ x) = D (π x)) (f : SL(2, K) →* G) (hperf : Group.IsPerfect SL(2, K))
    (hup : ∀ c : K, ∃ y ∈ f.range, D (π (f (upperSL2 c))) = π y)
    (hlo : ∀ c : K, ∃ y ∈ f.range, D (π (f (lowerSL2 c))) = π y) :
    ∀ x, x ∈ f.range ↔ φ x ∈ f.range := by
  have hB : ⁅f.range, f.range⁆ = f.range := by
    have h1 : ⁅(⊤ : Subgroup SL(2, K)), ⊤⁆ = ⊤ := hperf.commutator_eq_top
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, h1]
  have hmem : ∀ A : SL(2, K), D (π (f A)) ∈ f.range.map π := by
    have := CFSG.ClassicalInvolution.Models.OrthogonalPairs.Frame.sl2_apply_mem
      ((D : P →* P).comp (π.comp f)) (f.range.map π) (fun c => ?_) (fun c => ?_)
    · exact this
    · rw [← CFSG.ClassicalInvolution.ModelFacts.coe_upperSL2_eq_transvection]
      obtain ⟨y, hy, e⟩ := hup c
      exact Subgroup.mem_map.2 ⟨y, hy, e.symm⟩
    · rw [← CFSG.ClassicalInvolution.ModelFacts.coe_lowerSL2_eq_transvection]
      obtain ⟨y, hy, e⟩ := hlo c
      exact Subgroup.mem_map.2 ⟨y, hy, e.symm⟩
  refine mem_iff_of_perfect π hker f.range hB φ ?_
  rintro _ ⟨A, rfl⟩
  obtain ⟨y, hy, hy2⟩ := Subgroup.mem_map.1 (hmem A)
  exact ⟨y, hy, by rw [hφ, hy2]⟩

/-- **Image of the range of an `SL₂`-homomorphism lies in the range of another one.** -/
theorem map_range_le_of_roots {G P : Type} [Group G] [Group P] (π : G →* P)
    (hker : π.ker ≤ Subgroup.center G) (D : MulAut P) (φ : MulAut G)
    (hφ : ∀ x, π (φ x) = D (π x)) (f f' : SL(2, K) →* G) (hperf : Group.IsPerfect SL(2, K))
    (hup : ∀ c : K, ∃ y ∈ f'.range, D (π (f (upperSL2 c))) = π y)
    (hlo : ∀ c : K, ∃ y ∈ f'.range, D (π (f (lowerSL2 c))) = π y) :
    ∀ x ∈ f.range, φ x ∈ f'.range := by
  have hB : ⁅f.range, f.range⁆ = f.range := by
    have h1 : ⁅(⊤ : Subgroup SL(2, K)), ⊤⁆ = ⊤ := hperf.commutator_eq_top
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, h1]
  have hmem : ∀ A : SL(2, K), D (π (f A)) ∈ f'.range.map π := by
    have := CFSG.ClassicalInvolution.Models.OrthogonalPairs.Frame.sl2_apply_mem
      ((D : P →* P).comp (π.comp f)) (f'.range.map π) (fun c => ?_) (fun c => ?_)
    · exact this
    · rw [← CFSG.ClassicalInvolution.ModelFacts.coe_upperSL2_eq_transvection]
      obtain ⟨y, hy, e⟩ := hup c
      exact Subgroup.mem_map.2 ⟨y, hy, e.symm⟩
    · rw [← CFSG.ClassicalInvolution.ModelFacts.coe_lowerSL2_eq_transvection]
      obtain ⟨y, hy, e⟩ := hlo c
      exact Subgroup.mem_map.2 ⟨y, hy, e.symm⟩
  refine map_le_of_perfect π hker f.range f'.range hB φ ?_
  rintro _ ⟨A, rfl⟩
  obtain ⟨y, hy, hy2⟩ := Subgroup.mem_map.1 (hmem A)
  exact ⟨y, hy, by rw [hφ, hy2]⟩

end NikolovSegal.Quasisimple.LargeField.O
