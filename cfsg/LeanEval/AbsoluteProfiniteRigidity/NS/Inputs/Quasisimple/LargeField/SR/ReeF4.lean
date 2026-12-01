module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Sl2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Sz
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Bridge
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.Sl2Cover
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.Suz
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.Transport

/-!
# Node `lf-SR-ReeF4`: large-field `AutCover` for `²F₄(2^{2m+1})`

`²F₄ = ∏ (29 sets)`, each a conjugate of `SL₂(K)`- or `Sz(K)`-image (`f4_decomp`); both rank-one
images are `StdCover`ed by 30 field automorphisms (`sr_sl2_stdCover`, `sr_sz_stdCover_univ`
transported along `ι`); aut-form `af_reeF4_std_form`; bridge `sr_f4_bridge`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open Pointwise TauCeti NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.AutForm
  CFSG.Blueprint CFSG.LieType.Ree CFSG.SignalizerFunctorTheorem.NearModels.Suzuki

theorem altL_mem {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
    (R : J4 → Subgroup (ReeTag.F4.reeGamma K a)) :
    ∀ (m : ℕ) (s : J4) (T : Set (ReeTag.F4.reeGamma K a)), T ∈ altL R s m → ∃ i, T = R i
  | 0, s, T, h => by simp [altL] at h
  | m + 1, s, T, h => by
    rw [show altL R s (m + 1) = (R s : Set _) :: altL R s.rev m from rfl, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨s, rfl⟩
    · exact altL_mem R m s.rev T h

theorem altL_length {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
    (R : J4 → Subgroup (ReeTag.F4.reeGamma K a)) : ∀ (m : ℕ) (s : J4), (altL R s m).length = m
  | 0, s => rfl
  | m + 1, s => by
    rw [show altL R s (m + 1) = (R s : Set _) :: altL R s.rev m from rfl, List.length_cons,
      altL_length R m s.rev]

theorem sr_f4_stdCover_univ {a : ℕ} (ha : 1 ≤ a) {K : Type} [Field K] [Finite K]
    [CharP K ReeTag.F4.prime] (hK : Nat.card K = 2 ^ (2 * a + 1)) (h6 : 2 * (2 + 1) < Nat.card K) :
    StdCover (Set.univ : Set (ReeTag.F4.reeGamma K a))
      (Set.range (ReeTag.F4.reeGammaFieldAut K a)) ((8 + 2 + 9 + 8 + 2) * 30) := by
  obtain ⟨ι0, hι0, hF0⟩ := f4_sl2_hom_pf (a := a) (K := K) ha hK
  obtain ⟨ι1, hι1, hF1⟩ := f4_sz_hom_pf (a := a) (K := K) ha hK
  have hc0 : ∀ γ ∈ Set.range (ReeTag.F4.reeGammaFieldAut K a), ∃ γ' ∈ Set.range (sl2Field (K := K)),
      ∀ x, ι0 (γ' x) = γ (ι0 x) := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨sl2Field σ, ⟨σ, rfl⟩, hι0 σ⟩
  have hc1 : ∀ γ ∈ Set.range (ReeTag.F4.reeGammaFieldAut K a),
      ∃ γ' ∈ Set.range (szFieldAut a K), ∀ x, ι1 (γ' x) = γ (ι1 x) := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨szFieldAut a K σ, ⟨σ, rfl⟩, hι1 σ⟩
  have s0 : StdCover ((ι0.range : Subgroup _) : Set (ReeTag.F4.reeGamma K a))
      (Set.range (ReeTag.F4.reeGammaFieldAut K a)) 30 := by
    have := sr_stdCover_of_hom ι0 hc0 (sr_sl2_stdCover h6)
    rw [Set.image_univ] at this
    exact StdCover.mono_len (by simpa using this) (by norm_num)
  have s1 : StdCover ((ι1.range : Subgroup _) : Set (ReeTag.F4.reeGamma K a))
      (Set.range (ReeTag.F4.reeGammaFieldAut K a)) 30 := by
    have := sr_stdCover_of_hom ι1 hc1 (sr_sz_stdCover_univ hK (by omega))
    rw [Set.image_univ] at this
    exact StdCover.mono_len (by simpa using this) (by norm_num)
  have hR : ∀ i : Fin 2, StdCover ((![ι0.range, ι1.range] i : Subgroup _) :
      Set (ReeTag.F4.reeGamma K a)) (Set.range (ReeTag.F4.reeGammaFieldAut K a)) 30 := by
    intro i
    fin_cases i
    · exact s0
    · exact s1
  obtain ⟨g, j, hg⟩ := f4_decomp hK ι0.range ι1.range hF0 hF1
  have hU : ∀ T ∈ List.ofFn (fun k : Fin 8 => MulAut.conj (g k) ''
      (((![ι0.range, ι1.range] : Fin 2 → Subgroup _) (j k) : Subgroup _) :
        Set (ReeTag.F4.reeGamma K a))),
      StdCover T (Set.range (ReeTag.F4.reeGammaFieldAut K a)) 30 := by
    intro T hT
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hT
    exact (hR (j k)).conj (g k)
  have hTl : ∀ T ∈ [((ι0.range : Subgroup _) : Set (ReeTag.F4.reeGamma K a)),
      ((ι1.range : Subgroup _) : Set (ReeTag.F4.reeGamma K a))],
      StdCover T (Set.range (ReeTag.F4.reeGammaFieldAut K a)) 30 := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact s0
    · exact s1
  have hN : ∀ T ∈ altL (fun j : J4 => if j.val = 0 then ι0.range else ι1.range)
      ⟨0, by decide⟩ 9, StdCover T (Set.range (ReeTag.F4.reeGammaFieldAut K a)) 30 := by
    intro T hT
    obtain ⟨i, rfl⟩ := altL_mem _ _ _ T hT
    by_cases hi : i.val = 0
    · simp only [hi, if_true]
      exact s0
    · simp only [hi, if_false]
      exact s1
  have hall : ∀ T ∈ F4List ι0.range ι1.range g j,
      StdCover T (Set.range (ReeTag.F4.reeGammaFieldAut K a)) 30 := by
    intro T hT
    unfold F4List at hT
    rcases List.mem_append.1 hT with hT | hT
    · rcases List.mem_append.1 hT with hT | hT
      · rcases List.mem_append.1 hT with hT | hT
        · rcases List.mem_append.1 hT with hT | hT
          · exact hU T hT
          · exact hTl T hT
        · exact hN T hT
      · exact hU T hT
    · exact hTl T hT
  have hstd := stdCover_lp (L := 30) _ hall
  have hlen : (F4List ι0.range ι1.range g j).length = 8 + 2 + 9 + 8 + 2 := by
    simp [F4List, altL_length]
  rw [hlen] at hstd
  exact hstd.mono_set fun x _ => hg x

theorem sr_f4_stdForm {a : ℕ} (ha : 1 ≤ a) {K : Type} [Field K] [Finite K]
    [CharP K ReeTag.F4.prime] (hK : Nat.card K = 2 ^ (2 * a + 1))
    (β : MulAut (ReeTag.F4.reeGamma K a)) :
    ∃ g : ReeTag.F4.reeGamma K a, ∃ γ ∈ Set.range (ReeTag.F4.reeGammaFieldAut K a),
      β = MulAut.conj g * γ := by
  obtain ⟨γ, hγ, g, hg⟩ := af_reeF4_std_form a ha K hK β
  exact ⟨g, γ, hγ, hg⟩

/-- (`lf-SR-ReeF4`) -/
theorem sr_ReeF4_autCover : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex, (∃ m, d.1 = .reeF4 m) →
    K₀ < d.fieldOrder → AutCover d.Group M := by
  refine ⟨6, (8 + 2 + 9 + 8 + 2) * 30, fun d hd hK => ?_⟩
  obtain ⟨a, K, _, _, _, ha, hKa, hcard, ⟨e⟩⟩ := sr_f4_bridge d hd
  have h6 : 2 * (2 + 1) < Nat.card K := by omega
  exact AutCover.of_mulEquiv e
    (autCover_of_stdCover (fun β => sr_f4_stdForm ha hKa β) (sr_f4_stdCover_univ ha hKa h6))

end NikolovSegal.Quasisimple.LargeField.SR
