module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.VariantDim

set_option maxSynthPendingDepth 3

/-!
# The variant fundamental theorem of definable projective geometry (KLOS Theorem 2.2.1)
-/

@[expose] public noncomputable section

universe u v

open Module

namespace KLOS

section Bij

variable {k₁ k₂ : Type*} {V₁ V₂ : Type*} [Field k₁] [Field k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
  [FiniteDimensional k₁ V₁] [FiniteDimensional k₂ V₂]

/-- An injective semilinear map over a field isomorphism between spaces of equal finite dimension is
bijective. -/
theorem Variant.bijective_of_injective_finrank_eq (σ : k₁ ≃+* k₂)
    (ψ : V₁ →ₛₗ[(σ : k₁ →+* k₂)] V₂) (hψ : Function.Injective ψ)
    (hd : finrank k₁ V₁ = finrank k₂ V₂) (hpos : 0 < finrank k₁ V₁) : Function.Bijective ψ := by
  refine ⟨hψ, ?_⟩
  haveI : Nonempty (Fin (finrank k₁ V₁)) := ⟨⟨0, hpos⟩⟩
  let b := Module.finBasis k₁ V₁
  have hli : LinearIndependent k₂ (fun i => ψ (b i)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 : ψ (∑ j ∈ s, σ.symm (g j) • b j) = 0 := by
      rw [map_sum]
      simpa [map_smulₛₗ] using hg
    have h2 := hψ (h1.trans (map_zero ψ).symm)
    have h3 := (linearIndependent_iff'.1 b.linearIndependent) s _ h2 i hi
    simpa using h3
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hd])
  intro y
  have hy : y ∈ Submodule.span k₂ (Set.range fun i => ψ (b i)) := by rw [hspan]; trivial
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨b i, rfl⟩
  | zero => exact ⟨0, map_zero ψ⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hy; exact ⟨x' + y', map_add ψ _ _⟩
  | smul a x _ hx =>
    obtain ⟨x', rfl⟩ := hx; exact ⟨σ.symm a • x', by simp [map_smulₛₗ]⟩

end Bij

variable {k₁ k₂ : Type u} {V₁ V₂ : Type v} [Field k₁] [Field k₂] [Infinite k₁] [Infinite k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
  [FiniteDimensional k₁ V₁] [FiniteDimensional k₂ V₂]

open scoped Classical in
/-- **Variant fundamental theorem** (KLOS Theorem 2.2.1). -/
theorem variant_ftpg (h₁ : 3 ≤ finrank k₁ V₁) (h₂ : 3 ≤ finrank k₂ V₂)
    (φ : Projectivization k₁ V₁ ≃ Projectivization k₂ V₂)
    (L₁ : Set (Submodule k₁ V₁)) (hL₁ : ∀ l ∈ L₁, finrank k₁ l = 2) (hL₁o : IsOpenLines L₁)
    (hL₁ne : L₁.Nonempty) (hφ₁ : ∀ l ∈ L₁, ∃ T : Submodule k₂ V₂, φ '' projPoints l = projPoints T)
    (L₂ : Set (Submodule k₂ V₂)) (hL₂ : ∀ l ∈ L₂, finrank k₂ l = 2) (hL₂o : IsOpenLines L₂)
    (hL₂ne : L₂.Nonempty)
    (hφ₂ : ∀ l ∈ L₂, ∃ T : Submodule k₁ V₁, φ.symm '' projPoints l = projPoints T) :
    finrank k₁ V₁ = finrank k₂ V₂ ∧
    (∀ l ∈ L₁, ∃ l' : Submodule k₂ V₂, finrank k₂ l' = 2 ∧ φ '' projPoints l = projPoints l') ∧
    ∃ (σ : k₁ ≃+* k₂) (ψ : V₁ →ₛₗ[(σ : k₁ →+* k₂)] V₂), Function.Bijective ψ ∧
      ∀ (v : V₁) (hv : v ≠ 0) (hψv : ψ v ≠ 0), Projectivization.mk k₁ v hv ∈ sweep L₁ →
        φ (Projectivization.mk k₁ v hv) = Projectivization.mk k₂ (ψ v) hψv := by
  let T₁ : Submodule k₁ V₁ → Submodule k₂ V₂ := fun l =>
    if h : ∃ T : Submodule k₂ V₂, φ '' projPoints l = projPoints T then h.choose else ⊥
  have hT₁ : ∀ l ∈ L₁, φ '' projPoints l = projPoints (T₁ l) := fun l hl => by
    simp only [T₁, dif_pos (hφ₁ l hl)]; exact (hφ₁ l hl).choose_spec
  let T₂ : Submodule k₂ V₂ → Submodule k₁ V₁ := fun l =>
    if h : ∃ T : Submodule k₁ V₁, φ.symm '' projPoints l = projPoints T then h.choose else ⊥
  have hT₂ : ∀ l ∈ L₂, φ.symm '' projPoints l = projPoints (T₂ l) := fun l hl => by
    simp only [T₂, dif_pos (hφ₂ l hl)]; exact (hφ₂ l hl).choose_spec
  let C₁ : Variant.Cfg k₁ V₁ k₂ V₂ := ⟨φ, L₁, T₁, hL₁, hT₁, Variant.hcof_of_isOpenLines hL₁o⟩
  let C₂ : Variant.Cfg k₂ V₂ k₁ V₁ := ⟨φ.symm, L₂, T₂, hL₂, hT₂, Variant.hcof_of_isOpenLines hL₂o⟩
  have hext₁ : C₁.Ext := fun D s _ hY hs => Variant.exists_extension hL₁o hs hY
  have hext₂ : C₂.Ext := fun D s _ hY hs => Variant.exists_extension hL₂o hs hY
  obtain ⟨p, q, hpq⟩ := Variant.exists_goodL hL₁ hL₁ne
  obtain ⟨p', q', hpq'⟩ := Variant.exists_goodL hL₂ hL₂ne
  have i1 := Variant.Cfg.dim_ineq hext₁ hpq (by omega)
  have i2 := Variant.Cfg.dim_ineq hext₂ hpq' (by omega)
  have t1 := C₁.two_le_finrank_T hpq
  have t2 := C₂.two_le_finrank_T hpq'
  have hdim : finrank k₁ V₁ = finrank k₂ V₂ := by omega
  have hlines : ∀ l ∈ L₁, ∃ l' : Submodule k₂ V₂, finrank k₂ l' = 2 ∧
      φ '' projPoints l = projPoints l' := by
    intro l hl
    obtain ⟨a, ha, b, hb, hab⟩ := (Variant.infinite_projPoints (by rw [hL₁ l hl]) :
      (projPoints l).Infinite).nontrivial
    have hln : Variant.ln a b = l := Variant.eq_ln_of_le (hL₁ l hl) hab ha hb
    have hg : Variant.GoodL L₁ a b := ⟨hab, by rw [hln]; exact hl⟩
    have i3 := Variant.Cfg.dim_ineq hext₁ hg (by omega)
    have t3 := C₁.two_le_finrank_T hg
    rw [hln] at i3 t3
    have i3' : finrank k₁ V₁ + finrank k₂ (T₁ l) ≤ finrank k₂ V₂ + 2 := i3
    have t3' : 2 ≤ finrank k₂ (T₁ l) := t3
    exact ⟨T₁ l, by omega, hT₁ l hl⟩
  obtain ⟨σ, ψ, hψinj, hψ⟩ := definable_ftpg h₁ h₂ L₁ hL₁ hL₁o hL₁ne φ φ.injective hlines
  exact ⟨hdim, hlines, σ, ψ, Variant.bijective_of_injective_finrank_eq σ ψ hψinj hdim (by omega), hψ⟩

end KLOS

end
