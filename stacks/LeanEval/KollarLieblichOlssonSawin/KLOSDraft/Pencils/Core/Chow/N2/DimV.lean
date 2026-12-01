module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Basic

set_option maxSynthPendingDepth 3

/-!
# N2.4: `dim V = dim Z₂ + d`, `dim Z₂ ≥ 1`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.MinimalFamily

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {d : ℕ} (m : MinimalFamily f d)

/-- `dim closure {v j} = d` for `j ∈ J`. -/
theorem dim_closure_v (hX : NPVar X k f) [IsProper f]
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {j : CodimOne X} (hj : j ∈ m.J) :
    topologicalKrullDim (closure {m.fam.v j} : Set (fprod f m.fam.g)) = d := by
  apply le_antisymm
  · rw [← m.fam.fibre_eq j hj]
    exact m.fam.dim_fibre_le _
  · have h := KLOS.Chow.N2.dim_image_le m.gP f (pullback.fst f m.fam.g) m.fst_comp
      (T := closure {m.fam.v j}) isIrreducible_singleton.closure isClosed_closure j.1
      (m.closure_image_fst_closure_v j hj)
    rwa [KLOS.Chow.N2.dim_closure_codimOne hX hdX j] at h

/-- Every `v j`-closure `T'` used for upper semicontinuity. -/
theorem dim_V_eq (hX : NPVar X k f) [IsProper f] (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    topologicalKrullDim m.V = topologicalKrullDim m.Z₂ + d ∧ 1 ≤ topologicalKrullDim m.Z₂ := by
  set p := pullback.snd f m.fam.g with hp
  have hζ := m.closure_image_snd_V
  have hform := KLOS.Chow.N2.dim_formula m.gP m.fam.g p rfl m.V_isIrreducible m.V_isClosed
    (p m.ξ) hζ
  -- the generic fibre has dimension exactly `d`
  have hle : topologicalKrullDim (m.V ∩ p ⁻¹' {p m.ξ} : Set (fprod f m.fam.g)) ≤ d :=
    (KLOS.Chow.N2.dim_mono (fun x hx => ⟨m.V_subset_W hx.1, hx.2⟩ :
      m.V ∩ p ⁻¹' {p m.ξ} ⊆ m.fam.W ∩ fibreOver f m.fam.g (p m.ξ))).trans (m.fam.dim_fibre_le _)
  have hge : (d : WithBot ℕ∞) ≤ topologicalKrullDim (m.V ∩ p ⁻¹' {p m.ξ} : Set (fprod f m.fam.g)) := by
    refine KLOS.Chow.N2.dim_usc m.gP m.fam.g p rfl m.V_isIrreducible m.V_isClosed (p m.ξ) hζ
      (m.fam.v '' m.J') m.V_subset_closure_v ?_ d ?_
    · rintro _ ⟨j, hj, rfl⟩; exact m.v_mem_V hj
    · rintro _ ⟨j, hj, rfl⟩
      refine ⟨closure {m.fam.v j}, isIrreducible_singleton.closure, isClosed_closure,
        subset_closure rfl, ?_, (m.dim_closure_v hX hdX (m.subset hj)).ge⟩
      intro x hx
      refine ⟨m.closure_v_subset_V hj hx, ?_⟩
      show p x = p (m.fam.v j)
      rw [m.snd_of_mem_closure_v hj hx, m.fam.snd_v j (m.subset hj)]
  have hdeq := le_antisymm hle hge
  have hdimV : topologicalKrullDim m.V = topologicalKrullDim m.Z₂ + d :=
    hform.trans (by rw [hdeq]; rfl)
  refine ⟨hdimV, ?_⟩
  -- `dim V ≥ d + 1` since `V → X` is dominant
  have hV := KLOS.Chow.N2.dim_image_le m.gP f (pullback.fst f m.fam.g) m.fst_comp
    (T := m.V) m.V_isIrreducible m.V_isClosed (genericPoint X) (by
      rw [m.chi_dense hX hdX]
      exact ((genericPoint_spec X).def).symm)
  have hcl : (closure {genericPoint X} : Set X) = Set.univ := (genericPoint_spec X).def
  rw [hcl, KLOS.Chow.N2.dim_univ, hdX, hdimV] at hV
  by_contra hlt
  have h0 : topologicalKrullDim m.Z₂ ≤ 0 := by
    have := not_le.1 hlt
    generalize topologicalKrullDim m.Z₂ = a at this ⊢
    induction a using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe a =>
      induction a using ENat.recTopCoe with
      | top => exact absurd this (by simp)
      | coe n =>
        have : n < 1 := by exact_mod_cast this
        have : n = 0 := by omega
        subst this; simp
  have := add_le_add_left h0 (d : WithBot ℕ∞)
  have h2 : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ d := by
    calc ((d + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim m.Z₂ + d := hV
      _ ≤ 0 + d := add_le_add_left h0 _ |> fun h => by simpa [add_comm] using h
      _ = d := by simp
  have : d + 1 ≤ d := by exact_mod_cast h2
  omega

end KLOS.Chow.MinimalFamily

end
