module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Krull

set_option maxSynthPendingDepth 3

/-!
# N2.5: no second point of `V` over `j`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Topology

universe u

namespace KLOS.Chow.MinimalFamily

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {d : ℕ} (m : MinimalFamily f d)

theorem second_point' (hX : NPVar X k f) [IsProper f]
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    ∀ j ∈ m.J', ∀ x ∈ m.V, (pullback.fst f m.fam.g) x = j.1 → x = m.fam.v j := by
  intro j hj x hxV hxj
  set p := pullback.snd f m.fam.g with hp
  set χ := pullback.fst f m.fam.g with hχ
  set T : Set (fprod f m.fam.g) := closure {x} with hTdef
  have hT : IsIrreducible T := isIrreducible_singleton.closure
  have hTc : IsClosed T := isClosed_closure
  have hxT : x ∈ T := subset_closure rfl
  have hTV : T ⊆ m.V := closure_minimal (Set.singleton_subset_iff.2 hxV) m.V_isClosed
  have hclχ : closure (χ '' T) = closure {j.1} := by
    rw [hTdef, closure_image_closure χ.continuous]; simp [hxj]
  have hTi : ∀ t ∈ T, χ t ∈ closure {j.1} := fun t ht =>
    hclχ ▸ subset_closure ⟨t, ht, rfl⟩
  have hjB : χ x ∉ m.B := by
    rw [hxj]
    intro h
    have := m.isCodimTwo.2 _ h
    have h1 : coheight j.1 = 1 := j.2
    rw [h1] at this
    exact absurd this (by norm_num)
  have hne := m.not_dense_image hj hT hTc hTV hTi hxT hjB
  have hirr : IsIrreducible (closure (p '' T)) :=
    (hT.image p p.continuous.continuousOn).closure
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober hirr isClosed_closure
  have hζ' : closure (p '' T) = closure {ζ} := hζ.def.symm
  have hZ₂irr : IsIrreducible m.Z₂ := by
    have h := (m.V_isIrreducible.image p p.continuous.continuousOn).closure
    rw [m.closure_image_snd_V] at h; exact h
  obtain ⟨nT, hnT⟩ := KLOS.Chow.N2.dim_finite m.gP hT hTc
  have hform := KLOS.Chow.N2.dim_formula m.gP m.fam.g p rfl hT hTc ζ hζ'
  have hZ'sub : closure {ζ} ⊆ m.Z₂ := by
    rw [← hζ']
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨t, ht, rfl⟩
    rw [Z₂, ← m.closure_image_snd_V]
    exact subset_closure ⟨t, hTV ht, rfl⟩
  have hZ'ne : closure {ζ} ≠ m.Z₂ := fun h => hne (hζ' ▸ h)
  have hlt := KLOS.Chow.N2.dim_lt_of_ssubset m.fam.g hZ₂irr isIrreducible_singleton.closure
    isClosed_closure isClosed_closure hZ'sub hZ'ne
  obtain ⟨a, ha⟩ := KLOS.Chow.N2.dim_finite m.fam.g
    (isIrreducible_singleton.closure : IsIrreducible (closure {ζ})) isClosed_closure
  have hfib0 := KLOS.Chow.N2.dim_nonneg (KLOS.Chow.N2.generic_mem_fibre p hT hTc ζ hζ')
  have hfibT : topologicalKrullDim (T ∩ p ⁻¹' {ζ} : Set (fprod f m.fam.g)) ≤ nT := by
    rw [← hnT]; exact KLOS.Chow.N2.dim_mono Set.inter_subset_left
  obtain ⟨b, hb⟩ := KLOS.Chow.N2.exists_nat_of_nonneg_le hfib0 hfibT
  rw [ha, hb, hnT] at hform
  have hδ := m.dim_Z₂_eq_one' hX hdX
  rw [ha, hδ] at hlt
  have ha0 : a = 0 := by
    have : a < 1 := by exact_mod_cast hlt
    omega
  have hnTab : nT = b := by
    have : (nT : WithBot ℕ∞) = ((a + b : ℕ) : WithBot ℕ∞) := by
      rw [hform]; push_cast; rfl
    have h' : nT = a + b := by exact_mod_cast this
    omega
  -- `dim T ≥ d`
  have hdT : (d : WithBot ℕ∞) ≤ nT := by
    have h := KLOS.Chow.N2.dim_image_le m.gP f χ m.fst_comp hT hTc j.1 hclχ
    rwa [KLOS.Chow.N2.dim_closure_codimOne hX hdX j, hnT] at h
  by_cases hζz : ζ = m.fam.z j
  · have hTsub' : T ⊆ closure {m.fam.v j} := by
      intro t ht
      rw [← m.V_inter_fibre hj]
      refine ⟨hTV ht, ?_⟩
      have : p t ∈ closure {ζ} := hζ' ▸ subset_closure ⟨t, ht, rfl⟩
      rw [hζz, (m.fam.isClosed_z j (m.subset hj)).closure_eq] at this
      exact this
    have hTeq : T = closure {m.fam.v j} := by
      by_contra hne'
      have := KLOS.Chow.N2.dim_lt_of_ssubset m.gP (isIrreducible_singleton.closure :
        IsIrreducible (closure {m.fam.v j})) hT isClosed_closure hTc hTsub' hne'
      rw [m.dim_closure_v hX hdX (m.subset hj), hnT] at this
      exact absurd hdT (not_le.2 this)
    exact (inseparable_iff_closure_eq.2 (hTdef.symm.trans hTeq)).eq
  · exfalso
    have hrig : ¬ (d : WithBot ℕ∞) ≤ topologicalKrullDim (T ∩ p ⁻¹' {ζ} : Set (fprod f m.fam.g)) := by
      intro hle
      apply hζz
      refine m.fam.rigid j (m.subset hj) ζ (hle.trans (KLOS.Chow.N2.dim_mono ?_))
      rintro t ⟨htT, htζ⟩
      exact ⟨⟨m.V_subset_W (hTV htT), htζ⟩, hTi t htT⟩
    rw [hb] at hrig
    have hbd : b < d := by
      by_contra h; exact hrig (by exact_mod_cast not_lt.1 h)
    have : d ≤ nT := by exact_mod_cast hdT
    omega

end KLOS.Chow.MinimalFamily

end
