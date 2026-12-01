module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Key

set_option maxSynthPendingDepth 3

/-!
# N2.6: `dim Z₂ = 1` (Krull + Chevalley + density + rigidity)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Topology

universe u

namespace KLOS.Chow.MinimalFamily

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {d : ℕ} (m : MinimalFamily f d)

theorem dim_Z₂_le_one (hX : NPVar X k f) [IsProper f]
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) : topologicalKrullDim m.Z₂ ≤ 1 := by
  obtain ⟨i, hi⟩ := m.infinite.nonempty
  set p := pullback.snd f m.fam.g with hp
  set χ := pullback.fst f m.fam.g with hχ
  have hvi : m.fam.v i ∈ m.V := m.v_mem_V hi
  obtain ⟨T, hT, hTc, hvT, hTsub, hdimT⟩ := KLOS.Chow.N2.krull_divisor hX m.gP χ m.fst_comp
    m.V_isIrreducible m.V_isClosed (m.chi_dense hX hdX) hvi i (m.fam.fst_v i (m.subset hi))
  have hTV : T ⊆ m.V := fun t ht => (hTsub ht).1
  have hTi : ∀ t ∈ T, χ t ∈ closure {i.1} := fun t ht => (hTsub ht).2
  have hiB : χ (m.fam.v i) ∉ m.B := by
    rw [m.fam.fst_v i (m.subset hi)]
    intro h
    have := m.isCodimTwo.2 _ h
    have h1 : coheight i.1 = 1 := i.2
    rw [h1] at this
    exact absurd this (by norm_num)
  have hne := m.not_dense_image hi hT hTc hTV hTi hvT hiB
  have hirr : IsIrreducible (closure (p '' T)) :=
    (hT.image p p.continuous.continuousOn).closure
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober hirr isClosed_closure
  have hζ' : closure (p '' T) = closure {ζ} := hζ.def.symm
  -- dimensions are finite
  obtain ⟨n, hn⟩ := KLOS.Chow.N2.dim_finite m.fam.g
    (m.V_isIrreducible.image p p.continuous.continuousOn |>.closure |> fun h => by
      rw [m.closure_image_snd_V] at h; exact h : IsIrreducible m.Z₂) (isClosed_closure : IsClosed m.Z₂)
  obtain ⟨nT, hnT⟩ := KLOS.Chow.N2.dim_finite m.gP hT hTc
  have hdimV := (m.dim_V_eq hX hdX).1
  rw [hn] at hdimV
  have hform := KLOS.Chow.N2.dim_formula m.gP m.fam.g p rfl hT hTc ζ hζ'
  -- `Z' = closure {ζ}` is a proper closed irreducible subset of `Z₂`
  have hZ'sub : closure {ζ} ⊆ m.Z₂ := by
    rw [← hζ']
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨t, ht, rfl⟩
    rw [Z₂, ← m.closure_image_snd_V]
    exact subset_closure ⟨t, hTV ht, rfl⟩
  have hZ'ne : closure {ζ} ≠ m.Z₂ := fun h => hne (hζ' ▸ h)
  have hlt := KLOS.Chow.N2.dim_lt_of_ssubset m.fam.g
    (m.V_isIrreducible.image p p.continuous.continuousOn |>.closure |> fun h => by
      rw [m.closure_image_snd_V] at h; exact h : IsIrreducible m.Z₂) isIrreducible_singleton.closure
    isClosed_closure isClosed_closure hZ'sub hZ'ne
  obtain ⟨a, ha⟩ := KLOS.Chow.N2.dim_finite m.fam.g (isIrreducible_singleton.closure : IsIrreducible (closure {ζ}))
    isClosed_closure
  have hfib0 := KLOS.Chow.N2.dim_nonneg (KLOS.Chow.N2.generic_mem_fibre p hT hTc ζ hζ')
  have hfibT : topologicalKrullDim (T ∩ p ⁻¹' {ζ} : Set (fprod f m.fam.g)) ≤ nT := by
    rw [← hnT]; exact KLOS.Chow.N2.dim_mono Set.inter_subset_left
  obtain ⟨b, hb⟩ := KLOS.Chow.N2.exists_nat_of_nonneg_le hfib0 hfibT
  rw [ha, hb, hnT] at hform
  rw [ha, hn] at hlt
  have hlt' : a < n := by exact_mod_cast hlt
  rw [hnT, hdimV] at hdimT
  have hnTab : nT = a + b := by exact_mod_cast hform
  by_cases hζz : ζ = m.fam.z i
  · -- `T ⊆ closure {v i}`, so `dim T ≤ d`
    have hTsub' : T ⊆ closure {m.fam.v i} := by
      intro t ht
      rw [← m.V_inter_fibre hi]
      refine ⟨hTV ht, ?_⟩
      have : p t ∈ closure {ζ} := hζ' ▸ subset_closure ⟨t, ht, rfl⟩
      rw [hζz, (m.fam.isClosed_z i (m.subset hi)).closure_eq] at this
      exact this
    have h1 := KLOS.Chow.N2.dim_mono hTsub'
    rw [hnT, m.dim_closure_v hX hdX (m.subset hi)] at h1
    have h2 : nT ≤ d := by exact_mod_cast h1
    have h3 : n + d ≤ nT + 1 := by exact_mod_cast hdimT
    have : n ≤ 1 := by omega
    show topologicalKrullDim m.Z₂ ≤ 1
    rw [hn]; exact_mod_cast this
  · -- rigidity: the generic fibre has dimension `< d`
    have hrig : ¬ (d : WithBot ℕ∞) ≤ topologicalKrullDim (T ∩ p ⁻¹' {ζ} : Set (fprod f m.fam.g)) := by
      intro hle
      apply hζz
      refine m.fam.rigid i (m.subset hi) ζ (hle.trans (KLOS.Chow.N2.dim_mono ?_))
      rintro t ⟨htT, htζ⟩
      exact ⟨⟨m.V_subset_W (hTV htT), htζ⟩, hTi t htT⟩
    rw [hb] at hrig
    have hbd : b < d := by
      by_contra h; exact hrig (by exact_mod_cast not_lt.1 h)
    have h3 : n + d ≤ nT + 1 := by exact_mod_cast hdimT
    omega

theorem dim_Z₂_eq_one' (hX : NPVar X k f) [IsProper f]
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) : topologicalKrullDim m.Z₂ = 1 :=
  le_antisymm (m.dim_Z₂_le_one hX hdX) (m.dim_V_eq hX hdX).2

end KLOS.Chow.MinimalFamily

end
