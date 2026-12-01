module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.Defs

/-! # Absolutely irreducible subgroups: `orbits_le_perfectCore` (`BLUEPRINT-AbsIrr.md`; split from `CaseB.lean`) -/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- A nonabelian simple subgroup is perfect. -/
theorem olpc_simple_perfect {G : Type*} [Group G] (T : Subgroup G) [IsSimpleGroup T]
    (h : ¬ IsMulCommutative T) : ⁅T, T⁆ = T := by
  have hn : (commutator T) ≠ ⊥ := fun h' => h ((_root_.commutator_eq_bot_iff T).mp h')
  have ht : commutator T = ⊤ :=
    ((Subgroup.commutator_normal (⊤ : Subgroup T) ⊤).eq_bot_or_eq_top).resolve_left
      (by rwa [← commutator_def])
  have := congrArg (Subgroup.map T.subtype) ht
  rw [Subgroup.map_subtype_commutator] at this
  rw [Subgroup.map_top, T.range_subtype] at this
  exact this

theorem olpc_sup_perfect {G : Type*} [Group G] {N : Subgroup G} {m : ℕ} {T : Fin m → Subgroup G}
    (hT : ∀ i, T i ≤ N) (hs : ∀ i, ⁅T i, T i⁆ = T i) (hsup : (⨆ i, T i) = N) : ⁅N, N⁆ = N := by
  refine le_antisymm (Subgroup.commutator_le_self N) ?_
  have : ∀ i, T i ≤ ⁅N, N⁆ := fun i => by
    rw [← hs i]; exact Subgroup.commutator_mono (hT i) (hT i)
  exact hsup.symm.le.trans (iSup_le this)

theorem olpc_card_subgroup (F : Type) [Field F] [Fintype F] :
    Nat.card (Subgroup Fˣ) ≤ Fintype.card F - 1 := by
  classical
  have hinj : Function.Injective (fun S : Subgroup Fˣ => Nat.card S) := by
    intro S S' h
    exact (IsCyclic.subgroup_eq_iff_card_eq).mpr h
  have : Nat.card (Subgroup Fˣ) ≤ Nat.card (Finset.Icc 1 (Nat.card Fˣ)) := by
    refine Nat.card_le_card_of_injective (fun S => ⟨Nat.card S, ?_⟩) ?_
    · simp only [Finset.mem_Icc]
      exact ⟨Nat.card_pos, Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card S)⟩
    · intro S S' h
      exact hinj (congrArg Subtype.val h)
  rw [Nat.card_eq_fintype_card (α := Finset.Icc 1 (Nat.card Fˣ))] at this
  simpa [Nat.card_eq_fintype_card, Fintype.card_units] using this

variable (ι F) in
/-- scalar matrices from a subgroup of `Fˣ`. -/
def olpcSc (S : Subgroup Fˣ) : Subgroup (GL ι F) :=
  S.map (Matrix.GeneralLinearGroup.scalar ι)

theorem olpc_scalar_conj (g : GL ι F) (u : Fˣ) :
    g * Matrix.GeneralLinearGroup.scalar ι u * g⁻¹ = Matrix.GeneralLinearGroup.scalar ι u := by
  have hc : Matrix.GeneralLinearGroup.scalar ι u ∈ Subgroup.center (GL ι F) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨u, rfl⟩
  rw [Subgroup.mem_center_iff.mp hc g]; group

theorem olpcSc_conj (g : GL ι F) (S : Subgroup Fˣ) :
    (olpcSc ι F S).map (MulAut.conj g).toMonoidHom = olpcSc ι F S := by
  ext x
  simp only [Subgroup.mem_map, olpcSc]
  constructor
  · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (olpc_scalar_conj g u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Matrix.GeneralLinearGroup.scalar ι u, ⟨u, hu, rfl⟩, olpc_scalar_conj g u⟩

theorem olpc_core [Fintype F] (H : Subgroup (GL ι F)) (hH : ModScalarsSimpleProd H) :
    H = ⁅H, H⁆ ⊔ olpcSc ι F (H.comap (Matrix.GeneralLinearGroup.scalar ι)) := by
  obtain ⟨-, m, T, -, hT⟩ := hH
  have hP : ⁅modScalars H, modScalars H⁆ = modScalars H := by
    refine olpc_sup_perfect hT.le ?_ hT.sup
    intro i
    haveI := hT.simple i
    exact olpc_simple_perfect _ (hT.nonab i)
  apply le_antisymm
  · intro h hh
    have hx : projS (⊤ : Subgroup (GL ι F)) ⟨h, trivial⟩ ∈ modScalars H :=
      ⟨⟨h, trivial⟩, by simpa [Subgroup.mem_subgroupOf] using hh, rfl⟩
    rw [← hP, modScalars, ← Subgroup.map_commutator] at hx
    obtain ⟨c', hc', hcx⟩ := hx
    have hc : (c' : GL ι F) ∈ ⁅H, H⁆ := by
      have h1 := Subgroup.mem_map_of_mem (⊤ : Subgroup (GL ι F)).subtype hc'
      rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le le_top] at h1
      exact h1
    have hz := (QuotientGroup.eq (a := c') (b := ⟨h, trivial⟩)).mp hcx
    rw [Subgroup.mem_subgroupOf, CFSG.Open.StatedScalars, MonoidHom.mem_range] at hz
    obtain ⟨u, hu⟩ := hz
    have hcH : (c' : GL ι F) ∈ H := Subgroup.commutator_le_self H hc
    have : h = (c' : GL ι F) * Matrix.GeneralLinearGroup.scalar ι u := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hu
      rw [hu]; group
    rw [this]
    refine Subgroup.mul_mem_sup hc ⟨u, ?_, rfl⟩
    show Matrix.GeneralLinearGroup.scalar ι u ∈ H
    have : Matrix.GeneralLinearGroup.scalar ι u = (c' : GL ι F)⁻¹ * h := by simpa using hu
    rw [this]; exact H.mul_mem (H.inv_mem hcH) hh
  · refine sup_le (Subgroup.commutator_le_self H) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hu

/-- **Node 7 (B1).**  If the image of every `H ∈ 𝒮` modulo scalars is a product of nonabelian
simple groups, then `H = [H,H] · (H ∩ Z)` (the image is perfect), so `H` is determined by
`[H,H]` and the subgroup `H ∩ Z` of the cyclic group `Z ≅ F^×` (at most `q` choices).
Hence the `GL`-classes of `𝒮` are at most `q ·` those of `{[H,H]}`. -/
theorem orbits_le_perfectCore [Fintype F] (𝒮 : Set (Subgroup (GL ι F)))
    (h𝒮 : ∀ H ∈ 𝒮, ModScalarsSimpleProd H) (b : ℕ)
    (hb : SubgroupOrbitBound (⊤ : Subgroup (GL ι F)) ((fun H => ⁅H, H⁆) '' 𝒮) b) :
    SubgroupOrbitBound (⊤ : Subgroup (GL ι F)) 𝒮 (Fintype.card F * b) := by
  classical
  obtain ⟨R, hR, hR'⟩ := hb
  refine ⟨(fun p : Subgroup (GL ι F) × Subgroup Fˣ => p.1 ⊔ olpcSc ι F p.2) '' (R ×ˢ Set.univ), ?_, ?_⟩
  · have hfin : (R ×ˢ (Set.univ : Set (Subgroup Fˣ))).Finite := Set.toFinite _
    rw [Nat.card_coe_set_eq] at hR ⊢
    refine (Set.ncard_image_le hfin).trans ?_
    rw [Set.ncard_prod, Set.ncard_univ, mul_comm (Fintype.card F)]
    exact Nat.mul_le_mul hR ((olpc_card_subgroup F).trans (Nat.sub_le _ _))
  · intro Y hY
    obtain ⟨r, hr, g, hg, e⟩ := hR' _ ⟨Y, hY, rfl⟩
    refine ⟨r ⊔ olpcSc ι F (Y.comap (Matrix.GeneralLinearGroup.scalar ι)), ⟨(r, _), ⟨hr, trivial⟩, rfl⟩, g, hg, ?_⟩
    have hY' := olpc_core Y (h𝒮 Y hY)
    rw [Subgroup.map_sup, e, olpcSc_conj]
    exact hY'.symm

end NikolovSegal.MS.Forms.AbsIrr
