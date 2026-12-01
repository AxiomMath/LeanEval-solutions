module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilFibreClass
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilNeron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankGeo
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankA

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The rows of the multiplicity matrix, and `neron_rel_ker` (8.5.12, kernel statement)

* `PencilData.fibre_class` (**leaf**): the fibre relation at the level of `Cl(V)`:
  `μ [b] = Σ eᵢ [cᵢ]` (the divisor of `s_{u₁}` is linearly equivalent to that of `s₀`), with the same
  `μ, e` as in the multiplicity identity at every `u ≠ u₁`.
* `PencilData.rows_trivial`: a combination `Σ mⱼ [Bⱼ]` whose multiplicity rows cancel at all base
  points of `C_u` is killed by `μ` (for `badDiv = ∅`).
* `neron_rel_ker`: the same infinite set `N` as `neron_rel` also satisfies `KerStmt`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.SheafOfModules

universe u

namespace KLOS.Lsim.Dense

attribute [local instance] schemePicardGroupAddCommGroup

section

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  {gS : S ⟶ Spec (.of K)} {W : Type u}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {c : Option W → CodimOne S}

/-- **Leaf (fibre relation in `Cl(V)`).**  There are `μ > 0` and `e : Option W → ℕ` (the order of
`s_{u₁}` along `b`, resp. of `s₀` along `D_i`) with `μ [b] = Σ eᵢ [cᵢ]` in `Cl(V)` (the divisors of the
two sections of `L` are linearly equivalent), and with the multiplicity identity
`μ·i_y(b, C_u) = Σ eᵢ·i_y(cᵢ, C_u)` at every base point `y` of every member `C_u`, `u ≠ u₁`
(this is `fibre_relation`, whose `μ, e` are these). -/
theorem PencilData.fibre_class [Fintype W] [IsNoetherian S] (hS : NPVar S K gS)
    (P : PencilData gS L s₀ s₁ c)
    [IsIntegral P.V.toScheme] [IsLocallyNoetherian P.V.toScheme] :
    ∃ (μ : ℕ) (e : Option W → ℕ), 0 < μ ∧
      μ • divClassV P.V P.b = ∑ i, e i • divClassV P.V (c i) ∧
      ∀ u (hu : u ∈ P.G), u ≠ P.u₁ → ∀ y : KLOS.pencilMember L s₀ s₁ u gS,
        memι gS L s₀ s₁ u y ∈ Set.range P.p →
          μ * (intersMult (memι gS L s₀ s₁ u) y P.b.1).toNat =
            ∑ i, e i * (intersMult (memι gS L s₀ s₁ u) y (c i).1).toNat :=
  P.fibre_class_aux hS

/-- **(G5, algebra of the rows.)**  If `μ [b] = Σ eᵢ [cᵢ]` in `Cl(V)` with the multiplicity identity
at the base points of `C_u`, and the combination `Σ mⱼ [Bⱼ]` has vanishing rows
`Σⱼ mⱼ i_{p_q}(Bⱼ, C_u) = 0` at all base points, then `μ·Σ mⱼ [Bⱼ] = 0` (private base points
force `μ m_{cᵢ} = - eᵢ m_b`). -/
theorem PencilData.rows_trivial [Fintype W] (hS : NPVar S K gS) [IsNoetherian S]
    (P : PencilData gS L s₀ s₁ c) (hbad : P.badDiv = ∅)
    [IsIntegral P.V.toScheme] [IsLocallyNoetherian P.V.toScheme] (u : K) (hu : u ∈ P.G)
    (hne : u ≠ P.u₁) (μ : ℕ) (e : Option W → ℕ) (hμ : 0 < μ)
    (hcls : μ • divClassV P.V P.b = ∑ i, e i • divClassV P.V (c i))
    (hfib : ∀ y : KLOS.pencilMember L s₀ s₁ u gS,
        memι gS L s₀ s₁ u y ∈ Set.range P.p →
          μ * (intersMult (memι gS L s₀ s₁ u) y P.b.1).toNat =
            ∑ i, e i * (intersMult (memι gS L s₀ s₁ u) y (c i).1).toNat)
    (pu : Fin P.r → CodimOne (KLOS.pencilMember L s₀ s₁ u gS))
    (hpu : ∀ i, memι gS L s₀ s₁ u (pu i).1 = P.p i)
    (m : Fin (Fintype.card P.Idx) → ℤ)
    (hm : ∀ i, ∑ j, m j * ((intersMult (memι gS L s₀ s₁ u) (pu i).1 (P.BF j).1).toNat : ℤ) = 0) :
    ∃ k : ℕ, 0 < k ∧ k • ∑ j, m j • divClassV P.V (P.BF j) = 0 := by
  classical
  haveI := (P.hG u hu).1
  haveI := (P.hG u hu).2.1
  haveI := (P.hG u hu).2.2.1
  haveI : IsNormal S := KLOS.isNormal_of_isNormalScheme hS.normal
  haveI : IsProper gS := hS.isProper
  haveI : CompactSpace S := (quasiCompact_iff_compactSpace gS).mp inferInstance
  haveI : CompactSpace (KLOS.pencilMember L s₀ s₁ u gS) :=
    (memι gS L s₀ s₁ u).isClosedEmbedding.compactSpace
  have hu0 : u ≠ 0 := fun h => P.zero_notMem (h ▸ hu)
  set ι := memι gS L s₀ s₁ u with hιdef
  have hCV := (P.hG u hu).2.2.2
  have hnot : ∀ i, ¬ Set.range ι ⊆ closure {(c i).1} := fun i =>
    Rk.not_range_subset P u hu 0 hu0 _ (by
      rw [pencilSec_zero, P.zero_eq]
      exact Set.subset_iUnion (fun i => closure {(c i).1}) i)
  haveI hemp : IsEmpty ↥P.badDiv := ⟨fun y => Finset.eq_empty_iff_forall_notMem.1 hbad y.1 y.2⟩
  let e' := Fintype.equivFin P.Idx
  let mm : P.Idx → ℤ := fun x => m (e' x)
  let M : Fin P.r → Option (Option W) → ℕ :=
    fun q o => (intersMult ι (pu q).1 (P.B (Sum.inl o)).1).toNat
  have hrow : ∀ q, mm (Sum.inl none) * (M q none : ℤ) +
      ∑ i, mm (Sum.inl (some i)) * (M q (some i) : ℤ) = 0 := by
    intro q
    have h := hm q
    rw [← Equiv.sum_comp e', Fintype.sum_sum_type] at h
    have h0 : ∑ y : ↥P.badDiv, mm (Sum.inr y) *
        ((intersMult ι (pu q).1 (P.BF (e' (Sum.inr y))).1).toNat : ℤ) = 0 :=
      Finset.sum_eq_zero fun y _ => (hemp.false y).elim
    simp only [mm]
    rw [Fintype.sum_option] at h
    simp only [PencilData.BF, Equiv.symm_apply_apply, e'] at h h0
    rw [h0, add_zero, Fintype.sum_option] at h
    simpa [M] using h
  have hMzero : ∀ q i'', P.p q ∉ closure {(c i'').1} → M q (some i'') = 0 := by
    intro q i'' h
    have : ¬ (c i'').1 ⤳ ι (pu q).1 := by
      rw [specializes_iff_mem_closure, hpu]; exact h
    simp [M, PencilData.B, intersMult_eq_zero_of_not_specializes ι _ _ this]
  have hMpos : ∀ q i'', P.p q ∈ closure {(c i'').1} → 1 ≤ M q (some i'') := by
    intro q i'' h
    have hsp : (c i'').1 ⤳ ι (pu q).1 := by
      rw [specializes_iff_mem_closure, hpu]; exact h
    exact (intersMult_pos_X P.V P.hV ι hCV (c i'') (hnot i'') (pu q) hsp).2
  have hclaim : ∀ i'', (μ : ℤ) * mm (Sum.inl (some i'')) = - (e i'' : ℤ) * mm (Sum.inl none) := by
    intro i''
    obtain ⟨q, hq1, hq2⟩ := P.private_pt i''
    have hr := hrow q
    rw [Finset.sum_eq_single i'' (fun i' _ hi' => by rw [hMzero q i' (hq2 i' hi')]; simp)
      (by simp)] at hr
    have hf := hfib (pu q).1 ⟨q, (hpu q).symm⟩
    rw [Finset.sum_eq_single i'' (fun i' _ hi' => by
        have := hMzero q i' (hq2 i' hi'); simp only [M, PencilData.B] at this
        rw [this, mul_zero]) (by simp)] at hf
    have hf' : (μ : ℤ) * (M q none : ℤ) = (e i'' : ℤ) * (M q (some i'') : ℤ) := by exact_mod_cast hf
    have hpos : (M q (some i'') : ℤ) ≠ 0 := by
      have := hMpos q i'' hq1; positivity
    refine mul_right_cancel₀ hpos ?_
    linear_combination (μ : ℤ) * hr - mm (Sum.inl none) * hf'
  refine ⟨μ, hμ, ?_⟩
  have hsum : ∑ j, m j • divClassV P.V (P.BF j) =
      mm (Sum.inl none) • divClassV P.V P.b +
        ∑ i, mm (Sum.inl (some i)) • divClassV P.V (c i) := by
    rw [← Equiv.sum_comp e', Fintype.sum_sum_type]
    have h0 : ∑ y : ↥P.badDiv, m (e' (Sum.inr y)) • divClassV P.V (P.BF (e' (Sum.inr y))) = 0 :=
      Finset.sum_eq_zero fun y _ => (hemp.false y).elim
    simp only [PencilData.BF, Equiv.symm_apply_apply, e'] at h0 ⊢
    rw [h0, add_zero, Fintype.sum_option]
    rfl
  rw [hsum, ← natCast_zsmul, smul_add, smul_comm (μ : ℤ) (mm (Sum.inl none)), natCast_zsmul, hcls,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← natCast_zsmul _ (e i), smul_smul, smul_smul, ← add_smul]
  have := hclaim i
  rw [show mm (Sum.inl none) * (e i : ℤ) + (μ : ℤ) * mm (Sum.inl (some i)) = 0 by linarith,
    zero_smul]

/-- **Leaf (8.4.7 + the kernel statement of 8.5.12).**  Same as `neron_rel`, with the same infinite
set `N` (here `N` avoids `u₁`) also satisfying `KerStmt`: `ker (Cl(S) → Pic(C_u))` is torsion.  From
`relations_and_ker_of_ntd` (`Pic(T_U) → Pic(C_u)` injective mod torsion on `N`, and
`Pic(T_U) = Cl(T)/⟨B_j^T⟩`) and the algebra of the rows (`rows_trivial`, G5). -/
theorem neron_rel_ker [Fintype W] (hS : NPVar S K gS) (hdim : topologicalKrullDim S = 2)
    (P : PencilData gS L s₀ s₁ c) (hbad : P.badDiv = ∅) :
    ∃ N : Set K, N.Infinite ∧ ∀ u ∈ N, ∃ hu : u ∈ P.G,
      haveI := (P.hG u hu).1
      haveI := (P.hG u hu).2.1
      RelStmt P.V P.BF P.p (memι gS L s₀ s₁ u) (P.hG u hu).2.2.2 ∧
        KerStmt P.V (memι gS L s₀ s₁ u) (P.hG u hu).2.2.2 := by
  haveI : IsNoetherian S := KLOS.isNoetherian_of_isProjectiveHom hS.proj
  haveI := (P.V_instances).1
  haveI := (P.V_instances).2.1
  haveI := (P.V_instances).2.2
  obtain ⟨N₀, hN, hN'⟩ := KLOS.Lsim.relations_and_ker_of_ntd hS hdim L s₀ s₁ P.r P.p P.p_inj
    P.p_closed P.base_eq P.V P.hV P.G P.G_cofinite P.hG
    (Fin (Fintype.card P.Idx)) P.BF P.hBsub P.hBcomp P.hBirr
  obtain ⟨μ, e, hμ, hcls, hfibA⟩ := P.fibre_class hS
  refine ⟨N₀ \ {P.u₁}, hN.diff (Set.finite_singleton _), fun u hu => ?_⟩
  obtain ⟨hu0, hu1⟩ := hu
  have hne : u ≠ P.u₁ := fun h => hu1 h
  obtain ⟨hu', hrel, hker⟩ := hN' u hu0
  refine ⟨hu', hrel, ?_⟩
  haveI := (P.hG u hu').1
  haveI := (P.hG u hu').2.1
  intro y hy
  obtain ⟨pu, hpu⟩ := P.exists_labelling u hu'
  obtain ⟨n, hn, m, hm, hmy⟩ := hker pu hpu y hy
  obtain ⟨k, hk, h0⟩ := P.rows_trivial hS hbad u hu' hne μ e hμ hcls (hfibA u hu' hne) pu hpu m hm
  refine ⟨k * n, Nat.mul_pos hk hn, ?_⟩
  apply picardToWeilDivisorClassGroup_injective P.V.toScheme
  have h1 : picardToWeilDivisorClassGroup P.V.toScheme (n • y) = ∑ j, m j • divClassV P.V (P.BF j) :=
    (map_nsmul (picardToWeilDivisorClassGroup P.V.toScheme) n y).trans
      ((natCast_zsmul _ n).symm.trans hmy)
  rw [mul_smul]
  exact ((map_nsmul (picardToWeilDivisorClassGroup P.V.toScheme) k (n • y)).trans
    ((congrArg (fun z => k • z) h1).trans h0)).trans (map_zero _).symm

end

end KLOS.Lsim.Dense

end
