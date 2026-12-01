module

public import LeanEval.Ore.Lie.ExcResidue.E6ThreeNegOneZ
public import LeanEval.Ore.Lie.ExcResidue.E6ThreeCover

/-!
# E6(3): the `A = −I` datum, with the Weyl element of the highest root

For `A = −I`: `c₀ = cE6 π = τ₁ π(S₀)` (outer, fixed-point-free on both radicals),
`n = ṅ_β` (centralises `π(SL₆)`, `n τ₁ n⁻¹ = z τ₁`, `n² = z`, swaps radical and opposite radical),
`d₀ = z c₀⁻¹ = n c₀⁻¹ n⁻¹`.  Then `c₀ d₀ = z = π(−I)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.E6Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

section Pi

variable {π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3)}

/-- `x_i(−1)` as a matrix -/
@[expose] def Xa (a : Fin 5) : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) :=
  Matrix.SpecialLinearGroup.transvection
    (show a.castSucc ≠ a.succ from Fin.castSucc_lt_succ.ne) (((-1 : (ZMod 3)ˣ) : ZMod 3))

/-- `y_i(1)` as a matrix -/
@[expose] def Ya (a : Fin 5) : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) :=
  Matrix.SpecialLinearGroup.transvection
    (show a.succ ≠ a.castSucc from Fin.castSucc_lt_succ.ne')
      (-((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3))

/-- `h_i(−1)` as a matrix -/
@[expose] def Da (a : Fin 5) : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) :=
  (Xa a * Ya a * Xa a) * (Xa a * Ya a * Xa a)

theorem pi_Da
    (hx : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) =
          xUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (hy : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) =
          yUnit Tag.E6 (ZMod 3) (nodeE6 i) c) (a : Fin 5) :
    π (Da a) = torusElt Tag.E6 (ZMod 3) (nodeE6 a) (-1) := by
  have hW : π (Xa a * Ya a * Xa a) = weylElt Tag.E6 (ZMod 3) (nodeE6 a) (-1) := by
    rw [map_mul, map_mul, Xa, Ya, hx, hy]
    exact (weylElt_eq_xyx _ _).symm
  rw [Da, map_mul, hW]; rfl

theorem Da_prod : ((Da 0 * Da 2 * Da 4 : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) :
    Matrix (Fin 6) (Fin 6) (ZMod 3)) = -1 := by
  decide +kernel

theorem pi_negOne
    (hx : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) =
          xUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (hy : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) =
          yUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (A : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3))
    (hA : (A : Matrix (Fin 6) (Fin 6) (ZMod 3)) = -1) : π A = zE6 := by
  have : A = Da 0 * Da 2 * Da 4 := Subtype.ext (hA.trans Da_prod.symm)
  rw [this, map_mul, map_mul, pi_Da hx hy, pi_Da hx hy, pi_Da hx hy, torusElt_eq_rootDiagUnit,
    torusElt_eq_rootDiagUnit, torusElt_eq_rootDiagUnit, ← rootDiagUnit_mul, ← rootDiagUnit_mul,
    zE6, zA_eq_prod]
  rfl

end Pi

section Conj

variable {π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3)}

theorem pathRoot_coord1 : ∀ i k : Fin 6, i ≠ k → pathRoot nodeE6 i k ⟨1, by decide⟩ = 0 := by
  decide +kernel

/-- `ṅ_β` centralises `π(SL₆)` -/
theorem nB_conj_pi {ε : Fin 6 → Fin 6 → ℤ} (hπ : PathHomSpec nodeE6 ε π)
    (X : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) : nB * π X * nB⁻¹ = π X := by
  have hE : (MonoidHom.eqLocus ((MulAut.conj nB).toMonoidHom.comp π) π) = ⊤ := by
    refine CFSG.ClassicalGroups.SpecialLinear.eq_top_of_forall_transvection_mem _ ?_
    intro i k hik c
    change nB * π _ * nB⁻¹ = π _
    rw [hπ.2 i k hik c]
    exact nB_conj_pinnedX_levi (pathRoot_isRoot isPath_E6 hik) (pathRoot_coord1 i k hik) _
  exact (Subgroup.eq_top_iff' _).1 hE X

theorem conj_rootSpan_le {τ : Tag} {K : Type} [Field K] (g : ModGL τ K)
    (S S' : Set (Fin τ.rank → ℤ))
    (h : ∀ α ∈ S, ∀ c : K, ∃ α' ∈ S', ∃ c' : K,
      g * pinnedX τ K α c * g⁻¹ = pinnedX τ K α' c') :
    ∀ y ∈ rootSpan τ K S, g * y * g⁻¹ ∈ rootSpan τ K S' := by
  have hle : rootSpan τ K S ≤ (rootSpan τ K S').comap (MulAut.conj g).toMonoidHom := by
    refine iSup₂_le fun α hα => ?_
    rw [rootSubgroup, Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    obtain ⟨α', hα', c', e⟩ := h α hα c
    show g * pinnedX τ K α c * g⁻¹ ∈ rootSpan τ K S'
    rw [e]
    exact le_iSup₂_of_le (f := fun a (_ : a ∈ S') => rootSubgroup τ K a) α' hα'
      le_rfl (mem_rootSubgroup.2 ⟨c', rfl⟩)
  intro y hy
  exact hle hy

theorem node_ne_one (a : Fin 5) : nodeE6 a ≠ ⟨1, by decide⟩ := by
  revert a; decide

theorem eq_one_of_not_range (i : Fin Tag.E6.rank) (hi : i ∉ pathSet nodeE6) : i = ⟨1, by decide⟩ := by
  by_contra hne
  have h : ∀ i : Fin Tag.E6.rank, i ≠ ⟨1, by decide⟩ → ∃ a : Fin 5, nodeE6 a = i := by decide
  obtain ⟨a, ha⟩ := h i hne
  exact hi ⟨a, ha⟩

theorem radRoots_E6 (α : Fin Tag.E6.rank → ℤ) :
    α ∈ parabolicRadicalRoots Tag.E6 (pathSet nodeE6) ↔
      IsRoot Tag.E6 α ∧ 1 ≤ α ⟨1, by decide⟩ := by
  constructor
  · rintro ⟨⟨hr, hh⟩, hn⟩
    refine ⟨hr, ?_⟩
    have h0 := nonneg_E6 α (mem_rootFinset.2 hr) hh
    have hne : α ⟨1, by decide⟩ ≠ 0 := by
      intro h0'
      apply hn
      refine ⟨⟨hr, fun i hi => ?_⟩, hr, hh⟩
      rw [eq_one_of_not_range i hi]; exact h0'
    omega
  · rintro ⟨hr, h1⟩
    refine ⟨⟨hr, pos_height_E6 α (mem_rootFinset.2 hr) h1⟩, ?_⟩
    rintro ⟨⟨-, hz⟩, -⟩
    have := hz ⟨1, by decide⟩ (fun ⟨a, ha⟩ => node_ne_one a ha)
    omega

/-- `ṅ_β` maps the radical into the opposite radical -/
theorem nB_rad_to_opp :
    ∀ y ∈ parabolicRadical Tag.E6 (ZMod 3) (pathSet nodeE6),
      nB * y * nB⁻¹ ∈ oppRadical Tag.E6 (ZMod 3) (pathSet nodeE6) := by
  refine conj_rootSpan_le nB _ _ ?_
  intro α hα c
  obtain ⟨hr, h1⟩ := (radRoots_E6 α).1 hα
  obtain ⟨c', e⟩ := nB_conj_pinnedX_rad hr h1 c
  refine ⟨imgE6 α, ⟨isRoot_imgE6 hr, ?_⟩, c', e⟩
  rw [radRoots_E6]
  obtain ⟨-, himg, -⟩ := rad_swap_E6 α (mem_rootFinset.2 hr) h1
  refine ⟨IsRoot.neg (isRoot_imgE6 hr), ?_⟩
  show 1 ≤ (-imgE6 α) ⟨1, by decide⟩
  simp only [Pi.neg_apply, himg]
  omega

end Conj

section Datum

variable {ε : Fin 6 → Fin 6 → ℤ}
  {π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3)}

/-- The `A = −I` datum (Weyl element of the highest root). -/
theorem negOne_E6_F3 (hπ : PathHomSpec nodeE6 ε π)
    (hx : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) =
          xUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (hy : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) =
          yUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (A : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3))
    (hA : (A : Matrix (Fin 6) (Fin 6) (ZMod 3)) = -1) : CovDatum π A := by
  classical
  obtain ⟨hfR, hfO⟩ := fpf_E6_F3 hπ hx hy
  set J := pathSet nodeE6 with hJ
  have hz : π A = zE6 := pi_negOne hx hy A hA
  have hzL : zE6 ∈ parabolicLevi Tag.E6 (ZMod 3) J := hz ▸ path_hom_mem_levi isPath_E6 hπ A
  have hsL : π S0E6 ∈ parabolicLevi Tag.E6 (ZMod 3) J := path_hom_mem_levi isPath_E6 hπ S0E6
  have htL : tau1E6 ∈ parabolicLevi Tag.E6 (ZMod 3) J :=
    torusGroup_le_parabolicLevi J (by
      have : tau1E6 = torusElt Tag.E6 (ZMod 3) ⟨1, by decide⟩ (-1) :=
        (torusElt_eq_rootDiagUnit _ _).symm
      rw [this]; exact torusElt_mem_torusGroup _ _)
  have hcL : cE6 π ∈ parabolicLevi Tag.E6 (ZMod 3) J := mul_mem htL hsL
  have hNo := parabolicLevi_le_normalizer_oppRadical (τ := Tag.E6) (K := ZMod 3) J
  -- z commutes with c
  have hnS : nB * π S0E6 = π S0E6 * nB := by
    have := nB_conj_pi hπ S0E6
    rw [mul_inv_eq_iff_eq_mul] at this
    exact this
  have hzS : zE6 * π S0E6 = π S0E6 * zE6 := by
    rw [← nB_sq, mul_assoc, hnS, ← mul_assoc, hnS, mul_assoc]
  have hzc : Commute zE6 (cE6 π) := by
    show zE6 * cE6 π = cE6 π * zE6
    rw [cE6, ← mul_assoc, zE6_comm_tau1, mul_assoc, hzS, mul_assoc]
  have hnc : nB * cE6 π * nB⁻¹ = zE6 * cE6 π := by
    have : nB * (tau1E6 * π S0E6) * nB⁻¹ = (nB * tau1E6 * nB⁻¹) * (nB * π S0E6 * nB⁻¹) := by group
    rw [cE6, this, nB_tau1, nB_conj_pi hπ, mul_assoc]
  have hzinv : zE6⁻¹ = zE6 := inv_eq_of_mul_eq_one_right zE6_sq
  have hd : nB * (cE6 π)⁻¹ * nB⁻¹ = zE6 * (cE6 π)⁻¹ := by
    have : nB * (cE6 π)⁻¹ * nB⁻¹ = (nB * cE6 π * nB⁻¹)⁻¹ := by group
    rw [this, hnc, mul_inv_rev, hzinv]
    exact (hzc.inv_right.eq).symm
  have hnz : nB * zE6 = zE6 * nB := by
    rw [← nB_sq]; group
  refine ⟨cE6 π, zE6 * (cE6 π)⁻¹, ⟨nB, nB_mem⟩, hcL, mul_mem hzL (inv_mem hcL), ?_, hfO, ?_, hd⟩
  · rw [hz]
    symm
    calc cE6 π * (zE6 * (cE6 π)⁻¹) = (cE6 π * zE6) * (cE6 π)⁻¹ := by group
      _ = zE6 := by rw [← hzc.eq]; group
  · intro y hy hdy
    -- y' = nB⁻¹ y nB lies in the opposite radical
    have hzn : zE6 * nB⁻¹ = nB⁻¹ * zE6 := (Commute.inv_right (show Commute zE6 nB from hnz.symm)).eq
    have hy1 := nB_rad_to_opp y hy
    have hy' : nB⁻¹ * y * nB ∈ oppRadical Tag.E6 (ZMod 3) J := by
      have e : nB⁻¹ * y * nB = zE6⁻¹ * (nB * y * nB⁻¹) * zE6 := by
        have h1 : nB⁻¹ = zE6⁻¹ * nB := by
          rw [← nB_sq]; group
        have h2 : nB = zE6 * nB⁻¹ := by
          rw [← nB_sq]; group
        calc nB⁻¹ * y * nB = (zE6⁻¹ * nB) * y * (zE6 * nB⁻¹) := by rw [← h1, ← h2]
          _ = zE6⁻¹ * (nB * y * (zE6 * nB⁻¹)) := by group
          _ = zE6⁻¹ * (nB * y * (nB⁻¹ * zE6)) := by rw [hzn]
          _ = _ := by group
      rw [e]
      have := (Subgroup.mem_normalizer_iff.1 (hNo (inv_mem hzL)) (nB * y * nB⁻¹)).1 hy1
      simpa using this
    have h2 : cE6 π * (nB⁻¹ * y * nB) = (nB⁻¹ * y * nB) * cE6 π := by
      have h1 : (zE6 * (cE6 π)⁻¹) * y = y * (zE6 * (cE6 π)⁻¹) := hdy
      rw [← hd] at h1
      have h3 : (cE6 π)⁻¹ * (nB⁻¹ * y * nB) = (nB⁻¹ * y * nB) * (cE6 π)⁻¹ := by
        calc (cE6 π)⁻¹ * (nB⁻¹ * y * nB)
            = nB⁻¹ * ((nB * (cE6 π)⁻¹ * nB⁻¹) * y) * nB := by group
          _ = nB⁻¹ * (y * (nB * (cE6 π)⁻¹ * nB⁻¹)) * nB := by rw [h1]
          _ = _ := by group
      have := congrArg (fun w => cE6 π * w * cE6 π) h3
      simpa [mul_assoc] using this.symm
    have h4 := hfO _ hy' h2
    calc y = nB * (nB⁻¹ * y * nB) * nB⁻¹ := by group
      _ = 1 := by rw [h4]; simp

theorem hcov_E6_F3 (hπ : PathHomSpec nodeE6 ε π)
    (hx : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) =
          xUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (hy : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) =
          yUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (A : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) : CovDatum π A := by
  by_cases h : (A : Matrix (Fin 6) (Fin 6) (ZMod 3)) = -1
  · exact negOne_E6_F3 hπ hx hy A h
  · exact covDatum_of_cover hπ hx hy A h

end Datum

end CFSG.LeanEval.Ore.ExcResidue.E6Three
