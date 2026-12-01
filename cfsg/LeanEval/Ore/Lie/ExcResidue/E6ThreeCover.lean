module

public import LeanEval.Ore.Lie.ExcResidue.E6ThreeBridge
public import LeanEval.Ore.Lie.ExcResidue.E6ThreeFpf
public import LeanEval.Ore.Lie.ExcResidue.MatCover.SingerCover3_6
public import LeanEval.Ore.Lie.ExcResidue.WeylFlipOdd
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpf

/-!
# E6(3): from the matrix-level cover to the per-`A` datum of `rg_outer_mem_commutatorSet`

Source (spike 94263063): `g = diag(1) ⊕ Comp(x⁵ − x + 1) ∈ GL₆(𝔽₃)`, `det g = -1`, `g = d S₀` with
`d = diag(1,1,1,-1,-1,-1)`, `S₀ ∈ SL₆(𝔽₃)`.  The outer Levi element is `c = τ₁ π(S₀)`.
Sorried inputs (each a separate piece):
* `cov_E6_F3_SL`: matrix cover `A = P g P⁻¹ · Q g⁻¹ Q⁻¹` for `A ≠ -I`, in the `SL₆` form obtained from
  the `GL₆` form with `P' = P g^{e}`;
* `fpf_E6_F3`: fixed-point-freeness of `c` on both radicals (rootmodel);
* `negOne_E6_F3`: the `A = -I` datum, with a Weyl element `n` outside `L`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.E6Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- the matrix `g = diag(1) ⊕ Comp(x⁵ − x + 1)` -/
@[expose] def gM : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  !![1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 2; 0, 1, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0]

theorem det_S0 : (dM * gM).det = 1 := by
  unfold dM gM dE6
  decide +kernel

/-- `S₀ = d g ∈ SL₆(𝔽₃)` -/
@[expose] def S0E6 : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) := ⟨dM * gM, det_S0⟩

/-- **Cover (matrix level, `SL₆` form).** -/
theorem cov_E6_F3_SL : ∀ A : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3),
    (A : Matrix (Fin 6) (Fin 6) (ZMod 3)) ≠ -1 →
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3),
      A = P * dconj (S0E6 * P⁻¹ * Q * S0E6⁻¹) * Q⁻¹ := by
  intro A hne
  obtain ⟨P, Q, hA⟩ := CFSG.LeanEval.Ore.ExcResidue.cov_outer_F3_6 A hne
  refine ⟨P, Q, ?_⟩
  have hg : CFSG.LeanEval.Ore.ExcResidue.gM6 = gM := rfl
  rw [hg] at hA
  have hSS : (S0E6 : Matrix (Fin 6) (Fin 6) (ZMod 3)) *
      ((S0E6⁻¹ : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) : Matrix (Fin 6) (Fin 6) (ZMod 3)) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
    rfl
  have hS : (S0E6 : Matrix (Fin 6) (Fin 6) (ZMod 3)) = dM * gM := rfl
  have hgg : gM = dM * (dM * gM) := by rw [← Matrix.mul_assoc, dM_mul_self, Matrix.one_mul]
  have hinv : gM⁻¹ = ((S0E6⁻¹ : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) :
      Matrix (Fin 6) (Fin 6) (ZMod 3)) * dM := by
    apply Matrix.inv_eq_right_inv
    rw [hS] at hSS
    calc gM * (((S0E6⁻¹ : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) :
          Matrix (Fin 6) (Fin 6) (ZMod 3)) * dM)
        = dM * ((dM * gM) * ((S0E6⁻¹ : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) :
            Matrix (Fin 6) (Fin 6) (ZMod 3))) * dM := by
          conv_lhs => rw [hgg]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSS, Matrix.mul_one, dM_mul_self]
  apply Subtype.ext
  rw [hinv] at hA
  rw [hA]
  show _ = (P : Matrix (Fin 6) (Fin 6) (ZMod 3)) * (dM * ((S0E6 : Matrix (Fin 6) (Fin 6) (ZMod 3)) *
    ((P⁻¹ : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) : Matrix (Fin 6) (Fin 6) (ZMod 3)) * Q *
    ((S0E6⁻¹ : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) : Matrix (Fin 6) (Fin 6) (ZMod 3))) * dM) *
    ((Q⁻¹ : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) : Matrix (Fin 6) (Fin 6) (ZMod 3))
  rw [hS]
  conv_lhs => rw [hgg]
  simp only [Matrix.mul_assoc]

/-- the outer Levi element `c = τ₁ π(S₀)` -/
@[expose] def cE6 (π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3)) :
    ModGL Tag.E6 (ZMod 3) := tau1E6 * π S0E6

/-- `S₀` as the adjacent-letter word `lS0`. -/
theorem S0E6_eq_lw : S0E6 = lw (ZMod 3) 5 lS0 := by
  apply Subtype.ext
  decide +kernel

/-- `c` is fixed-point-free on both radicals (for a normalised `π`; WP3 layer certificates). -/
theorem fpf_E6_F3 {ε : Fin 6 → Fin 6 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3)}
    (hπ : PathHomSpec nodeE6 ε π)
    (hx : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) =
          xUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (hy : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) =
          yUnit Tag.E6 (ZMod 3) (nodeE6 i) c) :
    (∀ y ∈ parabolicRadical Tag.E6 (ZMod 3) (pathSet nodeE6), cE6 π * y = y * cE6 π → y = 1) ∧
    (∀ y ∈ oppRadical Tag.E6 (ZMod 3) (pathSet nodeE6), cE6 π * y = y * cE6 π → y = 1) := by
  have h := fpf_c_lw (π := π) (fun i => hx i 1) (fun i => hy i 1)
  have hc : cE6 π = tau1E6 * π (lw (ZMod 3) 5 lS0) := by
    unfold cE6; rw [S0E6_eq_lw]
  rw [hc]
  exact h

/-- The per-`A` datum of `rg_outer_mem_commutatorSet`. -/
@[expose] def CovDatum (π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3))
    (A : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) : Prop :=
  ∃ (c₀ d₀ : ModGL Tag.E6 (ZMod 3)) (n : adjointGroup Tag.E6 (ZMod 3)),
    c₀ ∈ parabolicLevi Tag.E6 (ZMod 3) (pathSet nodeE6) ∧
    d₀ ∈ parabolicLevi Tag.E6 (ZMod 3) (pathSet nodeE6) ∧ π A = c₀ * d₀ ∧
    (∀ y ∈ oppRadical Tag.E6 (ZMod 3) (pathSet nodeE6), c₀ * y = y * c₀ → y = 1) ∧
    (∀ y ∈ parabolicRadical Tag.E6 (ZMod 3) (pathSet nodeE6), d₀ * y = y * d₀ → y = 1) ∧
    (n : ModGL Tag.E6 (ZMod 3)) * c₀⁻¹ * (n : ModGL Tag.E6 (ZMod 3))⁻¹ = d₀

theorem covDatum_of_cover {ε : Fin 6 → Fin 6 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3)}
    (hπ : PathHomSpec nodeE6 ε π)
    (hx : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) =
          xUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (hy : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) =
          yUnit Tag.E6 (ZMod 3) (nodeE6 i) c) (A : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3))
    (hne : (A : Matrix (Fin 6) (Fin 6) (ZMod 3)) ≠ -1) : CovDatum π A := by
  classical
  obtain ⟨P, Q, hA⟩ := cov_E6_F3_SL A hne
  obtain ⟨hfR, hfO⟩ := fpf_E6_F3 hπ hx hy
  set J := pathSet nodeE6 with hJ
  have hpL : π P ∈ parabolicLevi Tag.E6 (ZMod 3) J := path_hom_mem_levi isPath_E6 hπ P
  have hqL : π Q ∈ parabolicLevi Tag.E6 (ZMod 3) J := path_hom_mem_levi isPath_E6 hπ Q
  have hsL : π S0E6 ∈ parabolicLevi Tag.E6 (ZMod 3) J := path_hom_mem_levi isPath_E6 hπ S0E6
  have htL : tau1E6 ∈ parabolicLevi Tag.E6 (ZMod 3) J :=
    torusGroup_le_parabolicLevi J (by
      have : tau1E6 = torusElt Tag.E6 (ZMod 3) ⟨1, by decide⟩ (-1) :=
        (torusElt_eq_rootDiagUnit _ _).symm
      rw [this]; exact torusElt_mem_torusGroup _ _)
  have hcL : cE6 π ∈ parabolicLevi Tag.E6 (ZMod 3) J := mul_mem htL hsL
  have hNo := parabolicLevi_le_normalizer_oppRadical (τ := Tag.E6) (K := ZMod 3) J
  have hNr : parabolicLevi Tag.E6 (ZMod 3) J ≤
      Subgroup.normalizer (parabolicRadical Tag.E6 (ZMod 3) J : Set (ModGL Tag.E6 (ZMod 3))) :=
    (parabolicLevi_le_parabolicSubgroup J).trans (parabolicSubgroup_le_normalizer_parabolicRadical J)
  refine ⟨π P * cE6 π * (π P)⁻¹, π Q * (cE6 π)⁻¹ * (π Q)⁻¹,
    ⟨π Q * (π P)⁻¹, mul_mem (parabolicLevi_le_adjointGroup _ _ J hqL)
      (inv_mem (parabolicLevi_le_adjointGroup _ _ J hpL))⟩,
    mul_mem (mul_mem hpL hcL) (inv_mem hpL), mul_mem (mul_mem hqL (inv_mem hcL)) (inv_mem hqL),
    ?_, ?_, ?_, ?_⟩
  · have hX := tau1E6_conj hπ (S0E6 * P⁻¹ * Q * S0E6⁻¹)
    rw [hA, map_mul, map_mul, ← hX]
    simp only [cE6, map_mul, map_inv, mul_inv_rev]
    group
  · intro y hy hcy
    have hy' : (π P)⁻¹ * y * π P ∈ oppRadical Tag.E6 (ZMod 3) J := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem (hNo hpL)) y).1 hy
      simpa using this
    have h2 : cE6 π * ((π P)⁻¹ * y * π P) = ((π P)⁻¹ * y * π P) * cE6 π := by
      calc cE6 π * ((π P)⁻¹ * y * π P) = (π P)⁻¹ * ((π P * cE6 π * (π P)⁻¹) * y) * π P := by group
        _ = (π P)⁻¹ * (y * (π P * cE6 π * (π P)⁻¹)) * π P := by rw [hcy]
        _ = _ := by group
    have h3 := hfO _ hy' h2
    calc y = π P * ((π P)⁻¹ * y * π P) * (π P)⁻¹ := by group
      _ = 1 := by rw [h3]; simp
  · intro y hy hdy
    have hy' : (π Q)⁻¹ * y * π Q ∈ parabolicRadical Tag.E6 (ZMod 3) J := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem (hNr hqL)) y).1 hy
      simpa using this
    have h2 : cE6 π * ((π Q)⁻¹ * y * π Q) = ((π Q)⁻¹ * y * π Q) * cE6 π := by
      have h1 : (π Q * (cE6 π)⁻¹ * (π Q)⁻¹) * y = y * (π Q * (cE6 π)⁻¹ * (π Q)⁻¹) := hdy
      have h5 : (cE6 π)⁻¹ * ((π Q)⁻¹ * y * π Q) = ((π Q)⁻¹ * y * π Q) * (cE6 π)⁻¹ := by
        calc (cE6 π)⁻¹ * ((π Q)⁻¹ * y * π Q)
            = (π Q)⁻¹ * ((π Q * (cE6 π)⁻¹ * (π Q)⁻¹) * y) * π Q := by group
          _ = (π Q)⁻¹ * (y * (π Q * (cE6 π)⁻¹ * (π Q)⁻¹)) * π Q := by rw [h1]
          _ = _ := by group
      have := congrArg (fun z => cE6 π * z * cE6 π) h5
      simpa [mul_assoc] using this.symm
    have h3 := hfR _ hy' h2
    calc y = π Q * ((π Q)⁻¹ * y * π Q) * (π Q)⁻¹ := by group
      _ = 1 := by rw [h3]; simp
  · group

end CFSG.LeanEval.Ore.ExcResidue.E6Three
