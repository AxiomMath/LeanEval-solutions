module

public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2
public import LeanEval.Ore.Lie.ReeF4.Gauss.L1SL2

/-!
# Route P (L1): the Levi `L' = ⟨X₁, Y₁⟩ ≅ SL₂(8)` is strongly real (all inputs from `L1SL2`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.LargeReeInvolution CFSG.LieType.Chevalley.RootOps CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- Underlying matrix of an element of `Γ`. -/
@[expose] def reeMat (g : reeFixed ReeTag.F4 K m) : ModGL ReeTag.F4.tag K :=
  ((g : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)

theorem reeMat_mul (g h : reeFixed ReeTag.F4 K m) : reeMat (g * h) = reeMat g * reeMat h := rfl

theorem reeMat_one : reeMat (1 : reeFixed ReeTag.F4 K m) = 1 := rfl

theorem reeMat_inv (g : reeFixed ReeTag.F4 K m) : reeMat g⁻¹ = (reeMat g)⁻¹ := rfl

theorem reeMat_injective : Function.Injective (reeMat (m := m) (K := K)) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

theorem sigma_surjective : Function.Surjective (largeReeSigma m : K → K) := by
  have h : Function.Injective (sigmaHom m K) := (sigmaHom m K).injective
  intro c
  obtain ⟨b, hb⟩ := Finite.injective_iff_surjective.1 h c
  exact ⟨b, by rw [← sigmaHom_apply]; exact hb⟩


section Gens

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem reeMat_ucElt (b : K) :
    reeMat (ucElt hK (Pi.single 0 b) : reeFixed ReeTag.F4 K m) =
      largeReeA1Hom K m (uSL (largeReeSigma m b)) := by
  unfold reeMat
  rw [ucElt_val hK, sylowVec_single_zero, sylowA_eq hK]

theorem reeMat_Y (c : K) :
    reeMat (reeF4Y hK c : reeFixed ReeTag.F4 K m) = largeReeA1Hom K m (vSL (largeReeSigma m c)) :=
  reeF4Y_val hK c

theorem w0_conj_Y (c : K) :
    reeLongRep ReeTag.F4 K m * reeF4Y hK c * (reeLongRep ReeTag.F4 K m)⁻¹ =
      ucElt hK (Pi.single 0 c) := by
  apply reeMat_injective
  have hN : reeMat (reeLongRep ReeTag.F4 K m) =
      ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) := rfl
  have hy : ∀ (i : Fin ReeTag.F4.tag.rank) (d : K),
      ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) * yUnit ReeTag.F4.tag K i d *
      ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)⁻¹ = xUnit ReeTag.F4.tag K i d := by
    intro i d
    rw [← pinnedX_single, ← pinnedX_neg_single]
    have := w0_conj_pinnedX (K := K) (-Pi.single i 1) (isRoot_neg_single _ i) d
    rwa [neg_neg] at this
  rw [reeMat_mul, reeMat_mul, reeMat_inv, reeMat_Y hK, reeMat_ucElt hK, hN,
    largeReeA1Hom_vSL, largeReeA1Hom_uSL]
  have hmul : ∀ (w a b : ModGL ReeTag.F4.tag K), w * (a * b) * w⁻¹ = (w * a * w⁻¹) * (w * b * w⁻¹) := by
    intro w a b; group
  rw [hmul, hy, hy]


open CFSG.LeanEval.Ore.L1 in
theorem L1_main (hm : 1 ≤ m) (Lp : Subgroup (reeFixed ReeTag.F4 K m))
    (hLp : Lp = Subgroup.closure (Set.range (fun b : K => ucElt hK (Pi.single 0 b)) ∪
      Set.range (fun c : K => reeF4Y hK c))) :
    ∀ l ∈ Lp, ∃ i₁ i₂ : reeFixed ReeTag.F4 K m, i₁ ∈ Lp ∧ i₂ ∈ Lp ∧
      i₁ * i₁ = 1 ∧ i₂ * i₂ = 1 ∧ l = i₁ * i₂ ∧
      (∃ n ∈ Lp, n * i₁ * n⁻¹ = i₂) ∧
      (∃ n ∈ Lp, reeLongRep ReeTag.F4 K m * n * i₁ * n⁻¹ * (reeLongRep ReeTag.F4 K m)⁻¹ = i₂) := by
  have h3 : 3 ≤ Nat.card K := by
    rw [hK]
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hinj : Function.Injective (largeReeA1Hom K m) := largeReeA1Hom_injective
  -- every element of `Lp` is a `SL₂`-image
  have hF2 : ∀ g ∈ Lp, ∃ M : SL2 K, reeMat g = largeReeA1Hom K m M := by
    intro g hg
    rw [hLp] at hg
    refine Subgroup.closure_induction (p := fun g _ => ∃ M : SL2 K, reeMat g = largeReeA1Hom K m M)
      ?_ ?_ ?_ ?_ hg
    · rintro g (⟨b, rfl⟩ | ⟨c, rfl⟩)
      · exact ⟨_, reeMat_ucElt hK b⟩
      · exact ⟨_, reeMat_Y hK c⟩
    · exact ⟨1, by rw [reeMat_one, map_one]⟩
    · rintro x y - - ⟨M, hM⟩ ⟨N, hN⟩
      exact ⟨M * N, by rw [reeMat_mul, hM, hN, map_mul]⟩
    · rintro x - ⟨M, hM⟩
      exact ⟨M⁻¹, by rw [reeMat_inv, hM, map_inv]⟩
  have hF3 : ∀ M : SL2 K, ∃ g ∈ Lp, reeMat g = largeReeA1Hom K m M := by
    intro M
    refine Subgroup.closure_induction
      (p := fun M _ => ∃ g ∈ Lp, reeMat g = largeReeA1Hom K m M) ?_ ?_ ?_ ?_ (sl2_mem_closure M)
    · rintro g ⟨c, rfl | rfl⟩
      · obtain ⟨b, hb⟩ := sigma_surjective (m := m) c
        refine ⟨ucElt hK (Pi.single 0 b), ?_, by rw [reeMat_ucElt hK, hb]⟩
        rw [hLp]; exact Subgroup.subset_closure (Or.inl ⟨b, rfl⟩)
      · obtain ⟨b, hb⟩ := sigma_surjective (m := m) c
        refine ⟨reeF4Y hK b, ?_, by rw [reeMat_Y hK, hb]⟩
        rw [hLp]; exact Subgroup.subset_closure (Or.inr ⟨b, rfl⟩)
    · exact ⟨1, one_mem _, by rw [reeMat_one, map_one]⟩
    · rintro x y - - ⟨g, hg, hgx⟩ ⟨h, hh, hhy⟩
      exact ⟨g * h, mul_mem hg hh, by rw [reeMat_mul, hgx, hhy, map_mul]⟩
    · rintro x - ⟨g, hg, hgx⟩
      exact ⟨g⁻¹, inv_mem hg, by rw [reeMat_inv, hgx, map_inv]⟩
  -- `w₀⁻¹ · w₀` preserves `Lp`
  have hW : ∀ x ∈ Lp, (reeLongRep ReeTag.F4 K m)⁻¹ * x * reeLongRep ReeTag.F4 K m ∈ Lp := by
    intro x hx
    rw [hLp] at hx ⊢
    refine Subgroup.closure_induction
      (p := fun x _ => (reeLongRep ReeTag.F4 K m)⁻¹ * x * reeLongRep ReeTag.F4 K m ∈
        Subgroup.closure (Set.range (fun b : K => ucElt hK (Pi.single 0 b)) ∪
          Set.range (fun c : K => reeF4Y hK c))) ?_ ?_ ?_ ?_ hx
    · rintro g (⟨b, rfl⟩ | ⟨c, rfl⟩)
      · have : (reeLongRep ReeTag.F4 K m)⁻¹ * ucElt hK (Pi.single 0 b) * reeLongRep ReeTag.F4 K m =
            reeF4Y hK b := by
          have h := w0_conj_Y hK (m := m) (K := K) b
          calc (reeLongRep ReeTag.F4 K m)⁻¹ * ucElt hK (Pi.single 0 b) * reeLongRep ReeTag.F4 K m
              = (reeLongRep ReeTag.F4 K m)⁻¹ * (reeLongRep ReeTag.F4 K m * reeF4Y hK b *
                (reeLongRep ReeTag.F4 K m)⁻¹) * reeLongRep ReeTag.F4 K m := by rw [h]
            _ = reeF4Y hK b := by group
        rw [this]; exact Subgroup.subset_closure (Or.inr ⟨b, rfl⟩)
      · have : (reeLongRep ReeTag.F4 K m)⁻¹ * reeF4Y hK c * reeLongRep ReeTag.F4 K m =
            ucElt hK (Pi.single 0 c) := by
          unfold reeF4Y; group
        rw [this]; exact Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)
    · simp
    · rintro x y - - hx hy
      have : (reeLongRep ReeTag.F4 K m)⁻¹ * (x * y) * reeLongRep ReeTag.F4 K m =
          ((reeLongRep ReeTag.F4 K m)⁻¹ * x * reeLongRep ReeTag.F4 K m) *
            ((reeLongRep ReeTag.F4 K m)⁻¹ * y * reeLongRep ReeTag.F4 K m) := by group
      rw [this]; exact mul_mem hx hy
    · rintro x - hx
      have : (reeLongRep ReeTag.F4 K m)⁻¹ * x⁻¹ * reeLongRep ReeTag.F4 K m =
          ((reeLongRep ReeTag.F4 K m)⁻¹ * x * reeLongRep ReeTag.F4 K m)⁻¹ := by group
      rw [this]; exact inv_mem hx
  -- nontrivial involutions of `Lp` are conjugate in `Lp`
  have hC2 : ∀ x ∈ Lp, ∀ y ∈ Lp, x * x = 1 → x ≠ 1 → y * y = 1 → y ≠ 1 →
      ∃ n ∈ Lp, n * x * n⁻¹ = y := by
    intro x hx y hy hx2 hx1 hy2 hy1
    obtain ⟨X, hX⟩ := hF2 x hx
    obtain ⟨Y, hY⟩ := hF2 y hy
    have hXX : X * X = 1 := by
      apply hinj
      rw [map_mul, ← hX, ← reeMat_mul, hx2, reeMat_one, map_one]
    have hYY : Y * Y = 1 := by
      apply hinj
      rw [map_mul, ← hY, ← reeMat_mul, hy2, reeMat_one, map_one]
    have hX1 : X ≠ 1 := by
      rintro rfl
      apply hx1
      apply reeMat_injective
      rw [hX, map_one, reeMat_one]
    have hY1 : Y ≠ 1 := by
      rintro rfl
      apply hy1
      apply reeMat_injective
      rw [hY, map_one, reeMat_one]
    obtain ⟨G, hG⟩ := sl2_conj_invol hXX hX1 hYY hY1
    obtain ⟨n, hn, hnG⟩ := hF3 G
    refine ⟨n, hn, ?_⟩
    apply reeMat_injective
    rw [reeMat_mul, reeMat_mul, reeMat_inv, hnG, hX, hY, ← map_inv, ← map_mul, ← map_mul, hG]
  intro l hl
  obtain ⟨M, hM⟩ := hF2 l hl
  rcases sl2_strongly_real h3 M with rfl | ⟨a, b, ha, hb, ha1, hb1, hMab⟩
  · have hl1 : l = 1 := by
      apply reeMat_injective
      rw [hM, map_one, reeMat_one]
    exact ⟨1, 1, one_mem _, one_mem _, by simp, by simp, by simp [hl1],
      ⟨1, one_mem _, by simp⟩, ⟨1, one_mem _, by simp⟩⟩
  · obtain ⟨ga, hga, hga'⟩ := hF3 a
    obtain ⟨gb, hgb, hgb'⟩ := hF3 b
    have hga2 : ga * ga = 1 := by
      apply reeMat_injective
      rw [reeMat_mul, hga', ← map_mul, ha, map_one, reeMat_one]
    have hgb2 : gb * gb = 1 := by
      apply reeMat_injective
      rw [reeMat_mul, hgb', ← map_mul, hb, map_one, reeMat_one]
    have hga1 : ga ≠ 1 := by
      rintro rfl
      apply ha1
      apply hinj
      rw [← hga', reeMat_one, map_one]
    have hgb1 : gb ≠ 1 := by
      rintro rfl
      apply hb1
      apply hinj
      rw [← hgb', reeMat_one, map_one]
    have hl' : l = ga * gb := by
      apply reeMat_injective
      rw [hM, hMab, reeMat_mul, hga', hgb', map_mul]
    refine ⟨ga, gb, hga, hgb, hga2, hgb2, hl', hC2 ga hga gb hgb hga2 hga1 hgb2 hgb1, ?_⟩
    set w := reeLongRep ReeTag.F4 K m with hw
    have hj : w⁻¹ * gb * w ∈ Lp := hW gb hgb
    have hj2 : (w⁻¹ * gb * w) * (w⁻¹ * gb * w) = 1 := by
      calc (w⁻¹ * gb * w) * (w⁻¹ * gb * w) = w⁻¹ * (gb * gb) * w := by group
        _ = 1 := by rw [hgb2]; group
    have hj1 : w⁻¹ * gb * w ≠ 1 := by
      intro h
      apply hgb1
      calc gb = w * (w⁻¹ * gb * w) * w⁻¹ := by group
        _ = 1 := by rw [h]; group
    obtain ⟨n, hn, hnj⟩ := hC2 ga hga _ hj hga2 hga1 hj2 hj1
    refine ⟨n, hn, ?_⟩
    calc w * n * ga * n⁻¹ * w⁻¹ = w * (n * ga * n⁻¹) * w⁻¹ := by group
      _ = gb := by rw [hnj]; group

end Gens

end CFSG.LeanEval.Ore.Ree4
