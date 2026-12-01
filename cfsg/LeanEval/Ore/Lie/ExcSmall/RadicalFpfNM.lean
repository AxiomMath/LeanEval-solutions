module

public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfGlue
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfOpp
public import CFSG.LieType.Chevalley.ParabolicRadicalLevi

/-!
# `RadicalFpf` for a general additive grading `ρ` vanishing on `J`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall.Fpf

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

/-- The Levi subgroup preserves the `ρ`-grading when `ρ` vanishes on `J`. -/
theorem levi_preserves_rho (J : Set (Fin τ.rank)) (ρ : (Fin τ.rank → ℤ) →+ ℤ)
    (hρJ : ∀ i ∈ J, ρ (Pi.single i 1) = 0) {g : ModGL τ K} (hg : g ∈ parabolicLevi τ K J)
    (e : ℤ) {x : RootModule τ K}
    (hx : x ∈ Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e}) :
    (g : Module.End K (RootModule τ K)) x ∈
      Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e} := by
  have step : ∀ {f : Module.End K (RootModule τ K)} {v : Fin τ.rank → ℤ},
      MapsLabelWt f (· + v) → ρ v = 0 → ∀ {x : RootModule τ K},
      x ∈ Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e} →
      f x ∈ Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e} := by
    intro f v hf hv x hx
    refine mem_supported_of_mapsLabelWt hf (fun b hb a ha => ?_) hx
    simp only [Set.mem_setOf_eq] at hb ⊢
    rw [ha, map_add, hv, add_zero, hb]
  have hxop : ∀ j ∈ J, ∀ c : K, ∀ {x : RootModule τ K},
      x ∈ Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e} →
      xOp τ K j c x ∈ Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e} := by
    intro j hj c x hx
    rw [xOp_eq_sum_xCoeff, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [xCoeff_zero]; exact hx
    · exact step (mapsLabelWt_xCoeff j hk) (by rw [map_nsmul, hρJ j hj, smul_zero]) hx
  have hyop : ∀ j ∈ J, ∀ c : K, ∀ {x : RootModule τ K},
      x ∈ Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e} →
      yOp τ K j c x ∈ Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e} := by
    intro j hj c x hx
    rw [yOp_eq_sum_yCoeff, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [yCoeff_zero]; exact hx
    · have hf : MapsLabelWt (yCoeff τ K j k) (· + (-(k • Pi.single j 1))) :=
        (mapsLabelWt_yCoeff j hk).congr fun μ => sub_eq_add_neg _ _
      exact step hf (by rw [map_neg, map_nsmul, hρJ j hj, smul_zero, neg_zero]) hx
  have htor : ∀ (i : Fin τ.rank) (t : Kˣ) {x : RootModule τ K},
      x ∈ Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e} →
      (torusElt τ K i t : Module.End K (RootModule τ K)) x ∈
        Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e} := by
    intro i t x hx
    exact mem_supported_of_mapsLabelWt (mapsLabelWt_torusElt i t)
      (fun b hb a ha => by simp only [Set.mem_setOf_eq] at hb ⊢; rw [ha]; exact hb) hx
  have hM : parabolicLevi τ K J = Subgroup.closure
      (Set.range (fun p : Fin τ.rank × Kˣ => torusElt τ K p.1 p.2) ∪
        {g | ∃ j ∈ J, ∃ c : K, g = xUnit τ K j c ∨ g = yUnit τ K j c}) := by
    rw [parabolicLevi, Subgroup.closure_union]
    rfl
  rw [hM] at hg
  induction hg using Subgroup.closure_induction'' generalizing x with
  | mem g hgs =>
    rcases hgs with ⟨⟨i, t⟩, rfl⟩ | ⟨j, hj, c, rfl | rfl⟩
    · exact htor i t hx
    · rw [coe_xUnit]; exact hxop j hj c hx
    · rw [coe_yUnit]; exact hyop j hj c hx
  | inv_mem g hgs =>
    rcases hgs with ⟨⟨i, t⟩, rfl⟩ | ⟨j, hj, c, rfl | rfl⟩
    · have h : (torusElt τ K i t)⁻¹ = torusElt τ K i t⁻¹ :=
        inv_eq_of_mul_eq_one_right (by rw [← torusElt_mul, mul_inv_cancel, torusElt_one])
      rw [h]; exact htor i t⁻¹ hx
    · rw [← xUnit_neg, coe_xUnit]; exact hxop j hj (-c) hx
    · rw [← yUnit_neg, coe_yUnit]; exact hyop j hj (-c) hx
  | one => simpa using hx
  | mul g h _ _ hg hh =>
    rw [Units.val_mul, Module.End.mul_apply]
    exact hg (hh hx)

theorem fpf_of_rep_gen (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v) (m : ℕ)
    (S : Set (Fin τ.rank → ℤ))
    (hS : ∀ α ∈ S, IsRoot τ α ∧ 1 ≤ ρ α ∧ ρ α ≤ m)
    (Q : Subgroup (ModGL τ K))
    (hrep : ∀ y ∈ Q, ∃ L : List ((Fin τ.rank → ℤ) × K), (L.map Prod.fst).Nodup ∧
      (∀ p ∈ L, p.1 ∈ S) ∧ y = (L.map fun p => pinnedX τ K p.1 p.2).prod)
    (z b : ModGL τ K) (lam : Kˣ)
    (hz : ∀ i : Label τ, (z : Module.End K (RootModule τ K)) (Finsupp.single i 1) =
      ((lam ^ ρ (labelWt τ i) : Kˣ) : K) • Finsupp.single i 1)
    (hb : ∀ i : Label τ, (b : Module.End K (RootModule τ K)) (Finsupp.single i 1) ∈
      Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = ρ (labelWt τ i)})
    (hbu : ∃ N : ℕ, ((b : Module.End K (RootModule τ K)) - 1) ^ N = 0)
    (hlam : ∀ k : ℕ, 0 < k → k ≤ m → lam ^ k ≠ 1) :
    ∀ y ∈ Q, (z * b) * y = y * (z * b) → y = 1 := by
  intro y hy hcomm
  obtain ⟨L, hnd, hLS, rfl⟩ := hrep y hy
  by_cases hne : ∃ p ∈ L, p.2 ≠ 0
  swap
  · push Not at hne
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rw [hne p hp, pinnedX_zero]
  exfalso
  obtain ⟨a, b', h, h1, hm, hφ, hne0⟩ := lead (K := K) ρ hρ (m : ℤ) L hnd
    (fun p hp => ⟨(hS _ (hLS p hp)).1, (hS _ (hLS p hp)).2.1, (hS _ (hLS p hp)).2.2⟩) hne
  set Y : Module.End K (RootModule τ K) :=
    (((L.map fun p => pinnedX τ K p.1 p.2).prod : ModGL τ K) : Module.End K (RootModule τ K))
    with hY
  have hYe : Y = (L.map fun p => (pinnedX τ K p.1 p.2 : Module.End K (RootModule τ K))).prod := by
    rw [hY]
    exact map_list_prod (Units.coeHom (Module.End K (RootModule τ K))) _ |>.trans (by
      rw [List.map_map]; rfl)
  rw [← hYe] at hne0
  set c : Module.End K (RootModule τ K) := ((z * b : ModGL τ K) : Module.End K (RootModule τ K))
  have hc : Commute c Y := by
    have := congrArg (fun u : ModGL τ K => (u : Module.End K (RootModule τ K))) hcomm
    exact this
  have hcn : (c) * (Y - 1) = (Y - 1) * c := (hc.sub_right (Commute.one_right c)).eq
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ h by omega)
  have hh : (((lam) ^ (k : ℤ) : Kˣ) : K) ≠ 1 := by
    intro h'
    have h'' : lam ^ (k : ℤ) = 1 := Units.val_eq_one.1 h'
    rw [zpow_natCast] at h''
    exact hlam k (by omega) (by omega) h''
  have hcomm' : ((z : Module.End K (RootModule τ K)) * (b : Module.End K (RootModule τ K))) *
      (Y - 1) = (Y - 1) * ((z : Module.End K (RootModule τ K)) *
        (b : Module.End K (RootModule τ K))) := by
    rw [← Units.val_mul]; exact hcn
  have := core_vanish (fun i => ρ (labelWt τ i)) (z : Module.End K (RootModule τ K))
    (b : Module.End K (RootModule τ K)) (Y - 1) lam hz hb hbu hcomm' k hh b' a hφ
  exact hne0 this

end CFSG.LeanEval.Ore.ExcSmall.Fpf
