module

public import LeanEval.FiveTransitive.LieDXMinus
public import LeanEval.FiveTransitive.LieBXHeis
public import LeanEval.FiveTransitive.LieDForms
public import LeanEval.FiveTransitive.LieBHeisGen

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open CFSG.Open MulAction QuadraticMap Matrix CFSG.LieType.Universal.Spin
  CFSG.Applications.LeanEval.FiveTransitive.BX CFSG.Applications.LeanEval.FiveTransitive
  CFSG.Applications.LeanEval.FiveTransitive.Siegel CFSG.Applications.LeanEval.FiveTransitive.SL2

variable {K : Type} [Field K] {m : ℕ} {b c : K}

/-- The Eichler data indexed by `Fin m × Bool`. -/
@[expose] noncomputable def Ej (h2 : (2 : K) = 0) (hc : c ≠ 0) :
    Fin m × Bool → EichData (QM m K b c)
  | (i, true) => E1 b c i
  | (i, false) => E2 b c h2 hc i

/-- The Levi data for the minus family. -/
@[expose] noncomputable def minusLD (h2 : (2 : K) = 0) (hb : b ≠ 0) (hc : c ≠ 0) (hm : 1 ≤ m) :
    LeviData (QM m K b c) (Fin m × Bool) where
  ψ j := (Ej h2 hc j).eHom h2
  ψ_iso := fun j γ w => (Ej h2 hc j).eHom_iso h2 γ w
  irr := fun S hS => by
    by_cases h : S = ⊥
    · exact Or.inl h
    · exact Or.inr (minus_irr S h2 hb hc (fun i γ w hw => hS (i, true) γ w hw)
        (fun i γ w hw => hS (i, false) γ w hw) hm h)

theorem minus_hyp (hm : 1 ≤ m) :
    ∃ u u' : WM K m, QM m K b c u = 0 ∧ QM m K b c u' = 0 ∧ polar (QM m K b c) u u' = 1 :=
  ⟨evM ⟨0, hm⟩, fvM ⟨0, hm⟩, Q_evM b c _, Q_fvM b c _, polar_evM_fvM b c _⟩

theorem minus_hφ (h2 : (2 : K) = 0) (hb : b ≠ 0) (hc : c ≠ 0) (hm : 1 ≤ m)
    (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    phiT γ ∈ ⁅isoV2 (QM m K b c), isoV2 (QM m K b c)⁆ := by
  obtain ⟨u, u', hu, hu', huu⟩ := minus_hyp (K := K) (b := b) (c := c) hm
  exact phiT_mem_omega (QM m K b c) u u' hu hu' huu γ

theorem minus_hψ (h2 : (2 : K) = 0) (hb : b ≠ 0) (hc : c ≠ 0) (hm : 1 ≤ m) (j : Fin m × Bool)
    (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    liftψ (minusLD h2 hb hc hm) j γ ∈ ⁅isoV2 (QM m K b c), isoV2 (QM m K b c)⁆ := by
  obtain ⟨i, _ | _⟩ := j
  · -- E2
    refine eich_mem_omega (Ej h2 hc (i, false)) h2 ((b * (b / c))⁻¹ • (eps1 : WM K m)) ?_ ?_ ?_ γ
    · show polar (QM m K b c) (xi2 b c) _ = 1
      rw [polar_smul_right, polar_w_eps1 h2, smul_eq_mul]
      simp [xi2, eps1, eps2, Pi.single_apply]
      field_simp
    · show polar (QM m K b c) _ (evM i) = 0
      rw [polar_smul_left, polar_w_evM]; simp [eps1, Pi.single_apply]
    · show polar (QM m K b c) _ (fvM i) = 0
      rw [polar_smul_left, polar_w_fvM]; simp [eps1, Pi.single_apply]
  · -- E1
    refine eich_mem_omega (Ej h2 hc (i, true)) h2 (b⁻¹ • (eps2 : WM K m)) ?_ ?_ ?_ γ
    · show polar (QM m K b c) (eps1 : WM K m) _ = 1
      rw [polar_smul_right, polar_w_eps2 h2, smul_eq_mul]
      simp [eps1, Pi.single_apply]
      field_simp
    · show polar (QM m K b c) _ (evM i) = 0
      rw [polar_smul_left, polar_w_evM]; simp [eps2, Pi.single_apply]
    · show polar (QM m K b c) _ (fvM i) = 0
      rw [polar_smul_left, polar_w_fvM]; simp [eps2, Pi.single_apply]


section Transport

/-- Ambient index type. -/
abbrev IM2 (m : ℕ) := Fin (m + 2) ⊕ Fin (m + 2) ⊕ Fin 2

@[expose] def PhiM (x : V2 K (WM K m)) : IM2 m → K :=
  Sum.elim (Fin.cons (x.1 0) (Fin.cons (x.1 1) (fun j : Fin m => x.2.1 (Sum.inl j))) : Fin (m + 2) → K)
    (Sum.elim (Fin.cons (x.2.2 0) (Fin.cons (x.2.2 1) (fun j : Fin m => x.2.1 (Sum.inr (Sum.inl j)))) :
      Fin (m + 2) → K) (fun k => x.2.1 (Sum.inr (Sum.inr k))))

@[expose] def PsiM (v : IM2 m → K) : V2 K (WM K m) :=
  (![v (Sum.inl 0), v (Sum.inl 1)],
   fun y => Sum.elim (fun j : Fin m => v (Sum.inl j.succ.succ))
     (Sum.elim (fun j : Fin m => v (Sum.inr (Sum.inl j.succ.succ))) (fun k => v (Sum.inr (Sum.inr k)))) y,
   ![v (Sum.inr (Sum.inl 0)), v (Sum.inr (Sum.inl 1))])

theorem PsiM_PhiM (x : V2 K (WM K m)) : PsiM (PhiM x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; fin_cases i <;> simp [PsiM, PhiM]
  · funext y; rcases y with j | j | k <;> simp [PsiM, PhiM]
  · funext i; fin_cases i <;> simp [PsiM, PhiM]

theorem PhiM_PsiM (v : IM2 m → K) : PhiM (PsiM v) = v := by
  funext x
  rcases x with i | i | k
  · induction i using Fin.cases with
    | zero => simp [PsiM, PhiM]
    | succ i' =>
      induction i' using Fin.cases with
      | zero => simp [PsiM, PhiM]
      | succ j => simp [PsiM, PhiM]
  · induction i using Fin.cases with
    | zero => simp [PsiM, PhiM]
    | succ i' =>
      induction i' using Fin.cases with
      | zero => simp [PsiM, PhiM]
      | succ j => simp [PsiM, PhiM]
  · simp [PsiM, PhiM]

theorem PhiM_apply_inl_zero (x : V2 K (WM K m)) : PhiM x (Sum.inl 0) = x.1 0 := by simp [PhiM]
theorem PhiM_apply_inl_one (x : V2 K (WM K m)) : PhiM x (Sum.inl 1) = x.1 1 := by simp [PhiM]
theorem PhiM_apply_inl_succ (x : V2 K (WM K m)) (j : Fin m) :
    PhiM x (Sum.inl j.succ.succ) = x.2.1 (Sum.inl j) := by simp [PhiM]
theorem PhiM_apply_inr_zero (x : V2 K (WM K m)) : PhiM x (Sum.inr (Sum.inl 0)) = x.2.2 0 := by simp [PhiM]
theorem PhiM_apply_inr_one (x : V2 K (WM K m)) : PhiM x (Sum.inr (Sum.inl 1)) = x.2.2 1 := by simp [PhiM]
theorem PhiM_apply_inr_succ (x : V2 K (WM K m)) (j : Fin m) :
    PhiM x (Sum.inr (Sum.inl j.succ.succ)) = x.2.1 (Sum.inr (Sum.inl j)) := by simp [PhiM]
theorem PhiM_apply_z (x : V2 K (WM K m)) (k : Fin 2) :
    PhiM x (Sum.inr (Sum.inr k)) = x.2.1 (Sum.inr (Sum.inr k)) := by simp [PhiM]

/-- The linear identification `V2 K W ≃ K^{IM2}`. -/
@[expose] noncomputable def PhiMEquiv : V2 K (WM K m) ≃ₗ[K] (IM2 m → K) where
  toFun := PhiM
  invFun := PsiM
  left_inv := PsiM_PhiM
  right_inv := PhiM_PsiM
  map_add' x y := by
    funext i
    rcases i with i | i | k
    · induction i using Fin.cases with
      | zero => simp [PhiM]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiM]
        | succ j => simp [PhiM]
    · induction i using Fin.cases with
      | zero => simp [PhiM]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiM]
        | succ j => simp [PhiM]
    · simp [PhiM]
  map_smul' t x := by
    funext i
    rcases i with i | i | k
    · induction i using Fin.cases with
      | zero => simp [PhiM]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiM]
        | succ j => simp [PhiM]
    · induction i using Fin.cases with
      | zero => simp [PhiM]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiM]
        | succ j => simp [PhiM]
    · simp [PhiM]

theorem PhiMEquiv_apply (x : V2 K (WM K m)) : PhiMEquiv x = PhiM x := rfl

theorem quadMinus_PhiMEquiv (x : V2 K (WM K m)) :
    quadMinus (m + 3) K b c (PhiMEquiv x) = Qv (QM m K b c) x := by
  have h1 : quadMinus (m + 3) K b c (PhiMEquiv x) = ∑ i : Fin (m + 2), PhiMEquiv x (.inl i) *
      PhiMEquiv x (.inr (.inl i)) + PhiMEquiv x (.inr (.inr 0)) ^ 2 +
      b * PhiMEquiv x (.inr (.inr 0)) * PhiMEquiv x (.inr (.inr 1)) +
      c * PhiMEquiv x (.inr (.inr 1)) ^ 2 := quadMinus_apply (m + 3) K b c _
  rw [h1, Qv, QM_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, PhiMEquiv_apply, PhiM_apply_inl_zero, PhiM_apply_inl_one,
    PhiM_apply_inr_zero, PhiM_apply_inr_one, PhiM_apply_inl_succ, PhiM_apply_inr_succ, PhiM_apply_z]
  ring

end Transport


/-- The only scalar in `Ω⁻(2n,K)` (K of characteristic `2`, in the stated model) is `1`. -/
theorem omegaMinus_scalar_eq_one_even (n : ℕ) (hn : 2 ≤ n) (h2 : (2 : K) = 0)
    {A : GL (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) K}
    (hΩ : A ∈ StatedOmega (ι := Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) (K := K) (StatedQuadMinus n K b c))
    (hs : A ∈ StatedScalars (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) K) : A = 1 := by
  classical
  obtain ⟨u, rfl⟩ := hs
  have hcoe : ⇑(quadMinus n K b c) = StatedQuadMinus n K b c := coe_quadMinus n K b c
  rw [← hcoe, statedOmega_eq] at hΩ
  have hiso := omega_le_iso (quadMinus n K b c) hΩ
  have hpos : 0 < n - 1 := by omega
  have h1 := hiso (Pi.single (Sum.inl ⟨0, hpos⟩) 1 + Pi.single (Sum.inr (Sum.inl ⟨0, hpos⟩)) 1)
  rw [scalar_mulVec, QuadraticMap.map_smul] at h1
  have hq : quadMinus n K b c
      (Pi.single (Sum.inl ⟨0, hpos⟩) 1 + Pi.single (Sum.inr (Sum.inl ⟨0, hpos⟩)) 1) = 1 := by
    rw [quadMinus_apply, Finset.sum_eq_single ⟨0, hpos⟩]
    · simp
    · intro i _ hi
      have : i ≠ ⟨0, hpos⟩ := hi
      simp [Pi.single_apply, this]
    · simp
  rw [hq] at h1
  have hu : (u : K) = 1 := by
    have hu2 : (u : K) * u = 1 := by simpa using h1
    have h3 : ((u : K) - 1) ^ 2 = 0 := by linear_combination hu2 - ((u : K) - 1) * h2
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h3
    exact sub_eq_zero.mp this
  have : u = 1 := Units.ext hu
  rw [this, map_one]


theorem minus_hnd [Finite K] (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    ∀ w : WM K m, w ≠ 0 → ∃ w', polar (QM m K b c) w w' ≠ 0 := by
  intro w hw
  by_contra h
  push Not at h
  apply hw
  have hnd := nondegenerate_polarBilin_quadMinus_of_finite (m + 1) K hirr
  apply hnd.1 w
  intro w'
  exact h w'

/-- **Even-`q` orbit bound for `PΩ⁻(2r, q)`.**  Every faithful action of `G ≅ PΩ⁻(2r,2^f)`, `r ≥ 4`, on a
finite set has an orbit of size at least `2 · Q^(2r-3)`, `Q = 2^f`. -/
theorem pOmegaMinus_even_orbit {G : Type} [Group G] [Finite G] {r f : ℕ}
    (hmodel : StatedClassicalModel G .POmegaMinus r 2 f)
    {ΩA : Type} [MulAction G ΩA] [FaithfulSMul G ΩA] [Finite ΩA] :
    ∃ y : ΩA, 2 * (2 ^ f) ^ (2 * r - 3) ≤ (orbit G y).ncard := by
  classical
  obtain ⟨hadm, K, _, hfin, hK, b, c, hirr, ⟨e⟩⟩ := hmodel
  have hr : 4 ≤ r := hadm.2.2
  have hf : 1 ≤ f := hadm.2.1
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have hm : 1 ≤ m := by omega
  letI : Fintype K := Fintype.ofFinite K
  have hKc : Fintype.card K = 2 ^ f := by rw [← Nat.card_eq_fintype_card]; exact hK
  haveI : CharP K (ringChar K) := ringChar.charP K
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  have hchar : ringChar K = 2 := by
    obtain ⟨n, hp', hcard⟩ := FiniteField.card K (ringChar K)
    have hdvd : ringChar K ∣ 2 ^ f := by
      rw [← hKc, hcard]
      exact dvd_pow_self _ n.pos.ne'
    have : ringChar K ∣ 2 := hp'.dvd_of_dvd_pow hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).1 this
  haveI hc2 : CharP K 2 := hchar ▸ (ringChar.charP K)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hc : c ≠ 0 := by
    intro h; apply hirr 0; simp [h]
  have hb : b ≠ 0 := by
    intro h
    obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two hchar c
    apply hirr s
    rw [h, hs]
    linear_combination (s * s) * h2K
  haveI : Nonempty (Fin m ⊕ Fin m ⊕ Fin 2) := ⟨Sum.inr (Sum.inr 0)⟩
  haveI : Nontrivial (WM K m) := inferInstance
  obtain ⟨hΩ, hd⟩ := abs_heisDataX (p := 2) (QM m K b c) (minus_hnd hirr) (minusLD h2K hb hc hm)
    (Fintype.card K) (fun H hH => sl2_index_ge_even hchar H hH) (minus_hφ h2K hb hc hm)
    (minus_hψ h2K hb hc hm)
  set Kg := Kgrp (minusLD h2K hb hc hm) with hKg
  set Ω := StatedOmega (ι := IM2 m) (K := K) (StatedQuadMinus (m + 3) K b c) with hΩdef
  have hmemΩ : ∀ x : ↥Kg, LamG (PhiMEquiv (K := K) (m := m)) (x : V2 K (WM K m) ≃ₗ[K] V2 K (WM K m)) ∈ Ω := by
    intro x
    have := LamG_mem_omega (PhiMEquiv (K := K) (m := m)) (QM m K b c) (quadMinus (m + 3) K b c)
      quadMinus_PhiMEquiv (hΩ x.2)
    rwa [coe_quadMinus] at this
  let ρ0 : ↥Kg →* ↥Ω := ((LamG (PhiMEquiv (K := K) (m := m))).comp Kg.subtype).codRestrict Ω hmemΩ
  let ρ : ↥Kg →* G :=
    e.symm.toMonoidHom.comp ((QuotientGroup.mk' ((StatedScalars (IM2 m) K).subgroupOf Ω)).comp ρ0)
  have hρinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro c' hc'
    have h1 : QuotientGroup.mk' ((StatedScalars (IM2 m) K).subgroupOf Ω) (ρ0 c') = 1 := by
      have := congrArg e hc'
      simpa [ρ] using this
    have h2' := (QuotientGroup.eq_one_iff _).mp h1
    have h3 : (LamG (PhiMEquiv (K := K) (m := m)) (c' : V2 K (WM K m) ≃ₗ[K] V2 K (WM K m)) :
        GL (IM2 m) K) ∈ StatedScalars (IM2 m) K := Subgroup.mem_subgroupOf.mp h2'
    have h4 := omegaMinus_scalar_eq_one_even (b := b) (c := c) (m + 3) (by omega) h2K (hmemΩ c') h3
    exact Subtype.ext (LamG_injective _ (h4.trans (map_one _).symm))
  letI : MulAction ↥Kg ΩA := MulAction.compHom ΩA ρ
  haveI : FaithfulSMul ↥Kg ΩA := ⟨fun {a b} h => hρinj (FaithfulSMul.eq_of_smul_eq_smul (M := G) h)⟩
  have hq : Nat.card K = 2 ^ f := hK
  have hq2 : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf
  have hW : Nat.card (WM K m) = (2 ^ f) ^ (2 * m + 2) := by
    rw [Nat.card_fun, hq]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    congr 1; omega
  have hM : 2 ^ f ≤ Nat.card (WM K m) := by
    rw [hW]
    calc 2 ^ f = (2 ^ f) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  haveI : Finite (V2 K (WM K m) ≃ₗ[K] V2 K (WM K m)) :=
    Finite.of_injective (fun f : V2 K (WM K m) ≃ₗ[K] V2 K (WM K m) => (f : V2 K (WM K m) → V2 K (WM K m)))
      DFunLike.coe_injective
  rw [hq, hKc] at hd
  obtain ⟨y, hy⟩ := HeisData.orbit_bound hd hq2 hM (by omega) hM (Ω := ΩA)
  have hsub : orbit ↥Kg y ⊆ orbit G y := by
    rintro _ ⟨a, rfl⟩
    exact ⟨ρ a, rfl⟩
  have hexp : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
  refine ⟨y, ?_⟩
  calc 2 * (2 ^ f) ^ (2 * (m + 3) - 3) = 2 * 2 ^ f * Nat.card (WM K m) := by
        rw [hW, hexp, ← pow_succ']; ring
    _ ≤ (orbit ↥Kg y).ncard := hy
    _ ≤ (orbit G y).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)


/-- **Even-`q` index bound for `PΩ⁻(2r, q)`.** A proper subgroup of `PΩ⁻(2r,2^f)`, `r ≥ 4`, has index at
least `2 · Q^(2r-3)`, `Q = 2^f`. -/
theorem index_ge_pOmegaMinus_even {G : Type} [Group G] [Finite G] {r f : ℕ}
    (hmodel : StatedClassicalModel G .POmegaMinus r 2 f) (H : Subgroup G) (hH : H ≠ ⊤) :
    2 * (2 ^ f) ^ (2 * r - 3) ≤ H.index := by
  classical
  have hsimple : IsSimpleGroup G := CFSG.Open.StatedAPI.isSimpleGroup_of_statedClassicalModel hmodel
  have hcore : H.normalCore = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH
  haveI : FaithfulSMul G (G ⧸ H) := ⟨fun {a b} h => by
    have hc : a⁻¹ * b = 1 := by
      have : a⁻¹ * b ∈ H.normalCore := by
        rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
        ext y
        show (a⁻¹ * b) • y = y
        rw [mul_smul, inv_smul_eq_iff]
        exact (h y).symm
      rw [hcore, Subgroup.mem_bot] at this
      exact this
    exact inv_mul_eq_one.mp hc⟩
  obtain ⟨y, hy⟩ := pOmegaMinus_even_orbit hmodel (ΩA := G ⧸ H)
  refine hy.trans ?_
  calc (orbit G y).ncard ≤ (Set.univ : Set (G ⧸ H)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = H.index := by rw [Set.ncard_univ]; rfl

end CFSG.Applications.LeanEval.FiveTransitive.DX
