module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfKerAbs
public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfKerEx
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePGen

/-!
# ²E₆(4) node 0 fpf: the kernel lemma

If `y` lies in the level-`1` radical `RFil (levelWs0 σ) 1` and `E y − 1` shifts `Gs σ` by at least
`6`, then `y` lies in the level-`2` radical.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- the exact-`3` part of an element of a level-one root group -/
theorem level1_ex3 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hθ : ∀ c, θ (θ c) = c)
    {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) (hl : σ * β (nf 0) = 1)
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) :
    ∃ c d : k, (c = 0 → x = 1) ∧
      (CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot β) = liftRoot β → d = 0) ∧
      ∀ a b, ex3 σ (Ef x - 1) a b =
        c * e6Data.rootOp k (liftRoot β) (Finsupp.single a 1) b +
          d * e6Data.rootOp k (CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot β))
            (Finsupp.single a 1) b := by
  obtain ⟨hα, hp⟩ := liftRoot_spec hβ
  have hlev : liftRoot β (nd 1) = β (nf 0) := lvl_of_proj hp
  have hlσ : σ * liftRoot β (nd 1) = 1 := by rw [hlev]; exact hl
  have hlσ' : σ * (CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot β)) (nd 1) = 1 := by
    rw [lvl_of_proj (α := CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot β)) (β := β)
      (by rw [proj_rho]; exact hp)]
    exact hl
  have hE : ∀ c : k, e6Data_valid.endo k (e6Data_valid.xm k (liftRoot β) c) - 1 =
      c • e6Data.rootOp k (liftRoot β) := fun c => by
    rw [e6Data_valid.endo_xm]; abel
  by_cases hfix : CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot β) = liftRoot β
  · obtain ⟨c, -, hc⟩ := (mem_twistedRootGroup_iff_of_fixed θ hα hp hfix x).1 hx
    refine ⟨c, 0, fun h0 => ?_, fun _ => rfl, fun a b => ?_⟩
    · apply Subtype.ext
      rw [hc, h0, e6Data_valid.xm_zero]
      rfl
    · have : Ef x - 1 = c • e6Data.rootOp k (liftRoot β) := by
        unfold Ef; rw [hc]; exact hE c
      rw [this, ex3_smul]
      simp [ex3_rootOp hσ hα hlσ]
  · obtain ⟨c, hc⟩ := (mem_twistedRootGroup_iff_of_pair θ hα hp hfix x).1 hx
    refine ⟨c, (twistSign (liftRoot β) : k) * θ c, fun h0 => ?_, fun h => absurd h hfix,
      fun a b => ?_⟩
    · apply Subtype.ext
      rw [hc, h0, e6Data_valid.xm_zero, map_zero, mul_zero, e6Data_valid.xm_zero]
      rfl
    · set E := e6Data.rootOp k (liftRoot β) with hEd
      set E' := e6Data.rootOp k (CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot β)) with hEd'
      set d : k := (twistSign (liftRoot β) : k) * θ c with hd
      have h3 : Sh (Gs σ) 3 (c • E) := by
        have := (sh_rootOp_gs (k := k) σ hα).smul c
        rwa [mul_assoc, hlσ, mul_one] at this
      have h3' : Sh (Gs σ) 3 (d • E') := by
        have := (sh_rootOp_gs (k := k) σ (isRoot_rho hα)).smul d
        rwa [mul_assoc, hlσ', mul_one] at this
      have e : Ef x - 1 = c • E + d • E' + (c • E) * (d • E') := by
        have gen : ∀ A B : Module.End k (Fin e6Data.d →₀ k), (1 + A) * (1 + B) - 1 = A + B + A * B :=
          fun A B => by noncomm_ring
        unfold Ef; rw [hc, e6Data_valid.endo_mul, e6Data_valid.endo_xm, e6Data_valid.endo_xm]
        exact gen _ _
      rw [e, ex3_add, ex3_add, ex3_of_sh6 σ (Sh.mul h3' h3), ex3_smul, ex3_smul]
      have h1 := ex3_rootOp (k := k) hσ hα hlσ a b
      have h2 := ex3_rootOp (k := k) hσ (isRoot_rho hα) hlσ' a b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero]
      have h3 := congrArg₂ (· + ·) (congrArg (c * ·) h1) (congrArg (d * ·) h2)
      exact h3

theorem fpf_kernel (hθ : ∀ c, θ (θ c) = c) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {y : fixedGroup k θ}
    (hy : y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 1)
    (h6 : Sh (Gs σ) 6 (Ef y - 1)) :
    y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 2 := by
  classical
  set w := levelWs0 k θ σ with hw
  let I : Finset (Fin (twistedDatum k θ).rank → ℤ) :=
    (rootFinset Tag.F4).filter (fun β => 1 ≤ σ * β (nf 0))
  have hwβ : ∀ β, w β = σ * β (nf 0) := fun β => levelWs00_apply σ β
  have hmemI : ∀ β, β ∈ I ↔ IsRoot .F4 β ∧ 1 ≤ σ * β (nf 0) := by
    intro β
    exact (Finset.mem_filter).trans (and_congr_left (fun _ => mem_rootFinset))
  have hset : {β | β ∈ (twistedDatum k θ).roots ∧ 1 ≤ w β} = ↑I := by
    ext β
    constructor
    · rintro ⟨h1, h2⟩
      exact Finset.mem_coe.2 ((hmemI β).2 ⟨(mem_roots_iff k θ).1 h1, by rw [← hwβ]; exact h2⟩)
    · intro h
      have := (hmemI β).1 (Finset.mem_coe.1 h)
      exact ⟨(mem_roots_iff k θ).2 this.1, by rw [hwβ]; exact this.2⟩
  have hA : Datum.RFil (twistedDatum k θ) w 1 =
      ⨆ i ∈ (I : Set (Fin (twistedDatum k θ).rank → ℤ)), twistedRootGroup k θ i := by
    unfold Datum.RFil Layer.Fil
    rw [hset]
    rfl
  have hcommD := datum_comm_tw hθ w
  have hroot : ∀ i ∈ I, i ∈ (twistedDatum k θ).roots := fun i hi =>
    (mem_roots_iff k θ).2 ((hmemI i).1 hi).1
  have hcommI : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ twistedRootGroup k θ i, ∀ x' ∈ twistedRootGroup k θ j,
      x * x' * x⁻¹ * x'⁻¹ ∈ Datum.RFil (twistedDatum k θ) w 2 := by
    intro i hi j hj x hx x' hx'
    have h1 := ((hmemI i).1 hi).2
    have h2 := ((hmemI j).1 hj).2
    have := hcommD i (hroot i hi) j (hroot j hj) (by rw [hwβ]; exact h1) (by rw [hwβ]; exact h2)
      x hx x' hx'
    exact (Layer.Fil_mono _ _ _ (by rw [hwβ, hwβ]; omega)) this
  have hnormI : ∀ i ∈ I, ∀ x ∈ twistedRootGroup k θ i, ∀ n ∈ Datum.RFil (twistedDatum k θ) w 2,
      x * n * x⁻¹ ∈ Datum.RFil (twistedDatum k θ) w 2 := by
    intro i hi x hx n hn
    exact Layer.gen_conj_Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots w hcommD
      (m := 2) (by norm_num) (hroot i hi) (by rw [hwβ]; exact ((hmemI i).1 hi).2) hx n hn
  have hNA : Datum.RFil (twistedDatum k θ) w 2 ≤
      ⨆ i ∈ (I : Set (Fin (twistedDatum k θ).rank → ℤ)), twistedRootGroup k θ i := by
    rw [← hA]
    exact Layer.Fil_mono _ _ _ (by norm_num)
  let Θ : fixedGroup k θ → Multiplicative (Fin e6Data.d → Fin e6Data.d → k) :=
    fun g => Multiplicative.ofAdd (ex3 σ (Ef g - 1))
  have hshA : ∀ a ∈ Datum.RFil (twistedDatum k θ) w 1,
      Sh (Gs σ) 3 (Ef a - 1) := fun a ha => by
    have h := sh_of_rfil hσ hθ (m := 1) le_rfl ha
    norm_num at h
    exact h
  have hmul : ∀ a ∈ (⨆ i ∈ (I : Set (Fin (twistedDatum k θ).rank → ℤ)), twistedRootGroup k θ i),
      ∀ b ∈ (⨆ i ∈ (I : Set (Fin (twistedDatum k θ).rank → ℤ)), twistedRootGroup k θ i),
      Θ (a * b) = Θ a * Θ b := by
    intro a ha b hb
    rw [← hA] at ha hb
    have sa := hshA a ha
    have sb := hshA b hb
    change Multiplicative.ofAdd (ex3 σ (e6Data_valid.endo k ((a * b : fixedGroup k θ) :
      e6Data_valid.minGroup k) - 1)) = _
    rw [show ((a * b : fixedGroup k θ) : e6Data_valid.minGroup k) =
      (a : e6Data_valid.minGroup k) * b from rfl, ex3_mul_sub σ sa sb, ofAdd_add]
    rfl
  have hN : ∀ n ∈ Datum.RFil (twistedDatum k θ) w 2, Θ n = 1 := by
    intro n hn
    have h6' : Sh (Gs σ) 6 (Ef n - 1) := by
      have h := sh_of_rfil hσ hθ (m := 2) (by norm_num) hn
      norm_num at h
      exact h
    change Multiplicative.ofAdd (ex3 σ (Ef n - 1)) = 1
    rw [ex3_of_sh6 σ h6']
    rfl
  have hL : (Lmax (nf 0) : ℤ) = 2 := rfl
  have hlev12 : ∀ i ∈ I, σ * i (nf 0) = 1 ∨ σ * i (nf 0) = 2 := by
    intro i hi
    obtain ⟨hri, hli⟩ := (hmemI i).1 hi
    have hbd := f4_lvl_bound_N (nf 0) i hri
    rw [hL] at hbd
    rcases hσ with rfl | rfl <;> omega
  have hind : ∀ x : (Fin (twistedDatum k θ).rank → ℤ) → fixedGroup k θ,
      (∀ i ∈ I, x i ∈ twistedRootGroup k θ i) → ∏ i ∈ I, Θ (x i) = 1 →
      ∀ i ∈ I, x i ∈ Datum.RFil (twistedDatum k θ) w 2 := by
    intro x hx hprod i hi
    have hlvl2 : ∀ j ∈ I, σ * j (nf 0) = 2 → ex3 σ (Ef (x j) - 1) = 0 := by
      intro j hj h2
      have hmem : x j ∈ Datum.RFil (twistedDatum k θ) w 2 :=
        Layer.mem_Fil _ _ w (hroot j hj) (by rw [hwβ]; omega) (hx j hj)
      have h := sh_of_rfil hσ hθ (m := 2) (by norm_num) hmem
      norm_num at h
      exact ex3_of_sh6 σ h
    rcases hlev12 i hi with h1 | h2
    · have hri := ((hmemI i).1 hi).1
      obtain ⟨hα₀, hp₀⟩ := liftRoot_spec hri
      obtain ⟨a, b, hab, hoth⟩ := rootOp_witness (k := k) hα₀
      have hother : ∀ j ∈ I, j ≠ i → ex3 σ (Ef (x j) - 1) a b = 0 := by
        intro j hj hji
        rcases hlev12 j hj with hj1 | hj2
        · have hrj := ((hmemI j).1 hj).1
          obtain ⟨hαj, hpj⟩ := liftRoot_spec hrj
          obtain ⟨c, d, -, -, hform⟩ := level1_ex3 hσ hθ hrj hj1 (hx j hj)
          rw [hform]
          have n1 : liftRoot j ≠ liftRoot i := fun h => hji (by rw [← hpj, ← hp₀, h])
          have n2 : CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot j) ≠ liftRoot i := fun h =>
            hji (by rw [← hpj, ← proj_rho, h, hp₀])
          rw [hoth _ hαj n1, hoth _ (isRoot_rho hαj) n2]
          simp
        · rw [hlvl2 j hj hj2]; rfl
      have hsum : ∑ j ∈ I, ex3 σ (Ef (x j) - 1) a b = 0 := by
        have h := congrArg Multiplicative.toAdd hprod
        rw [toAdd_prod] at h
        have h' := congrFun (congrFun h a) b
        simpa [Finset.sum_apply, Θ] using h'
      rw [Finset.sum_eq_single i hother (fun h => absurd hi h)] at hsum
      obtain ⟨c, d, hc0, hdz, hform⟩ := level1_ex3 hσ hθ hri h1 (hx i hi)
      rw [hform] at hsum
      have hd : d * e6Data.rootOp k (CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot i))
          (Finsupp.single a 1) b = 0 := by
        by_cases hfix : CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot i) = liftRoot i
        · rw [hdz hfix, zero_mul]
        · rw [hoth _ (isRoot_rho hα₀) hfix, mul_zero]
      rw [hd, add_zero] at hsum
      have hc : c = 0 := by
        rcases mul_eq_zero.1 hsum with h | h
        · exact h
        · exact absurd h hab
      rw [hc0 hc]
      exact one_mem _
    · exact Layer.mem_Fil _ _ w (hroot i hi) (by rw [hwβ]; omega) (hx i hi)
  have key := Kernel.kernel_abstract (fun i => twistedRootGroup k θ i) I
    (Datum.RFil (twistedDatum k θ) w 2) hnormI hcommI hNA Θ hmul hN hind
  refine key y (by rw [hA] at hy; exact hy) ?_
  change Multiplicative.ofAdd (ex3 σ (Ef y - 1)) = 1
  rw [ex3_of_sh6 σ h6]
  rfl

end CFSG.LeanEval.Ore.TwistedE6Core
