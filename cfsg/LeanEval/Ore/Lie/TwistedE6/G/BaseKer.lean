module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseAd0
public import LeanEval.Ore.Lie.TwistedE6.G.Base6
public import LeanEval.Ore.Lie.TwistedE6.G.BaseTor1

/-!
# ²E₆ base case (I3-base), kernel layer: `e6IsogenyFixed` is injective on `Pos` and on `Neg`

`ker e6IsogenyT` is central; a central element of `Pos` raises the height grading on the 27-dimensional
module, commutes with the negative simple root elements, so `U - 1` is killed by them on the lowest
degree where it is nonzero, which is impossible since the only vector killed by all of them is the lowest
weight vector, of minimal degree.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.Isogeny CFSG.LieType.Steinberg.TwistedE6

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- the only basis vectors killed by every `F_i` have minimal height degree -/
theorem lowest_deg : ∀ b a : Fin 27, (∀ i : Fin (Tag.rank .E6), e6Data.wt (b : ℕ) i ≠ 1) →
    gdeg cHt (Fin.cast e6d.symm b) ≤ gdeg cHt (Fin.cast e6d.symm a) := by
  decide +kernel

theorem highest_deg : ∀ b a : Fin 27, (∀ i : Fin (Tag.rank .E6), e6Data.wt (b : ℕ) i ≠ -1) →
    gdeg cHt (Fin.cast e6d.symm a) ≤ gdeg cHt (Fin.cast e6d.symm b) := by
  decide +kernel

theorem lowest_deg' (b a : Fin e6Data.d) (hb : ∀ i : Fin (Tag.rank .E6), e6Data.wt (b : ℕ) i ≠ 1) :
    gdeg cHt b ≤ gdeg cHt a := by
  have := lowest_deg (Fin.cast e6d b) (Fin.cast e6d a) (by simpa using hb)
  simpa using this

theorem highest_deg' (b a : Fin e6Data.d) (hb : ∀ i : Fin (Tag.rank .E6), e6Data.wt (b : ℕ) i ≠ -1) :
    gdeg cHt a ≤ gdeg cHt b := by
  have := highest_deg (Fin.cast e6d b) (Fin.cast e6d a) (by simpa using hb)
  simpa using this

/-- the coefficient formula for the negative simple root operator -/
theorem F_coeff (i : Fin (Tag.rank .E6)) (v : Fin e6Data.d →₀ k) (b : Fin e6Data.d) :
    (e6Data.rootOp k (-Pi.single i 1)) v (e6Data_valid.sRefl i b) = if e6Data.wt b i = 1 then v b else 0 := by
  rw [apply_coeff]
  rw [Finsupp.sum_eq_single b]
  · rw [e6Data_valid.rootOp_neg_single_apply]
    by_cases h : e6Data.wt b i = 1
    · simp [h]
    · simp [h]
  · intro c _ hc
    rw [e6Data_valid.rootOp_neg_single_apply]
    by_cases h : e6Data.wt c i = 1
    · rw [if_pos h, Finsupp.single_apply, if_neg (fun e => hc (e6Data_valid.sRefl_injective i e)), mul_zero]
    · rw [if_neg h]; simp
  · intro h
    simp [h]

theorem E_coeff (i : Fin (Tag.rank .E6)) (v : Fin e6Data.d →₀ k) (b : Fin e6Data.d) :
    (e6Data.rootOp k (Pi.single i 1)) v (e6Data_valid.sRefl i b) = if e6Data.wt b i = -1 then v b else 0 := by
  rw [apply_coeff]
  rw [Finsupp.sum_eq_single b]
  · rw [e6Data_valid.rootOp_single_apply]
    by_cases h : e6Data.wt b i = -1
    · simp [h]
    · simp [h]
  · intro c _ hc
    rw [e6Data_valid.rootOp_single_apply]
    by_cases h : e6Data.wt c i = -1
    · rw [if_pos h, Finsupp.single_apply, if_neg (fun e => hc (e6Data_valid.sRefl_injective i e)), mul_zero]
    · rw [if_neg h]; simp
  · intro h
    simp [h]

theorem toWeight_single_apply (i j : Fin (Tag.rank .E6)) :
    MinData.toWeight (τ := .E6) (Pi.single i 1) j = (Tag.cartan .E6) j i := by
  simp only [MinData.toWeight]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl; simp [Pi.single_apply, hl]
  · simp

/-- degree of the reflected weight -/
theorem gdeg_sRefl (i : Fin (Tag.rank .E6)) (a : Fin e6Data.d) :
    gdeg cHt (e6Data_valid.sRefl i a) = gdeg cHt a - (e6Data.wt a i : ℚ) := by
  unfold gdeg
  have h := e6Data_valid.wt_sRefl i a
  have hj : ∀ j, (e6Data.wt (e6Data_valid.sRefl i a) j : ℚ) =
      (e6Data.wt a j : ℚ) - (e6Data.wt a i : ℚ) * (((Tag.cartan .E6) j i : ℤ) : ℚ) := by
    intro j
    have := congrFun h j
    rw [MinData.reflectWeight] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toWeight_single_apply] at this
    rw [this]
    push_cast
    ring
  simp_rw [hj, mul_sub, Finset.sum_sub_distrib]
  congr 1
  have := cHt_spec i
  calc ∑ j, cHt j * ((e6Data.wt a i : ℚ) * (((Tag.cartan .E6) j i : ℤ) : ℚ))
      = (e6Data.wt a i : ℚ) * ∑ j, cHt j * (((Tag.cartan .E6) j i : ℤ) : ℚ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = e6Data.wt a i := by rw [this, mul_one]

theorem ker_central {U : fixedGroup k θ} (h : e6IsogenyFixed θ U = 1) :
    (U : e6Data_valid.minGroup k) ∈ Subgroup.center (e6Data_valid.minGroup k) :=
  ker_e6IsogenyT_le_center k (by rw [MonoidHom.mem_ker]; exact Subtype.ext h)

theorem F_comm {U : fixedGroup k θ} (h : e6IsogenyFixed θ U = 1) (i : Fin (Tag.rank .E6)) :
    e6Data.rootOp k (-Pi.single i 1) * e6Data_valid.endo k (U : e6Data_valid.minGroup k) =
      e6Data_valid.endo k (U : e6Data_valid.minGroup k) * e6Data.rootOp k (-Pi.single i 1) := by
  have h1 := Subgroup.mem_center_iff.1 (ker_central h) (e6Data_valid.xm k (-Pi.single i 1) 1)
  have h2 := congrArg (e6Data_valid.endo k) h1
  rw [e6Data_valid.endo_mul, e6Data_valid.endo_mul, e6Data_valid.endo_xm, one_smul] at h2
  rw [mul_add, add_mul, mul_one, one_mul] at h2
  exact add_left_cancel (a := e6Data_valid.endo k (U : e6Data_valid.minGroup k)) (by
    simpa [add_comm, add_left_comm] using h2)

/-- `Pos` meets the kernel of the adjoint isogeny trivially -/
theorem pos_ker {U : fixedGroup k θ} (hU : U ∈ Pos (θ := θ)) (h : e6IsogenyFixed θ U = 1) : U = 1 := by
  classical
  set M := e6Data_valid.endo k (U : e6Data_valid.minGroup k) with hM
  have hN : LiftsBy (gdeg cHt) 1 (M - 1) := (pos_mem_liftSub θ hU).1
  have hcomm : ∀ i, e6Data.rootOp k (-Pi.single i 1) * (M - 1) = (M - 1) * e6Data.rootOp k (-Pi.single i 1) := by
    intro i
    rw [mul_sub, sub_mul, mul_one, one_mul, F_comm h i]
  by_contra hne
  have hM1 : M - 1 ≠ 0 := by
    intro h0
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact sub_eq_zero.1 h0
  obtain ⟨a0, ha0⟩ : ∃ a, (M - 1) (Finsupp.single a 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hM1 (ext_single hcon)
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun a => (M - 1) (Finsupp.single a 1) ≠ 0)
    (gdeg cHt) ⟨a0, by simpa using ha0⟩
  have haN : (M - 1) (Finsupp.single a 1) ≠ 0 := (Finset.mem_filter.1 ha).2
  set v := (M - 1) (Finsupp.single a 1) with hv
  have hFv : ∀ i, e6Data.rootOp k (-Pi.single i 1) v = 0 := by
    intro i
    have e : e6Data.rootOp k (-Pi.single i 1) v = (M - 1) (e6Data.rootOp k (-Pi.single i 1) (Finsupp.single a 1)) := by
      rw [hv]
      exact (LinearMap.congr_fun (hcomm i) (Finsupp.single a 1))
    rw [e, e6Data_valid.rootOp_neg_single_apply]
    by_cases hw : e6Data.wt a i = 1
    · rw [if_pos hw]
      by_contra hne2
      have hmem : e6Data_valid.sRefl i a ∈ Finset.univ.filter fun a => (M - 1) (Finsupp.single a 1) ≠ 0 := by
        simpa using hne2
      have := hmin _ hmem
      rw [gdeg_sRefl, hw] at this
      norm_num at this
    · rw [if_neg hw, map_zero]
  obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact haN (Finsupp.ext hcon)
  have hbi : ∀ i, e6Data.wt b i ≠ 1 := by
    intro i hw
    have := F_coeff i v b
    rw [hFv i, if_pos hw] at this
    exact hb this.symm
  have h1 := lowest_deg' b a hbi
  have h2 := hN a b (by simpa [hv] using hb)
  linarith

theorem gdeg_neg (c : Fin (Tag.rank .E6) → ℚ) (x : Fin e6Data.d) :
    gdeg (fun l => - c l) x = - gdeg c x := by
  simp [gdeg, neg_mul, Finset.sum_neg_distrib]

theorem E_comm {U : fixedGroup k θ} (h : e6IsogenyFixed θ U = 1) (i : Fin (Tag.rank .E6)) :
    e6Data.rootOp k (Pi.single i 1) * e6Data_valid.endo k (U : e6Data_valid.minGroup k) =
      e6Data_valid.endo k (U : e6Data_valid.minGroup k) * e6Data.rootOp k (Pi.single i 1) := by
  have h1 := Subgroup.mem_center_iff.1 (ker_central h) (e6Data_valid.xm k (Pi.single i 1) 1)
  have h2 := congrArg (e6Data_valid.endo k) h1
  rw [e6Data_valid.endo_mul, e6Data_valid.endo_mul, e6Data_valid.endo_xm, one_smul] at h2
  rw [mul_add, add_mul, mul_one, one_mul] at h2
  exact add_left_cancel (a := e6Data_valid.endo k (U : e6Data_valid.minGroup k)) (by
    simpa [add_comm, add_left_comm] using h2)

/-- `Neg` meets the kernel of the adjoint isogeny trivially -/
theorem neg_ker {V : fixedGroup k θ} (hV : V ∈ Neg (θ := θ)) (h : e6IsogenyFixed θ V = 1) : V = 1 := by
  classical
  set M := e6Data_valid.endo k (V : e6Data_valid.minGroup k) with hM
  have hN : LiftsBy (gdeg (fun j => - cHt j)) 1 (M - 1) := (neg_mem_liftSub θ hV).1
  have hcomm : ∀ i, e6Data.rootOp k (Pi.single i 1) * (M - 1) = (M - 1) * e6Data.rootOp k (Pi.single i 1) := by
    intro i
    rw [mul_sub, sub_mul, mul_one, one_mul, E_comm h i]
  by_contra hne
  have hM1 : M - 1 ≠ 0 := by
    intro h0
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact sub_eq_zero.1 h0
  obtain ⟨a0, ha0⟩ : ∃ a, (M - 1) (Finsupp.single a 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hM1 (ext_single hcon)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun a => (M - 1) (Finsupp.single a 1) ≠ 0)
    (gdeg cHt) ⟨a0, by simpa using ha0⟩
  have haN : (M - 1) (Finsupp.single a 1) ≠ 0 := (Finset.mem_filter.1 ha).2
  set v := (M - 1) (Finsupp.single a 1) with hv
  have hEv : ∀ i, e6Data.rootOp k (Pi.single i 1) v = 0 := by
    intro i
    have e : e6Data.rootOp k (Pi.single i 1) v = (M - 1) (e6Data.rootOp k (Pi.single i 1) (Finsupp.single a 1)) := by
      rw [hv]
      exact (LinearMap.congr_fun (hcomm i) (Finsupp.single a 1))
    rw [e, e6Data_valid.rootOp_single_apply]
    by_cases hw : e6Data.wt a i = -1
    · rw [if_pos hw]
      by_contra hne2
      have hmem : e6Data_valid.sRefl i a ∈ Finset.univ.filter fun a => (M - 1) (Finsupp.single a 1) ≠ 0 := by
        simpa using hne2
      have := hmax _ hmem
      rw [gdeg_sRefl, hw] at this
      norm_num at this
    · rw [if_neg hw, map_zero]
  obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact haN (Finsupp.ext hcon)
  have hbi : ∀ i, e6Data.wt b i ≠ -1 := by
    intro i hw
    have := E_coeff i v b
    rw [hEv i, if_pos hw] at this
    exact hb this.symm
  have h1 := highest_deg' b a hbi
  have h2 := hN a b (by simpa [hv] using hb)
  rw [gdeg_neg, gdeg_neg] at h2
  linarith

end CFSG.LeanEval.Ore.TwistedE6Core
