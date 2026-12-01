module

public import LeanEval.Ore.Lie.TwistedE6.G.Base4

/-!
# ²E₆ base case (I3-base), layer 5: `Rad j`, `NegRad j` lift the node-`j` gradings; two-level raising
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6

variable {k : Type} [Field k] (θ : k →+* k)

theorem rad_mem_liftSub (j : Fin (Tag.rank .F4)) {U : fixedGroup k θ} (hU : U ∈ Rad (θ := θ) j) :
    (U : e6Data_valid.minGroup k) ∈ liftSub k (gdeg (cOut (fnode j))) := by
  have h := iSup_twistedRootGroup_le_Q θ (fun β => 0 < ht β ∧ β ≠ Pi.single (fnode j) 1) hU
  rw [Subgroup.mem_comap] at h
  refine iSup_rootGroup_le_liftSub (cOut (fnode j)) (wOut (fnode j)) (cOut_spec (fnode j)) _ ?_ h
  intro γ hγ
  refine ⟨hγ.1, out_pos (fnode j) hγ.1 ?_ hγ.2.2⟩
  have := hγ.2.1
  rwa [ht_proj] at this

theorem negrad_mem_liftSub (j : Fin (Tag.rank .F4)) {V : fixedGroup k θ} (hV : V ∈ NegRad (θ := θ) j) :
    (V : e6Data_valid.minGroup k) ∈ liftSub k (gdeg (fun l => - cOut (fnode j) l)) := by
  have h := iSup_twistedRootGroup_le_Q θ (fun β => ht β < 0 ∧ β ≠ -Pi.single (fnode j) 1) hV
  rw [Subgroup.mem_comap] at h
  refine iSup_rootGroup_le_liftSub (fun l => - cOut (fnode j) l) (fun i => - wOut (fnode j) i)
    (fun i => by simp only [neg_mul, Finset.sum_neg_distrib, cOut_spec (fnode j) i]; simp) _ ?_ h
  intro γ hγ
  refine ⟨hγ.1, out_neg (fnode j) hγ.1 ?_ hγ.2.2⟩
  have := hγ.2.1
  rwa [ht_proj] at this

theorem sum_fnode (f : Fin (Tag.rank .F4) → ℚ) : ∑ j, f (fnode j) = ∑ j, f j := by
  let e : Fin (Tag.rank .F4) ≃ Fin (Tag.rank .F4) :=
    ⟨fnode, fnode, fun j => by ext; simp only [fnode]; have := j.2; change j.val < 4 at this; omega,
      fun j => by ext; simp only [fnode]; have := j.2; change j.val < 4 at this; omega⟩
  exact Fintype.sum_equiv e _ _ (fun j => rfl)

theorem sum_cOut_fnode (a : Fin e6Data.d) : ∑ j, gdeg (cOut (fnode j)) a = 3 * gdeg cHt a := by
  rw [sum_fnode (fun j => gdeg (cOut j) a), sum_cOut]

/-- integer form of `cHt` -/
@[expose] def cHtZ : Fin (Tag.rank .E6) → ℤ := ![8, 11, 15, 21, 15, 8]

theorem gdeg_cHt_int (a : Fin e6Data.d) : gdeg cHt a = ((∑ j, cHtZ j * e6Data.wt a j : ℤ) : ℚ) := by
  have h : ∀ j, cHt j = (cHtZ j : ℚ) := by
    decide +kernel
  unfold gdeg
  push_cast
  exact Finset.sum_congr rfl fun j _ => by rw [h]

theorem tw27_raises_two {U : fixedGroup k θ} (h : ∀ j, U ∈ Rad (θ := θ) j) :
    RaisesHt27 2 (tM27 θ U - 1) := by
  unfold RaisesHt27
  intro a b hab
  simp only [Nat.cast_ofNat]
  have hj : ∀ j, gdeg (cOut (fnode j)) a + 1 ≤ gdeg (cOut (fnode j)) b := fun j => (rad_mem_liftSub θ j (h j)).1 a b hab
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (Tag.rank .F4)))) => hj j)
  rw [Finset.sum_add_distrib, sum_cOut_fnode, sum_cOut_fnode] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
  rw [gdeg_cHt_int, gdeg_cHt_int] at hs ⊢
  have h4 : (Tag.rank .F4) = 4 := rfl
  rw [h4] at hs
  have hz : (3 * ((∑ j, cHtZ j * e6Data.wt a j : ℤ) : ℚ) + 4 ≤ 3 * ((∑ j, cHtZ j * e6Data.wt b j : ℤ) : ℚ)) := by
    simpa using hs
  have hz' : 3 * (∑ j, cHtZ j * e6Data.wt a j) + 4 ≤ 3 * (∑ j, cHtZ j * e6Data.wt b j) := by
    exact_mod_cast hz
  have h2 : ∑ j, cHtZ j * e6Data.wt a j + 2 ≤ ∑ j, cHtZ j * e6Data.wt b j := by omega
  have h3 : ((∑ j, cHtZ j * e6Data.wt a j : ℤ) : ℚ) + 2 ≤ ((∑ j, cHtZ j * e6Data.wt b j : ℤ) : ℚ) := by
    exact_mod_cast h2
  linarith

theorem tw27_lowers_two {V : fixedGroup k θ} (h : ∀ j, V ∈ NegRad (θ := θ) j) :
    LowersHt27 2 (tM27 θ V - 1) := by
  unfold LowersHt27
  intro a b hab
  simp only [Nat.cast_ofNat]
  have hj : ∀ j, gdeg (fun l => - cOut (fnode j) l) a + 1 ≤ gdeg (fun l => - cOut (fnode j) l) b :=
    fun j => (negrad_mem_liftSub θ j (h j)).1 a b hab
  have hneg : ∀ (c : Fin (Tag.rank .E6) → ℚ) (x : Fin e6Data.d), gdeg (fun l => - c l) x = - gdeg c x := by
    intro c x; simp [gdeg, neg_mul, Finset.sum_neg_distrib]
  simp only [hneg] at hj ⊢
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (Tag.rank .F4)))) => hj j)
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, sum_cOut_fnode, sum_cOut_fnode] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
  rw [gdeg_cHt_int, gdeg_cHt_int] at hs ⊢
  have h4 : (Tag.rank .F4) = 4 := rfl
  rw [h4] at hs
  have hz : (3 * ((∑ j, cHtZ j * e6Data.wt b j : ℤ) : ℚ) + 4 ≤ 3 * ((∑ j, cHtZ j * e6Data.wt a j : ℤ) : ℚ)) := by
    rw [nsmul_eq_mul] at hs; push_cast at hs ⊢; linarith
  have hz' : 3 * (∑ j, cHtZ j * e6Data.wt b j) + 4 ≤ 3 * (∑ j, cHtZ j * e6Data.wt a j) := by
    exact_mod_cast hz
  have : ∑ j, cHtZ j * e6Data.wt b j + 2 ≤ ∑ j, cHtZ j * e6Data.wt a j := by omega
  have : ((∑ j, cHtZ j * e6Data.wt b j : ℤ) : ℚ) + 2 ≤ ((∑ j, cHtZ j * e6Data.wt a j : ℤ) : ℚ) := by
    exact_mod_cast this
  linarith

end CFSG.LeanEval.Ore.TwistedE6Core
