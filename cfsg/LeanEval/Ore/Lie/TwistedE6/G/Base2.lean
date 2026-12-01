module

public import LeanEval.Ore.Lie.TwistedE6.G.Base1
public import LeanEval.Ore.Lie.TwistedE6.G.Core

/-!
# ²E₆ base case (I3-base), layer 2: the raising subgroup, `Pos` raises and `Neg` lowers the height grading
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6

variable {k : Type} [Field k]

/-- `g` and `g⁻¹` both raise `deg` by at least `1` (on `g - 1`) -/
@[expose] def liftSub (k : Type*) [Field k] (deg : Fin e6Data.d → ℚ) :
    Subgroup (e6Data_valid.minGroup k) where
  carrier := {g | LiftsBy deg 1 (e6Data_valid.endo k g - 1) ∧ LiftsBy deg 1 (e6Data_valid.endo k g⁻¹ - 1)}
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [e6Data_valid.endo_one, sub_self]; exact LiftsBy.zero
    · rw [inv_one, e6Data_valid.endo_one, sub_self]; exact LiftsBy.zero
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    have key : ∀ X Y : Module.End k (Fin e6Data.d →₀ k), LiftsBy (k := k) deg 1 (X - 1) →
        LiftsBy deg 1 (Y - 1) → LiftsBy deg 1 (X * Y - 1) := by
      intro X Y hX hY
      have e : X * Y - 1 = (X - 1) * (Y - 1) + (X - 1) + (Y - 1) := by noncomm_ring
      rw [e]
      exact (((hX.mul hY).mono (by norm_num)).add hX).add hY
    refine ⟨?_, ?_⟩
    · rw [e6Data_valid.endo_mul]; exact key _ _ hg1 hh1
    · rw [mul_inv_rev, e6Data_valid.endo_mul]; exact key _ _ hh2 hg2
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    refine ⟨?_, ?_⟩
    · exact hg2
    · rw [inv_inv]; exact hg1

theorem mem_liftSub {deg : Fin e6Data.d → ℚ} {g : e6Data_valid.minGroup k} :
    g ∈ liftSub k deg ↔ LiftsBy deg 1 (e6Data_valid.endo k g - 1) ∧
      LiftsBy deg 1 (e6Data_valid.endo k g⁻¹ - 1) := Iff.rfl

theorem rootGroup_le_liftSub (c : Fin (Tag.rank .E6) → ℚ) (w : Fin (Tag.rank .E6) → ℤ)
    (hc : ∀ i, ∑ j, c j * (((Tag.cartan .E6) j i : ℤ) : ℚ) = (w i : ℚ))
    {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (hw : 1 ≤ ∑ i, w i * γ i) :
    e6Data_valid.rootGroup k γ ≤ liftSub k (gdeg c) := by
  intro g hg
  obtain ⟨r, rfl⟩ := (e6Data_valid.mem_rootGroup k).1 hg
  have hl := (rootOp_lifts (k := k) c w hc hγ hw).smul r
  refine ⟨?_, ?_⟩
  · rw [e6Data_valid.endo_xm, add_sub_cancel_left]; exact hl
  · rw [e6Data_valid.xm_neg, e6Data_valid.endo_xm, add_sub_cancel_left]
    exact (rootOp_lifts (k := k) c w hc hγ hw).smul (-r)

theorem iSup_rootGroup_le_liftSub (c : Fin (Tag.rank .E6) → ℚ) (w : Fin (Tag.rank .E6) → ℤ)
    (hc : ∀ i, ∑ j, c j * (((Tag.cartan .E6) j i : ℤ) : ℚ) = (w i : ℚ))
    (S : Set (Fin (Tag.rank .E6) → ℤ)) (hS : ∀ γ ∈ S, IsRoot .E6 γ ∧ 1 ≤ ∑ i, w i * γ i) :
    (⨆ γ ∈ S, e6Data_valid.rootGroup k γ) ≤ liftSub k (gdeg c) :=
  iSup₂_le fun γ hγ => rootGroup_le_liftSub c w hc (hS γ hγ).1 (hS γ hγ).2

variable (θ : k →+* k)

/-- the matrix (on the 27-dimensional module) of a fixed point -/
@[expose] def tM27 (g : fixedGroup k θ) : Module.End k (Fin e6Data.d →₀ k) :=
  e6Data_valid.endo k (g : e6Data_valid.minGroup k)

theorem ht_eq_sum (γ : Fin (Tag.rank .E6) → ℤ) : ht γ = ∑ i, γ i := rfl

theorem pos_mem_liftSub {U : fixedGroup k θ} (hU : U ∈ Pos (θ := θ)) :
    (U : e6Data_valid.minGroup k) ∈ liftSub k (gdeg cHt) := by
  have hU' : U ∈ ⨆ β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ 0 < ht β}, twistedRootGroup k θ β := by
    unfold Pos at hU
    unfold CFSG.LieType.Steinberg.posUnipotent at hU
    rw [twisted_setOf_pos_eq] at hU
    exact hU
  have h := iSup_twistedRootGroup_le θ (fun h => 0 < h) hU'
  rw [Subgroup.mem_comap] at h
  refine iSup_rootGroup_le_liftSub cHt (fun _ => 1) (fun i => by rw [cHt_spec i]; simp) _ ?_ h
  intro γ hγ
  refine ⟨hγ.1, ?_⟩
  simp only [one_mul]
  have := hγ.2
  rw [ht_eq_sum] at this
  omega

theorem neg_mem_liftSub {V : fixedGroup k θ} (hV : V ∈ Neg (θ := θ)) :
    (V : e6Data_valid.minGroup k) ∈ liftSub k (gdeg (fun j => - cHt j)) := by
  have hV' : V ∈ ⨆ β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ ht β < 0}, twistedRootGroup k θ β := by
    unfold Neg at hV
    unfold CFSG.LieType.Steinberg.negUnipotent at hV
    rw [twisted_setOf_neg_eq] at hV
    exact hV
  have h := iSup_twistedRootGroup_le θ (fun h => h < 0) hV'
  rw [Subgroup.mem_comap] at h
  refine iSup_rootGroup_le_liftSub (fun j => - cHt j) (fun _ => -1)
    (fun i => by simp only [neg_mul, Finset.sum_neg_distrib, cHt_spec i]; simp) _ ?_ h
  intro γ hγ
  refine ⟨hγ.1, ?_⟩
  have := hγ.2
  rw [ht_eq_sum] at this
  simp only [neg_mul, one_mul, Finset.sum_neg_distrib]
  omega

/-- the matrix of `f` raises the height grading by at least `m` -/
@[expose] def RaisesHt27 (m : ℕ) (f : Module.End k (Fin e6Data.d →₀ k)) : Prop :=
  LiftsBy (gdeg cHt) (m : ℚ) f

/-- the matrix of `f` lowers the height grading by at least `m` -/
@[expose] def LowersHt27 (m : ℕ) (f : Module.End k (Fin e6Data.d →₀ k)) : Prop :=
  LiftsBy (gdeg (fun j => - cHt j)) (m : ℚ) f

/-- `Pos` raises the height grading by at least one -/
theorem tw27_raises_one {U : fixedGroup k θ} (hU : U ∈ Pos (θ := θ)) :
    RaisesHt27 1 (tM27 θ U - 1) := by
  have := (pos_mem_liftSub θ hU).1
  unfold RaisesHt27 tM27
  simpa using this

/-- `Neg` lowers the height grading by at least one -/
theorem tw27_lowers_one {V : fixedGroup k θ} (hV : V ∈ Neg (θ := θ)) :
    LowersHt27 1 (tM27 θ V - 1) := by
  have := (neg_mem_liftSub θ hV).1
  unfold LowersHt27 tM27
  simpa using this

end CFSG.LeanEval.Ore.TwistedE6Core
