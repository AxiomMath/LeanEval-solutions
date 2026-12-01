module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Setup
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Levi.Abstract

/-!
# Coordinates for the Levi lemma (node `wOm-levi`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om.Levi

open Matrix CFSG.Open QuadraticMap Module CFSG.ClassicalGroups.Orthogonal CFSG.LieType.SeitzGeneration

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Coordinate vectors. -/
@[expose] def ex (i : Fin m) : OI m κ → K := Pi.single (.inl (.inl i)) 1
@[expose] def ey (i : Fin m) : OI m κ → K := Pi.single (.inr i) 1
@[expose] def ez (k : κ) : OI m κ → K := Pi.single (.inl (.inr k)) 1

theorem polar_Qform (M₀ : Matrix κ κ K) (v w : OI m κ → K) :
    polar (Qform m M₀) v w = Pf M₀ v w := by
  simp only [polar, Qform_apply, Qf_add]
  ring

theorem Pf_comm (M₀ : Matrix κ κ K) (v w : OI m κ → K) : Pf M₀ v w = Pf M₀ w v := by
  have hN : (M₀ + M₀ᵀ)ᵀ = M₀ + M₀ᵀ := by simp [Matrix.transpose_add, add_comm]
  have : vz v ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ vz w) = vz w ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ vz v) := by
    calc vz v ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ vz w) = (vz v ᵥ* (M₀ + M₀ᵀ)) ⬝ᵥ vz w :=
          Matrix.dotProduct_mulVec _ _ _
      _ = (vz v ᵥ* (M₀ + M₀ᵀ)ᵀ) ⬝ᵥ vz w := by rw [hN]
      _ = ((M₀ + M₀ᵀ) *ᵥ vz v) ⬝ᵥ vz w := by rw [Matrix.vecMul_transpose]
      _ = vz w ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ vz v) := dotProduct_comm _ _
  simp only [Pf, this]
  rw [add_comm (vx v ⬝ᵥ vy w)]

@[simp] theorem vx_ex (i : Fin m) : vx (ex i : OI m κ → K) = Pi.single i 1 := by
  ext j; simp [ex, vx, Pi.single_apply]
@[simp] theorem vy_ex (i : Fin m) : vy (ex i : OI m κ → K) = 0 := by
  ext j; simp [ex, vy, Pi.single_apply]
@[simp] theorem vz_ex (i : Fin m) : vz (ex i : OI m κ → K) = 0 := by
  ext j; simp [ex, vz, Pi.single_apply]
@[simp] theorem vx_ey (i : Fin m) : vx (ey i : OI m κ → K) = 0 := by
  ext j; simp [ey, vx, Pi.single_apply]
@[simp] theorem vy_ey (i : Fin m) : vy (ey i : OI m κ → K) = Pi.single i 1 := by
  ext j; simp [ey, vy, Pi.single_apply]
@[simp] theorem vz_ey (i : Fin m) : vz (ey i : OI m κ → K) = 0 := by
  ext j; simp [ey, vz, Pi.single_apply]
@[simp] theorem vx_ez (k : κ) : vx (ez k : OI m κ → K) = 0 := by
  ext j; simp [ez, vx, Pi.single_apply]
@[simp] theorem vy_ez (k : κ) : vy (ez k : OI m κ → K) = 0 := by
  ext j; simp [ez, vy, Pi.single_apply]
@[simp] theorem vz_ez (k : κ) : vz (ez k : OI m κ → K) = Pi.single k 1 := by
  ext j; simp [ez, vz, Pi.single_apply]

theorem Pf_ex (M₀ : Matrix κ κ K) (i : Fin m) (r : OI m κ → K) : Pf M₀ (ex i) r = vy r i := by
  simp [Pf]

theorem Pf_ey (M₀ : Matrix κ κ K) (i : Fin m) (r : OI m κ → K) : Pf M₀ (ey i) r = vx r i := by
  simp [Pf]

theorem Pf_ez (M₀ : Matrix κ κ K) (k : κ) (r : OI m κ → K) :
    Pf M₀ (ez k) r = ((M₀ + M₀ᵀ) *ᵥ vz r) k := by
  simp [Pf]


section Small

variable (hm : 3 ≤ m)

/-- The first three indices. -/
@[expose] def sm (i : Fin 3) : Fin m := ⟨i, by omega⟩

/-- The "small" coordinates: `e₀,e₁,e₂`, `V₀`, `f₀,f₁,f₂`. -/
@[expose] def jIdx : Fin 3 ⊕ (κ ⊕ Fin 3) → OI m κ
  | .inl i => .inl (.inl (sm hm i))
  | .inr (.inl k) => .inl (.inr k)
  | .inr (.inr i) => .inr (sm hm i)

theorem jIdx_injective : Function.Injective (jIdx (κ := κ) hm) := by
  rintro (i | k | i) (j | l | j) h <;> simp [jIdx, sm, Fin.ext_iff] at h ⊢ <;> try omega

/-- The nondegenerate subspace supported on the small coordinates. -/
@[expose] noncomputable def Usub : Submodule K (OI m κ → K) :=
  LinearMap.range (Function.ExtendByZero.linearMap K K (jIdx (κ := κ) hm))

theorem mem_Usub {v : OI m κ → K} :
    v ∈ Usub hm ↔ ∀ x, x ∉ Set.range (jIdx (κ := κ) hm) → v x = 0 := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ x hx
    rw [Function.ExtendByZero.linearMap_apply, Function.extend_apply' _ _ _ (by
      rintro ⟨j, rfl⟩; exact hx ⟨j, rfl⟩)]
    rfl
  · intro h
    refine ⟨fun j => v (jIdx hm j), ?_⟩
    ext x
    rw [Function.ExtendByZero.linearMap_apply]
    by_cases hx : x ∈ Set.range (jIdx (κ := κ) hm)
    · obtain ⟨j, rfl⟩ := hx
      rw [(jIdx_injective hm).extend_apply]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, rfl⟩; exact hx ⟨j, rfl⟩)]
      exact (h x hx).symm

theorem finrank_Usub : finrank K (Usub (K := K) (κ := κ) hm) = 6 + Fintype.card κ := by
  have hinj : Function.Injective (Function.ExtendByZero.linearMap K K (jIdx (κ := κ) hm)) := by
    classical
    intro f g h
    ext j
    have := congrFun h (jIdx hm j)
    simpa [Function.ExtendByZero.linearMap_apply, (jIdx_injective hm).extend_apply] using this
  rw [Usub, LinearMap.finrank_range_of_inj hinj]
  simp [Module.finrank_fintype_fun_eq_card]
  omega

theorem single_mem_Usub {x : OI m κ} (hx : x ∈ Set.range (jIdx (κ := κ) hm)) :
    (Pi.single x 1 : OI m κ → K) ∈ Usub hm := by
  rw [mem_Usub]
  intro y hy
  have : y ≠ x := fun h => hy (h ▸ hx)
  simp [Pi.single_apply, this]



theorem ex_mem_Usub (i : Fin 3) : (ex (sm hm i) : OI m κ → K) ∈ Usub hm :=
  single_mem_Usub hm ⟨.inl i, rfl⟩

theorem ey_mem_Usub (i : Fin 3) : (ey (sm hm i) : OI m κ → K) ∈ Usub hm :=
  single_mem_Usub hm ⟨.inr (.inr i), rfl⟩

theorem ez_mem_Usub (k : κ) : (ez k : OI m κ → K) ∈ Usub hm :=
  single_mem_Usub hm ⟨.inr (.inl k), rfl⟩

/-- A vector `r` that pairs to zero with all small coordinate vectors vanishes on the small
coordinates. -/
theorem vanish_small (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0) (r : OI m κ → K)
    (h : ∀ s ∈ Usub (K := K) (κ := κ) hm, Pf M₀ s r = 0) :
    (∀ i : Fin 3, vx r (sm hm i) = 0) ∧ (∀ i : Fin 3, vy r (sm hm i) = 0) ∧ vz r = 0 := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have := h _ (ey_mem_Usub hm i)
    rwa [Pf_ey] at this
  · have := h _ (ex_mem_Usub hm i)
    rwa [Pf_ex] at this
  · refine Matrix.eq_zero_of_mulVec_eq_zero hnd (funext fun k => ?_)
    have := h _ (ez_mem_Usub hm k)
    rwa [Pf_ez] at this

theorem polarNondegOn_Usub (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0) :
    PolarNondegOn (Qform m M₀) (Usub (K := K) (κ := κ) hm) := by
  intro x hx hxy
  obtain ⟨h1, h2, h3⟩ := vanish_small hm M₀ hnd x fun s hs => by
    rw [Pf_comm]; rw [← polar_Qform]; exact hxy s hs
  have hout := mem_Usub hm |>.mp hx
  funext idx
  by_cases hidx : idx ∈ Set.range (jIdx (κ := κ) hm)
  · obtain ⟨j, rfl⟩ := hidx
    rcases j with i | k | i
    · exact h1 i
    · exact congrFun h3 k
    · exact h2 i
  · exact hout idx hidx

theorem vanish_of_mem_perp (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0) {r : OI m κ → K}
    (hr : r ∈ OrthBlk.perp (Qform m M₀) (Usub (K := K) (κ := κ) hm)) :
    (∀ i : Fin 3, vx r (sm hm i) = 0) ∧ (∀ i : Fin 3, vy r (sm hm i) = 0) ∧ vz r = 0 :=
  vanish_small hm M₀ hnd r fun s hs => by
    rw [← polar_Qform]; exact OrthBlk.mem_perp.mp hr s hs



/-- Three-dimensional totally singular subspace `⟨e₀,e₁,e₂⟩`. -/
@[expose] noncomputable def Tsub : Submodule K (OI m κ → K) :=
  Submodule.span K (Set.range fun i : Fin 3 => (ex (sm hm i) : OI m κ → K))

theorem Tsub_le_Usub : Tsub (K := K) (κ := κ) hm ≤ Usub hm :=
  Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ex_mem_Usub hm i)

theorem finrank_Tsub : finrank K (Tsub (K := K) (κ := κ) hm) = 3 := by
  have hli : LinearIndependent K fun i : Fin 3 => (ex (sm hm i) : OI m κ → K) := by
    have := (Pi.basisFun K (OI m κ)).linearIndependent.comp
      (fun i : Fin 3 => (Sum.inl (Sum.inl (sm hm i)) : OI m κ)) (by
        intro i j h
        simp only [Sum.inl.injEq, sm, Fin.mk.injEq] at h
        exact Fin.ext h)
    convert this using 1
    ext i : 1
    simp [ex, Pi.basisFun_apply]
  rw [Tsub, finrank_span_eq_card hli]
  simp

/-- The subspace `{vy = 0, vz = 0}`. -/
def S0 : Submodule K (OI m κ → K) where
  carrier := {v | vy v = 0 ∧ vz v = 0}
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · ext i
      have := congrFun h1 i
      simp only [vy, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      rw [this, mul_zero]
    · ext i
      have := congrFun h2 i
      simp only [vz, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      rw [this, mul_zero]

theorem Tsub_singular (M₀ : Matrix κ κ K) : ∀ x ∈ Tsub (K := K) (κ := κ) hm, Qform m M₀ x = 0 := by
  have : Tsub (K := K) (κ := κ) hm ≤ S0 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨vy_ex _, vz_ex _⟩
  intro x hx
  obtain ⟨h1, h2⟩ := this hx
  rw [Qform_apply, Qf, h1, h2]
  simp

theorem polarBilin_Qform_nondegenerate (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0) :
    (polarBilin (Qform m M₀)).Nondegenerate := by
  have key : ∀ r : OI m κ → K, (∀ w, Pf M₀ w r = 0) → r = 0 := by
    intro r h
    funext idx
    rcases idx with (i | k) | i
    · simpa [vx] using (by rw [← Pf_ey]; exact h _ : vx r i = 0)
    · have : vz r = 0 := by
        refine Matrix.eq_zero_of_mulVec_eq_zero hnd (funext fun k => ?_)
        rw [← Pf_ez]; exact h _
      exact congrFun this k
    · simpa [vy] using (by rw [← Pf_ex]; exact h _ : vy r i = 0)
  constructor
  · intro x hx
    apply key
    intro w
    have := hx w
    rw [polarBilin_apply_apply] at this
    rw [← polar_Qform, polar_comm]
    exact this
  · intro x hx
    apply key
    intro w
    have := hx w
    rw [polarBilin_apply_apply] at this
    rw [← polar_Qform]
    exact this

end Small

theorem card_linearEquiv_le {K U : Type} [Field K] [Finite K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] : Nat.card (U ≃ₗ[K] U) ≤ Nat.card K ^ (finrank K U ^ 2) := by
  classical
  have := Fintype.ofFinite K
  let b := Module.finBasis K U
  have e : Nat.card (U →ₗ[K] U) = Nat.card K ^ (finrank K U ^ 2) := by
    rw [Nat.card_congr (LinearMap.toMatrix b b).toEquiv]
    show Nat.card (Fin (finrank K U) → Fin (finrank K U) → K) = _
    simp [Nat.card_fun, _root_.sq, pow_mul]
  have : Finite (U →ₗ[K] U) := by
    exact (Nat.card_pos_iff.mp (by rw [e]; exact pow_pos Nat.card_pos _)).2
  rw [← e]
  exact Nat.card_le_card_of_injective (fun f : U ≃ₗ[K] U => (f : U →ₗ[K] U))
    (fun f g h => LinearEquiv.ext fun x => LinearMap.congr_fun h x)

end NikolovSegal.Quasisimple.Width.Om.Levi
