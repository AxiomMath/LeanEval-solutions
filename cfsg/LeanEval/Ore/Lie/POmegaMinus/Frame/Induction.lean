module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.ConjEmb
public import LeanEval.Ore.Lie.POmegaMinus.Frame.Inputs

/-!
# The induction for `frame_exists`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

/-- the invariant carried by the induction. -/
@[expose] def FrameDet (b c : K) (g : GL (Idx m) K) : Prop :=
  ∃ k ∈ IsoG (Q m K b c), FrameCond b c g k ∧
    (tEE ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K)).det = 1

theorem frameDet_one (b c : K) : FrameDet b c (1 : GL (Idx m) K) := by
  refine ⟨1, (IsoG _).one_mem, ?_, ?_⟩
  · rw [frameCond_conj b c (IsoG _).one_mem, inv_one, one_mul, mul_one, frameCond_one_iff]
    refine ⟨?_, fun a => ?_⟩
    · have : (Matrix.of fun i j : Fin m => Bf b c (act (1 : GL (Idx m) K) (Pi.single (.inl i) 1))
          (Pi.single (.inr (.inl j)) 1)) = 1 := by
        ext i j
        simp [act_one, Bf, Matrix.one_apply, Pi.single_apply, Finset.sum_ite_eq]
        simp [eq_comm]
      rw [this]; simp
    · simp [act_one]
  · have : tEE (1 : Matrix (Idx m) (Idx m) K) = 1 := by
      ext i j; simp [tEE, Matrix.one_apply]
    simp [this]

theorem frameGood_step (b c : K) {g k₀ : GL (Idx (m + 1)) K} {G : GL (Idx m) K} (hk₀ : k₀ ∈ IsoG (Q (m + 1) K b c))
    (w₁ w₂ : Idx (m + 1) → K) (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0)
    (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0)
    (hdec : k₀ * g * k₀⁻¹ = zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂)
    (hG : FrameDet b c G) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), FrameCond b c g k ∧ FramePGood g k := by
  obtain ⟨k', hk', hF, hd⟩ := hG
  have hEI : embGL0 m K k' ∈ IsoG (Q (m + 1) K b c) := emb0_mem_isoG b c hk'
  have hkI : k₀⁻¹ * embGL0 m K k' ∈ IsoG (Q (m + 1) K b c) :=
    (IsoG _).mul_mem ((IsoG _).inv_mem hk₀) hEI
  obtain ⟨w₁', w₂', h₁', h₂', hc⟩ := conj_emb b c hk' G w₁ w₂ h₁ h₂
  have hconj : (k₀⁻¹ * embGL0 m K k')⁻¹ * g * (k₀⁻¹ * embGL0 m K k') =
      (embGL0 m K k')⁻¹ * (k₀ * g * k₀⁻¹) * embGL0 m K k' := by group
  have hform : (k₀⁻¹ * embGL0 m K k')⁻¹ * g * (k₀⁻¹ * embGL0 m K k') =
      zlow b c w₁' h₁' * embGL0 m K (k'⁻¹ * G * k') * zup b c w₂' h₂' := by
    rw [hconj, hdec, hc]
  have hF' : FrameCond b c (k'⁻¹ * G * k') 1 := (frameCond_conj b c hk' G).1 hF
  obtain ⟨hdet, h00⟩ := tEE_det_step b c (k'⁻¹ * G * k') w₁' w₂' h₁' h₂'
  refine ⟨_, hkI, (frameCond_conj b c hkI g).2 (by rw [hform]; exact frameCond_step b c _ _ _ _ hF'), ?_⟩
  unfold FramePGood
  rw [hform]
  refine ⟨by rw [hdet]; exact hd, ?_⟩
  by_cases hs : ∃ a : K, tEE (((zlow b c w₁' h₁' * embGL0 m K (k'⁻¹ * G * k') * zup b c w₂' h₂' :
      GL (Idx (m + 1)) K) : Matrix (Idx (m + 1)) (Idx (m + 1)) K)) = a • 1
  · obtain ⟨a, ha⟩ := hs
    left
    have : a = 1 := by
      have h := h00
      rw [ha] at h
      simpa using h
    rw [ha, this, one_smul]
  · right
    intro a ha
    exact hs ⟨a, ha⟩

end CFSG.LeanEval.Ore.OmegaMinus
