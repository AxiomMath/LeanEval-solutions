module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.Span

/-!
# The span condition for `zlow · emb G · zup`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem act_zup_of (b c : K) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0)
    (x : Idx (m + 1) → K) (hx : x (.inr (.inl 0)) = 0) :
    act (zup b c w hw) x = x - Bf b c x w • E0 m := by
  unfold zup
  rw [act_eichGL]
  unfold eichFun
  have : Bf b c x (E0 m) = 0 := by rw [Bf_E0_right]; exact hx
  rw [this]; simp

theorem act_zlow_of (b c : K) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0)
    (x : Idx (m + 1) → K) (hx : x (.inl 0) = 0) :
    act (zlow b c w hw) x = x - Bf b c x w • F0 m := by
  unfold zlow
  rw [act_eichGL]
  unfold eichFun
  have : Bf b c x (F0 m) = 0 := by rw [Bf_F0_right]; exact hx
  rw [this]; simp

theorem act_zlow_inv_of (b c : K) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0)
    (x : Idx (m + 1) → K) (hx : x (.inl 0) = 0) :
    act (zlow b c w hw)⁻¹ x = x + Bf b c x w • F0 m := by
  rw [zlow_inv b c w hw ⟨by simp [hw.1], by simp [hw.2]⟩]
  unfold zlow
  rw [act_eichGL]
  unfold eichFun
  have : Bf b c x (F0 m) = 0 := by rw [Bf_F0_right]; exact hx
  rw [this, Bf_neg_right]; simp

/-- the frame spans for the peeled element. -/
theorem span_step (b c : K) (G : GL (Idx m) K) (w₁ w₂ : Idx (m + 1) → K)
    (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0) (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0)
    (hspan : ∀ a : Fin 2, act G (Pi.single (.inr (.inr a)) 1) - Pi.single (.inr (.inr a)) 1 ∈
      Submodule.span K (Set.range (fun i : Fin m => act G (Pi.single (.inl i) 1)) ∪
        Set.range (fun j : Fin m => (Pi.single (.inr (.inl j)) 1 : Idx m → K))))
    (a : Fin 2) :
    act (zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂) (Pi.single (.inr (.inr a)) 1) -
        Pi.single (.inr (.inr a)) 1 ∈
      Submodule.span K (Set.range (fun i : Fin (m + 1) =>
          act (zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂) (Pi.single (.inl i) 1)) ∪
        Set.range (fun j : Fin (m + 1) => (Pi.single (.inr (.inl j)) 1 : Idx (m + 1) → K))) := by
  set X := embGL0 m K G with hX
  set zl := zlow b c w₁ h₁ with hzl
  set zu := zup b c w₂ h₂ with hzu
  set T := Submodule.span K (Set.range (fun i : Fin (m + 1) => act (zl * X * zu) (Pi.single (.inl i) 1)) ∪
        Set.range (fun j : Fin (m + 1) => (Pi.single (.inr (.inl j)) 1 : Idx (m + 1) → K))) with hT
  set S0 := Submodule.span K (Set.range (fun i : Fin (m + 1) => act X (Pi.single (.inl i) 1)) ∪
        Set.range (fun j : Fin (m + 1) => (Pi.single (.inr (.inl j)) 1 : Idx (m + 1) → K))) with hS0
  have hE0 : (Pi.single (.inl 0) 1 : Idx (m + 1) → K) = E0 m := rfl
  have hF0 : (Pi.single (.inr (.inl 0)) 1 : Idx (m + 1) → K) = F0 m := rfl
  have hgen : ∀ i : Fin (m + 1), act (zl * X * zu) (Pi.single (.inl i) 1) ∈ T := fun i =>
    Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hfv : ∀ j : Fin (m + 1), (Pi.single (.inr (.inl j)) 1 : Idx (m + 1) → K) ∈ T := fun j =>
    Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  -- `zl` maps `S0` into `T`
  have hzlS : ∀ s ∈ S0, act zl s ∈ T := by
    intro s hs
    have hle : S0 ≤ T.comap (Matrix.mulVecLin (zl : Matrix (Idx (m + 1)) (Idx (m + 1)) K)) := by
      rw [hS0]
      refine Submodule.span_le.2 ?_
      rintro s (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · show act zl (act X (Pi.single (.inl i) 1)) ∈ T
        have h0 : act (zl * X * zu) (Pi.single (.inl 0) 1) = act zl (E0 m) := by
          rw [hE0, act_mul, act_mul, act_zup_E0, emb0_fix_E0]
        have hi : act (zl * X * zu) (Pi.single (.inl i) 1) = act zl (act X (Pi.single (.inl i) 1)) -
            Bf b c (Pi.single (.inl i) 1) w₂ • act zl (E0 m) := by
          rw [act_mul, act_mul, act_zup_ev, act_sub, act_smul, emb0_fix_E0, act_sub, act_smul]
        have : act zl (act X (Pi.single (.inl i) 1)) = act (zl * X * zu) (Pi.single (.inl i) 1) +
            Bf b c (Pi.single (.inl i) 1) w₂ • act (zl * X * zu) (Pi.single (.inl 0) 1) := by
          rw [h0, hi]; abel
        rw [this]
        exact T.add_mem (hgen i) (T.smul_mem _ (hgen 0))
      · show act zl (Pi.single (.inr (.inl j)) 1) ∈ T
        rw [act_zlow_of b c w₁ h₁ _ (by simp), hF0.symm]
        exact T.sub_mem (hfv j) (T.smul_mem _ (hfv 0))
    exact hle hs
  -- vectors of the small span embed into `S0`
  have hext : ∀ u ∈ Submodule.span K (Set.range (fun i : Fin m => act G (Pi.single (.inl i) 1)) ∪
        Set.range (fun j : Fin m => (Pi.single (.inr (.inl j)) 1 : Idx m → K))), ext0 u ∈ S0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [ext0_act_ev]; exact Submodule.subset_span (Or.inl ⟨i.succ, rfl⟩)
      · rw [ext0_fv]; exact Submodule.subset_span (Or.inr ⟨j.succ, rfl⟩)
    | zero => rw [ext0_zero]; exact S0.zero_mem
    | add x y _ _ ihx ihy => rw [ext0_add]; exact S0.add_mem ihx ihy
    | smul r x _ ih => rw [ext0_smul]; exact S0.smul_mem _ ih
  set x : Idx (m + 1) → K := Pi.single (.inr (.inr a)) 1 with hx
  set x' : Idx m → K := Pi.single (.inr (.inr a)) 1 with hx'
  have hx0 : x (.inl 0) = 0 := by simp [hx]
  have hx1 : x (.inr (.inl 0)) = 0 := by simp [hx]
  have hr : restr x = x' := by
    funext p
    rcases p with (p | p | p) <;> simp [hx, hx', restr, ι0, splitFun0, Pi.single_apply]
  have hdiff : act X x - x = ext0 (act G x' - x') := by
    rw [eq_ext0 (act X x - x) (by rw [Pi.sub_apply, hX, act_emb0_e0, hx0, sub_self]) (by rw [Pi.sub_apply, hX, act_emb0_f0, hx1, sub_self])]
    congr 1
    funext p
    simp only [restr, Pi.sub_apply]
    have := congrFun (restr_act_emb0 G x) p
    simp only [restr] at this
    have h3 : x (ι0 m p) = restr x p := rfl
    rw [this, h3, hr]
    rfl
  have hz : act zl⁻¹ (act (zl * X * zu) x - x) ∈ S0 := by
    rw [act_sub, act_mul, act_mul, act_inv_act, act_zup_of b c w₂ h₂ x hx1,
      act_zlow_inv_of b c w₁ h₁ x hx0, act_sub, act_smul, emb0_fix_E0]
    have e : act X x - Bf b c x w₂ • E0 m - (x + Bf b c x w₁ • F0 m) =
        (act X x - x) - Bf b c x w₂ • act X (Pi.single (.inl 0) 1) - Bf b c x w₁ • Pi.single (.inr (.inl 0)) 1 := by
      rw [hE0, emb0_fix_E0, hF0]; abel
    rw [e, hdiff]
    exact S0.sub_mem (S0.sub_mem (hext _ (hspan a)) (S0.smul_mem _ (Submodule.subset_span (Or.inl ⟨0, rfl⟩))))
      (S0.smul_mem _ (Submodule.subset_span (Or.inr ⟨0, rfl⟩)))
  have := hzlS _ hz
  rwa [act_act_inv] at this

end CFSG.LeanEval.Ore.OmegaMinus
