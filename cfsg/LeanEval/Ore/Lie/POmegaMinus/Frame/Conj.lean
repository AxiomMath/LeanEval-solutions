module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.BigCell
public import LeanEval.Ore.Lie.POmegaMinus.Act

/-!
# Conjugation invariance of `FrameCond`

`FrameCond g k ↔ FrameCond (k⁻¹ g k) 1` for an isometry `k`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem polar_eq_Bf (b c : K) (v w : Idx m → K) : polar (Q m K b c) v w = Bf b c v w := by
  unfold polar; rw [Q_add]; ring

theorem col_eq_act (k : GL (Idx m) K) (j : Idx m) : col k j = act k (Pi.single j 1) := rfl

theorem col_one (j : Idx m) : col (1 : GL (Idx m) K) j = Pi.single j 1 := by
  rw [col_eq_act, act_one]

theorem act_mem_span_iff (k : GL (Idx m) K) (S : Set (Idx m → K)) (x : Idx m → K) :
    act k x ∈ Submodule.span K (act k '' S) ↔ x ∈ Submodule.span K S := by
  have hl : Submodule.span K (act k '' S) = (Submodule.span K S).map (Matrix.mulVecLin (k : Matrix (Idx m) (Idx m) K)) :=
    Submodule.span_image (Matrix.mulVecLin (k : Matrix (Idx m) (Idx m) K))
  rw [hl]
  constructor
  · rintro hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hx
    have : y = x := by
      have h2 : act k y = act k x := hyx
      have := congrArg (act k⁻¹) h2
      rwa [act_inv_act, act_inv_act] at this
    rwa [← this]
  · intro hx
    exact Submodule.mem_map.2 ⟨x, hx, rfl⟩

theorem frameCond_conj (b c : K) {k : GL (Idx m) K} (hk : k ∈ IsoG (Q m K b c)) (g : GL (Idx m) K) :
    FrameCond b c g k ↔ FrameCond b c (k⁻¹ * g * k) 1 := by
  have hg : ∀ x, (g : Matrix (Idx m) (Idx m) K).mulVec (act k x) =
      act k ((((k⁻¹ * g * k : GL (Idx m) K)) : Matrix (Idx m) (Idx m) K).mulVec x) := by
    intro x
    show act g (act k x) = act k (act (k⁻¹ * g * k) x)
    rw [← act_mul, ← act_mul]; congr 1; group
  have hcol : ∀ j, col k j = act k (col (1 : GL (Idx m) K) j) := fun j => by
    rw [col_one]; rfl
  have hgc : ∀ j, (g : Matrix (Idx m) (Idx m) K).mulVec (col k j) =
      act k ((((k⁻¹ * g * k : GL (Idx m) K)) : Matrix (Idx m) (Idx m) K).mulVec (col (1 : GL (Idx m) K) j)) :=
    fun j => by rw [hcol, hg]
  have hg1 : ∀ x, ((g : Matrix (Idx m) (Idx m) K) - 1).mulVec (act k x) =
      act k (((((k⁻¹ * g * k : GL (Idx m) K)) : Matrix (Idx m) (Idx m) K) - 1).mulVec x) := by
    intro x
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hg, Matrix.one_mulVec, Matrix.one_mulVec]
    show _ = act k _
    rw [act_sub]
  unfold FrameCond
  have hdet : (Matrix.of fun i j : Fin m => polar (Q m K b c)
      ((g : Matrix (Idx m) (Idx m) K).mulVec (col k (.inl i))) (col k (.inr (.inl j)))) =
      Matrix.of fun i j : Fin m => polar (Q m K b c)
      ((((k⁻¹ * g * k : GL (Idx m) K)) : Matrix (Idx m) (Idx m) K).mulVec (col (1 : GL (Idx m) K) (.inl i)))
        (col (1 : GL (Idx m) K) (.inr (.inl j))) := by
    ext i j
    simp only [Matrix.of_apply, polar_eq_Bf, hgc, hcol (.inr (.inl j))]
    exact Bf_act_of_mem (b := b) (c := c) hk _ _
  have hS : ∀ a : Fin 2, (((g : Matrix (Idx m) (Idx m) K) - 1).mulVec (col k (.inr (.inr a))) ∈
      Submodule.span K (Set.range (fun i : Fin m =>
        (g : Matrix (Idx m) (Idx m) K).mulVec (col k (.inl i))) ∪
      Set.range (fun j : Fin m => col k (.inr (.inl j))))) ↔
      ((((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) - 1).mulVec
        (col (1 : GL (Idx m) K) (.inr (.inr a))) ∈
      Submodule.span K (Set.range (fun i : Fin m =>
        (((k⁻¹ * g * k : GL (Idx m) K)) : Matrix (Idx m) (Idx m) K).mulVec (col (1 : GL (Idx m) K) (.inl i))) ∪
      Set.range (fun j : Fin m => col (1 : GL (Idx m) K) (.inr (.inl j))))) := by
    intro a
    have e1 : Set.range (fun i : Fin m => (g : Matrix (Idx m) (Idx m) K).mulVec (col k (.inl i))) ∪
        Set.range (fun j : Fin m => col k (.inr (.inl j))) =
        act k '' (Set.range (fun i : Fin m =>
        (((k⁻¹ * g * k : GL (Idx m) K)) : Matrix (Idx m) (Idx m) K).mulVec (col (1 : GL (Idx m) K) (.inl i))) ∪
        Set.range (fun j : Fin m => col (1 : GL (Idx m) K) (.inr (.inl j)))) := by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
      congr 2
      · funext i; exact hgc _
      · funext j; exact hcol _
    rw [e1, hcol (.inr (.inr a)), hg1, act_mem_span_iff]
  rw [hdet]
  exact and_congr Iff.rfl (forall_congr' hS)

end CFSG.LeanEval.Ore.OmegaMinus
