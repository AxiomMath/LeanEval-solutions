module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.Gram

/-!
# The span condition of `FrameCond` for `zlow · emb G · zup`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

/-- Extension by zero of a vector of the smaller model. -/
@[expose] noncomputable def ext0 (u : Idx m → K) : Idx (m + 1) → K :=
  Sum.elim u (fun _ => 0) ∘ (splitEquiv0 m).symm

theorem ext0_ι (u : Idx m → K) (q : Idx m) : ext0 u (ι0 m q) = u q := by
  have : ι0 m q = splitEquiv0 m (.inl q) := rfl
  simp [ext0, this]

theorem ext0_e0 (u : Idx m → K) : ext0 u (.inl 0) = 0 := by
  have : (Sum.inl 0 : Idx (m + 1)) = splitEquiv0 m (.inr 0) := rfl
  simp [ext0, this]

theorem ext0_f0 (u : Idx m → K) : ext0 u (.inr (.inl 0)) = 0 := by
  have : (Sum.inr (Sum.inl 0) : Idx (m + 1)) = splitEquiv0 m (.inr 1) := rfl
  simp [ext0, this]

theorem ext0_add (u v : Idx m → K) : ext0 (u + v) = ext0 u + ext0 v := by
  funext p
  obtain ⟨z, rfl⟩ := (splitEquiv0 m).surjective p
  rcases z with z | z <;> simp [ext0]

theorem ext0_smul (r : K) (u : Idx m → K) : ext0 (r • u) = r • ext0 u := by
  funext p
  obtain ⟨z, rfl⟩ := (splitEquiv0 m).surjective p
  rcases z with z | z <;> simp [ext0]

theorem ext0_zero : ext0 (0 : Idx m → K) = 0 := by
  funext p
  obtain ⟨z, rfl⟩ := (splitEquiv0 m).surjective p
  rcases z with z | z <;> simp [ext0]

theorem eq_ext0 (v : Idx (m + 1) → K) (h0 : v (.inl 0) = 0) (h1 : v (.inr (.inl 0)) = 0) :
    v = ext0 (restr v) := by
  funext p
  obtain ⟨z, rfl⟩ := (splitEquiv0 m).surjective p
  rcases z with z | z
  · exact (ext0_ι (restr v) z).symm
  · fin_cases z
    · show v (Sum.inl 0) = ext0 (restr v) (Sum.inl 0)
      rw [h0, ext0_e0]
    · show v (Sum.inr (Sum.inl 0)) = ext0 (restr v) (Sum.inr (Sum.inl 0))
      rw [h1, ext0_f0]

theorem ext0_act_ev (G : GL (Idx m) K) (i : Fin m) :
    ext0 (act G (Pi.single (.inl i) 1)) = act (embGL0 m K G) (Pi.single (.inl i.succ) 1) := by
  symm
  rw [eq_ext0 (act (embGL0 m K G) (Pi.single (.inl i.succ) 1))
    (by rw [act_emb0_e0]; simp) (by rw [act_emb0_f0]; simp), restr_act_emb0, restr_ev_succ]
  rfl

theorem ext0_fv (j : Fin m) :
    ext0 (Pi.single (.inr (.inl j)) (1 : K) : Idx m → K) = Pi.single (.inr (.inl j.succ)) 1 := by
  rw [eq_ext0 (Pi.single (.inr (.inl j.succ)) (1 : K) : Idx (m + 1) → K) (by simp) (by simp),
    restr_fv_succ]

end CFSG.LeanEval.Ore.OmegaMinus
