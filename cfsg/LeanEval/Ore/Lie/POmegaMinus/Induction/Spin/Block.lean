module

public import LeanEval.Ore.Lie.POmegaMinus.Embed0
public import LeanEval.Ore.Lie.POmegaMinus.Defs

/-!
# Block data: a splitting `Idx m ⊕ Fin 2 ≃ Idx (m+1)` with its block embedding (generic over both
the "last" and the "first" hyperbolic plane).
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

/-- Embedding data for the induction step `m ↦ m + 1`: an index equivalence `s` and a monoid homomorphism `B` embedding matrices on `Idx m` as the block `M ⊕ 1` in `Idx (m + 1)`. -/
structure BlockData (m : ℕ) (K : Type) [Field K] (b c : K) where
  s : Idx m ⊕ Fin 2 ≃ Idx (m + 1)
  B : Matrix (Idx m) (Idx m) K →* Matrix (Idx (m + 1)) (Idx (m + 1)) K
  hB : ∀ M v, (fun z => (B M *ᵥ v) (s z)) =
    (fromBlocks M 0 0 (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ (fun z => v (s z))
  hQ : ∀ w, Q (m + 1) K b c w = Q m K b c (fun x => w (s (.inl x))) + w (s (.inr 0)) * w (s (.inr 1))

@[expose] noncomputable def lastData (m : ℕ) (K : Type) [Field K] (b c : K) : BlockData m K b c :=
  ⟨splitEquiv m, blk m K, blk_mulVec_split m, Q_split m b c⟩

@[expose] noncomputable def firstData (m : ℕ) (K : Type) [Field K] (b c : K) : BlockData m K b c :=
  ⟨splitEquiv0 m, blk0 m K, blk0_mulVec_split m, Q_split0 m b c⟩

namespace BlockData

variable {m : ℕ} {K : Type} [Field K] {b c : K} (D : BlockData m K b c)

/-- restriction to the small space -/
@[expose] def res (v : Idx (m + 1) → K) : Idx m → K := fun x => v (D.s (.inl x))

/-- extension by zero on the new plane -/
@[expose] def ext (u : Idx m → K) : Idx (m + 1) → K := fun i => Sum.elim u (fun _ => (0 : K)) (D.s.symm i)

theorem res_ext (u : Idx m → K) : D.res (D.ext u) = u := by
  funext x; simp [res, ext]

theorem ext_inr (u : Idx m → K) (j : Fin 2) : D.ext u (D.s (.inr j)) = 0 := by
  simp [ext]

theorem ext_add (u w : Idx m → K) : D.ext (u + w) = D.ext u + D.ext w := by
  funext i; rcases h : D.s.symm i with x | j <;> simp [ext, h]

theorem ext_sub (u w : Idx m → K) : D.ext (u - w) = D.ext u - D.ext w := by
  funext i; rcases h : D.s.symm i with x | j <;> simp [ext, h]

theorem ext_neg (u : Idx m → K) : D.ext (-u) = -D.ext u := by
  funext i; rcases h : D.s.symm i with x | j <;> simp [ext, h]

theorem ext_smul (a : K) (u : Idx m → K) : D.ext (a • u) = a • D.ext u := by
  funext i; rcases h : D.s.symm i with x | j <;> simp [ext, h]

theorem res_add (v w : Idx (m + 1) → K) : D.res (v + w) = D.res v + D.res w := rfl

theorem B_res (M : Matrix (Idx m) (Idx m) K) (v : Idx (m + 1) → K) :
    D.res (D.B M *ᵥ v) = M *ᵥ D.res v := by
  have h := congrFun (D.hB M v) 
  have hv : (fun z => v (D.s z)) =
      Sum.elim (fun x => v (D.s (.inl x))) (fun j => v (D.s (.inr j))) := by
    funext z; rcases z with z | z <;> rfl
  funext x
  have := h (.inl x)
  simp only [hv, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, add_zero] at this
  exact this

theorem B_inr (M : Matrix (Idx m) (Idx m) K) (v : Idx (m + 1) → K) (j : Fin 2) :
    (D.B M *ᵥ v) (D.s (.inr j)) = v (D.s (.inr j)) := by
  have h := congrFun (D.hB M v) (.inr j)
  have hv : (fun z => v (D.s z)) =
      Sum.elim (fun x => v (D.s (.inl x))) (fun j => v (D.s (.inr j))) := by
    funext z; rcases z with z | z <;> rfl
  simp only [hv, fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, zero_add, one_mulVec] at h
  exact h

theorem B_eq (M : Matrix (Idx m) (Idx m) K) (v : Idx (m + 1) → K) :
    D.B M *ᵥ v = v + D.ext (M *ᵥ D.res v - D.res v) := by
  funext i
  obtain ⟨z, rfl⟩ := D.s.surjective i
  rcases z with x | j
  · have := congrFun (D.B_res M v) x
    simp only [Pi.add_apply, ext, Equiv.symm_apply_apply, Sum.elim_inl, Pi.sub_apply]
    simp only [res] at this ⊢
    rw [this]; ring
  · rw [D.B_inr]; simp [ext]

theorem Q_ext (u : Idx m → K) : Q (m + 1) K b c (D.ext u) = Q m K b c u := by
  rw [D.hQ]
  have h1 : (fun x => D.ext u (D.s (.inl x))) = u := D.res_ext u
  rw [h1, D.ext_inr, D.ext_inr]; ring

theorem Q_B (M : Matrix (Idx m) (Idx m) K) (hM : ∀ v, Q m K b c (M *ᵥ v) = Q m K b c v)
    (v : Idx (m + 1) → K) : Q (m + 1) K b c (D.B M *ᵥ v) = Q (m + 1) K b c v := by
  rw [D.hQ, D.hQ v]
  have h1 : (fun x => (D.B M *ᵥ v) (D.s (.inl x))) = M *ᵥ D.res v := D.B_res M v
  rw [h1, hM, D.B_inr, D.B_inr]; rfl

end BlockData

end CFSG.LeanEval.Ore.OmegaMinus
