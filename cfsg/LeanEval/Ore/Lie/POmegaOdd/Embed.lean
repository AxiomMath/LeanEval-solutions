module

public import LeanEval.Ore.Lie.POmegaOdd.Act
public import LeanEval.Ore.Lie.POmegaOdd.Triangular

/-!
# Block embedding of the rank-`n` model into the rank-`n+1` model
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

/-- `Ix (n+1) ≃ Ix n ⊕ Bool`; `false ↦ e₁`, `true ↦ f₁`. -/
@[expose] def splitEquiv (n : ℕ) : Ix (n + 1) ≃ Ix n ⊕ Bool where
  toFun
    | .inl i => Fin.cases (.inr false) (fun j => .inl (.inl j)) i
    | .inr (.inl i) => Fin.cases (.inr true) (fun j => .inl (.inr (.inl j))) i
    | .inr (.inr ()) => .inl (.inr (.inr ()))
  invFun
    | .inl (.inl j) => .inl j.succ
    | .inl (.inr (.inl j)) => .inr (.inl j.succ)
    | .inl (.inr (.inr ())) => .inr (.inr ())
    | .inr false => .inl 0
    | .inr true => .inr (.inl 0)
  left_inv := by
    rintro (i | i | ⟨⟩)
    · cases i using Fin.cases <;> simp
    · cases i using Fin.cases <;> simp
    · rfl
  right_inv := by
    rintro ((j | j | ⟨⟩) | _ | _) <;> simp

/-- The multiplicative embedding of matrices. -/
@[expose] noncomputable def embMat (n : ℕ) : Matrix (Ix n) (Ix n) K →* Matrix (Ix (n + 1)) (Ix (n + 1)) K where
  toFun M := (Matrix.fromBlocks M 0 0 (1 : Matrix Bool Bool K)).submatrix (splitEquiv n) (splitEquiv n)
  map_one' := by
    show (Matrix.fromBlocks (1 : Matrix (Ix n) (Ix n) K) 0 0 (1 : Matrix Bool Bool K)).submatrix
      (splitEquiv n) (splitEquiv n) = 1
    rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  map_mul' M N := by
    have h : (Matrix.fromBlocks (M * N) 0 0 (1 : Matrix Bool Bool K)) =
        Matrix.fromBlocks M 0 0 (1 : Matrix Bool Bool K) *
          Matrix.fromBlocks N 0 0 (1 : Matrix Bool Bool K) := by
      rw [Matrix.fromBlocks_multiply]; simp
    show (Matrix.fromBlocks (M * N) 0 0 (1 : Matrix Bool Bool K)).submatrix
      (splitEquiv n) (splitEquiv n) = (Matrix.fromBlocks M 0 0 (1 : Matrix Bool Bool K)).submatrix
      (splitEquiv n) (splitEquiv n) * (Matrix.fromBlocks N 0 0 (1 : Matrix Bool Bool K)).submatrix
      (splitEquiv n) (splitEquiv n)
    rw [h, Matrix.submatrix_mul_equiv _ _ (splitEquiv n) (splitEquiv n) (splitEquiv n)]

/-- Block embedding on `GL`. -/
@[expose] noncomputable def embGL (n : ℕ) : GL (Ix n) K →* GL (Ix (n + 1)) K :=
  Units.map (embMat n)

/-- Index of the vector `x ∘ ε`. -/
@[expose] def epsIx (n : ℕ) (a : Ix n) : Ix (n + 1) := (splitEquiv n).symm (.inl a)

theorem act_embGL_eps (n : ℕ) (g : GL (Ix n) K) (x : Ix (n + 1) → K) (a : Ix n) :
    act (embGL n g) x (epsIx n a) = act g (fun b => x (epsIx n b)) a := by
  unfold act embGL epsIx
  show (Matrix.mulVec ((Matrix.fromBlocks (g : Matrix (Ix n) (Ix n) K) 0 0
    (1 : Matrix Bool Bool K)).submatrix (splitEquiv n) (splitEquiv n)) x) _ = _
  rw [Matrix.submatrix_mulVec_equiv]
  have : x ∘ (splitEquiv n).symm = Sum.elim (fun b => x ((splitEquiv n).symm (.inl b)))
      (fun b => x ((splitEquiv n).symm (.inr b))) := by
    ext (b | b) <;> rfl
  simp only [Function.comp_apply, Equiv.apply_symm_apply, this, Matrix.fromBlocks_mulVec]
  simp

theorem act_embGL_e (n : ℕ) (g : GL (Ix n) K) (x : Ix (n + 1) → K) :
    act (embGL n g) x ((splitEquiv n).symm (.inr false)) = x ((splitEquiv n).symm (.inr false)) := by
  unfold act embGL
  show (Matrix.mulVec ((Matrix.fromBlocks (g : Matrix (Ix n) (Ix n) K) 0 0
    (1 : Matrix Bool Bool K)).submatrix (splitEquiv n) (splitEquiv n)) x) _ = _
  rw [Matrix.submatrix_mulVec_equiv]
  have : x ∘ (splitEquiv n).symm = Sum.elim (fun b => x ((splitEquiv n).symm (.inl b)))
      (fun b => x ((splitEquiv n).symm (.inr b))) := by
    ext (b | b) <;> rfl
  simp only [Function.comp_apply, Equiv.apply_symm_apply, this, Matrix.fromBlocks_mulVec]
  simp

theorem act_embGL_f (n : ℕ) (g : GL (Ix n) K) (x : Ix (n + 1) → K) :
    act (embGL n g) x ((splitEquiv n).symm (.inr true)) = x ((splitEquiv n).symm (.inr true)) := by
  unfold act embGL
  show (Matrix.mulVec ((Matrix.fromBlocks (g : Matrix (Ix n) (Ix n) K) 0 0
    (1 : Matrix Bool Bool K)).submatrix (splitEquiv n) (splitEquiv n)) x) _ = _
  rw [Matrix.submatrix_mulVec_equiv]
  have : x ∘ (splitEquiv n).symm = Sum.elim (fun b => x ((splitEquiv n).symm (.inl b)))
      (fun b => x ((splitEquiv n).symm (.inr b))) := by
    ext (b | b) <;> rfl
  simp only [Function.comp_apply, Equiv.apply_symm_apply, this, Matrix.fromBlocks_mulVec]
  simp

theorem Q_split (n : ℕ) (x : Ix (n + 1) → K) :
    StatedQuadOdd (n + 1) K x = x (.inl 0) * x (.inr (.inl 0)) +
      StatedQuadOdd n K (fun b => x (epsIx n b)) := by
  unfold StatedQuadOdd
  rw [Fin.sum_univ_succ]
  have h1 : ∀ j : Fin n, epsIx n (.inl j) = .inl j.succ := fun j => rfl
  have h2 : ∀ j : Fin n, epsIx n (.inr (.inl j)) = .inr (.inl j.succ) := fun j => rfl
  have h3 : epsIx n (.inr (.inr ())) = .inr (.inr ()) := rfl
  simp only [h1, h2, h3]
  ring

theorem embGL_mem_iso (n : ℕ) {g : GL (Ix n) K} (hg : g ∈ IsoGrp (StatedQuadOdd n K)) :
    embGL n g ∈ IsoGrp (StatedQuadOdd (n + 1) K) := by
  rw [mem_isoGrp]
  intro v
  have e1 : (Matrix.mulVec ((embGL n g : GL (Ix (n + 1)) K) : Matrix _ _ K) v) = act (embGL n g) v := rfl
  rw [e1, Q_split, Q_split]
  have hE : act (embGL n g) v (.inl 0) = v (.inl 0) := act_embGL_e n g v
  have hF : act (embGL n g) v (.inr (.inl 0)) = v (.inr (.inl 0)) := act_embGL_f n g v
  have hR : (fun b => act (embGL n g) v (epsIx n b)) = act g (fun b => v (epsIx n b)) := by
    ext b; exact act_embGL_eps n g v b
  rw [hE, hF, hR, Q_act_of_mem hg]

theorem embGL_entry (n : ℕ) (g : GL (Ix n) K) (s t : Ix n ⊕ Bool) :
    ((embGL n g : GL (Ix (n + 1)) K) : Matrix _ _ K) ((splitEquiv n).symm s) ((splitEquiv n).symm t) =
      (Matrix.fromBlocks (g : Matrix (Ix n) (Ix n) K) 0 0 (1 : Matrix Bool Bool K)) s t := by
  show ((Matrix.fromBlocks (g : Matrix (Ix n) (Ix n) K) 0 0 (1 : Matrix Bool Bool K)).submatrix
    (splitEquiv n) (splitEquiv n)) _ _ = _
  simp

theorem embGL_mem_utGrp [Finite K] (n : ℕ) (p : Ix n → ℤ) (hp : Function.Injective p)
    (p' : Ix (n + 1) → ℤ) (hp' : Function.Injective p')
    (hc : ∀ a b : Ix n, p b < p a ↔ p' (epsIx n b) < p' (epsIx n a))
    {u : GL (Ix n) K} (hu : u ∈ utGrp p hp) : embGL n u ∈ utGrp p' hp' := by
  obtain ⟨h1, h0⟩ := (mem_utGrp _ _ _).1 hu
  refine (mem_utGrp _ _ _).2 ⟨fun a => ?_, fun a b hab => ?_⟩
  · obtain ⟨s, rfl⟩ := (splitEquiv n).symm.surjective a
    rw [embGL_entry]
    rcases s with s | s
    · simp [h1]
    · simp
  · obtain ⟨s, rfl⟩ := (splitEquiv n).symm.surjective a
    obtain ⟨t, rfl⟩ := (splitEquiv n).symm.surjective b
    rw [embGL_entry]
    rcases s with s | s <;> rcases t with t | t
    · simp only [Matrix.fromBlocks_apply₁₁]
      exact h0 _ _ ((hc s t).2 hab)
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      rw [if_neg]
      rintro rfl
      exact lt_irrefl _ hab

theorem posOdd_eps (n : ℕ) (a : Ix n) : posOdd (n + 1) (epsIx n a) = posOdd n a + 1 := by
  rcases a with i | i | ⟨⟩
  · show ((i.succ : Fin (n + 1)) : ℤ) = _
    simp [posOdd]
  · show 2 * ((n + 1 : ℕ) : ℤ) - ((i.succ : Fin (n + 1)) : ℕ) = _
    simp [posOdd]; ring
  · simp [posOdd, epsIx, splitEquiv]

theorem embGL_unip_pos (n : ℕ) [Finite K] {u : GL (Ix n) K}
    (hu : u ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n)) :
    embGL n u ∈ unipOdd (K := K) (posOdd (n + 1)) (posOdd_injective (n + 1)) :=
  ⟨embGL_mem_utGrp n _ _ _ _ (fun a b => by rw [posOdd_eps, posOdd_eps]; omega) hu.1,
    embGL_mem_iso n hu.2⟩

theorem embGL_unip_neg (n : ℕ) [Finite K] {u : GL (Ix n) K}
    (hu : u ∈ unipOdd (K := K) (fun a => - posOdd n a)
      (fun a b hab => posOdd_injective n (neg_injective hab))) :
    embGL n u ∈ unipOdd (K := K) (fun a => - posOdd (n + 1) a)
      (fun a b hab => posOdd_injective (n + 1) (neg_injective hab)) :=
  ⟨embGL_mem_utGrp n _ _ _ _ (fun a b => by simp only [posOdd_eps]; omega) hu.1,
    embGL_mem_iso n hu.2⟩

/-- First hyperbolic basis vectors in the model of rank `n + 1`. -/
@[expose] def e1 (n : ℕ) : Ix (n + 1) → K := Pi.single (.inl 0) 1
@[expose] def f1 (n : ℕ) : Ix (n + 1) → K := Pi.single (.inr (.inl 0)) 1

theorem e1_eq (n : ℕ) : (e1 n : Ix (n + 1) → K) = Pi.single ((splitEquiv n).symm (.inr false)) 1 := rfl
theorem f1_eq (n : ℕ) : (f1 n : Ix (n + 1) → K) = Pi.single ((splitEquiv n).symm (.inr true)) 1 := rfl

theorem splitEquiv_symm_ne {n : ℕ} {s t : Ix n ⊕ Bool} (h : s ≠ t) :
    (splitEquiv n).symm s ≠ (splitEquiv n).symm t := fun e => h ((splitEquiv n).symm.injective e)

theorem act_embGL_single (n : ℕ) (g : GL (Ix n) K) (b : Bool) :
    act (embGL n g) (Pi.single ((splitEquiv n).symm (.inr b)) 1 : Ix (n + 1) → K) =
      Pi.single ((splitEquiv n).symm (.inr b)) 1 := by
  ext a
  obtain ⟨s, rfl⟩ := (splitEquiv n).symm.surjective a
  rcases s with s | s
  · have h0 : (fun c => (Pi.single ((splitEquiv n).symm (.inr b)) 1 : Ix (n + 1) → K)
        ((splitEquiv n).symm (.inl c))) = 0 := by
      ext c
      simp [Pi.single_apply, splitEquiv_symm_ne (Sum.inl_ne_inr)]
    have h := act_embGL_eps n g (Pi.single ((splitEquiv n).symm (.inr b)) 1) s
    have e0 : act g (0 : Ix n → K) = 0 := by unfold act; simp
    simp only [epsIx] at h
    rw [h]
    have := h0
    simp only [this, e0]
    simp [Pi.single_apply, splitEquiv_symm_ne (Sum.inl_ne_inr)]
  · cases b <;> cases s
    · rw [act_embGL_e]
    · rw [act_embGL_f]
    · rw [act_embGL_e]
    · rw [act_embGL_f]

theorem act_embGL_e1 (n : ℕ) (g : GL (Ix n) K) : act (embGL n g) (e1 n) = e1 n :=
  act_embGL_single n g false

theorem act_embGL_f1 (n : ℕ) (g : GL (Ix n) K) : act (embGL n g) (f1 n) = f1 n :=
  act_embGL_single n g true

end CFSG.LeanEval.Ore
