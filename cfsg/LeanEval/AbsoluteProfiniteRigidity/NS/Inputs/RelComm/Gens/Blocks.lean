module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab

/-! # `movedBlocks` is invariant under conjugation

For a `G`-invariant block system `β` of the simple factors `T i`, conjugation by `g` induces a
permutation `bm g` of the blocks (`bm_mul`, `bm_one`), and `movedBlocks T β y` counts the blocks
moved by `bm y`; hence `movedBlocks T β (g⁻¹ y g) = movedBlocks T β y`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open Classical in
/-- The permutation of blocks induced by conjugation with `g`. -/
noncomputable def bm {G : Type u} [Group G] {n b : ℕ} (T : Fin n → Subgroup G) (β : Fin n → Fin b)
    (hsurj : Function.Surjective β) (hT : ∀ (x : G) (i : Fin n), ∃ j, cjSub x (T i) = T j)
    (g : G) (c : Fin b) : Fin b :=
  β (Classical.choose (hT g (Classical.choose (hsurj c))))

section

variable {G : Type u} [Group G] {n b : ℕ} {T : Fin n → Subgroup G} {β : Fin n → Fin b}

theorem bm_spec {hsurj : Function.Surjective β}
    {hT : ∀ (x : G) (i : Fin n), ∃ j, cjSub x (T i) = T j} (hinv : BlockInvariant T β) {g : G} {c : Fin b} {i j : Fin n} (hi : β i = c)
    (hj : cjSub g (T i) = T j) : β j = bm T β hsurj hT g c := by
  have h0 := Classical.choose_spec (hsurj c)
  have h1 := Classical.choose_spec (hT g (Classical.choose (hsurj c)))
  exact hinv g i (Classical.choose (hsurj c)) j _ (hi.trans h0.symm) hj h1

theorem bm_one {hsurj : Function.Surjective β}
    {hT : ∀ (x : G) (i : Fin n), ∃ j, cjSub x (T i) = T j} (hinv : BlockInvariant T β) (c : Fin b) : bm T β hsurj hT 1 c = c := by
  obtain ⟨i, hi⟩ := hsurj c
  rw [← bm_spec hinv hi (cj_one (T i)), hi]

theorem bm_mul {hsurj : Function.Surjective β}
    {hT : ∀ (x : G) (i : Fin n), ∃ j, cjSub x (T i) = T j} (hinv : BlockInvariant T β) (g h : G) (c : Fin b) :
    bm T β hsurj hT (g * h) c = bm T β hsurj hT g (bm T β hsurj hT h c) := by
  obtain ⟨i, hi⟩ := hsurj c
  obtain ⟨j, hj⟩ := hT h i
  obtain ⟨j2, hj2⟩ := hT g j
  rw [← bm_spec hinv (hi) (show cjSub (g * h) (T i) = T j2 by rw [← cj_cj, hj, hj2]),
    ← bm_spec hinv (bm_spec hinv hi hj) hj2]

theorem movedBlocks_eq (hsurj : Function.Surjective β)
    (hT : ∀ (x : G) (i : Fin n), ∃ j, cjSub x (T i) = T j) (hinv : BlockInvariant T β) (y : G) :
    movedBlocks T β y = Nat.card {c : Fin b // bm T β hsurj hT y c ≠ c} := by
  unfold movedBlocks
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
  constructor
  · rintro ⟨i, j, hi, hj, hne⟩
    rw [← bm_spec hinv hi hj]; exact hi ▸ hne
  · intro h
    obtain ⟨i, hi⟩ := hsurj c
    obtain ⟨j, hj⟩ := hT y i
    refine ⟨i, j, hi, hj, ?_⟩
    rw [bm_spec hinv hi hj]; exact h

theorem movedBlocks_conj (hsurj : Function.Surjective β)
    (hT : ∀ (x : G) (i : Fin n), ∃ j, cjSub x (T i) = T j) (hinv : BlockInvariant T β) (y g : G) :
    movedBlocks T β (g⁻¹ * y * g) = movedBlocks T β y := by
  classical
  rw [movedBlocks_eq hsurj hT hinv, movedBlocks_eq hsurj hT hinv]
  refine Nat.card_congr ?_
  have hinvl : ∀ c, bm T β hsurj hT g⁻¹ (bm T β hsurj hT g c) = c := fun c => by
    rw [← bm_mul hinv, inv_mul_cancel, bm_one hinv]
  have hinvr : ∀ c, bm T β hsurj hT g (bm T β hsurj hT g⁻¹ c) = c := fun c => by
    rw [← bm_mul hinv, mul_inv_cancel, bm_one hinv]
  have hconj : ∀ c, bm T β hsurj hT (g⁻¹ * y * g) c =
      bm T β hsurj hT g⁻¹ (bm T β hsurj hT y (bm T β hsurj hT g c)) := fun c => by
    rw [bm_mul hinv, bm_mul hinv]
  refine
    { toFun := fun c => ⟨bm T β hsurj hT g c.1, ?_⟩
      invFun := fun c => ⟨bm T β hsurj hT g⁻¹ c.1, ?_⟩
      left_inv := fun c => Subtype.ext (hinvl c.1)
      right_inv := fun c => Subtype.ext (hinvr c.1) }
  · intro h
    apply c.2
    rw [hconj, h, hinvl]
  · intro h
    apply c.2
    rw [hconj, hinvr] at h
    have := congrArg (bm T β hsurj hT g) h
    rwa [hinvr, hinvr] at this

end

end NikolovSegal.RelComm
