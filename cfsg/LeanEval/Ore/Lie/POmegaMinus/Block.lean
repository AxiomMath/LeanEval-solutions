module

public import LeanEval.Ore.Lie.POmegaMinus.Levi

/-!
# Isometries fixing `e₀, f₀` are block extensions of isometries of the smaller model
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- Index inclusion `Idx m → Idx (m+1)`. -/
@[expose] def ι0 (m : ℕ) (i : Idx m) : Idx (m + 1) := splitFun0 m (.inl i)

theorem blk0_eq_of_fix (M : Matrix (Idx (m + 1)) (Idx (m + 1)) K)
    (hE : ∀ p, M p (.inl 0) = E0 m p) (hF : ∀ p, M p (.inr (.inl 0)) = F0 m p)
    (hRE : ∀ q, M (.inl 0) q = E0 m q) (hRF : ∀ q, M (.inr (.inl 0)) q = F0 m q) :
    blk0 m K (fun i j => M (ι0 m i) (ι0 m j)) = M := by
  ext p q
  obtain ⟨z1, rfl⟩ := (splitEquiv0 m).surjective p
  obtain ⟨z2, rfl⟩ := (splitEquiv0 m).surjective q
  simp only [blk0, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases z1 with (i | i | i) | a <;> rcases z2 with (j | j | j) | a' <;>
    (try fin_cases a) <;> (try fin_cases a') <;>
    simp [fromBlocks, splitEquiv0, splitFun0, ι0, hE, hF, hRE, hRF, E0, F0, Pi.single_apply]

theorem blk0_injective : Function.Injective (blk0 m K) := by
  intro A B h2
  have h4 := congrArg (fun N => N.submatrix (splitEquiv0 m) (splitEquiv0 m)) h2
  have h3 : fromBlocks A 0 0 (1 : Matrix (Fin 2) (Fin 2) K) = fromBlocks B 0 0 1 := by
    simpa [blk0, Matrix.submatrix_submatrix] using h4
  exact (fromBlocks_inj.1 h3).1

/-- The block embedding as a group homomorphism on `GL`. -/
@[expose] noncomputable def embGL0 (m : ℕ) (K : Type) [Field K] :
    GL (Idx m) K →* GL (Idx (m + 1)) K := Units.map (blk0 m K)

theorem embGL0_val (g : GL (Idx m) K) :
    ((embGL0 m K g : GL (Idx (m + 1)) K) : Matrix (Idx (m + 1)) (Idx (m + 1)) K) =
      blk0 m K (g : Matrix (Idx m) (Idx m) K) := rfl

theorem row_e_of_fix (b c : K) {h : GL (Idx (m + 1)) K} (hI : h ∈ IsoG (Q (m + 1) K b c))
    (hF : act h (F0 m) = F0 m) (x : Idx (m + 1) → K) : act h x (.inl 0) = x (.inl 0) := by
  rw [← Bf_F0_right b c (act h x), ← Bf_F0_right b c x]
  have := Bf_act_of_mem (b := b) (c := c) hI x (F0 m)
  rwa [hF] at this

theorem row_f_of_fix (b c : K) {h : GL (Idx (m + 1)) K} (hI : h ∈ IsoG (Q (m + 1) K b c))
    (hE : act h (E0 m) = E0 m) (x : Idx (m + 1) → K) :
    act h x (.inr (.inl 0)) = x (.inr (.inl 0)) := by
  rw [← Bf_E0_right b c (act h x), ← Bf_E0_right b c x]
  have := Bf_act_of_mem (b := b) (c := c) hI x (E0 m)
  rwa [hE] at this

theorem val_eq_blk0_of_fix (b c : K) {h : GL (Idx (m + 1)) K} (hI : h ∈ IsoG (Q (m + 1) K b c))
    (hE : act h (E0 m) = E0 m) (hF : act h (F0 m) = F0 m) :
    blk0 m K (fun i j => (h : Matrix (Idx (m + 1)) (Idx (m + 1)) K) (ι0 m i) (ι0 m j)) = h := by
  apply blk0_eq_of_fix
  · intro p
    have := congrFun hE p
    simpa [act, Matrix.mulVec_single_one, E0] using this
  · intro p
    have := congrFun hF p
    simpa [act, Matrix.mulVec_single_one, F0] using this
  · intro q
    have := row_e_of_fix b c hI hF (Pi.single q 1)
    simpa [act, Matrix.mulVec_single_one, E0, Pi.single_apply, eq_comm] using this
  · intro q
    have := row_f_of_fix b c hI hE (Pi.single q 1)
    simpa [act, Matrix.mulVec_single_one, F0, Pi.single_apply, eq_comm] using this

theorem Q_blk0_ext (b c : K) (M : Matrix (Idx m) (Idx m) K) (v : Idx m → K) :
    Q (m + 1) K b c (blk0 m K M *ᵥ (fun p => Sum.elim v (0 : Fin 2 → K) ((splitEquiv0 m).symm p))) =
      Q m K b c (M *ᵥ v) := by
  rw [Q_split0]
  have key := blk0_mulVec_split m M (fun p => Sum.elim v (0 : Fin 2 → K) ((splitEquiv0 m).symm p))
  have hs : ∀ z, (blk0 m K M *ᵥ (fun p => Sum.elim v (0 : Fin 2 → K) ((splitEquiv0 m).symm p)))
      (splitFun0 m z) = (fromBlocks M 0 0 (1 : Matrix (Fin 2) (Fin 2) K) *ᵥ
        (Sum.elim v (0 : Fin 2 → K))) z := by
    intro z
    have := congrFun key z
    simpa [splitEquiv0] using this
  have hf : ∀ z : Idx m ⊕ Fin 2, splitFun0 m z = splitEquiv0 m z := fun z => rfl
  simp only [hs]
  rw [fromBlocks_mulVec]
  simp

theorem Q_ext (b c : K) (v : Idx m → K) :
    Q (m + 1) K b c (fun p => Sum.elim v (0 : Fin 2 → K) ((splitEquiv0 m).symm p)) =
      Q m K b c v := by
  have := Q_blk0_ext b c (1 : Matrix (Idx m) (Idx m) K) v
  simpa using this

theorem exists_block (b c : K) {h : GL (Idx (m + 1)) K} (hI : h ∈ IsoG (Q (m + 1) K b c))
    (hE : act h (E0 m) = E0 m) (hF : act h (F0 m) = F0 m) :
    ∃ G : GL (Idx m) K, G ∈ IsoG (Q m K b c) ∧ embGL0 m K G = h := by
  have hI' : h⁻¹ ∈ IsoG (Q (m + 1) K b c) := (IsoG _).inv_mem hI
  have hE' : act h⁻¹ (E0 m) = E0 m := by
    have := act_inv_act h (E0 m); rwa [hE] at this
  have hF' : act h⁻¹ (F0 m) = F0 m := by
    have := act_inv_act h (F0 m); rwa [hF] at this
  have e1 := val_eq_blk0_of_fix b c hI hE hF
  have e2 := val_eq_blk0_of_fix b c hI' hE' hF'
  set G₁ : Matrix (Idx m) (Idx m) K := fun i j => (h : Matrix (Idx (m + 1)) (Idx (m + 1)) K) (ι0 m i) (ι0 m j)
  set G₂ : Matrix (Idx m) (Idx m) K := fun i j =>
    ((h⁻¹ : GL (Idx (m + 1)) K) : Matrix (Idx (m + 1)) (Idx (m + 1)) K) (ι0 m i) (ι0 m j)
  have h12 : G₁ * G₂ = 1 := by
    apply blk0_injective
    rw [map_mul, e1, e2, map_one, ← Units.val_mul, mul_inv_cancel]; rfl
  have h21 : G₂ * G₁ = 1 := by
    apply blk0_injective
    rw [map_mul, e1, e2, map_one, ← Units.val_mul, inv_mul_cancel]; rfl
  refine ⟨⟨G₁, G₂, h12, h21⟩, ?_, Units.ext e1⟩
  rw [mem_isoG]
  intro v
  have := hI (fun p => Sum.elim v (0 : Fin 2 → K) ((splitEquiv0 m).symm p))
  rw [Q_ext] at this
  have e1' : (h : Matrix (Idx (m + 1)) (Idx (m + 1)) K) = blk0 m K G₁ := e1.symm
  rw [e1', Q_blk0_ext] at this
  exact this

/-- **Levi step.** A pivot `B(g e₀, f₀) = 1` gives `g = E(f₀,w₁) · emb(g') · E(e₀,w₂)` with
`g'` an isometry of the smaller model. -/
theorem levi_step (b c : K) {g : GL (Idx (m + 1)) K} (hg : g ∈ IsoG (Q (m + 1) K b c))
    (hp : Bf b c (act g (E0 m)) (F0 m) = 1) :
    ∃ (w₁ w₂ : Idx (m + 1) → K) (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0)
      (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0) (G : GL (Idx m) K),
      G ∈ IsoG (Q m K b c) ∧ g = zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂ := by
  obtain ⟨w₁, w₂, h₁, h₂, h, hI, hE, hF, hg'⟩ := levi_aux b c hg hp
  obtain ⟨G, hG, rfl⟩ := exists_block b c hI hE hF
  exact ⟨w₁, w₂, h₁, h₂, G, hG, hg'⟩

end CFSG.LeanEval.Ore.OmegaMinus
