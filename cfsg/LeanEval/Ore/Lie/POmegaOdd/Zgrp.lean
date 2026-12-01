module

public import LeanEval.Ore.Lie.POmegaOdd.Embed
public import LeanEval.Ore.Lie.POmegaOdd.Torus

/-!
# The groups `Z⁺`, `Z⁻` of Eichler elements are unitriangular
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

theorem entry_eq_act (n : ℕ) (g : GL (Ix n) K) (a b : Ix n) :
    (g : Matrix (Ix n) (Ix n) K) a b = act g (Pi.single b 1) a := by
  simp [act, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem Bf_e1_right (n : ℕ) (v : Ix (n + 1) → K) : Bf v (e1 n) = v (.inr (.inl 0)) := by
  simp [Bf, e1, Pi.single_apply]

theorem Bf_f1_right (n : ℕ) (v : Ix (n + 1) → K) : Bf v (f1 n) = v (.inl 0) := by
  simp [Bf, f1, Pi.single_apply]

theorem Bf_single_e (n : ℕ) (w : Ix (n + 1) → K) :
    Bf (Pi.single (.inl 0) 1 : Ix (n + 1) → K) w = w (.inr (.inl 0)) := by
  simp [Bf, Pi.single_apply]

theorem Bf_single_f (n : ℕ) (w : Ix (n + 1) → K) :
    Bf (Pi.single (.inr (.inl 0)) 1 : Ix (n + 1) → K) w = w (.inl 0) := by
  simp [Bf, Pi.single_apply]

theorem posOdd_nonneg (n : ℕ) (a : Ix n) : 0 ≤ posOdd n a := by
  rcases a with i | i | ⟨⟩ <;> simp [posOdd] <;> omega

theorem posOdd_eq_zero (n : ℕ) (a : Ix (n + 1)) : posOdd (n + 1) a = 0 ↔ a = .inl 0 := by
  rcases a with i | i | ⟨⟩
  · simp only [posOdd]
    rw [Sum.inl.injEq]
    constructor
    · intro h; ext; simpa using h
    · intro h; subst h; simp
  · simp only [posOdd]
    constructor
    · intro h; have := i.isLt; omega
    · intro h; cases h
  · simp only [posOdd]
    constructor
    · intro h; omega
    · intro h; cases h

theorem posOdd_le_max (n : ℕ) (a : Ix (n + 1)) : posOdd (n + 1) a ≤ 2 * ((n : ℤ) + 1) ∧
    (posOdd (n + 1) a = 2 * ((n : ℤ) + 1) → a = .inr (.inl 0)) := by
  rcases a with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨⟩ <;> simp [posOdd] <;> omega

/-- `Z⁺ = {E(e₁,w) : w(f₁) = 0}` and `Z⁻ = {E(f₁,w) : w(e₁) = 0}`. -/
@[expose] def Zup (n : ℕ) (K : Type) [Field K] : Set (GL (Ix (n + 1)) K) :=
  {z | ∃ w, w (.inr (.inl 0)) = 0 ∧ ∃ (h1 : StatedQuadOdd (n + 1) K (e1 n) = 0)
    (h2 : Bf (e1 n) w = 0), z = eichGL (e1 n) w h1 h2}

@[expose] def Zlow (n : ℕ) (K : Type) [Field K] : Set (GL (Ix (n + 1)) K) :=
  {z | ∃ w, w (.inl 0) = 0 ∧ ∃ (h1 : StatedQuadOdd (n + 1) K (f1 n) = 0)
    (h2 : Bf (f1 n) w = 0), z = eichGL (f1 n) w h1 h2}

theorem Zup_entry (n : ℕ) (w : Ix (n + 1) → K) (h1 h2) (a b : Ix (n + 1)) :
    ((eichGL (e1 n) w h1 h2 : GL (Ix (n + 1)) K) : Matrix _ _ K) a b =
      (if a = b then 1 else 0) + (if b = .inr (.inl 0) then w a else 0) -
        (if a = .inl 0 then Bf (Pi.single b 1) w else 0) -
        (if b = .inr (.inl 0) ∧ a = .inl 0 then StatedQuadOdd (n + 1) K w else 0) := by
  rw [entry_eq_act, act_eichGL]
  unfold eichFun
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Bf_e1_right]
  by_cases hb : b = .inr (.inl 0) <;> by_cases ha : a = .inl 0 <;> by_cases hab : a = b <;>
    simp [hb, ha, hab, e1, Pi.single_apply]

theorem Zup_unip (n : ℕ) [Finite K] {z : GL (Ix (n + 1)) K} (hz : z ∈ Zup n K) :
    z ∈ unipOdd (K := K) (posOdd (n + 1)) (posOdd_injective (n + 1)) := by
  obtain ⟨w, hw, h1, h2, rfl⟩ := hz
  refine ⟨(mem_utGrp _ _ _).2 ⟨fun a => ?_, fun a b hab => ?_⟩, eichGL_mem_iso _ _ h1 h2⟩
  · rw [Zup_entry]
    by_cases hf : a = .inr (.inl 0)
    · subst hf; simp [hw]
    · by_cases he : a = .inl 0
      · subst he; simp [Bf_single_e, hw]
      · simp [hf, he]
  · rw [Zup_entry]
    have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
    have hb : b ≠ .inr (.inl 0) := by
      rintro rfl
      have := (posOdd_le_max n a).1
      have h3 : posOdd (n + 1) (.inr (.inl 0)) = 2 * ((n : ℤ) + 1) := by
        simp [posOdd]
      omega
    have ha : a ≠ .inl 0 := by
      rintro rfl
      have := posOdd_nonneg (n + 1) b
      have h3 : posOdd (n + 1) (.inl 0 : Ix (n + 1)) = 0 := by simp [posOdd]
      omega
    simp [hne, hb, ha]

theorem Zlow_entry (n : ℕ) (w : Ix (n + 1) → K) (h1 h2) (a b : Ix (n + 1)) :
    ((eichGL (f1 n) w h1 h2 : GL (Ix (n + 1)) K) : Matrix _ _ K) a b =
      (if a = b then 1 else 0) + (if b = .inl 0 then w a else 0) -
        (if a = .inr (.inl 0) then Bf (Pi.single b 1) w else 0) -
        (if b = .inl 0 ∧ a = .inr (.inl 0) then StatedQuadOdd (n + 1) K w else 0) := by
  rw [entry_eq_act, act_eichGL]
  unfold eichFun
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Bf_f1_right]
  by_cases hb : b = .inl 0 <;> by_cases ha : a = .inr (.inl 0) <;> by_cases hab : a = b <;>
    simp [hb, ha, hab, f1, Pi.single_apply]

theorem Zlow_unip (n : ℕ) [Finite K] {z : GL (Ix (n + 1)) K} (hz : z ∈ Zlow n K) :
    z ∈ unipOdd (K := K) (fun a => - posOdd (n + 1) a)
      (fun a b hab => posOdd_injective (n + 1) (neg_injective hab)) := by
  obtain ⟨w, hw, h1, h2, rfl⟩ := hz
  refine ⟨(mem_utGrp _ _ _).2 ⟨fun a => ?_, fun a b hab => ?_⟩, eichGL_mem_iso _ _ h1 h2⟩
  · rw [Zlow_entry]
    by_cases hf : a = .inl 0
    · subst hf; simp [hw]
    · by_cases he : a = .inr (.inl 0)
      · subst he; simp [Bf_single_f, hw]
      · simp [hf, he]
  · rw [Zlow_entry]
    have hab' : posOdd (n + 1) a < posOdd (n + 1) b := by simpa using hab
    have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab'
    have hb : b ≠ .inl 0 := by
      rintro rfl
      have := posOdd_nonneg (n + 1) a
      have h3 : posOdd (n + 1) (.inl 0 : Ix (n + 1)) = 0 := by simp [posOdd]
      omega
    have ha : a ≠ .inr (.inl 0) := by
      rintro rfl
      have := (posOdd_le_max n b).1
      have h3 : posOdd (n + 1) (.inr (.inl 0)) = 2 * ((n : ℤ) + 1) := by
        simp [posOdd]
      omega
    simp [hne, hb, ha]

theorem act_injective {m : ℕ} {g h : GL (Ix m) K} (H : ∀ x, act g x = act h x) : g = h := by
  ext a b
  have := congrFun (H (Pi.single b 1)) a
  rwa [entry_eq_act, entry_eq_act]

theorem conj_eichFun {m : ℕ} {g : GL (Ix m) K} (hg : g ∈ IsoGrp (StatedQuadOdd m K))
    (e w x : Ix m → K) :
    act g (eichFun e w (act g⁻¹ x)) = eichFun (act g e) (act g w) x := by
  have hgi : g⁻¹ ∈ IsoGrp (StatedQuadOdd m K) := Subgroup.inv_mem _ hg
  unfold eichFun
  simp only [act_add, act_sub, act_smul, act_act_inv]
  have h1 : Bf (act g⁻¹ x) e = Bf x (act g e) := by
    have := Bf_act_of_mem hg (act g⁻¹ x) e
    rw [act_act_inv] at this; exact this.symm
  have h2 : Bf (act g⁻¹ x) w = Bf x (act g w) := by
    have := Bf_act_of_mem hg (act g⁻¹ x) w
    rw [act_act_inv] at this; exact this.symm
  have h3 : StatedQuadOdd m K w = StatedQuadOdd m K (act g w) := (Q_act_of_mem hg w).symm
  rw [h1, h2, h3]

theorem embGL_conj_Zup (n : ℕ) {k : GL (Ix n) K} (hk : k ∈ IsoGrp (StatedQuadOdd n K))
    {z : GL (Ix (n + 1)) K} (hz : z ∈ Zup n K) : embGL n k * z * (embGL n k)⁻¹ ∈ Zup n K := by
  obtain ⟨w, hw, h1, h2, rfl⟩ := hz
  have hg := embGL_mem_iso n hk
  have hb : Bf (e1 n) (act (embGL n k) w) = 0 := by
    have := Bf_act_of_mem hg (e1 n) w
    rwa [act_embGL_e1, h2] at this
  refine ⟨act (embGL n k) w, ?_, h1, hb, act_injective fun x => ?_⟩
  · exact (act_embGL_f n k w).trans hw
  · rw [act_mul, act_mul, act_eichGL, act_eichGL, conj_eichFun hg, act_embGL_e1]

theorem embGL_conj_Zlow (n : ℕ) {k : GL (Ix n) K} (hk : k ∈ IsoGrp (StatedQuadOdd n K))
    {z : GL (Ix (n + 1)) K} (hz : z ∈ Zlow n K) : embGL n k * z * (embGL n k)⁻¹ ∈ Zlow n K := by
  obtain ⟨w, hw, h1, h2, rfl⟩ := hz
  have hg := embGL_mem_iso n hk
  have hb : Bf (f1 n) (act (embGL n k) w) = 0 := by
    have := Bf_act_of_mem hg (f1 n) w
    rwa [act_embGL_f1, h2] at this
  refine ⟨act (embGL n k) w, ?_, h1, hb, act_injective fun x => ?_⟩
  · exact (act_embGL_e n k w).trans hw
  · rw [act_mul, act_mul, act_eichGL, act_eichGL, conj_eichFun hg, act_embGL_f1]

end CFSG.LeanEval.Ore
