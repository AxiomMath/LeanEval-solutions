module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.POmegaPlus.Blocks
public import LeanEval.Ore.Lie.POmegaPlus.SiegelBasic
public import LeanEval.Ore.Lie.POmegaPlus.Normalizes

/-!
# Generalised Ellers–Gordeev step for the Siegel parabolic (`siegel_eg_step`).

If `s` is Siegel-regular and `Lev s`, `Lev t ∈ Ω`, then
`low(C) · Lev(s · t s⁻¹ t⁻¹) · up(B)` is a commutator of two elements of `Ω`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `s` acts fixed-point-freely on the alternating matrices of both opposite Siegel unipotent radicals. -/
@[expose] def SiegelRegular (s : GL (Fin n) K) : Prop :=
  (∀ B : Matrix (Fin n) (Fin n) K, Alt B → s.1ᵀ * B * s.1 = B → B = 0) ∧
  (∀ C : Matrix (Fin n) (Fin n) K, Alt C → s.1 * C * s.1ᵀ = C → C = 0)

theorem Alt.add' {B B' : Matrix (Fin n) (Fin n) K} (h : Alt B) (h' : Alt B') : Alt (B + B') := by
  intro y; rw [Matrix.add_mulVec, dotProduct_add, h, h', add_zero]

theorem Alt.neg' {B : Matrix (Fin n) (Fin n) K} (h : Alt B) : Alt (-B) := by
  intro y; rw [Matrix.neg_mulVec, dotProduct_neg, h, neg_zero]

theorem Alt.sub' {B B' : Matrix (Fin n) (Fin n) K} (h : Alt B) (h' : Alt B') : Alt (B - B') := by
  rw [sub_eq_add_neg]; exact h.add' h'.neg'

theorem Alt.conj {X : Matrix (Fin n) (Fin n) K} (h : Alt X) (M : Matrix (Fin n) (Fin n) K) :
    Alt (Mᵀ * X * M) := by
  intro y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← mulVec_dotProduct' M y]
  exact h (M *ᵥ y)

theorem exists_alt_solve [Finite K] (M : Matrix (Fin n) (Fin n) K)
    (hinj : ∀ X : Matrix (Fin n) (Fin n) K, Alt X → Mᵀ * X * M = X → X = 0)
    (B : Matrix (Fin n) (Fin n) K) (hB : Alt B) :
    ∃ W : Matrix (Fin n) (Fin n) K, Alt W ∧ Mᵀ * W * M - W = B := by
  haveI : Finite (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Finite (Fin n → Fin n → K))
  let f : {X : Matrix (Fin n) (Fin n) K // Alt X} → {X : Matrix (Fin n) (Fin n) K // Alt X} :=
    fun X => ⟨Mᵀ * X.1 * M - X.1, (X.2.conj M).sub' X.2⟩
  have hf : Function.Injective f := by
    intro X Y hXY
    have h1 : Mᵀ * X.1 * M - X.1 = Mᵀ * Y.1 * M - Y.1 := congrArg Subtype.val hXY
    have h2 : Mᵀ * (X.1 - Y.1) * M = X.1 - Y.1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [sub_eq_sub_iff_sub_eq_sub] at h1
      exact h1
    have := hinj _ (X.2.sub' Y.2) h2
    exact Subtype.ext (sub_eq_zero.mp this)
  haveI : Finite {X : Matrix (Fin n) (Fin n) K // Alt X} := Subtype.finite
  obtain ⟨W, hW⟩ := (Finite.injective_iff_surjective.mp hf) ⟨B, hB⟩
  exact ⟨W.1, W.2, congrArg Subtype.val hW⟩

theorem isoGrp_upGL {B : Matrix (Fin n) (Fin n) K} (hB : Alt B) :
    upGL B ∈ isoGrp (StatedQuadPlus n K) := by
  rw [mem_isoGrp_iff]
  intro v
  rw [upGL_val]
  have := (iso_fromBlocks_iff (n := n) (K := K) 1 B 0 1).2 (by
    intro x y
    simp only [Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, add_dotProduct]
    rw [dotProduct_comm (B *ᵥ y) y, hB y, add_zero]) v
  exact this

theorem isoGrp_lowGL {C : Matrix (Fin n) (Fin n) K} (hC : Alt C) :
    lowGL C ∈ isoGrp (StatedQuadPlus n K) := by
  rw [mem_isoGrp_iff]
  intro v
  rw [lowGL_val]
  have := (iso_fromBlocks_iff (n := n) (K := K) 1 0 C 1).2 (by
    intro x y
    simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, dotProduct_add]
    rw [hC x, zero_add]) v
  exact this

theorem isoGrp_levGL (P : GL (Fin n) K) : levGL P ∈ isoGrp (StatedQuadPlus n K) := by
  rw [mem_isoGrp_iff]
  intro v
  rw [levGL_val]
  have := (iso_fromBlocks_iff (n := n) (K := K) ((P⁻¹ : GL (Fin n) K).1)ᵀ 0 0 P.1).2 (by
    intro x y
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    rw [mulVec_dotProduct', Matrix.transpose_transpose, Matrix.mulVec_mulVec, Units.inv_mul,
      Matrix.one_mulVec]) v
  exact this

theorem up_comm (P : GL (Fin n) K) (W : Matrix (Fin n) (Fin n) K) :
    (levGL P)⁻¹ * upGL W * levGL P * (upGL W)⁻¹ = upGL (P.1ᵀ * W * P.1 - W) := by
  have h : (levGL P)⁻¹ * upGL W =
      upGL (P.1ᵀ * W * P.1) * (levGL P)⁻¹ := by
    have := levGL_mul_upGL P⁻¹ W
    rw [levGL_inv]; simpa using this
  rw [h, mul_assoc (upGL _), inv_mul_cancel, mul_one, upGL_inv, upGL_mul, sub_eq_add_neg]

theorem low_comm (P : GL (Fin n) K) (Y : Matrix (Fin n) (Fin n) K) :
    lowGL Y * levGL P * (lowGL Y)⁻¹ * (levGL P)⁻¹ = lowGL (Y - P.1 * Y * P.1ᵀ) := by
  have h := levGL_mul_lowGL P (-Y)
  rw [lowGL_inv, mul_assoc (lowGL Y), h, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, lowGL_mul,
    mul_neg, neg_mul, sub_eq_add_neg]



theorem mul_cancel_l {A Ai Z : Matrix (Fin n) (Fin n) K} (h : A * Ai = 1) : A * (Ai * Z) = Z := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

theorem regular_conj (s t : GL (Fin n) K) (hs : SiegelRegular s) :
    ∀ X : Matrix (Fin n) (Fin n) K, Alt X →
      (t * s⁻¹ * t⁻¹).1ᵀ * X * (t * s⁻¹ * t⁻¹).1 = X → X = 0 := by
  intro X hX h
  have ht1 : (t⁻¹ : GL (Fin n) K).1 * t.1 = 1 := Units.inv_mul t
  have ht2 : t.1 * (t⁻¹ : GL (Fin n) K).1 = 1 := Units.mul_inv t
  have hs1 : (s⁻¹ : GL (Fin n) K).1 * s.1 = 1 := Units.inv_mul s
  have hs2 : s.1 * (s⁻¹ : GL (Fin n) K).1 = 1 := Units.mul_inv s
  have ht1T : t.1ᵀ * (t⁻¹ : GL (Fin n) K).1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ht1, Matrix.transpose_one]
  have ht2T : (t⁻¹ : GL (Fin n) K).1ᵀ * t.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ht2, Matrix.transpose_one]
  have hs1T : s.1ᵀ * (s⁻¹ : GL (Fin n) K).1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hs1, Matrix.transpose_one]
  have hs2T : (s⁻¹ : GL (Fin n) K).1ᵀ * s.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hs2, Matrix.transpose_one]
  set X' := t.1ᵀ * X * t.1 with hX'
  have hX'a : Alt X' := hX.conj t.1
  have e1 : X = (t⁻¹ : GL (Fin n) K).1ᵀ * ((s⁻¹ : GL (Fin n) K).1ᵀ * X' * (s⁻¹ : GL (Fin n) K).1) *
      (t⁻¹ : GL (Fin n) K).1 := by
    calc X = (t * s⁻¹ * t⁻¹).1ᵀ * X * (t * s⁻¹ * t⁻¹).1 := h.symm
      _ = _ := by
        simp only [hX', Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have e2 : X' = (s⁻¹ : GL (Fin n) K).1ᵀ * X' * (s⁻¹ : GL (Fin n) K).1 := by
    calc X' = t.1ᵀ * (((t⁻¹ : GL (Fin n) K).1ᵀ * ((s⁻¹ : GL (Fin n) K).1ᵀ * X' *
          (s⁻¹ : GL (Fin n) K).1) * (t⁻¹ : GL (Fin n) K).1)) * t.1 := by rw [← e1]
      _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [mul_cancel_l ht1T]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc _ (t⁻¹ : GL (Fin n) K).1 t.1, ht1, Matrix.mul_one]
  have e3 : s.1ᵀ * X' * s.1 = X' := by
    calc s.1ᵀ * X' * s.1
        = s.1ᵀ * ((s⁻¹ : GL (Fin n) K).1ᵀ * X' * (s⁻¹ : GL (Fin n) K).1) * s.1 := by rw [← e2]
      _ = X' := by
        simp only [Matrix.mul_assoc]
        rw [mul_cancel_l hs1T]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc _ (s⁻¹ : GL (Fin n) K).1 s.1, hs1, Matrix.mul_one]
  have e4 : X' = 0 := hs.1 X' hX'a e3
  rw [e1, e4]; simp



theorem lowGL_eq_comm [Finite K] {s : GL (Fin n) K} (hs : SiegelRegular s)
    {C : Matrix (Fin n) (Fin n) K} (hC : Alt C) :
    ∃ Y : Matrix (Fin n) (Fin n) K, Alt Y ∧
      lowGL C = lowGL Y * levGL s * (lowGL Y)⁻¹ * (levGL s)⁻¹ := by
  obtain ⟨Y, hY, hYe⟩ := exists_alt_solve (s.1ᵀ)
    (fun X hX h => hs.2 X hX (by simpa [Matrix.transpose_transpose] using h)) (-C) hC.neg'
  refine ⟨Y, hY, ?_⟩
  rw [low_comm]
  congr 1
  rw [Matrix.transpose_transpose] at hYe
  have : Y - s.1 * Y * s.1ᵀ = C := by
    rw [← neg_neg C, ← hYe]; abel
  exact this.symm

theorem upGL_eq_comm [Finite K] {P : GL (Fin n) K}
    (hP : ∀ X : Matrix (Fin n) (Fin n) K, Alt X → P.1ᵀ * X * P.1 = X → X = 0)
    {B : Matrix (Fin n) (Fin n) K} (hB : Alt B) :
    ∃ W : Matrix (Fin n) (Fin n) K, Alt W ∧
      upGL B = (levGL P)⁻¹ * upGL W * levGL P * (upGL W)⁻¹ := by
  obtain ⟨W, hW, hWe⟩ := exists_alt_solve P.1 hP B hB
  exact ⟨W, hW, by rw [up_comm, hWe]⟩

theorem lowGL_mem_omega [Finite K] {s : GL (Fin n) K} (hs : SiegelRegular s)
    {C : Matrix (Fin n) (Fin n) K} (hC : Alt C) :
    lowGL C ∈ StatedOmega (StatedQuadPlus n K) := by
  obtain ⟨Y, hY, e⟩ := lowGL_eq_comm hs hC
  rw [e, statedOmega_eq]
  have := Subgroup.commutator_mem_commutator (isoGrp_lowGL hY) (isoGrp_levGL s)
  rwa [commutatorElement_def] at this

theorem upGL_mem_omega [Finite K] {P : GL (Fin n) K}
    (hP : ∀ X : Matrix (Fin n) (Fin n) K, Alt X → P.1ᵀ * X * P.1 = X → X = 0)
    {B : Matrix (Fin n) (Fin n) K} (hB : Alt B) :
    upGL B ∈ StatedOmega (StatedQuadPlus n K) := by
  obtain ⟨W, hW, e⟩ := upGL_eq_comm hP hB
  rw [e, statedOmega_eq]
  have := Subgroup.commutator_mem_commutator
    ((isoGrp (StatedQuadPlus n K)).inv_mem (isoGrp_levGL P)) (isoGrp_upGL hW)
  rw [commutatorElement_def] at this
  rwa [inv_inv] at this

/-- Generalised Ellers–Gordeev step. -/
theorem siegel_eg_step [Finite K] (s t : GL (Fin n) K) (hs : SiegelRegular s)
    (ha : levGL s ∈ StatedOmega (StatedQuadPlus n K))
    (ht : levGL t ∈ StatedOmega (StatedQuadPlus n K))
    (B C : Matrix (Fin n) (Fin n) K) (hB : Alt B) (hC : Alt C) :
    ∃ a ∈ StatedOmega (StatedQuadPlus n K), ∃ b ∈ StatedOmega (StatedQuadPlus n K),
      lowGL C * levGL (s * (t * s⁻¹ * t⁻¹)) * upGL B = a * b * a⁻¹ * b⁻¹ := by
  set Ω := StatedOmega (StatedQuadPlus n K) with hΩ
  obtain ⟨Y, hY, hy⟩ := lowGL_eq_comm hs hC
  obtain ⟨W, hW, hw⟩ := upGL_eq_comm (regular_conj s t hs) hB
  have hyΩ : lowGL Y ∈ Ω := lowGL_mem_omega hs hY
  have hwΩ : upGL W ∈ Ω := upGL_mem_omega (regular_conj s t hs) hW
  have hb : levGL (t * s⁻¹ * t⁻¹) = levGL t * (levGL s)⁻¹ * (levGL t)⁻¹ := by
    rw [levGL_mul, levGL_mul, levGL_inv, levGL_inv]
  refine ⟨lowGL Y * levGL s * (lowGL Y)⁻¹, ?_, upGL W * levGL t * (lowGL Y)⁻¹, ?_, ?_⟩
  · exact Ω.mul_mem (Ω.mul_mem hyΩ ha) (Ω.inv_mem hyΩ)
  · exact Ω.mul_mem (Ω.mul_mem hwΩ ht) (Ω.inv_mem hyΩ)
  · rw [hy, hw, levGL_mul, hb]
    group

end CFSG.LeanEval.Ore
