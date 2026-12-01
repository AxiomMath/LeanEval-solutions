module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3GL16.Final

/-!
# Cover of the non-excluded classes of `SL_3(16)` by `B`- and `B⁻¹`-conjugates

`B` is the companion matrix of `x³ + ωx² + 1` (order 21).  Every `A ∈ SL₃(16)` which is not `ωI`,
`ω²I` or a transvection is `P B P⁻¹ · Q B⁻¹ Q⁻¹` with `P, Q ∈ SL₃(16)`.
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open Cover3GL16

/-- The companion matrix of `x³ + ωx² + 1`. -/
@[expose] def B16 : Matrix (Fin 3) (Fin 3) GF16 := bitMat16 3 Cover3GL16.S

/-- Its inverse. -/
@[expose] def B16i : Matrix (Fin 3) (Fin 3) GF16 := bitMat16 3 Cover3GL16.Si

set_option maxRecDepth 1000000 in
lemma B16_det : B16.det = 1 := by
  rw [det_eq_detF3]; unfold B16; decide +kernel

set_option maxRecDepth 1000000 in
lemma B16i_det : B16i.det = 1 := by
  rw [det_eq_detF3]; unfold B16i; decide +kernel

set_option maxRecDepth 1000000 in
lemma B16_mul : B16 * B16i = 1 ∧ B16i * B16 = 1 := by
  unfold B16 B16i; constructor <;> decide +kernel

set_option maxRecDepth 1000000 in
lemma centOK : ∀ k : Fin 16, k.val ≠ 0 →
    bitMat16 3 (cent.getD k.val ([], [])).1 * bitMat16 3 (cent.getD k.val ([], [])).2 = 1 ∧
    bitMat16 3 (cent.getD k.val ([], [])).2 * bitMat16 3 (cent.getD k.val ([], [])).1 = 1 ∧
    bitMat16 3 (cent.getD k.val ([], [])).1 * B16 = B16 * bitMat16 3 (cent.getD k.val ([], [])).1 ∧
    bitMat16 3 (cent.getD k.val ([], [])).1 * B16i = B16i * bitMat16 3 (cent.getD k.val ([], [])).1 ∧
    detF3 (bitMat16 3 (cent.getD k.val ([], [])).1) = GF16.ofN k.val := by
  unfold B16 B16i; decide +kernel

lemma hcent16 : ∀ d : GF16, d ≠ 0 → ∃ c Ci : Matrix (Fin 3) (Fin 3) GF16, c * Ci = 1 ∧ Ci * c = 1 ∧
    c * B16 = B16 * c ∧ c * B16i = B16i * c ∧ c.det = d := by
  intro d hd
  have hk : d.v.val ≠ 0 := by
    intro h; apply hd
    rw [← F16.ofN_v d, h]; rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := centOK d.v hk
  refine ⟨_, _, h1, h2, h3, h4, ?_⟩
  rw [det_eq_detF3, h5, F16.ofN_v]

set_option maxRecDepth 1000000 in
lemma excl_ok : ∀ L ∈ Cover3GL16.excl, Excl16 (GF16.ofN 6) (GF16.ofN 7) (NstdL16 L 3) := by
  decide +kernel

/-- **The `GL₃(16)` cover.** -/
theorem gl3_cover16 (A : Matrix.SpecialLinearGroup (Fin 3) GF16)
    (h1 : (A : Matrix (Fin 3) (Fin 3) GF16) ≠ GF16.ofN 6 • 1)
    (h2 : (A : Matrix (Fin 3) (Fin 3) GF16) ≠ GF16.ofN 7 • 1)
    (h3 : ((A : Matrix (Fin 3) (Fin 3) GF16) - 1) * ((A : Matrix (Fin 3) (Fin 3) GF16) - 1) = 0 →
      (A : Matrix (Fin 3) (Fin 3) GF16) = 1) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 3) GF16,
      (A : Matrix (Fin 3) (Fin 3) GF16) =
        (P : Matrix (Fin 3) (Fin 3) GF16) * B16 * ((P⁻¹ : Matrix.SpecialLinearGroup (Fin 3) GF16) :
          Matrix (Fin 3) (Fin 3) GF16) *
        ((Q : Matrix (Fin 3) (Fin 3) GF16) * B16i *
          ((Q⁻¹ : Matrix.SpecialLinearGroup (Fin 3) GF16) : Matrix (Fin 3) (Fin 3) GF16)) := by
  have hirr : IrrOK16 3 irrBits16 := ⟨irr_cls16', by decide +kernel, by decide +kernel⟩
  refine cover_generic16M (by norm_num) hirr B16 B16i (GF16.ofN 6) (GF16.ofN 7) hcent16
    B16_det B16i_det ?_ A ?_
  · intro L hL hd _
    rcases coverBG16_sound Cover3GL16.cover hL hd with hex | ⟨w, hw⟩
    · exact Or.inl (excl_ok L hex)
    · exact Or.inr (chunkOK16_sound Cover3GL16.ok hw)
  · rintro (h | h | ⟨h4, h5⟩)
    · exact h1 h
    · exact h2 h
    · exact h5 (h3 h4)

end CFSG.LeanEval.Ore.ExcResidue
