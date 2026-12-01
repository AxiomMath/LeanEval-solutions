module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCellResidues

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspCellCanonical
open KloostermanCosets CuspCellResidues

lemma translated_injective {c : ℕ} [NeZero c] (g : Cell c) :
    Function.Injective (fun p : ℤ × ℤ=>translated p.1 p.2 g) := by
  intro p s h
  have hc : (c:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hl := congrArg (fun a : Cell c=>a.val 0 0) h
  have hr := congrArg (fun a : Cell c=>a.val 1 1) h
  simp only [translated_upperLeft,translated_lowerRight] at hl hr
  exact Prod.ext (mul_right_cancel₀ hc (add_left_cancel hl))
    (mul_left_cancel₀ hc (add_right_cancel hr))

lemma coordinates_canonical {c : ℕ} [NeZero c] (u : (ZMod c)ˣ) (l r : ℤ) :
    coordinates (translated l r (cellRepresentative u))=(l,r) := by
  apply translated_injective (cellRepresentative u)
  apply Subtype.ext
  have h := coordinate_spec (translated l r (cellRepresentative u))
  change translation (coordinates (translated l r (cellRepresentative u))).1 *
    (cellRepresentative u).val * translation (coordinates (translated l r (cellRepresentative u))).2 = _
  simpa only [label_translated,label_representative] using h

/-- A canonical actual c-cell matrix for every finite unit and two-width residue tuple. -/
def reconstruct {c : ℕ} [NeZero c] (wL wR : ℕ+)
    (v : (ZMod c)ˣ × ZMod wL × ZMod wR) : Cell c :=
  translated (v.2.1.val:ℤ) (v.2.2.val:ℤ) (cellRepresentative v.1)

lemma code_reconstruct {c : ℕ} [NeZero c] (wL wR : ℕ+)
    (v : (ZMod c)ˣ × ZMod wL × ZMod wR) :
    code wL wR (reconstruct wL wR v)=v := by
  simp [reconstruct,code,label_translated,label_representative,coordinates_canonical]

/-- Normalizing both integer translations changes a true cell only by width translations. -/
lemma reconstruct_relation {c : ℕ} [NeZero c] (wL wR : ℕ+) (g : Cell c) :
    ∃ n m : ℤ, translation ((wL:ℤ)*n)*g.val*translation ((wR:ℤ)*m)=
      (reconstruct wL wR (code wL wR g)).val := by
  apply eq_of_code_eq
  rw [code_reconstruct]

lemma coordinates_translated {c : ℕ} [NeZero c] (g : Cell c) (l r : ℤ) :
    coordinates (translated l r g)=(l+(coordinates g).1,(coordinates g).2+r) := by
  apply translated_injective (cellRepresentative (label g))
  apply Subtype.ext
  change translation (coordinates (translated l r g)).1 * (cellRepresentative (label g)).val *
      translation (coordinates (translated l r g)).2 =
    translation (l+(coordinates g).1)*(cellRepresentative (label g)).val*
      translation ((coordinates g).2+r)
  have h := coordinate_spec (translated l r g)
  rw [label_translated] at h
  rw [h]
  change translation l*g.val*translation r=_
  rw [←coordinate_spec g,CuspCellResidues.translation_add,CuspCellResidues.translation_add]
  group

lemma code_translated_width {c : ℕ} [NeZero c] (wL wR : ℕ+) (g : Cell c) (n m : ℤ) :
    code wL wR (translated ((wL:ℤ)*n) ((wR:ℤ)*m) g)=code wL wR g := by
  simp [code,label_translated,coordinates_translated]

lemma code_eq_of_relation {c : ℕ} [NeZero c] (wL wR : ℕ+) (g h : Cell c) (n m : ℤ)
    (he : translation ((wL:ℤ)*n)*g.val*translation ((wR:ℤ)*m)=h.val) :
    code wL wR g=code wL wR h := by
  have ht : translated ((wL:ℤ)*n) ((wR:ℤ)*m) g=h := Subtype.ext he
  rw [←ht,code_translated_width]

end DirichletWeylBound.CuspCellCanonical
