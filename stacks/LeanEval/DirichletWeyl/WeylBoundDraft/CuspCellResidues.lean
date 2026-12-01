module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspCellResidues
open KloostermanCosets

lemma translation_add (n m : ℤ) : translation (n+m)=translation n*translation m := by
  simp only [translation_eq_T_zpow,zpow_add]

/-- Actual integer translation coordinates relative to the canonical primitive c-cell matrix. -/
def coordinates {c : ℕ} [NeZero c] (g : Cell c) : ℤ × ℤ :=
  ⟨(representative_class g).choose,(representative_class g).choose_spec.choose⟩

lemma coordinate_spec {c : ℕ} [NeZero c] (g : Cell c) :
    translation (coordinates g).1*(cellRepresentative (label g)).val*
      translation (coordinates g).2=g.val :=
  congrArg Subtype.val (representative_class g).choose_spec.choose_spec

/-- The primitive row label and the two true width residue classes. -/
def code {c : ℕ} [NeZero c] (wL wR : ℕ) (g : Cell c) : (ZMod c)ˣ × ZMod wL × ZMod wR :=
  (label g,((coordinates g).1:ZMod wL),((coordinates g).2:ZMod wR))

/-- Matching finite codes forces equivalence under translations by the actual widths. -/
theorem eq_of_code_eq {c : ℕ} [NeZero c] (wL wR : ℕ) (g h : Cell c)
    (hc : code wL wR g=code wL wR h) :
    ∃ n m : ℤ, translation ((wL:ℤ)*n)*g.val*translation ((wR:ℤ)*m)=h.val := by
  have hlabel : label g=label h := congrArg Prod.fst hc
  have hL : ((coordinates g).1:ZMod wL)=((coordinates h).1:ZMod wL) := congrArg (fun v=>v.2.1) hc
  have hR : ((coordinates g).2:ZMod wR)=((coordinates h).2:ZMod wR) := congrArg (fun v=>v.2.2) hc
  have hld : (wL:ℤ) ∣ (coordinates h).1-(coordinates g).1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ wL).mp
    rw [Int.cast_sub,hL,sub_self]
  have hrd : (wR:ℤ) ∣ (coordinates h).2-(coordinates g).2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ wR).mp
    rw [Int.cast_sub,hR,sub_self]
  obtain ⟨n,hn⟩ := hld
  obtain ⟨m,hm⟩ := hrd
  refine ⟨n,m,?_⟩
  rw [←coordinate_spec g,←coordinate_spec h,hlabel]
  rw [show translation ((wL:ℤ)*n) *
      (translation (coordinates g).1*(cellRepresentative (label h)).val*translation (coordinates g).2) *
      translation ((wR:ℤ)*m) =
      (translation ((wL:ℤ)*n)*translation (coordinates g).1)*(cellRepresentative (label h)).val*
        (translation (coordinates g).2*translation ((wR:ℤ)*m)) by group]
  rw [←translation_add,←translation_add]
  rw [show (wL:ℤ)*n+(coordinates g).1=(coordinates h).1 by linarith,
    show (coordinates g).2+(wR:ℤ)*m=(coordinates h).2 by linarith]

/-- Dependent positive-c codes can be compared without exposing any cusp definitions. -/
theorem sigma_eq_of_code_eq {c d : ℕ+} (wL wR : ℕ) (g : Cell c) (h : Cell d)
    (hc : (Sigma.mk c (code wL wR g) : Σ a : ℕ+, (ZMod a)ˣ × ZMod wL × ZMod wR)=
      Sigma.mk d (code wL wR h)) :
    ∃ n m : ℤ, translation ((wL:ℤ)*n)*g.val*translation ((wR:ℤ)*m)=h.val := by
  have hcd : c=d := congrArg Sigma.fst hc
  subst d
  have hv : code wL wR g=code wL wR h := eq_of_heq (Sigma.mk.inj_iff.mp hc).2
  exact eq_of_code_eq wL wR g h hv

end DirichletWeylBound.CuspCellResidues
