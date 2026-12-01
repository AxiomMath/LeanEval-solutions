module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassWordsX

/-!
# Fi22:2: centraliser bounds for outer representatives

Single-word variant of `ClassGlue4`: for the outer representative `repXP W` (not in `fi22P`),
`classOK4X` bounds the order of its centraliser in `fi22P`; `cent_le_fi22R` doubles it for `fi22R`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.KS CFSG.KS.Raw CFSG.KC.Enum
  CertificateChecks.KernelSpor CFSG.LeanEval.Ore.Sporadic

theorem card_cent_le_CsetX (c : Cfg) (g : P) :
    Nat.card {h : fi22P // h.1 * g = g * h.1} ≤ (Cset c fi22P g 0).card := by
  classical
  have hmem : ∀ h : {h : fi22P // h.1 * g = g * h.1}, (h.1.1 : P) ∈ Cset c fi22P g 0 := fun h =>
    mem_Cset.2 ⟨h.1.2, h.2, fun j hj => absurd hj (by omega)⟩
  let f : {h : fi22P // h.1 * g = g * h.1} → ↥(Cset c fi22P g 0) := fun h => ⟨h.1.1, hmem h⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext this)
  calc Nat.card {h : fi22P // h.1 * g = g * h.1}
      ≤ Nat.card ↥(Cset c fi22P g 0) := Nat.card_le_card_of_injective f hinj
    _ = (Cset c fi22P g 0).card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

@[expose] noncomputable def hdrX (W : List ℕ) (ord cg : ℕ) (GP : List (ℕ × ℕ))
    (FX : List ((ℕ × ℕ) × List ℕ × List ℕ)) : Bool :=
  (repXC W == cg) && (pwl2 cg cg (ord - 1) == GP) && fxOK2 GP FX

@[expose] noncomputable def classOK4X (mem : ℕ → Bool) (W : List ℕ) (ord cg : ℕ)
    (GPc : List ℕ) (FXc : List (ℕ × List ℕ)) (A R gens : List (List ℕ))
    (F : List (List (ℕ × ℕ × ℕ))) (bound : ℕ) : Bool :=
  hdrX W ord cg (GPc.map fun c => (c, c)) (FXc.map fun t => ((t.1, t.1), t.2, t.2)) &&
    orbOK (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg)
      mem A R gens F && boundB A bound

theorem repXC_of_classOK4X {mem : ℕ → Bool} {W : List ℕ} {ord cg : ℕ} {GPc : List ℕ}
    {FXc : List (ℕ × List ℕ)} {A R gens : List (List ℕ)} {F : List (List (ℕ × ℕ × ℕ))}
    {bound : ℕ} (h : classOK4X mem W ord cg GPc FXc A R gens F bound = true) :
    repXC W = cg := by
  unfold classOK4X hdrX at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem cent_le_of_classOK4X {mem : ℕ → Bool}
    (hmem : ∀ x, mem x = true → ∃ σ ∈ fi22P, PR x σ) {W : List ℕ} {ord cg : ℕ}
    {GPc : List ℕ} {FXc : List (ℕ × List ℕ)} {A R gens : List (List ℕ)}
    {F : List (List (ℕ × ℕ × ℕ))} {bound : ℕ}
    (h : classOK4X mem W ord cg GPc FXc A R gens F bound = true)
    (SL : ℕ → List (ℕ × ℕ))
    (hc : ∀ i < 6, covOK (R.getD i []).length 0 (SL i) = true)
    (hs : ∀ i < 6, ∀ s ∈ SL i,
      repsPart (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg)
        A R i s.1 s.2 = true) :
    Nat.card {h : fi22P // h.1 * repXP W = repXP W * h.1} ≤ bound := by
  unfold classOK4X at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hh, ha⟩, hb⟩ := h
  unfold hdrX at hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨hrc, hGP⟩, hfx⟩ := hh
  unfold boundB at hb
  simp only [decide_eq_true_eq] at hb
  unfold orbOK at ha
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at ha
  have hpr : PR cg (repXP W) := hrc ▸ repXC_pr W
  have hreps := repsOK_of_slices SL hc hs
  rw [← hGP] at ha hreps hfx
  have S := setup_of2 hpr hpr (ord - 1) hfx
  have hcb := Cset_bound_checked S hmem A R gens F (fun i hi => (ha i hi).1)
    (fun i hi => (ha i hi).2) hreps
  exact (card_cent_le_CsetX _ _).trans (hcb.trans hb)

theorem cent_le_of_classOK4XE {mem : ℕ → Bool}
    (hmem : ∀ x, mem x = true → ∃ σ ∈ fi22P, PR x σ) {W : List ℕ} {ord cg : ℕ}
    {GPc : List ℕ} {FXc : List (ℕ × List ℕ)} {A R gens E : List (List ℕ)}
    {F : List (List (ℕ × ℕ × ℕ))} {bound : ℕ}
    (h : classOK4X mem W ord cg GPc FXc A R gens F bound = true)
    (SL : ℕ → List (ℕ × ℕ))
    (hc : ∀ i < 6, covOK (R.getD i []).length 0 (SL i) = true)
    (hs : ∀ i < 6, ∀ s ∈ SL i,
      repsPartE (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg)
        A R E i s.1 s.2 = true)
    (hE : ∀ i < 6, ∀ r ∈ E.getD i [],
      (A.getD i []).contains r = false ∧
      (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).sub
        (5 - i) (i + 1)
        [(cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).TR
          ((cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).off i +
          (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).pos i r)]
        [(cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).TRI
          ((cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).off i +
          (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).pos i r)] = 0) :
    Nat.card {h : fi22P // h.1 * repXP W = repXP W * h.1} ≤ bound := by
  unfold classOK4X at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hh, ha⟩, hb⟩ := h
  unfold hdrX at hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨hrc, hGP⟩, hfx⟩ := hh
  unfold boundB at hb
  simp only [decide_eq_true_eq] at hb
  unfold orbOK at ha
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at ha
  have hpr : PR cg (repXP W) := hrc ▸ repXC_pr W
  have hreps := repsOK_of_slicesE SL hc hs hE
  rw [← hGP] at ha hreps hfx
  have S := setup_of2 hpr hpr (ord - 1) hfx
  have hcb := Cset_bound_checked S hmem A R gens F (fun i hi => (ha i hi).1)
    (fun i hi => (ha i hi).2) hreps
  exact (card_cent_le_CsetX _ _).trans (hcb.trans hb)

end CFSG.LeanEval.Ore.Fi22S
