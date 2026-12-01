module

public import LeanEval.Ore.Sporadic.Fi22b.ClassWords

/-!
# Fi22: per-class glue

For a class given by two words `WA WB` (the representative is `⁅ev WA, ev WB⁆`), the closed Boolean
`classOK` certifies a bound on the centraliser order; `noconjOK` certifies that two
representatives are not conjugate.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.KS CFSG.KS.Raw CFSG.KC.Enum
  CertificateChecks.KernelSpor CFSG.LeanEval.Ore.Sporadic

theorem card_cent_le_Cset (c : Cfg) (g : P) (hg : g ∈ fi22P) :
    Nat.card (Subgroup.centralizer ({(⟨g, hg⟩ : fi22P)} : Set fi22P)) ≤ (Cset c fi22P g 0).card := by
  classical
  have hmem : ∀ h : Subgroup.centralizer ({(⟨g, hg⟩ : fi22P)} : Set fi22P),
      (h.1.1 : P) ∈ Cset c fi22P g 0 := by
    intro h
    rw [mem_Cset]
    refine ⟨h.1.2, ?_, fun j hj => absurd hj (by omega)⟩
    have := Subgroup.mem_centralizer_iff.1 h.2 ⟨g, hg⟩ rfl
    have h2 := congrArg Subtype.val this
    exact h2.symm
  let f : Subgroup.centralizer ({(⟨g, hg⟩ : fi22P)} : Set fi22P) → ↥(Cset c fi22P g 0) :=
    fun h => ⟨h.1.1, hmem h⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext this)
  calc Nat.card (Subgroup.centralizer ({(⟨g, hg⟩ : fi22P)} : Set fi22P))
      ≤ Nat.card ↥(Cset c fi22P g 0) := Nat.card_le_card_of_injective f hinj
    _ = (Cset c fi22P g 0).card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ### Literal-code variants (the kernel does not share evaluated terms, so all packed codes
are passed as literals and checked once) -/

/-- Fixed point sets of powers: entries `((code of g^e, code of g'^e), points, points)`. -/
@[expose] noncomputable def fxOK2 (GP : List (ℕ × ℕ)) (FX : List ((ℕ × ℕ) × List ℕ × List ℕ)) :
    Bool :=
  FX.all fun t =>
    decide (t.1 ∈ GP) && ((List.range 3510).filter fun y => dg t.1.1 y == y) == t.2.1 &&
    ((List.range 3510).filter fun y => dg t.1.2 y == y) == t.2.2

@[expose] def FXof2 (FX : List ((ℕ × ℕ) × List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  FX.map fun t => (t.2.1, t.2.2)

theorem fx_spec2 {g g2 : P} {cg cg2 : ℕ} (h : PR cg g) (h2 : PR cg2 g2) (n : ℕ)
    {FX : List ((ℕ × ℕ) × List ℕ × List ℕ)} (hok : fxOK2 (pwl2 cg cg2 n) FX = true) :
    ∀ fp ∈ FXof2 FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 3510) ∧
      (∀ y ∈ fp.2, y < 3510) ∧ (∀ y < 3510, (y ∈ fp.1 ↔ app (g ^ e) y = y)) ∧
      (∀ y < 3510, (y ∈ fp.2 ↔ app (g2 ^ e) y = y)) := by
  intro fp hfp
  simp only [FXof2, List.mem_map] at hfp
  obtain ⟨t, ht, rfl⟩ := hfp
  unfold fxOK2 at hok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨hmem, h1⟩, h2'⟩ := hok t ht
  obtain ⟨e, he1, he2⟩ := (pwl2_pr h h2 n).2 t.1 hmem
  have hn : ∀ (l : List ℕ) (f : ℕ → Bool), l = (List.range 3510).filter f → l.Nodup := by
    intro l f hl; rw [hl]; exact (List.nodup_range).filter _
  refine ⟨e, hn _ _ h1.symm, hn _ _ h2'.symm, fun y hy => ?_, fun y hy => ?_,
    fun y hy' => ?_, fun y hy' => ?_⟩
  · rw [← h1] at hy; simpa using (List.mem_filter.1 hy).1
  · rw [← h2'] at hy; simpa using (List.mem_filter.1 hy).1
  · rw [← h1, List.mem_filter, dg_pr he1 hy']
    simp [hy']
  · rw [← h2', List.mem_filter, dg_pr he2 hy']
    simp [hy']

theorem setup_of2 {g g2 : P} {cg cg2 : ℕ} (h : PR cg g) (h2 : PR cg2 g2) (n : ℕ)
    {FX : List ((ℕ × ℕ) × List ℕ × List ℕ)} (hok : fxOK2 (pwl2 cg cg2 n) FX = true) :
    Setup fi22P g g2 (cfg (pwl2 cg cg2 n) (FXof2 FX) cg cg2) :=
  setup_fi22 g g2 _ _ cg cg2 (fun pr hpr => (pwl2_pr h h2 n).2 pr hpr) (fx_spec2 h h2 n hok) h h2

/-- The check at the candidate `v` of the new base point at level `i`. -/
@[expose] noncomputable def aCheck (c : Cfg) (A : List (List ℕ)) (i v : ℕ) : Bool :=
  (A.getD i []).contains v || !(c.okV i [] [] v) ||
    (c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i v)] [c.TRI (c.off i + c.pos i v)] == 0)

/-- Slice `[lo, lo + n)` of the candidates at level `i`. -/
@[expose] noncomputable def aPart (c : Cfg) (A : List (List ℕ)) (i lo n : ℕ) : Bool :=
  (((c.cands i []).drop lo).take n).all (aCheck c A i)

@[expose] noncomputable def aAllB (c : Cfg) (A : List (List ℕ)) : Bool :=
  (List.range 6).all fun i => (c.cands i []).all (aCheck c A i)

@[expose] noncomputable def hdrB (WA WB : List ℕ) (ord cg : ℕ) (GP : List (ℕ × ℕ))
    (FX : List ((ℕ × ℕ) × List ℕ × List ℕ)) : Bool :=
  (repC WA WB == cg) && (pwl2 cg cg (ord - 1) == GP) && fxOK2 GP FX

@[expose] def boundB (A : List (List ℕ)) (bound : ℕ) : Bool :=
  decide ((A.getD 0 []).length * ((A.getD 1 []).length * ((A.getD 2 []).length *
    ((A.getD 3 []).length * ((A.getD 4 []).length * (A.getD 5 []).length)))) ≤ bound)

/-- Centraliser bound, all packed codes given as literals: `cg` the code of the representative,
`GP` its powers, `FX` the fixed point sets. -/
@[expose] noncomputable def classOK2 (WA WB : List ℕ) (ord cg : ℕ) (GP : List (ℕ × ℕ))
    (FX : List ((ℕ × ℕ) × List ℕ × List ℕ)) (A : List (List ℕ)) (bound : ℕ) : Bool :=
  hdrB WA WB ord cg GP FX && aAllB (cfg GP (FXof2 FX) cg cg) A && boundB A bound

theorem cent_le_of_parts {WA WB : List ℕ} {ord cg : ℕ} {GP : List (ℕ × ℕ)}
    {FX : List ((ℕ × ℕ) × List ℕ × List ℕ)} {A : List (List ℕ)} {bound : ℕ}
    (hh : hdrB WA WB ord cg GP FX = true) (ha : aAllB (cfg GP (FXof2 FX) cg cg) A = true)
    (hb : boundB A bound = true) :
    Nat.card (Subgroup.centralizer ({(⟨repP WA WB, repP_mem WA WB⟩ : fi22P)} : Set fi22P)) ≤
      bound := by
  unfold hdrB at hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨hrc, hGP⟩, hfx⟩ := hh
  unfold boundB at hb
  simp only [decide_eq_true_eq] at hb
  unfold aAllB aCheck at ha
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
    at ha
  have hpr : PR cg (repP WA WB) := hrc ▸ repC_pr WA WB
  subst hGP
  have S := setup_of2 hpr hpr (ord - 1) hfx
  have hcb := Cset_bound S (fun i => A.getD i []) (by
    intro i hi v hv
    have := ha i hi v hv
    rcases this with (h1 | h1) | h1
    · left; simpa using h1
    · right; left; simpa using h1
    · right; right; exact h1)
  exact (card_cent_le_Cset _ _ (repP_mem WA WB)).trans (hcb.trans hb)

theorem cent_le_of_classOK2 {WA WB : List ℕ} {ord cg : ℕ} {GP : List (ℕ × ℕ)}
    {FX : List ((ℕ × ℕ) × List ℕ × List ℕ)} {A : List (List ℕ)} {bound : ℕ}
    (h : classOK2 WA WB ord cg GP FX A bound = true) :
    Nat.card (Subgroup.centralizer ({(⟨repP WA WB, repP_mem WA WB⟩ : fi22P)} : Set fi22P)) ≤
      bound := by
  unfold classOK2 at h
  simp only [Bool.and_eq_true] at h
  exact cent_le_of_parts h.1.1 h.1.2 h.2

/-! ### Slicing -/

/-- Contiguous slices `(lo, n)` starting at `pos` and covering up to `len`. -/
@[expose] def covOK (len : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | pos, [] => decide (len ≤ pos)
  | pos, (lo, n) :: T => (lo == pos) && covOK len (pos + n) T

theorem all_of_slices {L : List ℕ} {P : ℕ → Bool} :
    ∀ (S : List (ℕ × ℕ)) (pos : ℕ), covOK L.length pos S = true →
      (∀ s ∈ S, ((L.drop s.1).take s.2).all P = true) →
      ∀ j, pos ≤ j → ∀ hj : j < L.length, P L[j] = true := by
  intro S
  induction S with
  | nil =>
    intro pos hc _ j hpj hj
    simp only [covOK, decide_eq_true_eq] at hc
    omega
  | cons s T ih =>
    intro pos hc hs j hpj hj
    obtain ⟨lo, n⟩ := s
    simp only [covOK, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, hc⟩ := hc
    by_cases hjn : j < lo + n
    · have h1 := hs (lo, n) (by simp)
      simp only [List.all_eq_true] at h1
      apply h1
      rw [List.mem_iff_getElem]
      refine ⟨j - lo, ?_, ?_⟩
      · simp [List.length_take, List.length_drop]; omega
      · simp [List.getElem_take, List.getElem_drop]
        congr 1; omega
    · exact ih (lo + n) hc (fun s hs' => hs s (List.mem_cons_of_mem _ hs')) j (by omega) hj

theorem all_of_covered {L : List ℕ} {P : ℕ → Bool} (S : List (ℕ × ℕ))
    (hc : covOK L.length 0 S = true) (hs : ∀ s ∈ S, ((L.drop s.1).take s.2).all P = true) :
    L.all P = true := by
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
  exact all_of_slices S 0 hc hs j (Nat.zero_le _) hj

/-- The slice lists `SL i` cover the candidate lists and every slice is checked. -/
theorem aAllB_of_slices {c : Cfg} {A : List (List ℕ)} (SL : ℕ → List (ℕ × ℕ))
    (hc : ∀ i < 6, covOK (c.cands i []).length 0 (SL i) = true)
    (hs : ∀ i < 6, ∀ s ∈ SL i, aPart c A i s.1 s.2 = true) : aAllB c A = true := by
  unfold aAllB
  rw [List.all_eq_true]
  intro i hi
  have hi' := List.mem_range.1 hi
  exact all_of_covered (SL i) (hc i hi') (hs i hi')

/-- Same, for `g = g'` with the code lists given once. -/
@[expose] noncomputable def classOK3 (WA WB : List ℕ) (ord cg : ℕ) (GPc : List ℕ)
    (FXc : List (ℕ × List ℕ)) (A : List (List ℕ)) (bound : ℕ) : Bool :=
  classOK2 WA WB ord cg (GPc.map fun c => (c, c)) (FXc.map fun t => ((t.1, t.1), t.2, t.2)) A bound

theorem cent_le_of_classOK3 {WA WB : List ℕ} {ord cg : ℕ} {GPc : List ℕ}
    {FXc : List (ℕ × List ℕ)} {A : List (List ℕ)} {bound : ℕ}
    (h : classOK3 WA WB ord cg GPc FXc A bound = true) :
    Nat.card (Subgroup.centralizer ({(⟨repP WA WB, repP_mem WA WB⟩ : fi22P)} : Set fi22P)) ≤
      bound :=
  cent_le_of_classOK2 h

/-! ### Non-conjugacy -/

/-- `g` and `g'` (codes `cg`, `cg2` given as literals) are not conjugate in `fi22P`. -/
@[expose] noncomputable def noconjOK2 (WA WB WA2 WB2 : List ℕ) (ord cg cg2 : ℕ)
    (GP : List (ℕ × ℕ)) (FX : List ((ℕ × ℕ) × List ℕ × List ℕ)) : Bool :=
  (repC WA WB == cg) && (repC WA2 WB2 == cg2) && (pwl2 cg cg2 (ord - 1) == GP) &&
  fxOK2 GP FX && ((cfg GP (FXof2 FX) cg cg2).sub 6 0 [] [] == 0)

theorem not_conj_of_noconjOK2 {WA WB WA2 WB2 : List ℕ} {ord cg cg2 : ℕ} {GP : List (ℕ × ℕ)}
    {FX : List ((ℕ × ℕ) × List ℕ × List ℕ)}
    (h : noconjOK2 WA WB WA2 WB2 ord cg cg2 GP FX = true) :
    ¬ IsConj (⟨repP WA WB, repP_mem WA WB⟩ : fi22P) ⟨repP WA2 WB2, repP_mem WA2 WB2⟩ := by
  unfold noconjOK2 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hr1, hr2⟩, hGP⟩, hfx⟩, h0⟩ := h
  have hp1 : PR cg (repP WA WB) := hr1 ▸ repC_pr WA WB
  have hp2 : PR cg2 (repP WA2 WB2) := hr2 ▸ repC_pr WA2 WB2
  subst hGP
  have S := setup_of2 hp1 hp2 (ord - 1) hfx
  have := no_transporter S h0
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  apply this
  refine ⟨(c : P), c.2, ?_⟩
  have h2 := congrArg Subtype.val hc
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h2
  rw [← h2]
  group

end CFSG.LeanEval.Ore.Fi22S
