module

public import LeanEval.Ore.Sporadic.Fi22b.Orbits

/-!
# Fi22: per-class glue with orbit-reduced dead roots

`classOK4` replaces the full top-level subtree check `aAllB` of `classOK3` by the orbit data
`(R, gens, F)` of `Orbits.lean`: the generators and the forest are checked in `classOK4`; the (expensive)
subtree searches of the dead representatives are `repsPart`, which can be sliced like `aPart`.
`cent_le_of_classOK4` yields the same bound as `cent_le_of_classOK3`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.KS CFSG.KS.Raw CFSG.KC.Enum
  CertificateChecks.KernelSpor CFSG.LeanEval.Ore.Sporadic

/-- The check of a single dead-root representative `r` at level `i`. -/
@[expose] noncomputable def repCheck (c : Cfg) (A : List (List ℕ)) (i r : ℕ) : Bool :=
  !(A.getD i []).contains r &&
    (!(c.okV i [] [] r) || c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i r)]
      [c.TRI (c.off i + c.pos i r)] == 0)

/-- Slice `[lo, lo + n)` of the representatives `R i` at level `i`. -/
@[expose] noncomputable def repsPart (c : Cfg) (A R : List (List ℕ)) (i lo n : ℕ) : Bool :=
  (((R.getD i []).drop lo).take n).all (repCheck c A i)

theorem repsOK_of_slices {c : Cfg} {A R : List (List ℕ)} (SL : ℕ → List (ℕ × ℕ))
    (hc : ∀ i < 6, covOK (R.getD i []).length 0 (SL i) = true)
    (hs : ∀ i < 6, ∀ s ∈ SL i, repsPart c A R i s.1 s.2 = true) :
    ∀ i < 6, repsOK c A i (R.getD i []) = true := fun i hi =>
  all_of_covered (P := repCheck c A i) (SL i) (hc i hi) (hs i hi)

/-- Orbit data check without the subtree searches: generators and forests, at all six levels. -/
@[expose] noncomputable def orbOK (c : Cfg) (mem : ℕ → Bool) (A R gens : List (List ℕ))
    (F : List (List (ℕ × ℕ × ℕ))) : Bool :=
  (List.range 6).all fun i => gensOK c mem i (gens.getD i []) &&
    forestOK c A i (R.getD i []) (gens.getD i []) (F.getD i [])

/-- Orbit-reduced version of `classOK3`; the representatives' subtree checks are `repsPart`. -/
@[expose] noncomputable def classOK4 (mem : ℕ → Bool) (WA WB : List ℕ) (ord cg : ℕ)
    (GPc : List ℕ) (FXc : List (ℕ × List ℕ)) (A R gens : List (List ℕ))
    (F : List (List (ℕ × ℕ × ℕ))) (bound : ℕ) : Bool :=
  hdrB WA WB ord cg (GPc.map fun c => (c, c)) (FXc.map fun t => ((t.1, t.1), t.2, t.2)) &&
    orbOK (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg)
      mem A R gens F && boundB A bound

theorem cent_le_of_classOK4 {mem : ℕ → Bool}
    (hmem : ∀ x, mem x = true → ∃ σ ∈ fi22P, PR x σ) {WA WB : List ℕ} {ord cg : ℕ}
    {GPc : List ℕ} {FXc : List (ℕ × List ℕ)} {A R gens : List (List ℕ)}
    {F : List (List (ℕ × ℕ × ℕ))} {bound : ℕ}
    (h : classOK4 mem WA WB ord cg GPc FXc A R gens F bound = true)
    (SL : ℕ → List (ℕ × ℕ))
    (hc : ∀ i < 6, covOK (R.getD i []).length 0 (SL i) = true)
    (hs : ∀ i < 6, ∀ s ∈ SL i,
      repsPart (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg)
        A R i s.1 s.2 = true) :
    Nat.card (Subgroup.centralizer ({(⟨repP WA WB, repP_mem WA WB⟩ : fi22P)} : Set fi22P)) ≤
      bound := by
  unfold classOK4 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hh, ha⟩, hb⟩ := h
  unfold hdrB at hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨hrc, hGP⟩, hfx⟩ := hh
  unfold boundB at hb
  simp only [decide_eq_true_eq] at hb
  unfold orbOK at ha
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at ha
  have hpr : PR cg (repP WA WB) := hrc ▸ repC_pr WA WB
  have hreps := repsOK_of_slices SL hc hs
  rw [← hGP] at ha hreps hfx
  have S := setup_of2 hpr hpr (ord - 1) hfx
  have hcb := Cset_bound_checked S hmem A R gens F (fun i hi => (ha i hi).1)
    (fun i hi => (ha i hi).2) hreps
  exact (card_cent_le_Cset _ _ (repP_mem WA WB)).trans (hcb.trans hb)

/-! ### Sub-slicing of one heavy dead representative, and exempted representatives -/

/-- The check of a single child `v` of the node `(i, x, xi)` of the search: dead or its subtree is empty. -/
@[expose] noncomputable def subCheck (c : Cfg) (r i : ℕ) (x xi : List ℕ) (v : ℕ) : Bool :=
  !(c.okV i x xi v) || (c.sub r (i + 1) (x ++ [c.TR (c.off i + c.pos i (apL xi v))])
    (c.TRI (c.off i + c.pos i (apL xi v)) :: xi) == 0)

/-- Slice `[lo, lo + n)` of the children of the node `(i, x, xi)`. -/
@[expose] noncomputable def subPart (c : Cfg) (r i : ℕ) (x xi : List ℕ) (lo n : ℕ) : Bool :=
  (((c.cands i x).drop lo).take n).all (subCheck c r i x xi)

/-- A node is empty (`sub = 0`) if the slices of its children, covering the candidate list, are empty. -/
theorem sub_succ_eq_zero (c : Cfg) (r i : ℕ) (x xi : List ℕ) (SL : List (ℕ × ℕ))
    (hc : covOK (c.cands i x).length 0 SL = true)
    (hs : ∀ s ∈ SL, subPart c r i x xi s.1 s.2 = true) : c.sub (r + 1) i x xi = 0 := by
  have hall := all_of_covered (P := subCheck c r i x xi) SL hc hs
  rw [List.all_eq_true] at hall
  unfold Cfg.sub
  rw [List.sum_eq_zero_iff]
  intro n hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn
  have := hall v hv
  unfold subCheck at this
  by_cases hok : c.okV i x xi v = true
  · simp only [hok, Bool.not_true, Bool.false_or, beq_iff_eq] at this
    simp only [hok, if_true]; exact this
  · simp only [Bool.not_eq_true] at hok
    simp [hok]

/-- `repCheck` for a representative with a separately proved empty subtree. -/
theorem repCheck_of_sub {c : Cfg} {A : List (List ℕ)} {i r : ℕ}
    (h1 : (A.getD i []).contains r = false)
    (h2 : c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i r)] [c.TRI (c.off i + c.pos i r)] = 0) :
    repCheck c A i r = true := by
  unfold repCheck
  rw [h1, h2]
  simp

/-- Representatives in `E` are exempt from `repsPart`; they must be proved dead separately. -/
@[expose] noncomputable def repCheckE (c : Cfg) (A E : List (List ℕ)) (i r : ℕ) : Bool :=
  (E.getD i []).contains r || repCheck c A i r

@[expose] noncomputable def repsPartE (c : Cfg) (A R E : List (List ℕ)) (i lo n : ℕ) : Bool :=
  (((R.getD i []).drop lo).take n).all (repCheckE c A E i)

theorem repsOK_of_slicesE {c : Cfg} {A R E : List (List ℕ)} (SL : ℕ → List (ℕ × ℕ))
    (hc : ∀ i < 6, covOK (R.getD i []).length 0 (SL i) = true)
    (hs : ∀ i < 6, ∀ s ∈ SL i, repsPartE c A R E i s.1 s.2 = true)
    (hE : ∀ i < 6, ∀ r ∈ E.getD i [], (A.getD i []).contains r = false ∧
      c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i r)] [c.TRI (c.off i + c.pos i r)] = 0) :
    ∀ i < 6, repsOK c A i (R.getD i []) = true := by
  intro i hi
  have := all_of_covered (P := repCheckE c A E i) (SL i) (hc i hi) (hs i hi)
  unfold repsOK
  rw [List.all_eq_true] at this ⊢
  intro r hr
  have h := this r hr
  unfold repCheckE at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := hE i hi r (List.contains_iff_mem.1 h)
    exact repCheck_of_sub h1 h2
  · exact h

/-! ### Split form: separate Boolean facts, each checked in its own file -/

/-- `gensOK` without the membership test. -/
@[expose] noncomputable def gensRest (c : Cfg) (i : ℕ) (gens : List ℕ) : Bool :=
  gens.all fun x => (mc x c.cg == mc c.cg x) &&
    (List.range i).all fun m => dg x (c.bpt m) == c.bpt m

theorem gensOK_of_parts {c : Cfg} {mem : ℕ → Bool} {i : ℕ} {gens : List ℕ}
    (h1 : gens.all mem = true) (h2 : gensRest c i gens = true) : gensOK c mem i gens = true := by
  unfold gensOK gensRest at *
  rw [List.all_eq_true] at *
  intro x hx
  have a := h1 x hx
  have b := h2 x hx
  rw [Bool.and_eq_true] at b
  simp [a, b.1, b.2]

theorem classOK4_of_parts {mem : ℕ → Bool} {WA WB : List ℕ} {ord cg : ℕ} {GPc : List ℕ}
    {FXc : List (ℕ × List ℕ)} {A R gens : List (List ℕ)} {F : List (List (ℕ × ℕ × ℕ))}
    {bound : ℕ}
    (hrc : (repC WA WB == cg) = true)
    (hpw : (pwl2 cg cg (ord - 1) == GPc.map fun c => (c, c)) = true)
    (hfx : fxOK2 (GPc.map fun c => (c, c)) (FXc.map fun t => ((t.1, t.1), t.2, t.2)) = true)
    (hb : boundB A bound = true)
    (hgm : ∀ i < 6, (gens.getD i []).all mem = true)
    (hgr : ∀ i < 6, gensRest (cfg (GPc.map fun c => (c, c))
      (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg) i (gens.getD i []) = true)
    (hfor : ∀ i < 6, forestOK (cfg (GPc.map fun c => (c, c))
      (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg) A i (R.getD i []) (gens.getD i [])
      (F.getD i []) = true) :
    classOK4 mem WA WB ord cg GPc FXc A R gens F bound = true := by
  unfold classOK4 hdrB orbOK
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨hrc, hpw⟩, hfx⟩, fun i hi => ?_⟩, hb⟩
  exact ⟨gensOK_of_parts (hgm i hi) (hgr i hi), hfor i hi⟩

/-- The trivial membership checker (use with `gens = []`). -/
@[expose] def memNone : ℕ → Bool := fun _ => false

theorem hmem_none : ∀ x, memNone x = true → ∃ σ ∈ fi22P, PR x σ := fun x h => by
  simp [memNone] at h

theorem repC_of_classOK4 {mem : ℕ → Bool} {WA WB : List ℕ} {ord cg : ℕ} {GPc : List ℕ}
    {FXc : List (ℕ × List ℕ)} {A R gens : List (List ℕ)} {F : List (List (ℕ × ℕ × ℕ))}
    {bound : ℕ} (h : classOK4 mem WA WB ord cg GPc FXc A R gens F bound = true) :
    repC WA WB = cg := by
  unfold classOK4 hdrB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem cent_le_of_classOK4E {mem : ℕ → Bool}
    (hmem : ∀ x, mem x = true → ∃ σ ∈ fi22P, PR x σ) {WA WB : List ℕ} {ord cg : ℕ}
    {GPc : List ℕ} {FXc : List (ℕ × List ℕ)} {A R gens E : List (List ℕ)}
    {F : List (List (ℕ × ℕ × ℕ))} {bound : ℕ}
    (h : classOK4 mem WA WB ord cg GPc FXc A R gens F bound = true)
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
    Nat.card (Subgroup.centralizer ({(⟨repP WA WB, repP_mem WA WB⟩ : fi22P)} : Set fi22P)) ≤
      bound := by
  unfold classOK4 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hh, ha⟩, hb⟩ := h
  unfold hdrB at hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨hrc, hGP⟩, hfx⟩ := hh
  unfold boundB at hb
  simp only [decide_eq_true_eq] at hb
  unfold orbOK at ha
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at ha
  have hpr : PR cg (repP WA WB) := hrc ▸ repC_pr WA WB
  have hreps := repsOK_of_slicesE SL hc hs hE
  rw [← hGP] at ha hreps hfx
  have S := setup_of2 hpr hpr (ord - 1) hfx
  have hcb := Cset_bound_checked S hmem A R gens F (fun i hi => (ha i hi).1)
    (fun i hi => (ha i hi).2) hreps
  exact (card_cent_le_Cset _ _ (repP_mem WA WB)).trans (hcb.trans hb)

/-- `cent_le_of_classOK4` from separate Boolean facts (no single large `decide`). -/
theorem cent_le_of_classOK4P
    {mem : ℕ → Bool}
    (hmem : ∀ x, mem x = true → ∃ σ ∈ fi22P, PR x σ) {WA WB : List ℕ} {ord cg : ℕ}
    {GPc : List ℕ} {FXc : List (ℕ × List ℕ)} {A R gens : List (List ℕ)}
    {F : List (List (ℕ × ℕ × ℕ))} {bound : ℕ}
    (hrc : (repC WA WB == cg) = true)
    (hpw : (pwl2 cg cg (ord - 1) == GPc.map fun c => (c, c)) = true)
    (hfx : fxOK2 (GPc.map fun c => (c, c)) (FXc.map fun t => ((t.1, t.1), t.2, t.2)) = true)
    (hb : boundB A bound = true)
    (hgm : ∀ i < 6, (gens.getD i []).all mem = true)
    (hgr : ∀ i < 6, gensRest (cfg (GPc.map fun c => (c, c))
      (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg) i (gens.getD i []) = true)
    (hfor : ∀ i < 6, forestOK (cfg (GPc.map fun c => (c, c))
      (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg) A i (R.getD i []) (gens.getD i [])
      (F.getD i []) = true)
    (SL : ℕ → List (ℕ × ℕ))
    (hc : ∀ i < 6, covOK (R.getD i []).length 0 (SL i) = true)
    (hs : ∀ i < 6, ∀ s ∈ SL i, repsPart (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg) A R i s.1 s.2 = true) :
    Nat.card (Subgroup.centralizer ({(⟨repP WA WB, repP_mem WA WB⟩ : fi22P)} : Set fi22P)) ≤
      bound :=
  cent_le_of_classOK4 hmem (classOK4_of_parts hrc hpw hfx hb hgm hgr hfor) SL hc hs

/-- Same with exempt representatives. -/
theorem cent_le_of_classOK4PE
    {mem : ℕ → Bool}
    (hmem : ∀ x, mem x = true → ∃ σ ∈ fi22P, PR x σ) {WA WB : List ℕ} {ord cg : ℕ}
    {GPc : List ℕ} {FXc : List (ℕ × List ℕ)} {A R gens E : List (List ℕ)}
    {F : List (List (ℕ × ℕ × ℕ))} {bound : ℕ}
    (hrc : (repC WA WB == cg) = true)
    (hpw : (pwl2 cg cg (ord - 1) == GPc.map fun c => (c, c)) = true)
    (hfx : fxOK2 (GPc.map fun c => (c, c)) (FXc.map fun t => ((t.1, t.1), t.2, t.2)) = true)
    (hb : boundB A bound = true)
    (hgm : ∀ i < 6, (gens.getD i []).all mem = true)
    (hgr : ∀ i < 6, gensRest (cfg (GPc.map fun c => (c, c))
      (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg) i (gens.getD i []) = true)
    (hfor : ∀ i < 6, forestOK (cfg (GPc.map fun c => (c, c))
      (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg) A i (R.getD i []) (gens.getD i [])
      (F.getD i []) = true)
    (SL : ℕ → List (ℕ × ℕ))
    (hc : ∀ i < 6, covOK (R.getD i []).length 0 (SL i) = true)
    (hs : ∀ i < 6, ∀ s ∈ SL i, repsPartE (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg) A R E i s.1 s.2 = true)
    (hE : ∀ i < 6, ∀ r ∈ E.getD i [], (A.getD i []).contains r = false ∧
      (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).sub (5 - i) (i + 1) [(cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).TR ((cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).off i + (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).pos i r)]
        [(cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).TRI ((cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).off i + (cfg (GPc.map fun c => (c, c)) (FXof2 (FXc.map fun t => ((t.1, t.1), t.2, t.2))) cg cg).pos i r)] = 0) :
    Nat.card (Subgroup.centralizer ({(⟨repP WA WB, repP_mem WA WB⟩ : fi22P)} : Set fi22P)) ≤
      bound :=
  cent_le_of_classOK4E hmem (classOK4_of_parts hrc hpw hfx hb hgm hgr hfor) SL hc hs hE

end CFSG.LeanEval.Ore.Fi22S
