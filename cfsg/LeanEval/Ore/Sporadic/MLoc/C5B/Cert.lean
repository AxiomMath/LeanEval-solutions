module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Chain

/-!
# Concrete orbit–stabiliser certificates on `F₅⁶`

Vectors are lists of 6 naturals `< 5`.  A group element acts on the points `P v` (`P : List ℕ → Ω`) by a
function `f : List ℕ → List ℕ` (`Rep`).  `chainCheck` verifies the chain data; `chainCheck_sound` turns
it into `ChainOK`.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

/-- normalised vector -/
@[expose] def Norm (v : List ℕ) : Prop := v.length = 6 ∧ ∀ x ∈ v, x < 5

/-- Decidability of the normal-form predicate `Norm`, so certificates can be checked by `decide`. -/
instance (v : List ℕ) : Decidable (Norm v) := by unfold Norm; infer_instance

/-- base-5 code of a vector -/
@[expose] def vcode (v : List ℕ) : ℕ := v.foldr (fun x s => x + 5 * s) 0

/-- `vcode` is injective on normalised vectors. -/
theorem vcode_inj {v w : List ℕ} (hv : Norm v) (hw : Norm w) (h : vcode v = vcode w) : v = w := by
  obtain ⟨hvl, hvx⟩ := hv
  obtain ⟨hwl, hwx⟩ := hw
  match v, hvl with
  | [a0, a1, a2, a3, a4, a5], _ =>
    match w, hwl with
    | [b0, b1, b2, b3, b4, b5], _ =>
      have h0 := hvx a0 (by simp)
      have h1 := hvx a1 (by simp)
      have h2 := hvx a2 (by simp)
      have h3 := hvx a3 (by simp)
      have h4 := hvx a4 (by simp)
      have h5 := hvx a5 (by simp)
      have g0 := hwx b0 (by simp)
      have g1 := hwx b1 (by simp)
      have g2 := hwx b2 (by simp)
      have g3 := hwx b3 (by simp)
      have g4 := hwx b4 (by simp)
      have g5 := hwx b5 (by simp)
      simp only [vcode, List.foldr] at h
      have : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 := by omega
      obtain ⟨e0, e1, e2, e3, e4, e5⟩ := this
      subst e0 e1 e2 e3 e4 e5; rfl

/-- strictly increasing check -/
@[expose] def inc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && inc (b :: t)

/-- Strictly increasing check implies no duplicates (cons form). -/
theorem inc_nodup : ∀ (l : List ℕ) (a : ℕ), inc (a :: l) = true →
    (∀ x ∈ l, a < x) ∧ (a :: l).Nodup := by
  intro l
  induction l with
  | nil => intro a _; simp
  | cons b t ih =>
    intro a h
    simp only [inc, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, h2⟩ := h
    obtain ⟨hall, hnd⟩ := ih b h2
    have hall' : ∀ x ∈ b :: t, a < x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hab
      · exact lt_trans hab (hall x hx)
    refine ⟨hall', ?_⟩
    rw [List.nodup_cons]
    exact ⟨fun hm => (lt_irrefl a (hall' a hm)), hnd⟩

/-- A list passing the `inc` check has no duplicates. -/
theorem inc_nodup' (l : List ℕ) (h : inc l = true) : l.Nodup := by
  cases l with
  | nil => exact List.nodup_nil
  | cons a t => exact (inc_nodup t a h).2

/-- matrix-vector action `v ↦ v A` over `F₅` -/
@[expose] def mv (A : List (List ℕ)) (v : List ℕ) : List ℕ :=
  (List.range 6).map fun k =>
    ((List.range 6).foldl (fun s i => s + v.getD i 0 * (A.getD i []).getD k 0) 0) % 5

/-- Matrix-vector multiplication `mv` preserves normalised vectors. -/
theorem norm_mv (A : List (List ℕ)) (v : List ℕ) : Norm (mv A v) := by
  refine ⟨by simp [mv], ?_⟩
  intro x hx
  simp only [mv, List.mem_map, List.mem_range] at hx
  obtain ⟨k, -, rfl⟩ := hx
  exact Nat.mod_lt _ (by decide)

/-- evaluate a word on a vector (rightmost letter first) -/
@[expose] def evalW (fs : List (List ℕ → List ℕ)) (w : List ℕ) (v : List ℕ) : List ℕ :=
  w.foldr (fun i u => (fs.getD i id) u) v

/-- A family of vector maps is `Good` if each preserves `Norm`. -/
@[expose] def Good (fs : List (List ℕ → List ℕ)) : Prop := ∀ f ∈ fs, ∀ v, Norm v → Norm (f v)

/-- Evaluating a word with good maps preserves `Norm`. -/
theorem norm_evalW {fs : List (List ℕ → List ℕ)} (hg : Good fs) (w : List ℕ) {v : List ℕ}
    (hv : Norm v) : Norm (evalW fs w v) := by
  induction w with
  | nil => exact hv
  | cons i w ih =>
    show Norm ((fs.getD i id) (evalW fs w v))
    by_cases hi : i < fs.length
    · have : fs.getD i id = fs[i] := by simp [List.getD_eq_getElem?_getD, hi]
      rw [this]; exact hg _ (List.getElem_mem hi) _ ih
    · have : fs.getD i id = id := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rw [this]; exact ih

/-- Evaluating a list of words with good maps yields normalised vectors. -/
theorem good_map_evalW {fs : List (List ℕ → List ℕ)} (hg : Good fs) (ws : List (List ℕ)) :
    Good (ws.map fun w => fun v => evalW fs w v) := by
  intro f hf v hv
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hf
  exact norm_evalW hg w hv

/-- the chain check -/
@[expose] def chainCheck (fs : List (List ℕ → List ℕ)) : List Level → Bool
  | [] => true
  | lv :: rest =>
      decide (Norm lv.p) && lv.gens.all (fun w => decide (evalW fs w lv.p = lv.p)) &&
      inc (lv.T.map (fun w => vcode (evalW fs w lv.p))) &&
      chainCheck (lv.gens.map fun w => fun v => evalW fs w v) rest

section Sound

variable {K : Type*} [Group K] {Ω : Type*} [MulAction K Ω]

/-- representation: the element `g` acts on the points `P v` by `f` -/
@[expose] def Rep (P : List ℕ → Ω) (g : K) (f : List ℕ → List ℕ) : Prop :=
  ∀ v, g • P v = P (f v)

/-- The product of a word acts on points as the composite of the corresponding maps. -/
theorem wordProd_smul (P : List ℕ → Ω) (alph : List K) (fs : List (List ℕ → List ℕ))
    (hrep : ∀ i, Rep P (alph.getD i 1) (fs.getD i id)) (w : List ℕ) (v : List ℕ) :
    wordProd alph w • P v = P (evalW fs w v) := by
  induction w with
  | nil => simp [wordProd, evalW]
  | cons i w ih =>
    show (alph.getD i 1 * wordProd alph w) • P v = P ((fs.getD i id) (evalW fs w v))
    rw [mul_smul, ih, hrep i]

/-- The derived representation of the word product matches the evaluated vector maps. -/
theorem rep_derived (P : List ℕ → Ω) (alph : List K) (fs : List (List ℕ → List ℕ))
    (hrep : ∀ i, Rep P (alph.getD i 1) (fs.getD i id)) (ws : List (List ℕ)) (i : ℕ) :
    Rep P ((ws.map (wordProd alph)).getD i 1) ((ws.map fun w => fun v => evalW fs w v).getD i id) := by
  intro v
  by_cases hi : i < ws.length
  · have h1 : (ws.map (wordProd alph)).getD i 1 = wordProd alph ws[i] := by
      simp [List.getD_eq_getElem?_getD, hi]
    have h2 : (ws.map fun w => fun v => evalW fs w v).getD i id = fun v => evalW fs ws[i] v := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [h1, h2]
    exact wordProd_smul P alph fs hrep ws[i] v
  · have h1 : (ws.map (wordProd alph)).getD i 1 = 1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    have h2 : (ws.map fun w => fun v => evalW fs w v).getD i id = id := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rw [h1, h2]; simp

/-- Soundness of the decidable `chainCheck`: a passing chain certificate gives a lower bound on the subgroup order. -/
theorem chainCheck_sound (N : Subgroup K) (P : List ℕ → Ω)
    (hinj : ∀ v w, Norm v → Norm w → P v = P w → v = w) :
    ∀ (lvls : List Level) (S : Subgroup K) (alph : List K) (fs : List (List ℕ → List ℕ)),
      (∀ g ∈ alph, g ∈ S) → Good fs → (∀ i, Rep P (alph.getD i 1) (fs.getD i id)) →
      chainCheck fs lvls = true → ChainOK N P S alph lvls := by
  intro lvls
  induction lvls with
  | nil => intros; trivial
  | cons lv rest ih =>
    intro S alph fs hal hg hrep hc
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hnorm, hfix⟩, hnd⟩, hrest⟩ := hc
    refine ⟨hal, ?_, ?_, ?_⟩
    · intro w hw
      rw [wordProd_smul P alph fs hrep]
      rw [hfix w hw]
    · have himg : (lv.T.map fun w => wordProd alph w • P lv.p) =
          (lv.T.map fun w => P (evalW fs w lv.p)) := by
        refine List.map_congr_left fun w _ => wordProd_smul P alph fs hrep w lv.p
      have hmm : (lv.T.map fun w => P (evalW fs w lv.p)) =
          (lv.T.map fun w => evalW fs w lv.p).map P := by
        simp [List.map_map, Function.comp_def]
      rw [himg, hmm]
      have hn1 : ((lv.T.map fun w => vcode (evalW fs w lv.p))).Nodup := inc_nodup' _ hnd
      have hn2 : ((lv.T.map fun w => evalW fs w lv.p)).Nodup := by
        have : (lv.T.map fun w => vcode (evalW fs w lv.p)) =
            (lv.T.map fun w => evalW fs w lv.p).map vcode := by
          simp [List.map_map, Function.comp_def]
        rw [this] at hn1
        exact List.Nodup.of_map _ hn1
      -- injectivity transports `Nodup`
      refine List.Nodup.map_on ?_ hn2
      intro x hx y hy hxy
      obtain ⟨wx, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨wy, -, rfl⟩ := List.mem_map.1 hy
      exact hinj _ _ (norm_evalW hg wx hnorm) (norm_evalW hg wy hnorm) hxy
    · refine ih _ _ _ ?_ (good_map_evalW hg lv.gens) (rep_derived P alph fs hrep lv.gens) hrest
      intro g hg'
      exact Subgroup.mem_sup_left (Subgroup.subset_closure hg')

end Sound

end CFSG.LeanEval.Ore.M.C5B
