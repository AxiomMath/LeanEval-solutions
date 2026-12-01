module

public import LeanEval.Ore.Sporadic.Common
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Digits.Defs

/-!
# List-level certificates for the Ore conjecture in permutation groups

Permutations of `Fin n` are represented by their image lists (`lp`); products are computed on
lists (`mulL`), which the kernel evaluates far faster than `Equiv.Perm` products.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic

open Equiv

attribute [local instance] commutatorElement

@[expose] def lp {n : ℕ} (σ : Perm (Fin n)) : List ℕ := (List.finRange n).map fun i => (σ i).val

@[expose] def mulL (s t : List ℕ) : List ℕ := t.map fun j => s.getD j 0

theorem lp_mul {n : ℕ} (σ τ : Perm (Fin n)) : lp (σ * τ) = mulL (lp σ) (lp τ) := by
  unfold lp mulL
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]

theorem lp_one (n : ℕ) : lp (1 : Perm (Fin n)) = List.range n := by
  simp [lp]

theorem lp_injective {n : ℕ} : Function.Injective (lp (n := n)) := by
  intro σ τ h
  unfold lp at h
  rw [List.map_inj_left] at h
  exact Equiv.ext fun i => Fin.ext (h i (List.mem_finRange i))

/-- Letters `k` are interpreted through `k % 4`. -/
@[expose] def ev {n : ℕ} (lt : ℕ → Perm (Fin n)) (w : List ℕ) : Perm (Fin n) :=
  w.foldl (fun acc k => acc * lt (k % 4)) 1

@[expose] def evalL (tabs : List (List ℕ)) (n : ℕ) (w : List ℕ) : List ℕ :=
  w.foldl (fun acc k => mulL acc (tabs.getD (k % 4) [])) (List.range n)

@[expose] def invW (w : List ℕ) : List ℕ := (w.map fun k => k ^^^ 1).reverse

theorem evalL_ev {n : ℕ} (lt : ℕ → Perm (Fin n)) (w : List ℕ) :
    evalL ((List.range 4).map fun k => lp (lt k)) n w = lp (ev lt w) := by
  unfold evalL ev
  suffices h : ∀ (x : Perm (Fin n)) (w : List ℕ),
      w.foldl (fun acc k => mulL acc (((List.range 4).map fun k => lp (lt k)).getD (k % 4) []))
        (lp x) = lp (w.foldl (fun acc k => acc * lt (k % 4)) x) by
    simpa [lp_one] using h 1 w
  intro x w
  induction w generalizing x with
  | nil => rfl
  | cons k w ih =>
    simp only [List.foldl_cons]
    have hg : ((List.range 4).map fun k => lp (lt k)).getD (k % 4) [] = lp (lt (k % 4)) := by
      have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
      simp [List.getD_eq_getElem?_getD, this]
    rw [hg, ← lp_mul]
    exact ih _

@[expose] def codeL (b : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x acc => x + b * acc) 0

@[expose] def digit (b c k : ℕ) : ℕ := c / b ^ k % b

theorem digit_codeL (b : ℕ) : ∀ (l : List ℕ) (k : ℕ), (∀ x ∈ l, x < b) → (hk : k < l.length) →
    digit b (codeL b l) k = l[k]
  | [], k, _, hk => absurd hk (by simp)
  | x :: l, 0, hl, _ => by
    have hx : x < b := hl x (by simp)
    simp [digit, codeL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  | x :: l, k + 1, hl, hk => by
    have hx : x < b := hl x (by simp)
    have hl' : ∀ y ∈ l, y < b := fun y hy => hl y (by simp [hy])
    have ih := digit_codeL b l k hl' (by simpa using hk)
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hx
    unfold digit at ih ⊢
    simp only [codeL, List.foldr_cons, List.getElem_cons_succ]
    rw [← ih, pow_succ', ← Nat.div_div_eq_div_mul]
    congr 2
    rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, zero_add]
    rfl

/-- Code of a permutation: base-`n` digits are its images. -/
@[expose] def cd {n : ℕ} (σ : Perm (Fin n)) : ℕ := codeL n (lp σ)

theorem digit_cd {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) (hk : k < n) :
    digit n (cd σ) k = (σ ⟨k, hk⟩).val := by
  unfold cd
  have hlen : k < (lp σ).length := by simpa [lp] using hk
  rw [digit_codeL n (lp σ) k ?_ hlen]
  · simp [lp]
  · intro x hx
    simp only [lp, List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact (σ i).2

theorem cd_injective {n : ℕ} : Function.Injective (cd (n := n)) := by
  intro σ τ h
  refine Equiv.ext fun i => Fin.ext ?_
  have h1 := digit_cd σ i.1 i.2
  have h2 := digit_cd τ i.1 i.2
  rw [h] at h1
  have := h1.symm.trans h2
  simpa using this

@[expose] def mulC (n s t : ℕ) : ℕ :=
  codeL n ((List.range n).map fun k => digit n s (digit n t k))

theorem cd_mul {n : ℕ} (σ τ : Perm (Fin n)) : cd (σ * τ) = mulC n (cd σ) (cd τ) := by
  unfold mulC cd
  congr 1
  apply List.ext_getElem
  · simp [lp]
  · intro i h1 h2
    have hi : i < n := by simpa [lp] using h1
    have e1 := digit_cd τ i hi
    have e2 := digit_cd σ (τ ⟨i, hi⟩).val (τ ⟨i, hi⟩).2
    unfold cd at e1 e2
    simp only [List.getElem_map, List.getElem_range]
    rw [e1, e2]
    simp [lp]

@[expose] def evalC (n : ℕ) (tabs : List ℕ) (w : List ℕ) : ℕ :=
  w.foldl (fun acc k => mulC n acc (tabs.getD (k % 4) 0)) (codeL n (List.range n))

theorem evalC_ev {n : ℕ} (lt : ℕ → Perm (Fin n)) (w : List ℕ) :
    evalC n ((List.range 4).map fun k => cd (lt k)) w = cd (ev lt w) := by
  unfold evalC ev
  suffices h : ∀ (x : Perm (Fin n)) (w : List ℕ),
      w.foldl (fun acc k => mulC n acc (((List.range 4).map fun k => cd (lt k)).getD (k % 4) 0))
        (cd x) = cd (w.foldl (fun acc k => acc * lt (k % 4)) x) by
    simpa [cd, lp_one] using h 1 w
  intro x w
  induction w generalizing x with
  | nil => rfl
  | cons k w ih =>
    simp only [List.foldl_cons]
    have hg : ((List.range 4).map fun k => cd (lt k)).getD (k % 4) 0 = cd (lt (k % 4)) := by
      have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
      simp [List.getD_eq_getElem?_getD, this]
    rw [hg, ← cd_mul]
    exact ih _

@[expose] def chainB : List ℕ → Bool
  | a :: b :: t => decide (a < b) && chainB (b :: t)
  | _ => true

theorem chainB_isChain : ∀ l : List ℕ, chainB l = true → l.IsChain (· < ·)
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.isChain_cons_cons.2 ⟨h.1, chainB_isChain (b :: t) h.2⟩

theorem ev_mem {n : ℕ} (G : Subgroup (Perm (Fin n))) (lt : ℕ → Perm (Fin n))
    (hlt : ∀ k, lt k ∈ G) (w : List ℕ) : ev lt w ∈ G := by
  unfold ev
  suffices h : ∀ (w : List ℕ) (x : Perm (Fin n)), x ∈ G →
      w.foldl (fun acc k => acc * lt (k % 4)) x ∈ G from h w 1 G.one_mem
  intro w
  induction w with
  | nil => intro x hx; exact hx
  | cons k w ih => intro x hx; exact ih _ (G.mul_mem hx (hlt _))

/-- The certificate: words `W` for `s` elements `w_i`; items `m = i * 4096 + j` meaning the
commutator `[w_i, w_j]`; the commutators must have strictly increasing codes. -/
@[expose] def Etab (n : ℕ) (tabs : List ℕ) (W : List (List ℕ)) : ℕ :=
  codeL (n ^ n) (W.map (evalC n tabs))

@[expose] def Itab (n : ℕ) (tabs : List ℕ) (W : List (List ℕ)) : ℕ :=
  codeL (n ^ n) (W.map (fun w => evalC n tabs (invW w)))

@[expose] def tabPart (n : ℕ) (tabs : List ℕ) (W : List (List ℕ)) : Bool :=
  let M := n ^ n
  let Se := W.map (evalC n tabs)
  let Si := W.map (fun w => evalC n tabs (invW w))
  (List.range W.length).all (fun i => mulC n (Se.getD i 0) (Si.getD i 0) == codeL n (List.range n)) &&
  Se.all (· < M) && Si.all (· < M)

@[expose] def inRange (W : List (List ℕ)) (B : List ℕ) : Bool :=
  B.all (fun m => decide (m / 4096 < W.length) && decide (m % 4096 < W.length))

@[expose] def itemCode (n M E I m : ℕ) : ℕ :=
  mulC n (mulC n (mulC n (digit M E (m / 4096)) (digit M E (m % 4096)))
    (digit M I (m / 4096))) (digit M I (m % 4096))

@[expose] def codesOf (n : ℕ) (tabs : List ℕ) (W : List (List ℕ)) (B : List ℕ) : List ℕ :=
  B.map (itemCode n (n ^ n) (Etab n tabs W) (Itab n tabs W))

@[expose] def certOK (n : ℕ) (tabs : List ℕ) (W : List (List ℕ)) (B : List ℕ) : Bool :=
  tabPart n tabs W && inRange W B && chainB (codesOf n tabs W B)

theorem getD_map_evalC {n : ℕ} (lt : ℕ → Perm (Fin n)) (W : List (List ℕ)) (f : List ℕ → ℕ)
    (i : ℕ) (hi : i < W.length) : (W.map f).getD i 0 = f (W.getD i []) := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem ore_of_cert {n N : ℕ} (G : Subgroup (Perm (Fin n))) (hcard : Nat.card G ≤ N)
    (lt : ℕ → Perm (Fin n)) (hlt : ∀ k, lt k ∈ G) (W : List (List ℕ)) (B : List ℕ)
    (hlen : B.length = N)
    (h : certOK n ((List.range 4).map fun k => cd (lt k)) W B = true) :
    commutatorSet G = Set.univ := by
  set tabs := (List.range 4).map fun k => cd (lt k) with htabs
  unfold certOK tabPart inRange codesOf Etab Itab at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hinv, hSe⟩, hSi⟩, hB⟩, hch⟩ := h
  set M := n ^ n with hM
  set Se := W.map (evalC n tabs) with hSedef
  set Si := W.map (fun w => evalC n tabs (invW w)) with hSidef
  have hSelen : Se.length = W.length := by simp [hSedef]
  have hSilen : Si.length = W.length := by simp [hSidef]
  have hEi : ∀ i, i < W.length → digit M (codeL M Se) i = cd (ev lt (W.getD i [])) := by
    intro i hi
    rw [digit_codeL M Se i hSe (by rw [hSelen]; exact hi), ← evalC_ev]
    have := getD_map_evalC lt W (evalC n tabs) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)] at this
    simpa [hSedef] using this
  have hIi : ∀ i, i < W.length → digit M (codeL M Si) i = cd (ev lt (invW (W.getD i []))) := by
    intro i hi
    rw [digit_codeL M Si i hSi (by rw [hSilen]; exact hi), ← evalC_ev]
    have := getD_map_evalC lt W (fun w => evalC n tabs (invW w)) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)] at this
    simpa [hSidef] using this
  have hinv' : ∀ i, i < W.length →
      ev lt (W.getD i []) * ev lt (invW (W.getD i [])) = 1 := by
    intro i hi
    have h1 := hinv i hi
    have e1 : Se.getD i 0 = cd (ev lt (W.getD i [])) := by
      rw [hSedef, getD_map_evalC lt W _ i hi, evalC_ev]
    have e2 : Si.getD i 0 = cd (ev lt (invW (W.getD i []))) := by
      rw [hSidef, getD_map_evalC lt W _ i hi, evalC_ev]
    rw [e1, e2, ← cd_mul] at h1
    apply cd_injective
    rw [h1]
    simp [cd, lp_one]
  have hW : ∀ i, ev lt (W.getD i []) ∈ G := fun i => ev_mem G lt hlt _
  refine commutatorSet_eq_univ_of_pairs G hcard
    (B.map fun m => (ev lt (W.getD (m / 4096) []), ev lt (W.getD (m % 4096) []))) ?_
    (by simp [hlen]) cd ?_
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨m, _, rfl⟩ := hp
    exact ⟨hW _, hW _⟩
  · have key : ∀ m ∈ B, cd (pcomm (ev lt (W.getD (m / 4096) []), ev lt (W.getD (m % 4096) []))) =
        itemCode n M (codeL M Se) (codeL M Si) m := by
      intro m hm
      obtain ⟨hi, hj⟩ := hB m hm
      unfold itemCode
      rw [hEi _ hi, hEi _ hj, hIi _ hi, hIi _ hj]
      have ha := inv_eq_of_mul_eq_one_right (hinv' _ hi)
      have hb := inv_eq_of_mul_eq_one_right (hinv' _ hj)
      unfold pcomm
      simp only
      rw [commutatorElement_def, ha, hb, cd_mul, cd_mul, cd_mul]
    have hmap : (B.map fun m => (ev lt (W.getD (m / 4096) []), ev lt (W.getD (m % 4096) []))).map
          (fun p => cd (pcomm p)) = B.map fun m =>
        itemCode n M (codeL M Se) (codeL M Si) m := by
      rw [List.map_map]
      exact List.map_congr_left fun m hm => key m hm
    rw [hmap]
    exact chainB_isChain _ hch

/-! ### Chunked verification (to bound kernel memory) -/

theorem gl_cons (a x : ℕ) (A : List ℕ) : (a :: A).getLastD x = A.getLastD a := by
  cases A <;> rfl

theorem chainB_append : ∀ (A : List ℕ) (x : ℕ) (R : List ℕ), chainB (x :: A) = true →
    chainB (A.getLastD x :: R) = true → chainB (x :: (A ++ R)) = true
  | [], x, R, _, h2 => by simpa using h2
  | a :: A, x, R, h1, h2 => by
    have e1 : chainB (x :: a :: A) = (decide (x < a) && chainB (a :: A)) := rfl
    have e2 : chainB (x :: a :: (A ++ R)) = (decide (x < a) && chainB (a :: (A ++ R))) := rfl
    rw [e1, Bool.and_eq_true] at h1
    rw [List.cons_append, e2, Bool.and_eq_true]
    exact ⟨h1.1, chainB_append A a R h1.2 (by rwa [gl_cons] at h2)⟩

theorem getLastD_append' : ∀ (A R : List ℕ) (x : ℕ),
    (A ++ R).getLastD x = R.getLastD (A.getLastD x)
  | [], R, x => by simp
  | a :: A, R, x => by rw [List.cons_append, gl_cons, gl_cons, getLastD_append' A R a]

theorem chainB_tail : ∀ (x : ℕ) (l : List ℕ), chainB (x :: l) = true → chainB l = true
  | _, [], _ => rfl
  | x, a :: l, h => by
    simp only [chainB, Bool.and_eq_true] at h
    exact h.2

@[expose] def chunkRes (n : ℕ) (tabs : List ℕ) (W : List (List ℕ)) (lo : ℕ) (Bk : List ℕ) :
    Option ℕ :=
  if inRange W Bk && chainB (lo :: codesOf n tabs W Bk) then
    some ((codesOf n tabs W Bk).getLastD lo) else none

@[expose] def allChunks (n : ℕ) (tabs : List ℕ) (W : List (List ℕ)) :
    ℕ → List (List ℕ) → Option ℕ
  | lo, [] => some lo
  | lo, c :: cs =>
    match chunkRes n tabs W lo c with
    | some lo' => allChunks n tabs W lo' cs
    | none => none

theorem allChunks_cons {n : ℕ} {tabs : List ℕ} {W : List (List ℕ)} {lo lo' : ℕ} {c : List ℕ}
    (cs : List (List ℕ)) (h : chunkRes n tabs W lo c = some lo') :
    allChunks n tabs W lo (c :: cs) = allChunks n tabs W lo' cs := by
  simp only [allChunks, h]

theorem allChunks_nil (n : ℕ) (tabs : List ℕ) (W : List (List ℕ)) (lo : ℕ) :
    allChunks n tabs W lo [] = some lo := rfl

theorem allChunks_spec (n : ℕ) (tabs : List ℕ) (W : List (List ℕ)) :
    ∀ (cs : List (List ℕ)) (lo r : ℕ), allChunks n tabs W lo cs = some r →
      inRange W cs.flatten = true ∧ chainB (lo :: codesOf n tabs W cs.flatten) = true ∧
        (codesOf n tabs W cs.flatten).getLastD lo = r
  | [], lo, r, h => by
    simp only [allChunks, Option.some.injEq] at h
    subst h
    simp [inRange, codesOf, chainB]
  | c :: cs, lo, r, h => by
    simp only [allChunks] at h
    cases hc : chunkRes n tabs W lo c with
    | none => rw [hc] at h; simp at h
    | some lo' =>
      rw [hc] at h
      simp only at h
      obtain ⟨i2, c2, l2⟩ := allChunks_spec n tabs W cs lo' r h
      unfold chunkRes at hc
      split at hc
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        simp only [Option.some.injEq] at hc
        subst hc
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.flatten_cons, inRange, List.all_append, Bool.and_eq_true] at i2 ⊢
          exact ⟨hcond.1, i2⟩
        · simp only [List.flatten_cons, codesOf, List.map_append] at c2 ⊢
          exact chainB_append _ _ _ hcond.2 c2
        · simp only [List.flatten_cons, codesOf, List.map_append] at l2 ⊢
          rw [getLastD_append']
          exact l2
      · simp at hc

theorem ore_of_certChunks {n N : ℕ} (G : Subgroup (Perm (Fin n))) (hcard : Nat.card G ≤ N)
    (lt : ℕ → Perm (Fin n)) (hlt : ∀ k, lt k ∈ G) (W : List (List ℕ)) (cs : List (List ℕ))
    (hlen : cs.flatten.length = N) (r : ℕ)
    (htab : tabPart n ((List.range 4).map fun k => cd (lt k)) W = true)
    (hch : allChunks n ((List.range 4).map fun k => cd (lt k)) W 0 cs = some r) :
    commutatorSet G = Set.univ := by
  obtain ⟨h1, h2, _⟩ := allChunks_spec n _ W cs 0 r hch
  refine ore_of_cert G hcard lt hlt W cs.flatten hlen ?_
  unfold certOK
  rw [htab, h1, chainB_tail _ _ h2]
  rfl

end CFSG.LeanEval.Ore.Sporadic
