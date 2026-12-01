module

public import LeanEval.Ore.Sporadic.Fi22b.Basic

/-!
# Fi22: kernel search for centraliser / transporter bounds (3510 points)

The stabiliser chain is given by the corpus level data `LR`, `TR`, `TRI`
(`rpt`/`rcnt`/`roff`); the base points are `bpt j = pg BP j`.

`Cfg.sub` is a depth-first search through the chain; children `k` of a node at level `i` are
first filtered by `preK`, which only uses the `G`-invariant orbital graph `ADJ` (adjacency of the
image of the new base point to the `σ`-orbits of the earlier images), then by `condK` (orbit labels
of the level stabiliser and fixed-point-label profiles of powers).
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open Equiv CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb

structure Cfg where
  LT : ℕ → ℕ
  ADJ : ℕ → ℕ
  LR : ℕ → ℕ
  TR : ℕ → ℕ
  TRI : ℕ → ℕ
  BP : ℕ
  GPP : List (ℕ × ℕ)
  FX : List (List ℕ × List ℕ)
  cg : ℕ
  cg2 : ℕ
  /-- initial candidate masks for the image of the `i`-th base point -/
  CM : ℕ → ℕ

/-- The `j`-th base point. -/
@[expose] noncomputable def Cfg.bpt (c : Cfg) (j : ℕ) : ℕ := dg c.BP j

/-- Offset of the level-`i` table. -/
@[expose] noncomputable def Cfg.off (c : Cfg) (i : ℕ) : ℕ := roff 3510 (3510 * 12) (c.LR i)

/-- Number of children at level `i`. -/
@[expose] noncomputable def Cfg.cnt (c : Cfg) (i : ℕ) : ℕ := rcnt (c.LR i)

/-- Image of the `i`-th base point under the `k`-th transversal of level `i`. -/
@[expose] noncomputable def Cfg.img (c : Cfg) (i k : ℕ) : ℕ := rpt 12 (mask 12) (c.LR i) k

/-- Index of the child with image point `z` (junk if `z` is not an image). -/
@[expose] noncomputable def Cfg.pos (c : Cfg) (i z : ℕ) : ℕ := rpos 12 (mask 12) (3510 * 12) (c.LR i) z

/-- Action of a lazily composed permutation: a list of factors, the first applied last. -/
@[expose] noncomputable def apL (xs : List ℕ) (z : ℕ) : ℕ := xs.foldr (fun t a => dg t a) z

/-- The list of factors `xs` represents the permutation `X`. -/
def PL (xs : List ℕ) (X : P) : Prop := ∀ z < 3510, apL xs z = app X z

theorem pl_eq {xs : List ℕ} {X : P} (h : PL xs X) {z : ℕ} (hz : z < 3510) : apL xs z = app X z :=
  h z hz

theorem PL_nil : PL [] (1 : P) := fun z _ => by simp [apL, app_one]

theorem apL_snoc (xs : List ℕ) (t z : ℕ) : apL (xs ++ [t]) z = apL xs (dg t z) := by
  simp [apL, List.foldr_append]

theorem apL_cons (xs : List ℕ) (t z : ℕ) : apL (t :: xs) z = dg t (apL xs z) := rfl

theorem PL_snoc {xs : List ℕ} {X τ : P} {t : ℕ} (h : PL xs X) (ht : PR t τ) :
    PL (xs ++ [t]) (X * τ) := fun z hz => by
  rw [apL_snoc, h (dg t z) (by rw [dg_pr ht hz]; exact app_lt _ hz), dg_pr ht hz, app_mul]

theorem PL_cons {xs : List ℕ} {X τ : P} {t : ℕ} (h : PL xs X) (ht : PR t τ) :
    PL (t :: xs) (τ * X) := fun z hz => by
  rw [apL_cons, h z hz, dg_pr ht (app_lt _ hz), app_mul]

/-- Label profile (as a power sum) of the image under `f` of a list of points. -/
@[expose] def hsumF (LT : ℕ → ℕ) (j : ℕ) (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  (l.map fun y => 2 ^ (12 * tlab LT j (f y))).sum

/-- Necessary condition on the images of the first `i + 1` base points.  `fx`, `fxi` are the
actions of the partial product and of its inverse. -/
@[expose] noncomputable def Cfg.condF (c : Cfg) (i : ℕ) (fx fxi : ℕ → ℕ) : Bool :=
  (c.FX.all fun fp => hsumF c.LT (i + 1) fxi fp.2 == hsumF c.LT (i + 1) id fp.1) &&
  c.GPP.all fun pr => (List.range (i + 1)).all fun jj =>
    tlab c.LT (i + 1) (fxi (dg pr.2 (fx (c.bpt jj)))) == tlab c.LT (i + 1) (dg pr.1 (c.bpt jj))

/-- Necessary conditions on the image `v` of the new base point that involve the earlier images
only through pairs `(σ^e v, v_k)`. -/
@[expose] noncomputable def Cfg.selfK (c : Cfg) (i : ℕ) (x : List ℕ) (v : ℕ) : Bool :=
  ((idC, idC) :: c.GPP).all fun pr =>
    (List.range (i + 1)).all fun kk =>
      let vk := if kk == i then v else apL x (c.bpt kk)
      adjb c.ADJ (dg pr.2 v) vk == adjb c.ADJ (dg pr.1 (c.bpt i)) (c.bpt kk) &&
        (decide (dg pr.2 v = vk) == decide (dg pr.1 (c.bpt i) = c.bpt kk))

/-- Neighbour counts into the fixed point sets of powers. -/
@[expose] noncomputable def Cfg.cntK (c : Cfg) (i v : ℕ) : Bool :=
  c.FX.all fun fp =>
    (fp.2.filter fun z => adjb c.ADJ v z).length ==
      (fp.1.filter fun z => adjb c.ADJ (c.bpt i) z).length

/-- The bitmask of all points. -/
@[expose] def ALLM : ℕ := 2 ^ 3510 - 1

attribute [irreducible] ALLM

/-- Refine the mask `m` by the condition on `v`: `adj(w, v) = rel` and `(v = w) = eq`. -/
@[expose] noncomputable def Cfg.maskStep (c : Cfg) (m w : ℕ) (rel eq : Bool) : ℕ :=
  (m &&& (if rel then c.ADJ w else ALLM ^^^ c.ADJ w)) &&&
    (if eq then 2 ^ w else ALLM ^^^ 2 ^ w)

/-- The constraints `(w, rel, eq)` on the image `v` of the new base point coming from the earlier
images: `adj(w, v) = rel` and `(v = w) = eq`. -/
@[expose] noncomputable def Cfg.cons (c : Cfg) (i : ℕ) (x : List ℕ) : List (ℕ × Bool × Bool) :=
  (List.range i).flatMap fun jj => ((idC, idC) :: c.GPP).map fun pr =>
    (dg pr.2 (apL x (c.bpt jj)), adjb c.ADJ (dg pr.1 (c.bpt jj)) (c.bpt i),
      decide (dg pr.1 (c.bpt jj) = c.bpt i))

/-- Bitmask of the possible images of the new base point given the earlier images. -/
@[expose] noncomputable def Cfg.cmask (c : Cfg) (i : ℕ) (x : List ℕ) : ℕ :=
  (c.cons i x).foldl (fun m t => c.maskStep m t.1 t.2.1 t.2.2) (c.CM i)

/-- The set bits of `m` inside `[lo, lo + 2^d)`, in increasing order (segment-tree descent). -/
@[expose] def bitsR : ℕ → ℕ → ℕ → List ℕ
  | 0, lo, m => if Nat.testBit m lo then [lo] else []
  | d + 1, lo, m =>
    if (m >>> lo) % 2 ^ (2 ^ (d + 1)) = 0 then []
    else bitsR d lo m ++ bitsR d (lo + 2 ^ d) m

/-- Candidate images of the new base point. -/
@[expose] noncomputable def Cfg.cands (c : Cfg) (i : ℕ) (x : List ℕ) : List ℕ :=
  bitsR 12 0 (c.cmask i x)

/-- The candidate `v` survives all filters; the child is then `c.pos i (xi v)`. -/
@[expose] noncomputable def Cfg.okV (c : Cfg) (i : ℕ) (x xi : List ℕ) (v : ℕ) : Bool :=
  c.selfK i x v && c.cntK i v &&
    decide (c.pos i (apL xi v) < c.cnt i) && (c.img i (c.pos i (apL xi v)) == apL xi v) &&
    c.condF i (fun z => apL x (dg (c.TR (c.off i + c.pos i (apL xi v))) z))
      (fun z => dg (c.TRI (c.off i + c.pos i (apL xi v))) (apL xi z))

@[expose] noncomputable def Cfg.leafK (c : Cfg) (x : List ℕ) : Bool :=
  (List.range 3510).all fun k => apL x (dg c.cg k) == dg c.cg2 (apL x k)

/-- Search through levels `i, i+1, …`, `r` levels remaining. -/
@[expose] noncomputable def Cfg.sub (c : Cfg) : ℕ → ℕ → List ℕ → List ℕ → ℕ
  | 0, _, x, _ => if c.leafK x then 1 else 0
  | r + 1, i, x, xi => ((c.cands i x).map fun v =>
      if c.okV i x xi v
      then c.sub r (i + 1) (x ++ [c.TR (c.off i + c.pos i (apL xi v))])
        (c.TRI (c.off i + c.pos i (apL xi v)) :: xi)
      else 0).sum

theorem ALLM_bit (v : ℕ) (hv : v < 3510) : Nat.testBit ALLM v = true := by
  unfold ALLM
  simp [Nat.testBit_two_pow_sub_one, hv]

theorem maskStep_bit (c : Cfg) (m w : ℕ) (rel eq : Bool) (v : ℕ) (hv : v < 3510) :
    Nat.testBit (c.maskStep m w rel eq) v =
      (Nat.testBit m v && (adjb c.ADJ w v == rel) && (decide (v = w) == eq)) := by
  have hA := ALLM_bit v hv
  unfold Cfg.maskStep adjb
  cases rel <;> cases eq <;>
    simp [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow, hA, eq_comm]

theorem foldl_mask (c : Cfg) (v : ℕ) (hv : v < 3510) :
    ∀ (L : List (ℕ × Bool × Bool)) (m : ℕ),
      Nat.testBit (L.foldl (fun m t => c.maskStep m t.1 t.2.1 t.2.2) m) v =
        (Nat.testBit m v &&
          L.all fun t => (adjb c.ADJ t.1 v == t.2.1) && (decide (v = t.1) == t.2.2)) := by
  intro L
  induction L with
  | nil => intro m; simp
  | cons a L ih =>
    intro m
    simp only [List.foldl_cons, List.all_cons, ih, maskStep_bit c m a.1 a.2.1 a.2.2 v hv]
    cases Nat.testBit m v <;> simp [Bool.and_assoc]

theorem cmask_bit (c : Cfg) (i : ℕ) (x : List ℕ) (v : ℕ) (hv : v < 3510) :
    Nat.testBit (c.cmask i x) v =
      (Nat.testBit (c.CM i) v &&
        (c.cons i x).all fun t => (adjb c.ADJ t.1 v == t.2.1) && (decide (v = t.1) == t.2.2)) := by
  unfold Cfg.cmask
  rw [foldl_mask c v hv]

theorem mem_bitsR (m : ℕ) : ∀ d lo v, v ∈ bitsR d lo m ↔ lo ≤ v ∧ v < lo + 2 ^ d ∧
    Nat.testBit m v = true := by
  intro d
  induction d with
  | zero =>
    intro lo v
    unfold bitsR
    by_cases h : Nat.testBit m lo = true
    · simp only [h, if_true, List.mem_singleton]
      constructor
      · rintro rfl; simp [h]
      · rintro ⟨h1, h2, -⟩; simp at h2; omega
    · simp only [h, Bool.false_eq_true, if_false, List.not_mem_nil, false_iff, not_and]
      intro h1 h2
      simp at h2
      have : v = lo := by omega
      subst this
      exact h
  | succ d ih =>
    intro lo v
    unfold bitsR
    by_cases h0 : (m >>> lo) % 2 ^ (2 ^ (d + 1)) = 0
    · simp only [h0, if_true, List.not_mem_nil, false_iff, not_and]
      intro h1 h2 h3
      have hb := congrArg (fun z => Nat.testBit z (v - lo)) h0
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit] at hb
      have : lo + (v - lo) = v := by omega
      rw [this, h3] at hb
      have hlt : v - lo < 2 ^ (d + 1) := by omega
      simp [hlt] at hb
    · simp only [h0, if_false, List.mem_append, ih]
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, by omega, h3⟩
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hc : v < lo + 2 ^ d
        · exact Or.inl ⟨h1, hc, h3⟩
        · exact Or.inr ⟨by omega, by omega, h3⟩

theorem foldl_hi (c : Cfg) (v : ℕ) (hv : 3510 ≤ v) :
    ∀ (L : List (ℕ × Bool × Bool)) (m : ℕ), Nat.testBit m v = false →
      Nat.testBit (L.foldl (fun m t => c.maskStep m t.1 t.2.1 t.2.2) m) v = false := by
  intro L
  induction L with
  | nil => intro m h; simpa using h
  | cons a L ih =>
    intro m h
    simp only [List.foldl_cons]
    apply ih
    unfold Cfg.maskStep
    simp [Nat.testBit_and, h]

theorem ALLM_hi (v : ℕ) (hv : 3510 ≤ v) : Nat.testBit ALLM v = false := by
  unfold ALLM
  simp [Nat.testBit_two_pow_sub_one]
  omega

theorem mem_cands (c : Cfg) (i : ℕ) (x : List ℕ) (v : ℕ)
    (hcm : ∀ v, 3510 ≤ v → Nat.testBit (c.CM i) v = false) :
    v ∈ c.cands i x ↔ v < 3510 ∧ Nat.testBit (c.cmask i x) v = true := by
  unfold Cfg.cands
  rw [mem_bitsR]
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨?_, h3⟩
    by_contra hc
    have := foldl_hi c v (by omega) (c.cons i x) (c.CM i) (hcm v (by omega))
    unfold Cfg.cmask at h3
    rw [this] at h3
    exact absurd h3 (by simp)
  · rintro ⟨h1, h3⟩
    exact ⟨Nat.zero_le _, by simp; omega, h3⟩

/-! ### Semantics -/

structure Setup (Gp : Subgroup P) (g g2 : P) (c : Cfg) : Prop where
  bp_lt : ∀ j < 6, c.bpt j < 3510
  GPP_spec : ∀ pr ∈ c.GPP, ∃ e : ℕ, PR pr.1 (g ^ e) ∧ PR pr.2 (g2 ^ e)
  FX_spec : ∀ fp ∈ c.FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 3510) ∧
    (∀ y ∈ fp.2, y < 3510) ∧ (∀ y < 3510, (y ∈ fp.1 ↔ app (g ^ e) y = y)) ∧
    (∀ y < 3510, (y ∈ fp.2 ↔ app (g2 ^ e) y = y))
  cg_pr : PR c.cg g
  cg2_pr : PR c.cg2 g2
  adj_inv : ∀ s ∈ Gp, ∀ p q, p < 3510 → q < 3510 →
    adjb c.ADJ (app s p) (app s q) = adjb c.ADJ p q
  tlab_inv : ∀ j, 1 ≤ j → j ≤ 6 → ∀ σ ∈ Gp, (∀ m < j, app σ (c.bpt m) = c.bpt m) → ∀ p < 3510,
    tlab c.LT j (app σ p) = tlab c.LT j p
  tree : ∀ i < 6, ∀ k < c.cnt i, ∃ τ ∈ Gp, PR (c.TR (c.off i + k)) τ ∧
    PR (c.TRI (c.off i + k)) τ⁻¹ ∧ (∀ j < i, app τ (c.bpt j) = c.bpt j) ∧
    app τ (c.bpt i) = c.img i k
  cover : ∀ i < 6, ∀ x ∈ Gp, (∀ j < i, app x (c.bpt j) = c.bpt j) →
    ∃ k < c.cnt i, c.img i k = app x (c.bpt i)
  pos_inv : ∀ i < 6, ∀ k < c.cnt i, c.pos i (c.img i k) = k
  base : ∀ x ∈ Gp, (∀ j < 6, app x (c.bpt j) = c.bpt j) → x = 1
  cm_lt : ∀ i < 6, ∀ v, 3510 ≤ v → Nat.testBit (c.CM i) v = false
  cm_spec : ∀ y ∈ Gp, y * g = g2 * y → ∀ i < 6, Nat.testBit (c.CM i) (app y (c.bpt i)) = true

theorem beq_decide {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (decide P == decide Q) = true := by
  simp [h]

theorem pow_comm_of {g g2 y : P} (hyc : y * g = g2 * y) (e : ℕ) : y * g ^ e = g2 ^ e * y := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, ← hyc]

theorem app_pow_comm {g g2 y : P} (hyc : y * g = g2 * y) (e : ℕ) (a : ℕ) :
    app (g2 ^ e) (app y a) = app y (app (g ^ e) a) := by
  have h1 := congrArg (fun z => app z a) (pow_comm_of hyc e)
  simp only [app_mul] at h1
  exact h1.symm

theorem dg_idC {z : ℕ} (hz : z < 3510) : dg idC z = z := by
  rw [dg_pr idC_pr hz, app_one]

theorem condF_of_comm {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c)
    {y Xp : P} {fx fxi : ℕ → ℕ} (hy : y ∈ Gp) (hXp : Xp ∈ Gp)
    (hfx : ∀ z < 3510, fx z = app Xp z) (hfxi : ∀ z < 3510, fxi z = app Xp⁻¹ z)
    (hyc : y * g = g2 * y) {i : ℕ} (hi : i < 6)
    (hxy : ∀ j ≤ i, app Xp (c.bpt j) = app y (c.bpt j)) : c.condF i fx fxi = true := by
  set s : P := Xp⁻¹ * y with hs
  have hsG : s ∈ Gp := Gp.mul_mem (Gp.inv_mem hXp) hy
  have hsfix : ∀ m < i + 1, app s (c.bpt m) = c.bpt m := by
    intro m hm
    rw [hs, app_mul, ← hxy m (by omega), app_inv_app]
  have hV : ∀ (b : ℕ) (e : ℕ), PR b (g2 ^ e) → ∀ jj ≤ i,
      fxi (dg b (fx (c.bpt jj))) = app s (app (g ^ e) (c.bpt jj)) := by
    intro b e hb jj hjj
    have hjj' : c.bpt jj < 3510 := S.bp_lt jj (by omega)
    rw [hfx _ hjj', dg_pr hb (app_lt _ hjj'), hfxi _ (app_lt _ (app_lt _ hjj')), hxy jj hjj,
      hs, app_mul, app_pow_comm hyc]
  have hprof : ∀ fp ∈ c.FX, hsumF c.LT (i + 1) fxi fp.2 = hsumF c.LT (i + 1) id fp.1 := by
    intro fp hfp
    obtain ⟨e, hn1, hn2, hl1, hl2, hi1, hi2⟩ := S.FX_spec fp hfp
    have hpe' : g ^ e * y⁻¹ = y⁻¹ * g2 ^ e := by
      calc g ^ e * y⁻¹ = y⁻¹ * (y * g ^ e) * y⁻¹ := by group
        _ = y⁻¹ * (g2 ^ e * y) * y⁻¹ := by rw [pow_comm_of hyc e]
        _ = y⁻¹ * g2 ^ e := by group
    unfold hsumF
    rw [← List.sum_toFinset (fun a => 2 ^ (12 * tlab c.LT (i + 1) (fxi a))) hn2,
      ← List.sum_toFinset (fun a => 2 ^ (12 * tlab c.LT (i + 1) (id a))) hn1]
    refine Finset.sum_nbij' (fun a => app y⁻¹ a) (fun z => app y z) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [List.mem_toFinset] at ha ⊢
      have ha' := hl2 a ha
      rw [hi1 _ (app_lt _ ha')]
      have h2 := (hi2 a ha').1 ha
      have := congrArg (fun z => app z a) hpe'
      simp only [app_mul] at this
      rw [this, h2]
    · intro z hz
      rw [List.mem_toFinset] at hz ⊢
      have hz' := hl1 z hz
      rw [hi2 _ (app_lt _ hz')]
      have h2 := (hi1 z hz').1 hz
      have := congrArg (fun w => app w z) (pow_comm_of hyc e)
      simp only [app_mul] at this
      rw [← this, h2]
    · intro a ha
      exact app_app_inv y a
    · intro z hz
      exact app_inv_app y z
    · intro a ha
      rw [List.mem_toFinset] at ha
      have ha' := hl2 a ha
      have hw : app y⁻¹ a < 3510 := app_lt _ ha'
      have e1 : fxi a = app s (app y⁻¹ a) := by
        rw [hfxi _ ha', hs, app_mul, app_app_inv]
      simp only [id]
      rw [e1, S.tlab_inv (i + 1) (by omega) (by omega) s hsG hsfix _ hw]
  unfold Cfg.condF
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun fp hfp => by simpa using hprof fp hfp, ?_⟩
  intro pr hpr jj hjj
  obtain ⟨e, h1, h2⟩ := S.GPP_spec pr hpr
  have hjj' : c.bpt jj < 3510 := S.bp_lt jj (by omega)
  rw [hV pr.2 e h2 jj (by omega), dg_pr h1 hjj']
  exact S.tlab_inv (i + 1) (by omega) (by omega) s hsG hsfix _ (app_lt _ hjj')

theorem selfK_of_comm {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c)
    {y : P} {x : List ℕ} (hy : y ∈ Gp) (hyc : y * g = g2 * y) {i : ℕ} (hi : i < 6)
    (hvj : ∀ j < i, apL x (c.bpt j) = app y (c.bpt j)) : c.selfK i x (app y (c.bpt i)) = true := by
  have hbp : ∀ j ≤ i, c.bpt j < 3510 := fun j hj => S.bp_lt j (by omega)
  have hPW : ∀ pr ∈ ((idC, idC) :: c.GPP), ∃ e : ℕ, PR pr.1 (g ^ e) ∧ PR pr.2 (g2 ^ e) := by
    intro pr hpr
    rcases List.mem_cons.1 hpr with rfl | hpr
    · exact ⟨0, by rw [pow_zero]; exact idC_pr, by rw [pow_zero]; exact idC_pr⟩
    · exact S.GPP_spec pr hpr
  have hyb : ∀ j ≤ i, app y (c.bpt j) < 3510 := fun j hj => app_lt y (hbp j hj)
  unfold Cfg.selfK
  simp only [List.all_eq_true, List.mem_range]
  intro pr hpr kk hkk
  obtain ⟨e, h1, h2⟩ := hPW pr hpr
  have hkk' : kk ≤ i := by omega
  have hvk : (if kk == i then app y (c.bpt i) else apL x (c.bpt kk)) = app y (c.bpt kk) := by
    by_cases h : kk = i
    · subst h; simp
    · have : kk < i := by omega
      simp [h, hvj kk this]
  simp only [hvk]
  have key : ∀ a b : ℕ, a < 3510 → b < 3510 →
      adjb c.ADJ (app (g2 ^ e) (app y a)) (app y b) = adjb c.ADJ (app (g ^ e) a) b ∧
      (app (g2 ^ e) (app y a) = app y b ↔ app (g ^ e) a = b) := by
    intro a b ha hb
    rw [app_pow_comm hyc e]
    refine ⟨?_, ?_⟩
    · exact S.adj_inv y hy _ _ (app_lt _ ha) hb
    · exact ⟨fun h => app_inj y (app_lt _ ha) hb h, fun h => by rw [h]⟩
  rw [dg_pr h2 (hyb i le_rfl), dg_pr h1 (hbp i le_rfl)]
  obtain ⟨k1, k2⟩ := key (c.bpt i) (c.bpt kk) (hbp i le_rfl) (hbp kk hkk')
  rw [k1]
  simp only [Bool.and_eq_true]
  exact ⟨by simp, beq_decide k2⟩

theorem cntK_of_comm {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c)
    {y : P} (hy : y ∈ Gp) (hyc : y * g = g2 * y) {i : ℕ} (hi : i < 6) :
    c.cntK i (app y (c.bpt i)) = true := by
  have hbi : c.bpt i < 3510 := S.bp_lt i hi
  unfold Cfg.cntK
  simp only [List.all_eq_true, beq_iff_eq]
  intro fp hfp
  obtain ⟨e, hn1, hn2, hl1, hl2, hi1, hi2⟩ := S.FX_spec fp hfp
  have hfilt : ∀ (l : List ℕ) (p : ℕ → Bool), l.Nodup →
      (l.filter p).length = (l.toFinset.filter fun z => p z = true).card := by
    intro l p hl
    rw [← List.toFinset_card_of_nodup (hl.filter _), List.toFinset_filter]
  rw [hfilt _ _ hn2, hfilt _ _ hn1]
  symm
  have hfix' : ∀ z, z ∈ fp.1 → z < 3510 → app (g ^ e) z = z := fun z hz hz' => (hi1 z hz').1 hz
  apply Finset.card_bij (fun z _ => app y z)
  · intro z hz
    simp only [Finset.mem_filter, List.mem_toFinset] at hz ⊢
    obtain ⟨hzm, hzadj⟩ := hz
    have hz' := hl1 z hzm
    refine ⟨?_, ?_⟩
    · rw [hi2 _ (app_lt _ hz'), app_pow_comm hyc e, hfix' z hzm hz']
    · rw [S.adj_inv y hy _ _ hbi hz']
      exact hzadj
  · intro a ha b hb hab
    simp only [Finset.mem_filter, List.mem_toFinset] at ha hb
    exact app_inj y (hl1 a ha.1) (hl1 b hb.1) hab
  · intro b hb
    simp only [Finset.mem_filter, List.mem_toFinset] at hb
    obtain ⟨hbm, hbadj⟩ := hb
    have hb' := hl2 b hbm
    have hbfix := (hi2 b hb').1 hbm
    have hw : app y⁻¹ b < 3510 := app_lt _ hb'
    have hwfix : app (g ^ e) (app y⁻¹ b) = app y⁻¹ b := by
      have h2 := app_pow_comm hyc e (app y⁻¹ b)
      rw [app_app_inv, hbfix] at h2
      have := congrArg (app y⁻¹) h2
      rw [app_inv_app] at this
      exact this.symm
    refine ⟨app y⁻¹ b, ?_, app_app_inv y b⟩
    simp only [Finset.mem_filter, List.mem_toFinset]
    refine ⟨(hi1 _ hw).2 hwfix, ?_⟩
    have := S.adj_inv y hy (c.bpt i) (app y⁻¹ b) hbi hw
    rw [app_app_inv] at this
    rw [← this]
    exact hbadj

theorem cands_mem {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c)
    {y : P} {x : List ℕ} (hy : y ∈ Gp) (hyc : y * g = g2 * y) {i : ℕ} (hi : i < 6)
    (hvj : ∀ j < i, apL x (c.bpt j) = app y (c.bpt j)) : app y (c.bpt i) ∈ c.cands i x := by
  have hbp : ∀ j ≤ i, c.bpt j < 3510 := fun j hj => S.bp_lt j (by omega)
  have hv : app y (c.bpt i) < 3510 := app_lt y (hbp i le_rfl)
  have hPW : ∀ pr ∈ ((idC, idC) :: c.GPP), ∃ e : ℕ, PR pr.1 (g ^ e) ∧ PR pr.2 (g2 ^ e) := by
    intro pr hpr
    rcases List.mem_cons.1 hpr with rfl | hpr
    · exact ⟨0, by rw [pow_zero]; exact idC_pr, by rw [pow_zero]; exact idC_pr⟩
    · exact S.GPP_spec pr hpr
  rw [mem_cands c i x _ (S.cm_lt i hi)]
  refine ⟨hv, ?_⟩
  rw [cmask_bit c i x _ hv, S.cm_spec y hy hyc i hi, Bool.true_and]
  unfold Cfg.cons
  simp only [List.all_flatMap, List.all_map, List.all_eq_true, List.mem_range,
    Function.comp_apply, Bool.and_eq_true, beq_iff_eq]
  intro jj hjj pr hpr
  obtain ⟨e, h1, h2⟩ := hPW pr hpr
  have hjj' : c.bpt jj < 3510 := hbp jj hjj.le
  rw [hvj jj hjj, dg_pr h2 (app_lt _ hjj'), dg_pr h1 hjj']
  have key := S.adj_inv y hy (app (g ^ e) (c.bpt jj)) (c.bpt i) (app_lt _ hjj') (hbp i le_rfl)
  rw [app_pow_comm hyc e] at *
  refine ⟨?_, ?_⟩
  · rw [key]
  · exact decide_eq_decide.2 ⟨fun h => (app_inj y (hbp i le_rfl) (app_lt _ hjj') h).symm,
      fun h => by rw [h]⟩

open Classical in
/-- Commuting group elements below a node. -/
noncomputable def Yc (c : Cfg) (Gp : Subgroup P) (g g2 : P) (i : ℕ) (c' : List ℕ) : Finset P :=
  Finset.univ.filter fun y => y ∈ Gp ∧ y * g = g2 * y ∧ ∀ j < i, apL c' (c.bpt j) = app y (c.bpt j)

theorem mem_Yc {c : Cfg} {Gp : Subgroup P} {g g2 : P} {i : ℕ} {c' : List ℕ} {y : P} :
    y ∈ Yc c Gp g g2 i c' ↔
      y ∈ Gp ∧ y * g = g2 * y ∧ ∀ j < i, apL c' (c.bpt j) = app y (c.bpt j) := by
  unfold Yc
  simp

attribute [irreducible] Yc

theorem list_sum_le_sum {α : Type*} (L : List α) (f g : α → ℕ) (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    omega

theorem card_le_sum_of_cover {α β : Type*} [DecidableEq β] (L : List α) (F : α → Finset β) :
    ∀ S : Finset β, (∀ y ∈ S, ∃ t ∈ L, y ∈ F t) → S.card ≤ (L.map fun t => (F t).card).sum := by
  induction L with
  | nil =>
    intro S hS
    have : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨t, ht, _⟩ := hS y hy
      simp at ht
    simp [this]
  | cons a L ih =>
    intro S hS
    have h1 : S ⊆ F a ∪ S.filter (fun y => y ∉ F a) := by
      intro y hy
      by_cases h : y ∈ F a
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hy, h⟩)
    have h2 := ih (S.filter (fun y => y ∉ F a)) (by
      intro y hy
      obtain ⟨hyS, hyn⟩ := Finset.mem_filter.1 hy
      obtain ⟨t, ht, hyt⟩ := hS y hyS
      rcases List.mem_cons.1 ht with rfl | ht
      · exact absurd hyt hyn
      · exact ⟨t, ht, hyt⟩)
    calc S.card ≤ (F a ∪ S.filter (fun y => y ∉ F a)).card := Finset.card_le_card h1
      _ ≤ (F a).card + (S.filter (fun y => y ∉ F a)).card := Finset.card_union_le _ _
      _ ≤ _ := by rw [List.map_cons, List.sum_cons]; omega

theorem leafK_of_comm {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c)
    {x : List ℕ} {X : P} (hx : PL x X) (h : X * g = g2 * X) : c.leafK x = true := by
  unfold Cfg.leafK
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro k hk
  rw [pl_eq hx (by rw [dg_pr S.cg_pr hk]; exact app_lt _ hk), dg_pr S.cg_pr hk,
    pl_eq hx hk, dg_pr S.cg2_pr (app_lt _ hk), ← app_mul, ← app_mul, h]

theorem img_lt {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c) {i k : ℕ}
    (hi : i < 6) (hk : k < c.cnt i) : c.img i k < 3510 := by
  obtain ⟨τ, -, -, -, -, h⟩ := S.tree i hi k hk
  rw [← h]
  exact app_lt τ (S.bp_lt i hi)

/-- The key step: the element `y` below the node `(x, xi)` (agreeing with `X` on the first `i` base
points) passes all filters at its image `v` of the new base point, and lies below the child. -/
theorem step_fact {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c)
    {y X : P} {x xi : List ℕ} (hyG : y ∈ Gp) (hX : X ∈ Gp) (hx : PL x X) (hxi : PL xi X⁻¹)
    (hyc : y * g = g2 * y) {i : ℕ} (hi : i < 6)
    (hXy : ∀ j < i, app X (c.bpt j) = app y (c.bpt j)) :
    ∃ k < c.cnt i, ∃ τ ∈ Gp, PR (c.TR (c.off i + k)) τ ∧ PR (c.TRI (c.off i + k)) τ⁻¹ ∧
      c.pos i (apL xi (app y (c.bpt i))) = k ∧ app y (c.bpt i) ∈ c.cands i x ∧
      c.okV i x xi (app y (c.bpt i)) = true ∧
      y ∈ Yc c Gp g g2 (i + 1) (x ++ [c.TR (c.off i + k)]) := by
  have hbi : c.bpt i < 3510 := S.bp_lt i hi
  have hvj : ∀ j < i, apL x (c.bpt j) = app y (c.bpt j) := fun j hj => by
    rw [pl_eq hx (S.bp_lt j (by omega)), hXy j hj]
  have hfix : ∀ j < i, app (X⁻¹ * y) (c.bpt j) = c.bpt j := by
    intro j hj
    rw [app_mul, ← hXy j hj, app_inv_app]
  obtain ⟨k, hk, hkimg⟩ := S.cover i hi (X⁻¹ * y) (Gp.mul_mem (Gp.inv_mem hX) hyG) hfix
  obtain ⟨τ, hτG, hτ1, hτ2, hτfix, hτi⟩ := S.tree i hi k hk
  have hv : app y (c.bpt i) < 3510 := app_lt y hbi
  have hdxi : apL xi (app y (c.bpt i)) = c.img i k := by
    rw [hkimg, app_mul, pl_eq hxi hv]
  have hpos : c.pos i (apL xi (app y (c.bpt i))) = k := by
    rw [hdxi]; exact S.pos_inv i hi k hk
  have hdig : ∀ j ≤ i, app (X * τ) (c.bpt j) = app y (c.bpt j) := by
    intro j hj
    rw [app_mul]
    rcases Nat.lt_or_ge j i with hlt | hge
    · rw [hτfix j hlt, hXy j hlt]
    · obtain rfl : j = i := by omega
      rw [hτi, hkimg, ← app_mul, mul_inv_cancel_left]
  have hxτ : PL (x ++ [c.TR (c.off i + k)]) (X * τ) := PL_snoc hx hτ1
  have hcands := cands_mem S hyG hyc hi hvj
  have hself := selfK_of_comm S hyG hyc hi hvj
  have hcnt := cntK_of_comm S hyG hyc hi
  have hcondF : c.condF i (fun z => apL x (dg (c.TR (c.off i + k)) z))
      (fun z => dg (c.TRI (c.off i + k)) (apL xi z)) = true := by
    refine condF_of_comm S hyG (Gp.mul_mem hX hτG) ?_ ?_ hyc hi
      (fun j hj => by rw [hdig j hj])
    · intro z hz
      rw [dg_pr hτ1 hz, pl_eq hx (app_lt _ hz), app_mul]
    · intro z hz
      rw [pl_eq hxi hz, dg_pr hτ2 (app_lt _ hz), mul_inv_rev, app_mul]
  have hok : c.okV i x xi (app y (c.bpt i)) = true := by
    have h3 : decide (k < c.cnt i) = true := by simp [hk]
    have h4 : (c.img i k == apL xi (app y (c.bpt i))) = true := by rw [hdxi]; simp
    simp only [Cfg.okV, hpos, hself, hcnt, h3, h4, hcondF, Bool.and_self]
  refine ⟨k, hk, τ, hτG, hτ1, hτ2, hpos, hcands, hok, ?_⟩
  rw [mem_Yc]
  refine ⟨hyG, hyc, fun j hj => ?_⟩
  rw [pl_eq hxτ (S.bp_lt j (by omega))]
  exact (hdig j (by omega))

theorem sub_sound {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c) :
    ∀ r i : ℕ, r + i = 6 → ∀ (x xi : List ℕ) (X : P), X ∈ Gp → PL x X → PL xi X⁻¹ →
      (Yc c Gp g g2 i x).card ≤ c.sub r i x xi := by
  intro r
  induction r with
  | zero =>
    intro i hi x xi X hX hx hxi
    obtain rfl : i = 6 := by omega
    have hsub : ∀ y ∈ Yc c Gp g g2 6 x, y = X := by
      intro y hy
      rw [mem_Yc] at hy
      obtain ⟨hyG, hgood, hpre⟩ := hy
      have h1 : X⁻¹ * y = 1 := by
        apply S.base _ (Gp.mul_mem (Gp.inv_mem hX) hyG)
        intro j hj
        rw [app_mul, ← hpre j hj, pl_eq hx (S.bp_lt j hj), app_inv_app]
      exact (inv_mul_eq_one.1 h1).symm
    by_cases hl : c.leafK x = true
    · have h1 : c.sub 0 6 x xi = 1 := by simp [Cfg.sub, hl]
      rw [h1]
      calc (Yc c Gp g g2 6 x).card ≤ ({X} : Finset P).card :=
            Finset.card_le_card (fun y hy => Finset.mem_singleton.2 (hsub y hy))
        _ = 1 := Finset.card_singleton X
    · have h1 : c.sub 0 6 x xi = 0 := by simp [Cfg.sub, hl]
      have hempty : Yc c Gp g g2 6 x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hyx := hsub y hy
        subst hyx
        rw [mem_Yc] at hy
        exact hl (leafK_of_comm S hx hy.2.1)
      rw [hempty, h1]; simp
  | succ r ih =>
    intro i hi x xi X hX hx hxi
    have hi6 : i < 6 := by omega
    let F : ℕ → Finset P := fun v =>
      if c.okV i x xi v = true
      then Yc c Gp g g2 (i + 1) (x ++ [c.TR (c.off i + c.pos i (apL xi v))]) else ∅
    have hcov : ∀ y ∈ Yc c Gp g g2 i x, ∃ v ∈ c.cands i x, y ∈ F v := by
      intro y hy
      rw [mem_Yc] at hy
      obtain ⟨hyG, hgood, hpre⟩ := hy
      have hXy : ∀ j < i, app X (c.bpt j) = app y (c.bpt j) := fun j hj => by
        rw [← hpre j hj, pl_eq hx (S.bp_lt j (by omega))]
      obtain ⟨k, hk, τ, hτG, hτ1, hτ2, hpos, hcands, hok, hY⟩ :=
        step_fact S hyG hX hx hxi hgood hi6 hXy
      refine ⟨_, hcands, ?_⟩
      simp only [F, hok, if_true]
      rw [hpos]
      exact hY
    refine le_trans (card_le_sum_of_cover (c.cands i x) F _ hcov) ?_
    unfold Cfg.sub
    refine list_sum_le_sum _ _ _ fun v hv => ?_
    by_cases hc : c.okV i x xi v = true
    · simp only [F, hc, if_true]
      have hc' := hc
      unfold Cfg.okV at hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
      have hk : c.pos i (apL xi v) < c.cnt i := hc'.1.1.2
      obtain ⟨τ, hτ, hτ1, hτ2, -⟩ := S.tree i hi6 _ hk
      have hxτ : PL (x ++ [c.TR (c.off i + c.pos i (apL xi v))]) (X * τ) := PL_snoc hx hτ1
      have hxτi : PL (c.TRI (c.off i + c.pos i (apL xi v)) :: xi) (X * τ)⁻¹ := by
        rw [mul_inv_rev]; exact PL_cons hxi hτ2
      have hcond := ih (i + 1) (by omega) _ _ (X * τ) (Gp.mul_mem hX hτ) hxτ hxτi
      simpa [hc] using hcond
    · simp [F, hc]

theorem no_transporter {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c)
    (h : c.sub 6 0 [] [] = 0) : ¬ ∃ y ∈ Gp, y * g = g2 * y := by
  rintro ⟨y, hyG, hy⟩
  have h1 := sub_sound S 6 0 rfl [] [] 1 Gp.one_mem PL_nil (by rw [inv_one]; exact PL_nil)
  rw [h] at h1
  have : y ∈ Yc c Gp g g2 0 [] := by
    rw [mem_Yc]
    exact ⟨hyG, hy, fun j hj => absurd hj (by omega)⟩
  have h2 := Finset.card_pos.2 ⟨y, this⟩
  omega

open Classical in
/-- Elements of `Gp` commuting with `g`, fixing the first `i` base points. -/
noncomputable def Cset (c : Cfg) (Gp : Subgroup P) (g : P) (i : ℕ) : Finset P :=
  Finset.univ.filter fun y => y ∈ Gp ∧ y * g = g * y ∧ ∀ j < i, app y (c.bpt j) = c.bpt j

theorem mem_Cset {c : Cfg} {Gp : Subgroup P} {g : P} {i : ℕ} {y : P} :
    y ∈ Cset c Gp g i ↔ y ∈ Gp ∧ y * g = g * y ∧ ∀ j < i, app y (c.bpt j) = c.bpt j := by
  unfold Cset
  simp

attribute [irreducible] Cset

theorem Cset_step {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < 6, ∀ v ∈ c.cands i [], v ∈ A i ∨ c.okV i [] [] v = false ∨
      c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i v)] [c.TRI (c.off i + c.pos i v)] = 0)
    {i : ℕ} (hi : i < 6) :
    (Cset c Gp g i).card ≤ (A i).length * (Cset c Gp g (i + 1)).card := by
  classical
  have himg : (Cset c Gp g i).image (fun y => app y (c.bpt i)) ⊆ (A i).toFinset := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    rw [mem_Cset] at hy
    obtain ⟨hyG, hyc, hyfix⟩ := hy
    have hx1 : PL [] (1 : P) := PL_nil
    have hxi1 : PL [] (1 : P)⁻¹ := by rw [inv_one]; exact PL_nil
    obtain ⟨k, hk, τ, hτG, hτ1, hτ2, hpos, hcands, hok, hY⟩ :=
      step_fact S hyG Gp.one_mem hx1 hxi1 hyc hi
        (fun j hj => by rw [app_one, hyfix j hj])
    rw [List.mem_toFinset]
    rcases hA i hi _ hcands with h | h | h
    · exact h
    · rw [hok] at h; exact absurd h (by simp)
    · exfalso
      have hpos' : c.pos i (app y (c.bpt i)) = k := hpos
      rw [hpos'] at h
      have hxτ : PL ([] ++ [c.TR (c.off i + k)]) ((1 : P) * τ) := PL_snoc hx1 hτ1
      have hxτi : PL (c.TRI (c.off i + k) :: []) ((1 : P) * τ)⁻¹ := by
        rw [mul_inv_rev]; exact PL_cons hxi1 hτ2
      have h1 := sub_sound S (5 - i) (i + 1) (by omega) _ _ _ (Gp.mul_mem Gp.one_mem hτG) hxτ hxτi
      simp only [List.nil_append] at h1 hY
      rw [h] at h1
      have h2 := Finset.card_pos.2 ⟨y, hY⟩
      omega
  have hfib : ∀ a ∈ (Cset c Gp g i).image (fun y => app y (c.bpt i)),
      ((Cset c Gp g i).filter fun y => app y (c.bpt i) = a).card ≤ (Cset c Gp g (i + 1)).card := by
    intro a ha
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 ha
    rw [mem_Cset] at hy0
    obtain ⟨hy0G, hy0c, hy0fix⟩ := hy0
    refine Finset.card_le_card_of_injOn (fun y => y0⁻¹ * y) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy
      obtain ⟨hy, hya⟩ := hy
      rw [mem_Cset] at hy
      obtain ⟨hyG, hyc, hyfix⟩ := hy
      simp only [Finset.mem_coe]
      rw [mem_Cset]
      refine ⟨Gp.mul_mem (Gp.inv_mem hy0G) hyG, ?_, ?_⟩
      · calc y0⁻¹ * y * g = y0⁻¹ * (y * g) := by rw [mul_assoc]
          _ = y0⁻¹ * (g * y) := by rw [hyc]
          _ = (y0⁻¹ * g) * y := by rw [mul_assoc]
          _ = (g * y0⁻¹) * y := by
              congr 1
              calc y0⁻¹ * g = y0⁻¹ * g * y0 * y0⁻¹ := by group
                _ = y0⁻¹ * (g * y0) * y0⁻¹ := by group
                _ = y0⁻¹ * (y0 * g) * y0⁻¹ := by rw [← hy0c]
                _ = g * y0⁻¹ := by group
          _ = g * (y0⁻¹ * y) := by rw [mul_assoc]
      · intro j hj
        rw [app_mul]
        rcases Nat.lt_or_ge j i with hlt | hge
        · rw [hyfix j hlt]
          have := app_inv_app y0 (c.bpt j)
          rwa [hy0fix j hlt] at this
        · obtain rfl : j = i := by omega
          rw [hya]
          exact app_inv_app y0 (c.bpt j)
    · intro y1 hy1 y2 hy2 h
      simpa using h
  calc (Cset c Gp g i).card ≤ (Cset c Gp g (i + 1)).card *
        ((Cset c Gp g i).image (fun y => app y (c.bpt i))).card :=
        Finset.card_le_mul_card_image _ _ hfib
    _ ≤ (Cset c Gp g (i + 1)).card * (A i).length := by
        apply Nat.mul_le_mul_left
        calc _ ≤ (A i).toFinset.card := Finset.card_le_card himg
          _ ≤ (A i).length := List.toFinset_card_le _
    _ = _ := mul_comm _ _

theorem Cset_six {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c) :
    (Cset c Gp g 6).card ≤ 1 := by
  classical
  have : Cset c Gp g 6 ⊆ {1} := by
    intro y hy
    rw [mem_Cset] at hy
    rw [Finset.mem_singleton]
    exact S.base y hy.1 hy.2.2
  exact le_trans (Finset.card_le_card this) (by simp)

theorem Cset_bound {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < 6, ∀ v ∈ c.cands i [], v ∈ A i ∨ c.okV i [] [] v = false ∨
      c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i v)] [c.TRI (c.off i + c.pos i v)] = 0) :
    (Cset c Gp g 0).card ≤ (A 0).length * ((A 1).length * ((A 2).length * ((A 3).length *
      ((A 4).length * (A 5).length)))) := by
  have h0 := Cset_step S A hA (i := 0) (by omega)
  have h1 := Cset_step S A hA (i := 1) (by omega)
  have h2 := Cset_step S A hA (i := 2) (by omega)
  have h3 := Cset_step S A hA (i := 3) (by omega)
  have h4 := Cset_step S A hA (i := 4) (by omega)
  have h5 := Cset_step S A hA (i := 5) (by omega)
  have h6 := Cset_six S
  have k5 : (Cset c Gp g 5).card ≤ (A 5).length := by
    have := Nat.mul_le_mul_left (A 5).length h6
    have h5' : (Cset c Gp g 5).card ≤ (A 5).length * (Cset c Gp g 6).card := h5
    omega
  have k4 : (Cset c Gp g 4).card ≤ (A 4).length * (A 5).length :=
    h4.trans (Nat.mul_le_mul_left _ k5)
  have k3 : (Cset c Gp g 3).card ≤ (A 3).length * ((A 4).length * (A 5).length) :=
    h3.trans (Nat.mul_le_mul_left _ k4)
  have k2 : (Cset c Gp g 2).card ≤
      (A 2).length * ((A 3).length * ((A 4).length * (A 5).length)) :=
    h2.trans (Nat.mul_le_mul_left _ k3)
  have k1 : (Cset c Gp g 1).card ≤ (A 1).length * ((A 2).length * ((A 3).length *
      ((A 4).length * (A 5).length))) :=
    h1.trans (Nat.mul_le_mul_left _ k2)
  exact h0.trans (Nat.mul_le_mul_left _ k1)

end CFSG.LeanEval.Ore.Fi22S
