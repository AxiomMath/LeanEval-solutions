module

public import LeanEval.Ore.Sporadic.CertKitBig.Forced

/-!
# CertKitBig: restricted candidate lists

If the base point `i` is fixed by `g^e`, a transporter `y` (`y g = g2 y`) maps it into `Fix(g2^e)`.
`forcedTsS` replaces the whole candidate list `pathTs i` of a non-forced level by the nodes
`τ_{i, pos_i (x⁻¹ p)}` for the points `p` of a (short) list `S ⊇ Fix(g2^e)`; `forced_coverS` proves
`Setup.cover` for it.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {Gp : Subgroup (P n)}

/-- candidate children: forced by `frc`, else restricted to the images in `SS i` (if given), else all -/
@[expose] def forcedTsS (D : PathData n m Gp) (cg2 : List PA) (frc : ℕ → Option (ℕ × ℕ))
    (SS : ℕ → Option (List ℕ)) (pos : ℕ → ℕ → ℕ) (i : ℕ) (x : List PA) : List (List PA) :=
  match frc i, SS i with
  | some _, _ => forcedTs D cg2 frc pos i x
  | none, none => pathTs D i
  | none, some S => S.filterMap fun p =>
      if pos i (D.ev (invPath x) p) < D.cnt i then
        some [(false, i, pos i (D.ev (invPath x) p))] else none

/-- Every restricted candidate is the code of an element of `Gp`. -/
theorem forcedTsS_mem (D : PathData n m Gp) (cg2 : List PA) (frc : ℕ → Option (ℕ × ℕ))
    (SS : ℕ → Option (List ℕ)) (pos : ℕ → ℕ → ℕ) {i : ℕ} (hi : i < m) (x : List PA) {t : List PA}
    (ht : t ∈ forcedTsS D cg2 frc SS pos i x) : ∃ τ ∈ Gp, (pathEnc D).PR t τ := by
  unfold forcedTsS at ht
  cases hf : frc i with
  | some p => rw [hf] at ht; exact forcedTs_mem D cg2 frc pos hi x (by simpa using ht)
  | none =>
    cases hs : SS i with
    | none =>
      rw [hf, hs] at ht
      exact pathTs_mem D hi ht
    | some S =>
      rw [hf, hs] at ht
      simp only [List.mem_filterMap] at ht
      obtain ⟨a, _, ha⟩ := ht
      split_ifs at ha with hc
      · rw [Option.some_inj] at ha
        subst ha
        have hv : D.Valid [(false, i, pos i (D.ev (invPath x) a))] := by
          intro b hb
          rw [List.mem_singleton] at hb
          subst hb
          exact ⟨hi, hc⟩
        exact ⟨_, D.perm_mem _ hv, hv, rfl⟩

/-- **Cover for restricted levels.** `hSS`: `SS i = some S` only if the base point `i` is fixed by some
`g^e` and `S ⊇ Fix(g2^e)`. -/
theorem forced_coverS (D : PathData n m Gp) (hmn : m ≤ n) {cg cg2 : List PA} {g g2 : P n}
    (hg : (pathEnc D).PR cg g) (hg2 : (pathEnc D).PR cg2 g2)
    (frc : ℕ → Option (ℕ × ℕ)) (SS : ℕ → Option (List ℕ)) (pos : ℕ → ℕ → ℕ)
    (hfrc : ∀ i < m, ∀ e j, frc i = some (e, j) → j < i ∧ app (g ^ e) j = i)
    (hSS : ∀ i < m, ∀ S, SS i = some S → ∃ e, app (g ^ e) i = i ∧
      ∀ z < n, app (g2 ^ e) z = z → z ∈ S)
    (hpos : ∀ i < m, ∀ k < D.cnt i, pos i (D.tev i k i) = k)
    (hcov : ∀ i < m, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < D.cnt i, (∀ j < i, app (D.τ i k) j = j) ∧ app (D.τ i k) i = app x i) :
    ∀ i < m, ∀ x ∈ Gp, ∀ xc, (pathEnc D).PR xc x → ∀ y ∈ Gp, y * g = g2 * y →
      (∀ j < i, app y j = app x j) →
      ∃ τ ∈ Gp, ∃ t ∈ forcedTsS D cg2 frc SS pos i xc, (pathEnc D).PR t τ ∧
        (∀ j < i, app τ j = j) ∧ app τ i = app (x⁻¹ * y) i := by
  intro i hi x hx xc hxc y hy hyc hag
  have hbase := forced_cover D hmn hg hg2 frc pos hfrc hpos hcov i hi x hx xc hxc y hy hyc hag
  cases hf : frc i with
  | some p =>
    obtain ⟨τ, hτ, t, ht, h⟩ := hbase
    refine ⟨τ, hτ, t, ?_, h⟩
    simpa [forcedTsS, hf] using ht
  | none =>
    cases hs : SS i with
    | none =>
      obtain ⟨τ, hτ, t, ht, h⟩ := hbase
      refine ⟨τ, hτ, t, ?_, h⟩
      simpa [forcedTsS, forcedTs, hf, hs] using ht
    | some S =>
      obtain ⟨e, hei, hS⟩ := hSS i hi S hs
      have hx' : x⁻¹ * y ∈ Gp := Gp.mul_mem (Gp.inv_mem hx) hy
      have hfix : ∀ j < i, app (x⁻¹ * y) j = j := fun j hj => by
        rw [app_mul, hag j hj, app_inv_app]
      obtain ⟨k, hk, hfk, hik⟩ := hcov i hi _ hx' hfix
      have hv : D.Valid [(false, i, k)] := by
        intro a ha
        rw [List.mem_singleton] at ha
        subst ha
        exact ⟨hi, hk⟩
      have hp : D.perm [(false, i, k)] = D.τ i k := by simp [PathData.perm, PathData.letter]
      have hPR : (pathEnc D).PR [(false, i, k)] (D.τ i k) := ⟨hv, hp.symm⟩
      refine ⟨D.τ i k, D.τ_mem i hi k hk, [(false, i, k)], ?_, hPR, hfk, hik⟩
      have hin : i < n := by omega
      have hyi : app y i ∈ S := by
        apply hS _ (app_lt y hin)
        have hpow : ∀ e : ℕ, y * g ^ e = g2 ^ e * y := by
          intro e
          induction e with
          | zero => simp
          | succ e ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, ← hyc]
        have h1 := congrArg (fun z => app z i) (hpow e)
        simp only [app_mul] at h1
        rw [hei] at h1
        exact h1.symm
      have hq : D.ev (invPath xc) (app y i) = app (x⁻¹ * y) i := by
        have e2 := (pathEnc D).dg_pr (pathEnc_inv D hxc) (app_lt y hin)
        change D.ev (invPath xc) _ = _ at e2
        rw [e2, app_mul]
      have htev : D.tev i k i = app (x⁻¹ * y) i := by
        rw [D.tev_eq i hi k hk i hin, hik]
      have hpk : pos i (D.ev (invPath xc) (app y i)) = k := by
        rw [hq, ← htev]; exact hpos i hi k hk
      simp only [forcedTsS, hf, hs, List.mem_filterMap]
      exact ⟨app y i, hyi, by simp [hpk, hk]⟩

end CFSG.LeanEval.Ore.CertKitBig
