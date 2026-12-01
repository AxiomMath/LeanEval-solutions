module

public import LeanEval.Ore.Sporadic.CertKitBig.Path

/-!
# CertKitBig: forced levels

If `g^e j = i` with `j < i`, a transporter `y` (`y g = g2 y`) agreeing with the partial product `x`
below level `i` satisfies `y i = y (g^e j) = g2^e (y j) = g2^e (x j)`: the level-`i` component of
`x⁻¹ y` is *forced*, `τ_{i,k}` with `k = pos_i (x⁻¹ (g2^e (x j)))`.  `forcedTs` replaces the whole
candidate list `pathTs i` by that single node (or none), and `forced_cover` proves `Setup.cover`.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {Gp : Subgroup (P n)}

/-- candidate children at level `i` of the node `x`: forced by `frc i = some (e, j)` (meaning
`g^e j = i`, `j < i`), or the whole level otherwise. `pos i q` inverts `k ↦ τ_{i,k}(i)`. -/
@[expose] def forcedTs (D : PathData n m Gp) (cg2 : List PA) (frc : ℕ → Option (ℕ × ℕ))
    (pos : ℕ → ℕ → ℕ) (i : ℕ) (x : List PA) : List (List PA) :=
  (frc i).elim (pathTs D i) fun p =>
    if pos i (D.ev (invPath x) ((fun z => D.ev cg2 z)^[p.1] (D.ev x p.2))) < D.cnt i then
      [[(false, i, pos i (D.ev (invPath x) ((fun z => D.ev cg2 z)^[p.1] (D.ev x p.2))))]]
    else []

/-- Every forced candidate is the code of an element of `Gp`. -/
theorem forcedTs_mem (D : PathData n m Gp) (cg2 : List PA) (frc : ℕ → Option (ℕ × ℕ))
    (pos : ℕ → ℕ → ℕ) {i : ℕ} (hi : i < m) (x : List PA) {t : List PA}
    (ht : t ∈ forcedTs D cg2 frc pos i x) : ∃ τ ∈ Gp, (pathEnc D).PR t τ := by
  unfold forcedTs at ht
  cases h : frc i with
  | none => rw [h] at ht; exact pathTs_mem D hi ht
  | some p =>
    rw [h] at ht
    simp only [Option.elim] at ht
    split_ifs at ht with hc
    · rw [List.mem_singleton] at ht
      subst ht
      have hv : D.Valid [(false, i, pos i (D.ev (invPath x) ((fun z => D.ev cg2 z)^[p.1]
          (D.ev x p.2))))] := by
        intro a ha
        rw [List.mem_singleton] at ha
        subst ha
        exact ⟨hi, hc⟩
      exact ⟨_, D.perm_mem _ hv, hv, rfl⟩
    · simp at ht

/-- Iterating the pointwise evaluator of a code of `g2` computes powers: `ev^[e] z = (g2 ^ e) z`. -/
theorem iter_ev {D : PathData n m Gp} {cg2 : List PA} {g2 : P n} (hg2 : (pathEnc D).PR cg2 g2) :
    ∀ e z, z < n → (fun w => D.ev cg2 w)^[e] z = app (g2 ^ e) z := by
  intro e
  induction e with
  | zero => intro z hz; simp [app, hz]
  | succ e ih =>
    intro z hz
    have h := (pathEnc D).dg_pr hg2 (app_lt (g2 ^ e) hz)
    change D.ev cg2 (app (g2 ^ e) z) = _ at h
    rw [Function.iterate_succ_apply', ih z hz, h, ← app_mul, pow_succ']

/-- **Cover for forced levels.**  `hfrc`: the forcing table is correct (`g^e j = i`, `j < i`);
`hpos`: `pos` inverts the level-`i` images; `hcov`: the generic cover for `pathTs` (e.g. from
`cover_of_decomp`). -/
theorem forced_cover (D : PathData n m Gp) (hmn : m ≤ n) {cg cg2 : List PA} {g g2 : P n}
    (hg : (pathEnc D).PR cg g) (hg2 : (pathEnc D).PR cg2 g2)
    (frc : ℕ → Option (ℕ × ℕ)) (pos : ℕ → ℕ → ℕ)
    (hfrc : ∀ i < m, ∀ e j, frc i = some (e, j) → j < i ∧ app (g ^ e) j = i)
    (hpos : ∀ i < m, ∀ k < D.cnt i, pos i (D.tev i k i) = k)
    (hcov : ∀ i < m, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < D.cnt i, (∀ j < i, app (D.τ i k) j = j) ∧ app (D.τ i k) i = app x i) :
    ∀ i < m, ∀ x ∈ Gp, ∀ xc, (pathEnc D).PR xc x → ∀ y ∈ Gp, y * g = g2 * y →
      (∀ j < i, app y j = app x j) →
      ∃ τ ∈ Gp, ∃ t ∈ forcedTs D cg2 frc pos i xc, (pathEnc D).PR t τ ∧
        (∀ j < i, app τ j = j) ∧ app τ i = app (x⁻¹ * y) i := by
  intro i hi x hx xc hxc y hy hyc hag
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
  unfold forcedTs
  cases hf : frc i with
  | none =>
    simp only [Option.elim]
    exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  | some p =>
    simp only [Option.elim]
    obtain ⟨hji, hgj⟩ := hfrc i hi p.1 p.2 hf
    have hjn : p.2 < n := by omega
    -- the forced image
    have hq : D.ev (invPath xc) ((fun z => D.ev cg2 z)^[p.1] (D.ev xc p.2)) = app (x⁻¹ * y) i := by
      have e1 : D.ev xc p.2 = app x p.2 := (pathEnc D).dg_pr hxc hjn
      rw [e1, iter_ev hg2 p.1 _ (app_lt x hjn)]
      have e2 := (pathEnc D).dg_pr (pathEnc_inv D hxc) (app_lt (g2 ^ p.1) (app_lt x hjn))
      change D.ev (invPath xc) _ = _ at e2
      rw [e2, app_mul]
      congr 1
      have hpow : y * g ^ p.1 = g2 ^ p.1 * y := by
        induction p.1 with
        | zero => simp
        | succ e ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, ← hyc]
      have h1 := congrArg (fun z => app z p.2) hpow
      simp only [app_mul] at h1
      rw [← hgj, h1, hag p.2 hji]
    have htev : D.tev i k i = app (x⁻¹ * y) i := by
      rw [D.tev_eq i hi k hk i (by omega), hik]
    have hpk : pos i (D.ev (invPath xc) ((fun z => D.ev cg2 z)^[p.1] (D.ev xc p.2))) = k := by
      rw [hq, ← htev]; exact hpos i hi k hk
    simp only [hpk, hk, if_true]
    simp

end CFSG.LeanEval.Ore.CertKitBig
