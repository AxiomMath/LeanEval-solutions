module

public import LeanEval.Ore.Sporadic.Fi23.BigFinal

/-!
# Fi23: pair search with fixed-point restricted candidates (for the pair `(58, 92)`)

If `g i = i` for the first `L` base points `i`, then every transporter `y` (`y g = g2 y`) satisfies
`g2 (y i) = y (g i) = y i`: the level-`i` component of `x⁻¹ y` is one of the nodes `τ_{i, pos i (x⁻¹ z)}`,
`z ∈ Fix g2`.  `restrTs` lists exactly these nodes at the levels `i < L` (full level lists above), and
`restr_cover` proves `Setup.cover` for it.  The class representatives are replaced by conjugates `P⁻¹ g P`
with `P` a product of at most three transversal elements, chosen so that `0, 1, 2` are fixed.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {Gp : Subgroup (P n)}

/-- candidates: at the levels `i < L` one node per fixed point `z ∈ F` of `g2` (`F` ⊇ `Fix g2`), else all nodes -/
@[expose] def restrTs (D : PathData n m Gp) (F : List ℕ) (pos : ℕ → ℕ → ℕ) (L : ℕ) (i : ℕ)
    (x : List PA) : List (List PA) :=
  if i < L then F.filterMap fun z =>
    if pos i (D.ev (invPath x) z) < D.cnt i then some [(false, i, pos i (D.ev (invPath x) z))] else none
  else pathTs D i

/-- Every element of the restricted transversal list `restrTs` codes an element of `Gp`. -/
theorem restrTs_mem (D : PathData n m Gp) (F : List ℕ) (pos : ℕ → ℕ → ℕ) (L : ℕ) {i : ℕ} (hi : i < m)
    (x : List PA) {t : List PA} (ht : t ∈ restrTs D F pos L i x) : ∃ τ ∈ Gp, (pathEnc D).PR t τ := by
  unfold restrTs at ht
  by_cases hL : i < L
  · rw [if_pos hL] at ht
    obtain ⟨z, -, hz⟩ := List.mem_filterMap.1 ht
    by_cases hc : pos i (D.ev (invPath x) z) < D.cnt i
    · rw [if_pos hc] at hz
      rw [← Option.some.inj hz]
      have hv : D.Valid [(false, i, pos i (D.ev (invPath x) z))] := by
        intro a ha
        rw [List.mem_singleton] at ha
        subst ha
        exact ⟨hi, hc⟩
      exact ⟨_, D.perm_mem _ hv, hv, rfl⟩
    · rw [if_neg hc] at hz
      cases hz
  · rw [if_neg hL] at ht
    exact pathTs_mem D hi ht

/-- The restricted transversal lists cover the elements of `Gp` that fix the first `L` points and are compatible with the fixed-point set `F`. -/
theorem restr_cover (D : PathData n m Gp) (hmn : m ≤ n) {cg cg2 : List PA} {g g2 : P n}
    (hg : (pathEnc D).PR cg g) (hg2 : (pathEnc D).PR cg2 g2)
    (L : ℕ) (F : List ℕ) (pos : ℕ → ℕ → ℕ)
    (hfix : ∀ i < L, app g i = i) (hF : ∀ z < n, app g2 z = z → z ∈ F)
    (hpos : ∀ i < m, ∀ k < D.cnt i, pos i (D.tev i k i) = k)
    (hcov : ∀ i < m, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < D.cnt i, (∀ j < i, app (D.τ i k) j = j) ∧ app (D.τ i k) i = app x i) :
    ∀ i < m, ∀ x ∈ Gp, ∀ xc, (pathEnc D).PR xc x → ∀ y ∈ Gp, y * g = g2 * y →
      (∀ j < i, app y j = app x j) →
      ∃ τ ∈ Gp, ∃ t ∈ restrTs D F pos L i xc, (pathEnc D).PR t τ ∧
        (∀ j < i, app τ j = j) ∧ app τ i = app (x⁻¹ * y) i := by
  intro i hi x hx xc hxc y hy hyc hag
  have hx' : x⁻¹ * y ∈ Gp := Gp.mul_mem (Gp.inv_mem hx) hy
  have hfix' : ∀ j < i, app (x⁻¹ * y) j = j := fun j hj => by
    rw [app_mul, hag j hj, app_inv_app]
  obtain ⟨k, hk, hfk, hik⟩ := hcov i hi _ hx' hfix'
  have hv : D.Valid [(false, i, k)] := by
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨hi, hk⟩
  have hp : D.perm [(false, i, k)] = D.τ i k := by simp [PathData.perm, PathData.letter]
  have hPR : (pathEnc D).PR [(false, i, k)] (D.τ i k) := ⟨hv, hp.symm⟩
  refine ⟨D.τ i k, D.τ_mem i hi k hk, [(false, i, k)], ?_, hPR, hfk, hik⟩
  unfold restrTs
  by_cases hL : i < L
  · rw [if_pos hL]
    have hin : i < n := by omega
    -- `z = y i` is fixed by `g2`
    have hz : app g2 (app y i) = app y i := by
      have h1 := congrArg (fun w => app w i) hyc
      simp only [app_mul] at h1
      rw [← h1, hfix i hL]
    have hzn : app y i < n := app_lt y hin
    have hzF := hF _ hzn hz
    have hq : D.ev (invPath xc) (app y i) = app (x⁻¹ * y) i := by
      have e2 := (pathEnc D).dg_pr (pathEnc_inv D hxc) hzn
      change D.ev (invPath xc) _ = _ at e2
      rw [e2, app_mul]
    have htev : D.tev i k i = app (x⁻¹ * y) i := by
      rw [D.tev_eq i hi k hk i hin, hik]
    have hpk : pos i (D.ev (invPath xc) (app y i)) = k := by
      rw [hq, ← htev]; exact hpos i hi k hk
    refine List.mem_filterMap.2 ⟨app y i, hzF, ?_⟩
    simp only [hpk, hk, if_true]
  · rw [if_neg hL]
    exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩

end CFSG.LeanEval.Ore.CertKitBig
