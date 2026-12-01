module

public import LeanEval.Ore.Sporadic.Local.L2
import Mathlib.Tactic.Group

/-!
# L2, the `Z`-step: from "one of `c w`, `c w z₀`" to "both"

`E` with `Z = {1, z₀}` central, `E / Z` abelian, `c` normalising `E` and centralising `z₀`.
`f₁..f_k ∈ E` are fixed by `c` modulo `Z` and `u₁..u_k ∈ E` are dual to them (`[f_i, u_j] = z₀^{δ_ij}`).
If every `c v` is `E`-conjugate to some `c · u^a · z` (`hred`) and, for every `w ∈ E`, one of
`c w`, `c w z₀` is a commutator (`hcov`, from `two_var`), then two witnesses `c u^b`, `c u^b z₀`
(`b_i ↔ [f_i, c] = z₀`) give the whole coset `c E` (`zstep`).
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local

variable {G : Type*} [Group G]

/-- `∏_{j : a j} u j` in the order of `Fin k` -/
@[expose] def uprod {k : ℕ} (u : Fin k → G) (a : Fin k → Bool) : G :=
  ((List.finRange k).map fun j => if a j then u j else 1).prod

theorem prod_mem_E (E : Subgroup G) : ∀ l : List G, (∀ x ∈ l, x ∈ E) → l.prod ∈ E := by
  intro l
  induction l with
  | nil => intro _; exact E.one_mem
  | cons x l ih =>
    intro hl
    rw [List.prod_cons]
    exact E.mul_mem (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))

theorem comm_list_prod (E Z : Subgroup G) (hZc : ∀ z ∈ Z, ∀ x ∈ E, z * x = x * z)
    (hab : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z) {f : G} (hf : f ∈ E) :
    ∀ l : List G, (∀ x ∈ l, x ∈ E) →
      f * l.prod * f⁻¹ * l.prod⁻¹ = (l.map fun x => f * x * f⁻¹ * x⁻¹).prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro hl
    have hx : x ∈ E := hl x (by simp)
    have hl' : ∀ y ∈ l, y ∈ E := fun y hy => hl y (by simp [hy])
    have hP : l.prod ∈ E := prod_mem_E E l hl'
    have hq := hab _ hf _ hP
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih hl']
    have e : f * (x * l.prod) * f⁻¹ * (x * l.prod)⁻¹ =
        (f * x * f⁻¹) * (f * l.prod * f⁻¹ * l.prod⁻¹) * x⁻¹ := by group
    rw [e, mul_assoc (f * x * f⁻¹), hZc _ hq _ (E.inv_mem hx)]
    group

theorem prod_map_single {k : ℕ} (i : Fin k) (w : G) :
    ∀ l : List (Fin k), l.Nodup →
      (l.map fun j => if j = i then w else 1).prod = if i ∈ l then w else 1 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2]
    by_cases hj : j = i
    · subst hj; simp [hnd.1]
    · simp only [hj, if_false, one_mul, List.mem_cons]
      by_cases hi : i ∈ l
      · simp [hi]
      · simp [hi, Ne.symm hj]

variable (E Z : Subgroup G) {z₀ : G}

/-- the pairing of `f i` with a normal-form product -/
theorem comm_uprod (hZc : ∀ z ∈ Z, ∀ x ∈ E, z * x = x * z)
    (hab : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z) {k : ℕ} {f u : Fin k → G}
    (hf : ∀ i, f i ∈ E) (hu : ∀ j, u j ∈ E)
    (hdual : ∀ i j, f i * u j * (f i)⁻¹ * (u j)⁻¹ = if j = i then z₀ else 1)
    (a : Fin k → Bool) (i : Fin k) :
    f i * uprod u a * (f i)⁻¹ * (uprod u a)⁻¹ = if a i then z₀ else 1 := by
  have hl : ∀ x ∈ (List.finRange k).map (fun j => if a j then u j else 1), x ∈ E := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact hu j
    · exact E.one_mem
  rw [uprod, comm_list_prod E Z hZc hab (hf i) _ hl, List.map_map]
  have : ((fun x => f i * x * (f i)⁻¹ * x⁻¹) ∘ fun j => if a j then u j else 1) =
      fun j => if j = i then (if a i then z₀ else 1) else 1 := by
    funext j
    simp only [Function.comp_apply]
    by_cases hj : j = i
    · subst hj; by_cases ha : a j <;> simp [ha, hdual]
    · by_cases ha : a j <;> simp [ha, hdual, hj]
  rw [this, prod_map_single i _ _ (List.nodup_finRange k)]
  simp [List.mem_finRange]

/-- **The `Z`-step.** -/
theorem zstep (hZE : Z ≤ E) (hZc : ∀ z ∈ Z, ∀ x ∈ E, z * x = x * z)
    (hab : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z) (hz₀ : z₀ ∈ Z)
    (hZ2 : ∀ z ∈ Z, z = 1 ∨ z = z₀) (hz₀1 : z₀ ≠ 1) {c : G} (hcz : c * z₀ = z₀ * c)
    {k : ℕ} {f u : Fin k → G} (hf : ∀ i, f i ∈ E) (hu : ∀ j, u j ∈ E)
    (hdual : ∀ i j, f i * u j * (f i)⁻¹ * (u j)⁻¹ = if j = i then z₀ else 1)
    (hfix : ∀ i, f i * c * (f i)⁻¹ * c⁻¹ ∈ Z)
    (hred : ∀ v ∈ E, ∃ e ∈ E, ∃ a : Fin k → Bool, ∃ z ∈ Z,
      e * (c * v) * e⁻¹ = c * uprod u a * z)
    (hcov : ∀ w ∈ E, c * w ∈ commutatorSet G ∨ c * w * z₀ ∈ commutatorSet G)
    (b : Fin k → Bool) (hb : ∀ i, b i = true ↔ f i * c * (f i)⁻¹ * c⁻¹ = z₀)
    (hwit : c * uprod u b ∈ commutatorSet G ∧ c * uprod u b * z₀ ∈ commutatorSet G) :
    ∀ v ∈ E, c * v ∈ commutatorSet G := by
  intro v hv
  obtain ⟨e, -, a, z, hz, hconj⟩ := hred v hv
  -- it suffices to treat `c * uprod u a * z`
  suffices h : c * uprod u a * z ∈ commutatorSet G by
    have := conj_mem_commutatorSet (g := e⁻¹) h
    rw [← hconj] at this
    simpa [mul_assoc] using this
  have huE : uprod u a ∈ E := by
    refine prod_mem_E E _ fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact hu j
    · exact E.one_mem
  by_cases hab' : a = b
  · subst hab'
    rcases hZ2 z hz with rfl | rfl
    · rw [mul_one]; exact hwit.1
    · exact hwit.2
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra h; push Not at h; exact hab' (funext h)
    set w := uprod u a * z with hw
    have hwE : w ∈ E := E.mul_mem huE (hZE hz)
    -- `[f i, c w] = z₀`
    have hfc : f i * c * (f i)⁻¹ * c⁻¹ = if b i then z₀ else 1 := by
      rcases hZ2 _ (hfix i) with h | h
      · have : b i = false := by
          rw [Bool.eq_false_iff]; intro h'; rw [(hb i).1 h'] at h; exact hz₀1 h
        rw [this, h]; rfl
      · have : b i = true := (hb i).2 h
        rw [this, h]; rfl
    have hfw : f i * w * (f i)⁻¹ * w⁻¹ = if a i then z₀ else 1 := by
      have h1 := comm_uprod E Z hZc hab hf hu hdual a i
      have hzf : z * f i = f i * z := hZc z hz _ (hf i)
      have e : f i * w * (f i)⁻¹ * w⁻¹ = f i * uprod u a * (f i)⁻¹ * (uprod u a)⁻¹ := by
        rw [hw]
        calc f i * (uprod u a * z) * (f i)⁻¹ * (uprod u a * z)⁻¹
            = f i * uprod u a * (z * (f i)⁻¹) * z⁻¹ * (uprod u a)⁻¹ := by group
          _ = _ := by
            rw [show z * (f i)⁻¹ = (f i)⁻¹ * z by
              rw [hZc z hz _ (E.inv_mem (hf i))]]
            group
      rw [e, h1]
    have hcz' : ∀ t : G, (t = 1 ∨ t = z₀) → c * t * c⁻¹ = t := by
      rintro t (rfl | rfl)
      · group
      · rw [hcz]; group
    have hkey : f i * (c * w) * (f i)⁻¹ = c * w * z₀ := by
      have e : f i * (c * w) * (f i)⁻¹ =
          (f i * c * (f i)⁻¹ * c⁻¹) * (c * (f i * w * (f i)⁻¹ * w⁻¹) * c⁻¹) * (c * w) := by group
      rw [e, hfc, hfw, hcz' _ (by split_ifs <;> simp)]
      have hzw : z₀ * (c * w) = c * w * z₀ := by
        rw [← mul_assoc, ← hcz, mul_assoc, hZc z₀ hz₀ w hwE, ← mul_assoc]
      cases ha : a i <;> cases hbi : b i <;> simp_all
    rw [mul_assoc]
    rcases hcov w hwE with h | h
    · exact h
    · have := conj_mem_commutatorSet (g := (f i)⁻¹) h
      rw [← hkey] at this
      simpa [mul_assoc] using this

end CFSG.LeanEval.Ore.Sporadic.Local
