module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.Solvability
public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.Local
public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.Norm
public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.Squarefree
public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.PID
public import LeanEval.AbsoluteProfiniteRigidity.Eisenstein

/-!
# HAS H7: descent

Blueprint node HAS (step H7). Main result: `descent`, a strong induction on `N a + N b` reducing a locally solvable pair of squarefree elements to a global solution. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Example 4.12 (Hasse principle input).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IsDedekindDomain

/-- Local solvability of `(a,b)` at every finite place. -/
def LocSolv (a b : 𝓞) : Prop :=
  ∀ v : HeightOneSpectrum 𝓞, Solv (algebraMap KK (HeightOneSpectrum.adicCompletion KK v) (a : KK))
    (algebraMap KK (HeightOneSpectrum.adicCompletion KK v) (b : KK))

/-- Units of `ℤ[ω]` are `±` squares (units are `±ω^k`, and `ω = (ω²)²`, `ω² = ω²`). -/
theorem unit_sq_or_neg_sq (u : 𝓞) (hu : IsUnit u) : IsSquare u ∨ IsSquare (-u) := by
  obtain ⟨ω, hω, huniq⟩ := AbsoluteProfiniteRigidity.Submission.exists_omega
  have hω3 : ω * ω * ω = 1 := by linear_combination (ω - 1) * hω
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨⟨a, b⟩, hab, -⟩ := huniq u
  obtain ⟨⟨c, d⟩, hcd, -⟩ := huniq v
  simp only at hab hcd
  have key : (1 : 𝓞) = ((a * c - b * d : ℤ) : 𝓞) + ((a * d + b * c - b * d : ℤ) : 𝓞) * ω := by
    have h1 : (a + b * ω) * (c + d * ω) = (1 : 𝓞) := by rw [← hab, ← hcd]; exact hv
    push_cast
    linear_combination -h1 + (b * d : 𝓞) * hω
  have huq := (huniq 1).unique (y₁ := (a * c - b * d, a * d + b * c - b * d)) (y₂ := (1, 0))
    key (by simp)
  simp only [Prod.mk.injEq] at huq
  obtain ⟨e1, e2⟩ := huq
  have hN : (a ^ 2 - a * b + b ^ 2) * (c ^ 2 - c * d + d ^ 2) = 1 := by
    linear_combination (a * c - b * d + 1) * e1 + (-(a * c - b * d) + (a * d + b * c - b * d)) * e2
  have hnn : 0 ≤ a ^ 2 - a * b + b ^ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
  have hN1 : a ^ 2 - a * b + b ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hN with h | h
    · exact h
    · omega
  have hb : b ≤ 1 ∧ -1 ≤ b := by constructor <;> nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  have ha2 : a ≤ 1 ∧ -1 ≤ a := by constructor <;> nlinarith [sq_nonneg (2 * b - a), sq_nonneg a]
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨ha1, ha2⟩ := ha2
  have hsq : IsSquare ω := ⟨ω * ω, by linear_combination (-ω) * hω3⟩
  have hsq2 : IsSquare (ω * ω) := ⟨ω, rfl⟩
  have hsq1 : IsSquare (1 : 𝓞) := ⟨1, by ring⟩
  subst hab
  interval_cases a <;> interval_cases b <;> simp at hN1
  · -- (-1,-1): u = -1 - ω = ω²
    left; exact ⟨ω, by push_cast; linear_combination -hω⟩
  · -- (-1,0): u = -1
    right; exact ⟨1, by push_cast; ring⟩
  · -- (0,-1): u = -ω
    right; simpa using hsq
  · -- (0,1): u = ω
    left; simpa using hsq
  · left; exact ⟨1, by push_cast; ring⟩
  · right; exact ⟨ω, by push_cast; linear_combination -hω⟩

/-- Base case: any two units of `ℤ[ω]` give a solvable conic over `KK` (units mod squares are
`±1`; `-1 = ω + ω²` with `ω = (ω²)²`, `ω² = ω²`). -/
theorem solv_units (a b : 𝓞) (ha : IsUnit a) (hb : IsUnit b) : Solv (a : KK) (b : KK) := by
  have hsq : ∀ (c : 𝓞) (e : KK), (c : KK) = e * e → ∀ y : KK, Solv (c : KK) y :=
    fun c e h y => ⟨1, 0, e, Or.inl one_ne_zero, by rw [h]; ring⟩
  rcases unit_sq_or_neg_sq a ha with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hsq a s (by rw [hs]; push_cast; ring) _
  rcases unit_sq_or_neg_sq b hb with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact (solv_comm _ _).2 (hsq b r (by rw [hr]; push_cast; ring) _)
  obtain ⟨ω, hω, -⟩ := exists_omega
  have hω' : (ω : KK) ^ 2 + ω + 1 = 0 := by exact_mod_cast congrArg (fun y : 𝓞 => (y : KK)) hω
  have hs0 : (s : KK) ≠ 0 := by
    rintro h; apply ha.ne_zero
    have : a = -(s * s) := by linear_combination (-1 : 𝓞) * hs
    rw [this]; have : s = 0 := by exact_mod_cast h
    simp [this]
  have hr0 : (r : KK) ≠ 0 := by
    rintro h; apply hb.ne_zero
    have : b = -(r * r) := by linear_combination (-1 : 𝓞) * hr
    rw [this]; have : r = 0 := by exact_mod_cast h
    simp [this]
  have ha' : (a : KK) = -((s : KK) * s) := by
    have : a = -(s * s) := by linear_combination (-1 : 𝓞) * hs
    rw [this]; push_cast; ring
  have hb' : (b : KK) = -((r : KK) * r) := by
    have : b = -(r * r) := by linear_combination (-1 : 𝓞) * hr
    rw [this]; push_cast; ring
  refine ⟨(ω : KK) ^ 2 / s, (ω : KK) / r, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
  rw [ha', hb']
  field_simp
  linear_combination (-1 - (ω : KK) * ((ω : KK) - 1)) * hω'

/-- Square-free decomposition inside `𝓞` (needs `UniqueFactorizationMonoid 𝓞`, i.e. class number 1;
`exists_sq_mul_squarefree`). -/
theorem exists_sqfree_int (t : 𝓞) (ht : t ≠ 0) :
    ∃ t' s : 𝓞, t' ≠ 0 ∧ Squarefree t' ∧ t = t' * s ^ 2 := by
  obtain ⟨e, d, hed, hd⟩ := exists_sq_mul_squarefree t
  refine ⟨d, e, ?_, hd, by rw [← hed]; ring⟩
  rintro rfl
  exact ht (by rw [← hed]; ring)

/-- Chain step: if `b·(t' s²) = x² - a`, then solvability of `(a, b)` is equivalent to that of `(a, t')`. -/
theorem solv_chain {L : Type*} [Field L] (a b t' s x : L) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht' : t' ≠ 0) (hs : s ≠ 0) (h : b * (t' * s ^ 2) = x ^ 2 - a) :
    Solv a b ↔ Solv a t' := by
  rw [solv_congr_norm a b (t' * s ^ 2) ha hb (mul_ne_zero ht' (pow_ne_zero 2 hs))
    ⟨x, 1, by rw [h]; ring⟩]
  exact solv_mul_sq a t' s hs

/-- One descent step (H4+H5+H6+H2). For squarefree `a, b`, `N a ≤ N b`, `b` a nonunit and local
solvability: either `a` is a square in `𝓞`, or there is squarefree `t'` with `N t' < N b`,
`(a,t')` locally solvable everywhere, and `(a,t')` globally solvable ⇒ `(a,b)` globally solvable. -/
theorem descent_step (a b : 𝓞) (ha : a ≠ 0) (hb : b ≠ 0) (ha' : Squarefree a)
    (hb' : Squarefree b) (hab : nrm a ≤ nrm b) (hnu : ¬ IsUnit b) (hloc : LocSolv a b) :
    IsSquare a ∨ ∃ t' : 𝓞, t' ≠ 0 ∧ Squarefree t' ∧ nrm t' < nrm b ∧ LocSolv a t' ∧
      (Solv (a : KK) (t' : KK) → Solv (a : KK) (b : KK)) := by
  obtain ⟨x₀, hx₀⟩ := exists_sq_cong a b hb hb' (fun p hp => local_square_mod a b ha hb hb' p hp (hloc p))
  obtain ⟨x₁, hx₁, hx₁n⟩ := exists_small_rep b x₀ hb
  have hdvd : b ∣ x₁ ^ 2 - a := by
    have : x₁ ^ 2 - a = (x₀ ^ 2 - a) - (x₀ - x₁) * (x₀ + x₁) := by ring
    rw [this]
    exact dvd_sub hx₀ (dvd_mul_of_dvd_left hx₁ _)
  obtain ⟨t, ht⟩ := hdvd
  by_cases ht0 : t = 0
  · left
    refine ⟨x₁, ?_⟩
    rw [ht0, mul_zero] at ht
    linear_combination -ht
  right
  have hlt := nrm_quot_lt a b x₁ t hb hnu hab hx₁n ht.symm
  obtain ⟨t', s, ht'0, ht'1, hts⟩ := exists_sqfree_int t ht0
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply ht0; rw [hts]; ring
  have hnr : nrm t' ≤ nrm t := by
    have : nrm t = nrm t' * nrm s ^ 2 := by
      simp only [nrm, hts, map_mul, map_pow, Int.natAbs_mul, Int.natAbs_pow]
    rw [this]
    exact Nat.le_mul_of_pos_right _ (pow_pos (nrm_pos hs0) 2)
  have heq : b * (t' * s ^ 2) = x₁ ^ 2 - a := by rw [← hts]; exact ht.symm
  have hcast : ∀ y : 𝓞, y ≠ 0 → (y : KK) ≠ 0 := fun y hy h => hy (by exact_mod_cast h)
  refine ⟨t', ht'0, ht'1, lt_of_le_of_lt hnr hlt, ?_, ?_⟩
  · intro v
    have key := congrArg (fun y : 𝓞 =>
      algebraMap KK (HeightOneSpectrum.adicCompletion KK v) (y : KK)) heq
    push_cast at key
    have hn : ∀ y : 𝓞, y ≠ 0 →
        algebraMap KK (HeightOneSpectrum.adicCompletion KK v) (y : KK) ≠ 0 :=
      fun y hy => (map_ne_zero _).2 (hcast y hy)
    exact (solv_chain _ _ _ _ _ (hn a ha) (hn b hb) (hn t' ht'0) (hn s hs0) key).1 (hloc v)
  · intro h
    have key : (b : KK) * ((t' : KK) * (s : KK) ^ 2) = (x₁ : KK) ^ 2 - (a : KK) := by
      exact_mod_cast congrArg (fun y : 𝓞 => (y : KK)) heq
    exact (solv_chain _ _ _ _ _ (hcast a ha) (hcast b hb) (hcast t' ht'0) (hcast s hs0) key).2 h

/-- Local solvability of `(a, b)` is symmetric in `a` and `b`. -/
theorem LocSolv.comm {a b : 𝓞} (h : LocSolv a b) : LocSolv b a := fun v => (solv_comm _ _).1 (h v)

/-- H7: strong induction on `N a + N b` (swap `a,b` as needed). -/
theorem descent (n : ℕ) : ∀ a b : 𝓞, a ≠ 0 → b ≠ 0 → Squarefree a → Squarefree b →
    nrm a + nrm b ≤ n → LocSolv a b → Solv (a : KK) (b : KK) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ a b : 𝓞, a ≠ 0 → b ≠ 0 → Squarefree a → Squarefree b →
        nrm a + nrm b ≤ n → nrm a ≤ nrm b → LocSolv a b → Solv (a : KK) (b : KK) := by
      intro a b ha hb ha' hb' hn hab hloc
      by_cases hbu : IsUnit b
      · have h1 : nrm b = 1 := (nrm_eq_one_iff b).2 hbu
        have h2 : nrm a = 1 := le_antisymm (h1 ▸ hab) (nrm_pos ha)
        exact solv_units a b ((nrm_eq_one_iff a).1 h2) hbu
      · rcases descent_step a b ha hb ha' hb' hab hbu hloc with ⟨c, hc⟩ | ⟨t, ht0, ht1, hlt, hl, hs⟩
        · exact ⟨1, 0, (c : KK), Or.inl one_ne_zero, by rw [hc]; push_cast; ring⟩
        · apply hs
          exact ih (nrm a + nrm t) (by omega) a t ha ht0 ha' ht1 le_rfl hl
    intro a b ha hb ha' hb' hn hloc
    rcases le_total (nrm a) (nrm b) with h | h
    · exact key a b ha hb ha' hb' hn h hloc
    · exact (solv_comm _ _).2 (key b a hb ha hb' ha' (by omega) h hloc.comm)

end AbsoluteProfiniteRigidity.Submission.D1
