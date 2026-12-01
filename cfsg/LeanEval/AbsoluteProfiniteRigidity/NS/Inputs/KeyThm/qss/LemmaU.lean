module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.Words

/-! # Lemma U (node `kt-qss`)

One twisted-commutator slot on a connected permutation orbit: prescribing all coordinates except
the root `k`, the possible values at `k` contain a translate of the set of twisted commutators
`T_{a',b'}(S,S)`.  -/

@[expose] public section

namespace NikolovSegal.KeyThm.QSS

open scoped Classical

universe u

variable {S : Type u} [Group S] {I : Type u}

/-- The `s`-coordinate of the twisted commutator of the slot `(σ, τ, a, b)`:
`x(s)⁻¹ y(s)⁻¹ a_s(x(σ s)) b_s(y(τ s))`. -/
@[expose] def TSys (σ τ : Equiv.Perm I) (a b : I → MulAut S) (x y : I → S) (s : I) : S :=
  (x s)⁻¹ * (y s)⁻¹ * a s (x (σ s)) * b s (y (τ s))

/-- Adjacency in the Schreier graph of `⟨σ, τ⟩`. -/
@[expose] def Adj (σ τ : Equiv.Perm I) (s t : I) : Prop := t = σ s ∨ s = σ t ∨ t = τ s ∨ s = τ t

/-- `s` lies in the connected component of `k`. -/
@[expose] def Conn (σ τ : Equiv.Perm I) (k s : I) : Prop := Relation.ReflTransGen (Adj σ τ) k s


/-- The word `x(s)⁻¹ y(s)⁻¹ a_s(x(σ s)) b_s(y(τ s))` with variables `(false,s) = x s`,
`(true,s) = y s`. -/
def Lw (σ τ : Equiv.Perm I) (a b : I → MulAut S) (s : I) :
    Word ((Bool × I) ⊕ I) (MulAut S) :=
  [⟨Sum.inl (false, s), true, 1⟩, ⟨Sum.inl (true, s), true, 1⟩,
    ⟨Sum.inl (false, σ s), false, a s⟩, ⟨Sum.inl (true, τ s), false, b s⟩]

theorem ev_Lw {G : Type*} [Group G] [MulDistribMulAction (MulAut S) G]
    (σ τ : Equiv.Perm I) (a b : I → MulAut S) (A : ((Bool × I) ⊕ I) → G) (s : I) :
    Word.ev A (Lw σ τ a b s) = (A (Sum.inl (false, s)))⁻¹ * (A (Sum.inl (true, s)))⁻¹ *
      (a s • A (Sum.inl (false, σ s))) * (b s • A (Sum.inl (true, τ s))) := by
  simp [Word.ev, Letter.ev, Lw, mul_assoc]

theorem cnt_Lw_false (σ τ : Equiv.Perm I) (a b : I → MulAut S) (s : I) (j : Bool × I) :
    (Lw σ τ a b s).cnt (Sum.inl j) false =
      (if j = (false, σ s) then 1 else 0) + (if j = (true, τ s) then 1 else 0) := by
  simp only [Word.cnt, Lw, List.countP_cons, List.countP_nil, decide_eq_true_eq,
    Letter.mk.injEq, Sum.inl.injEq, Sum.inl_injective.eq_iff]
  simp only [and_true, and_false, Bool.true_eq_false, Bool.false_eq_true, if_false, zero_add,
    add_zero, @eq_comm _ _ j, Prod.ext_iff]
  split_ifs <;> omega

theorem cnt_Lw_true (σ τ : Equiv.Perm I) (a b : I → MulAut S) (s : I) (j : Bool × I) :
    (Lw σ τ a b s).cnt (Sum.inl j) true =
      (if j = (false, s) then 1 else 0) + (if j = (true, s) then 1 else 0) := by
  simp only [Word.cnt, Lw, List.countP_cons, List.countP_nil, decide_eq_true_eq,
    Letter.mk.injEq, Sum.inl.injEq, Sum.inl_injective.eq_iff]
  simp only [and_true, and_false, Bool.true_eq_false, Bool.false_eq_true, if_false, zero_add,
    add_zero, @eq_comm _ _ j, Prod.ext_iff]
  split_ifs <;> omega

theorem occ_Lw (σ τ : Equiv.Perm I) (a b : I → MulAut S) (s : I) (j : Bool × I) :
    (Lw σ τ a b s).Occ j ↔
      j = (false, s) ∨ j = (true, s) ∨ j = (false, σ s) ∨ j = (true, τ s) := by
  simp [Word.Occ, Lw, eq_comm]

/-- The value of a word only depends on the names that occur in it. -/
theorem ev_congr {N : Type*} {G : Type*} [Group G] {w : Word N (MulAut S)}
    [MulDistribMulAction (MulAut S) G] {A B : N → G} (h : ∀ l ∈ w, A l.nm = B l.nm) :
    Word.ev A w = Word.ev B w := by
  unfold Word.ev
  congr 1
  apply List.map_congr_left
  intro l hl
  simp [Letter.ev, h l hl]

/-- Reachability in exactly `n` steps. -/
inductive Reach (σ τ : Equiv.Perm I) (k : I) : ℕ → I → Prop
  | zero : Reach σ τ k 0 k
  | succ {n s t} : Reach σ τ k n s → Adj σ τ s t → Reach σ τ k (n + 1) t

theorem Reach.conn {σ τ : Equiv.Perm I} {k : I} {n : ℕ} {s : I} (h : Reach σ τ k n s) :
    Conn σ τ k s := by
  induction h with
  | zero => exact Relation.ReflTransGen.refl
  | succ _ hadj ih => exact ih.tail hadj

theorem exists_reach {σ τ : Equiv.Perm I} {k s : I} (h : Conn σ τ k s) : ∃ n, Reach σ τ k n s := by
  induction h with
  | refl => exact ⟨0, Reach.zero⟩
  | tail _ hadj ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, hn.succ hadj⟩

theorem Conn.adj {σ τ : Equiv.Perm I} {k s t : I} (h : Conn σ τ k s) (hadj : Adj σ τ s t) :
    Conn σ τ k t := h.tail hadj

/-- **Lemma U.**  For a slot `(σ, τ, a, b)` and a root `k`: for any prescribed values `p` away
from `k`, the values at `k` of the solutions contain a translate of the twisted commutators
`T_{a',b'}(S,S)` (for some `a', b', W` depending on `p`). -/
theorem lemmaU [Fintype I] [DecidableEq I] (σ τ : Equiv.Perm I) (a b : I → MulAut S) (k : I)
    (p : I → S) :
    ∃ (a' b' : MulAut S) (W : S), ∀ ξ η : S, ∃ x y : I → S,
      (∀ s, Conn σ τ k s → s ≠ k → TSys σ τ a b x y s = p s) ∧
        TSys σ τ a b x y k = twistComm a' b' ξ η * W := by
  classical
  -- the component `V` of `k`
  set V : Finset I := Finset.univ.filter (fun s => Conn σ τ k s) with hV
  have hmem : ∀ s, s ∈ V ↔ Conn σ τ k s := by intro s; simp [hV]
  have hkV : k ∈ V := (hmem k).2 Relation.ReflTransGen.refl
  have hσ : ∀ t, (∑ s ∈ V, if t = σ s then 1 else 0) = if t ∈ V then 1 else 0 := by
    intro t
    simp_rw [← Equiv.symm_apply_eq]
    rw [Finset.sum_ite_eq]
    have : σ.symm t ∈ V ↔ t ∈ V := by
      rw [hmem, hmem]
      constructor
      · intro h; exact h.tail (Or.inl (by simp))
      · intro h; exact h.tail (Or.inr (by simp))
    simp only [this]
  have hτ : ∀ t, (∑ s ∈ V, if t = τ s then 1 else 0) = if t ∈ V then 1 else 0 := by
    intro t
    simp_rw [← Equiv.symm_apply_eq]
    rw [Finset.sum_ite_eq]
    have : τ.symm t ∈ V ↔ t ∈ V := by
      rw [hmem, hmem]
      constructor
      · intro h; exact h.tail (Or.inr (Or.inr (Or.inl (by simp))))
      · intro h; exact h.tail (Or.inr (Or.inr (Or.inr (by simp))))
    simp only [this]
  have hid : ∀ t, (∑ s ∈ V, if t = s then 1 else 0) = if t ∈ V then 1 else 0 := by
    intro t; rw [Finset.sum_ite_eq]
  have hbal : BalancedFam V (Lw σ τ a b) := by
    rintro ⟨c, t⟩
    simp only [cnt_Lw_false, cnt_Lw_true, Finset.sum_add_distrib]
    cases c <;> simp [hσ, hτ, hid] <;> split_ifs <;> simp
  -- depth function
  have hex : ∀ s, Conn σ τ k s → ∃ n, Reach σ τ k n s := fun s h => exists_reach h
  let d : I → ℕ := fun s => if h : Conn σ τ k s then Nat.find (hex s h) else 0
  have hd : ∀ s ∈ V, s ≠ k → ∃ s' ∈ V, d s' < d s ∧ ∃ j, (Lw σ τ a b s).Occ j ∧
      (Lw σ τ a b s').Occ j := by
    intro s hs hsk
    have hc : Conn σ τ k s := (hmem s).1 hs
    have hds : d s = Nat.find (hex s hc) := by simp only [d, dif_pos hc]
    have hspec := Nat.find_spec (hex s hc)
    rcases hn : Nat.find (hex s hc) with _ | m
    · rw [hn] at hspec
      cases hspec
      exact absurd rfl hsk
    · rw [hn] at hspec
      cases hspec with
      | succ hr hadj =>
        rename_i s'
        have hc' : Conn σ τ k s' := hr.conn
        refine ⟨s', (hmem s').2 hc', ?_, ?_⟩
        · have : d s' = Nat.find (hex s' hc') := by simp only [d, dif_pos hc']
          rw [this, hds, hn]
          exact Nat.lt_succ_of_le (Nat.find_min' _ hr)
        · rcases hadj with h | h | h | h
          · exact ⟨(false, s), (occ_Lw ..).2 (Or.inl rfl), (occ_Lw ..).2 (Or.inr (Or.inr (Or.inl (by simp [h]))))⟩
          · exact ⟨(false, s'), (occ_Lw ..).2 (Or.inr (Or.inr (Or.inl (by simp [h])))), (occ_Lw ..).2 (Or.inl rfl)⟩
          · exact ⟨(true, s), (occ_Lw ..).2 (Or.inr (Or.inl rfl)), (occ_Lw ..).2 (Or.inr (Or.inr (Or.inr (by simp [h]))))⟩
          · exact ⟨(true, s'), (occ_Lw ..).2 (Or.inr (Or.inr (Or.inr (by simp [h])))), (occ_Lw ..).2 (Or.inr (Or.inl rfl))⟩
  obtain ⟨R, hRed, hRbal, hRpar, -⟩ := exists_rootWord.{u, u, u, u} (Θ := MulAut S) V (Lw σ τ a b) k hkV
    (fun s _ l hl => by
      simp only [Lw, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩) hbal d hd
  -- crossing
  obtain ⟨G₁, hG₁, ξ₀, η₀, z, hz, hord, hcomm⟩ := exists_heis.{u}
  letI : MulDistribMulAction (MulAut S) G₁ :=
    MulDistribMulAction.compHom G₁ (1 : MulAut S →* MulAut G₁)
  have hcross : R.Crossing := by
    refine crossing_of_central V (Lw σ τ a b) k hkV R hRed hRbal hRpar G₁ ?_
      (fun j => if j.1 then η₀ else ξ₀) z hz hord ?_
    · intro θ g; rfl
    · intro s _
      rw [ev_Lw]
      have h1 : ∀ (θ : MulAut S) (g : G₁), θ • g = g := fun _ _ => rfl
      simp only [h1, Sum.elim_inl, Bool.false_eq_true, if_false, if_true]
      simpa [mul_assoc] using hcomm
  obtain ⟨u, v, -, -, -, hext⟩ := extract_twisted R hRbal hcross
  obtain ⟨a', b', W, hW⟩ := hext p (fun _ => 1)
  refine ⟨a', b', W, fun ξ η => ?_⟩
  obtain ⟨f', -, hf'⟩ := hW ξ η
  obtain ⟨⟨w, hwocc, hwsol⟩, hall⟩ := hRed S p f'
  have hsol : ∀ s ∈ V, s ≠ k → TSys σ τ a b (fun s => w (false, s)) (fun s => w (true, s)) s = p s := by
    intro s hs hsk
    have := hwsol s hs hsk
    rw [ev_Lw] at this
    simpa [TSys] using this
  have hk' := hall w hwsol
  have hcongr : Word.ev (Sum.elim w p) R = Word.ev (Sum.elim f' p) R := by
    apply ev_congr
    intro l hl
    rcases hn : l.nm with j | t
    · simp only [Sum.elim_inl]
      exact hwocc j ⟨l, hl, hn⟩
    · simp
  refine ⟨fun s => w (false, s), fun s => w (true, s), ?_, ?_⟩
  · intro s hs hsk
    exact hsol s ((hmem s).2 hs) hsk
  · have := hk'
    rw [ev_Lw, hcongr, hf'] at this
    simpa [TSys] using this

end NikolovSegal.KeyThm.QSS
