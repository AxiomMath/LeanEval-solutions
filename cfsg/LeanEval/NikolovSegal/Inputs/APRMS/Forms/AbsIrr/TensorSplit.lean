module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.Defs
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.AbsIrrSpanTop
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.TensorSplitAux
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.TensorSplitBinary
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.TensorSplitGlue
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.TensorSplitSmall

/-! # Absolutely irreducible subgroups: `tensor_split` (`BLUEPRINT-AbsIrr.md`; split from `CaseB.lean`) -/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- Two bijective finite types give a (trivially) similar pair of trivial subgroups. -/
theorem sim_bot_bot {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    Sim (⊥ : Subgroup (GL ι F)) (⊥ : Subgroup (GL κ F)) := by
  refine ⟨Matrix.of fun k i => if e i = k then 1 else 0,
    Matrix.of fun i k => if e i = k then 1 else 0, ?_, ?_, ?_⟩
  · ext k k'
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have := Equiv.sum_comp e (fun x : κ => if x = k' then (if x = k then (1 : F) else 0) else 0)
    simp only [mul_ite, mul_one, mul_zero]
    rw [this]
    by_cases h : k = k'
    · subst h; simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro x _
      by_cases h1 : x = k'
      · rw [if_pos h1, if_neg (fun hx => h (hx.symm.trans h1))]
      · rw [if_neg h1]
  · ext i i'
    simp [Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq]
  · rw [Subgroup.map_bot]

/-- Induction on `k` for `tensor_split`, with `SpanTop` (Burnside form of absolute
irreducibility) as the hypothesis. -/
theorem tensor_split_aux [Finite F] : ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Fin k → Subgroup (GL ι F)), (∀ i, IsQuasisimpleSub (Q i)) →
    (∀ i j, i ≠ j → ∀ a ∈ Q i, ∀ b ∈ Q j, a * b = b * a) → SpanTop (⨆ i, Q i) →
    ∃ (n : Fin k → ℕ) (Q' : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n i)) F)),
      (∀ i, 2 ≤ n i) ∧ (∀ i, Q' i ∈ QS F (n i)) ∧ Sim (⨆ i, Q i) (tensorSub n Q') := by
  intro k
  induction k with
  | zero =>
    intro ι _ _ _ Q _ _ hspan
    have hbot : (⨆ i, Q i) = ⊥ := by simp
    rw [hbot] at hspan ⊢
    haveI := subsingleton_of_spanTop_bot hspan
    haveI : Unique ι := uniqueOfSubsingleton (Classical.arbitrary ι)
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    have hts : tensorSub (F := F) (fun i : Fin 0 => i.elim0) (fun i => i.elim0) = (⊥ : Subgroup _) := by
      unfold tensorSub
      convert Subgroup.closure_empty
      first | (ext g; simp) | simp
    rw [hts]
    exact sim_bot_bot (Equiv.ofUnique ι _)
  | succ k ih =>
    intro ι _ _ _ Q hQ hc hspan
    have hsup : (⨆ i, Q i) = Q 0 ⊔ ⨆ i : Fin k, Q i.succ :=
      le_antisymm
        (iSup_le fun i => Fin.cases le_sup_left
          (fun j => le_sup_of_le_right (le_iSup (fun j : Fin k => Q j.succ) j)) i)
        (sup_le (le_iSup Q 0) (iSup_le fun j => le_iSup Q j.succ))
    have hcAB : ∀ a ∈ Q 0, ∀ b ∈ ⨆ i : Fin k, Q i.succ, a * b = b * a := by
      intro a ha b hb
      have : (⨆ i : Fin k, Q i.succ) ≤ Subgroup.centralizer {a} :=
        iSup_le fun j x hx => by
          rw [Subgroup.mem_centralizer_iff]
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          subst hz
          exact hc 0 j.succ (Fin.succ_ne_zero j).symm z ha x hx
      exact (Subgroup.mem_centralizer_iff.1 (this hb)) a rfl
    obtain ⟨a, b, A₀, B₀, P, Qm, h1, h2, hA0, hB0, hAeq, hBeq⟩ :=
      tensor_split_binary (Q 0) (⨆ i : Fin k, Q i.succ) hcAB (hsup ▸ hspan)
    haveI : Nonempty (Fin a × Fin b) := nonempty_of_left_inv h2
    haveI : Nonempty (Fin a) := ⟨(Classical.arbitrary (Fin a × Fin b)).1⟩
    haveI : Nonempty (Fin b) := ⟨(Classical.arbitrary (Fin a × Fin b)).2⟩
    set T := simHom P Qm h1 h2 with hT
    have hTinj : Function.Injective T := simHom_injective P Qm h1 h2
    set Ψ : GL (Fin b) F →* GL ι F := T.comp (kronRight (Fin a) (Fin b) F) with hΨ
    have hΨinj : Function.Injective Ψ := hTinj.comp kronRight_injective
    have hΨB : (⨆ i : Fin k, Q i.succ) = B₀.map Ψ := by
      rw [hBeq, hΨ, Subgroup.map_map]
    set Q'' : Fin k → Subgroup (GL (Fin b) F) := fun i => (Q i.succ).comap Ψ with hQ''
    have hmap : ∀ i, (Q'' i).map Ψ = Q i.succ := fun i => by
      apply Subgroup.map_comap_eq_self
      calc Q i.succ ≤ ⨆ i : Fin k, Q i.succ := le_iSup (fun j : Fin k => Q j.succ) i
        _ ≤ Ψ.range := by rw [hΨB]; exact Subgroup.map_le_range _ _
    have hQ''q : ∀ i, IsQuasisimpleSub (Q'' i) := fun i => by
      rw [← isQuasisimpleSub_map_iff hΨinj, hmap]; exact hQ i.succ
    have hc'' : ∀ i j, i ≠ j → ∀ x ∈ Q'' i, ∀ y ∈ Q'' j, x * y = y * x := by
      intro i j hij x hx y hy
      apply hΨinj
      rw [map_mul, map_mul]
      exact hc i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) _ hx _ hy
    have hsupQ'' : (⨆ i, Q'' i) = B₀ := by
      apply Subgroup.map_injective hΨinj
      rw [Subgroup.map_iSup, ← hΨB]
      exact iSup_congr hmap
    have hspan'' : SpanTop (⨆ i, Q'' i) := by rw [hsupQ'']; exact hB0
    obtain ⟨n', Q''', hn', hQS', hsim'⟩ := ih Q'' hQ''q hc'' hspan''
    rw [hsupQ''] at hsim'
    -- the `A` side
    have hAq : IsQuasisimpleSub A₀ := by
      have h0 := hQ 0
      rw [hAeq, Subgroup.map_map] at h0
      have hinj : Function.Injective (T.comp (kronLeft (Fin a) (Fin b) F)) :=
        hTinj.comp kronLeft_injective
      rwa [isQuasisimpleSub_map_iff hinj] at h0
    obtain ⟨Q0, hQ0, hQ0S, ha2⟩ := exists_sl_of_quasisimple A₀ hAq hA0
    have hsim := sim_cons n' Q0 Q''' B₀ hsim'
    refine ⟨Fin.cons a n', Fin.cons (α := fun i => Subgroup (Matrix.SpecialLinearGroup
      (Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) i)) F)) Q0 Q''', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha2
      · exact hn' j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hQ0S
      · exact hQS' j
    · refine sim_trans P Qm h1 h2 ?_ hsim
      rw [hsup, hAeq, hBeq, ← hQ0, Subgroup.map_sup]

/-- **Node 9 (B3+B4; Kleidman–Liebeck 4.4, Aschbacher 1984 §5, F-rational form).**  If `D` is
generated by pairwise commuting quasisimple subgroups `Q_i` and is absolutely irreducible, then
there are `n_i ≥ 2` with `∏ n_i = |ι|` and quasisimple absolutely irreducible
`Q̄_i ≤ SL_{n_i}(F)` such that `D` is `GL`-conjugate to `⊗ Q̄_i`.  Proof by induction on `k`
using the binary lemma (`tensor_split_binary`): commuting `A, B` with `AB` abs. irreducible give
`M_n(F) = 𝒜 ⊗ ℬ` with `𝒜 = span A` central simple over the finite field `F`, hence
`𝒜 ≅ M_a(F)`.  (`[Nonempty ι]` is needed: for `ι = ∅`, `k = 0` the statement is false.) -/
theorem tensor_split [Finite F] [Nonempty ι] (k : ℕ) (Q : Fin k → Subgroup (GL ι F))
    (hQ : ∀ i, IsQuasisimpleSub (Q i))
    (hc : ∀ i j, i ≠ j → ∀ a ∈ Q i, ∀ b ∈ Q j, a * b = b * a)
    (hI : IsIrred (⨆ i, Q i)) (hS : IsScalarCommutant (⨆ i, Q i)) :
    ∃ (n : Fin k → ℕ) (Q' : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n i)) F)),
      (∀ i, 2 ≤ n i) ∧ (∀ i, Q' i ∈ QS F (n i)) ∧ IsTensorOf (⨆ i, Q i) n Q' := by
  obtain ⟨n, Q', h2, hQS, hsim⟩ := tensor_split_aux k Q hQ hc (absIrr_span_top _ hI hS)
  exact ⟨n, Q', h2, hQS, sim_isTensorOf _ n Q' hsim⟩

end NikolovSegal.MS.Forms.AbsIrr
