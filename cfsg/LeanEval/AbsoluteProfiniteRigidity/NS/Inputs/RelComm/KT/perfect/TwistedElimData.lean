module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedTheta

/-! # Static data of the elimination (NS12 proof of Prop `thm`: `δ`, `C`, `K`, `i(j)`, Lemma `L2`)

`ElimData σ a r t` packages: the cycle representatives `δ j s` (rank-minimal element of the
`σⱼ`-cycle of `s`), the choice `ι s` of an index `i(s)` with `s` a non-representative of
`σ_{ι s}` (`s ≠ t`), and, for every representative `d`, the explicit formula (Lemma `L2`) of
the derivative `D(d)` as a word in `y(d)` and the derivatives at the other points of the cycle. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

variable {S : Type u} [Group S] {I : Type u} [Fintype I] [DecidableEq I]

/-- The list of points `σ^{m-1} s, …, σ s, s` (in this order). -/
def cyclePath (σ : Equiv.Perm I) : ℕ → I → List I
  | 0, _ => []
  | m + 1, s => cyclePath σ m (σ s) ++ [s]

/-- Membership in `cyclePath`. -/
theorem mem_cyclePath (σ : Equiv.Perm I) : ∀ (m : ℕ) (s k : I),
    k ∈ cyclePath σ m s ↔ ∃ i < m, (σ ^ i) s = k
  | 0, s, k => by simp [cyclePath]
  | m + 1, s, k => by
    rw [cyclePath, List.mem_append, mem_cyclePath σ m (σ s) k]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i + 1, by omega, by rw [pow_succ]; exact h⟩
      · exact ⟨0, by omega, by simp at h; simp [h]⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => right; simp at h ⊢; exact h.symm
      | succ i => left; exact ⟨i, by omega, by rw [pow_succ] at h; exact h⟩

/-- `cyclePath` is nodup when the orbit points are distinct. -/
theorem nodup_cyclePath (σ : Equiv.Perm I) : ∀ (m : ℕ) (s : I),
    (∀ i < m, ∀ j < m, (σ ^ i) s = (σ ^ j) s → i = j) → (cyclePath σ m s).Nodup
  | 0, s, _ => by simp [cyclePath]
  | m + 1, s, h => by
    rw [cyclePath, List.nodup_append]
    refine ⟨nodup_cyclePath σ m (σ s) fun i hi j hj hij => ?_, by simp, ?_⟩
    · have := h (i + 1) (by omega) (j + 1) (by omega)
        (by rw [pow_succ, pow_succ]; exact hij)
      omega
    · intro k hk k' hk' hkk
      simp only [List.mem_singleton] at hk'
      subst hk'
      obtain ⟨i, hi, hik⟩ := (mem_cyclePath σ m _ k).1 hk
      have := h (i + 1) (by omega) 0 (by omega)
        (by rw [pow_succ, Equiv.Perm.mul_apply, pow_zero, hik]; exact hkk)
      omega

/-- Unrolling `y s = a_s (y (σ s)) D(s)⁻¹` along `m` steps. -/
theorem exists_cycle_unroll (σ : Equiv.Perm I) (a : I → MulAut S) : ∀ (m : ℕ) (s : I),
    ∃ (θ : MulAut S) (ks : List (I × MulAut S)), ks.map Prod.fst = cyclePath σ m s ∧
      ∀ y : I → S, y s = θ (y ((σ ^ m) s)) *
        (ks.map fun p => (p.2 ((y p.1)⁻¹ * a p.1 (y (σ p.1))))⁻¹).prod
  | 0, s => ⟨1, [], by simp [cyclePath], fun y => by simp⟩
  | m + 1, s => by
    obtain ⟨θ', ks', hks', hy⟩ := exists_cycle_unroll σ a m (σ s)
    refine ⟨a s * θ', ks'.map (fun p => (p.1, a s * p.2)) ++ [(s, 1)], ?_, fun y => ?_⟩
    · simp [cyclePath, ← hks', Function.comp_def]
    · have h1 := hy y
      have e : y s = a s (y (σ s)) * ((y s)⁻¹ * a s (y (σ s)))⁻¹ := by group
      rw [pow_succ, Equiv.Perm.mul_apply, List.map_append, List.prod_append, List.map_map]
      have key : (ks'.map ((fun p : I × MulAut S =>
          (p.2 ((y p.1)⁻¹ * a p.1 (y (σ p.1))))⁻¹) ∘ fun p => (p.1, a s * p.2))) =
          ks'.map (fun p => a s ((p.2 ((y p.1)⁻¹ * a p.1 (y (σ p.1))))⁻¹)) := by
        refine List.map_congr_left fun p _ => ?_
        simp [map_inv]
      have key2 : (ks'.map (fun p => a s ((p.2 ((y p.1)⁻¹ * a p.1 (y (σ p.1))))⁻¹))).prod =
          a s ((ks'.map fun p => (p.2 ((y p.1)⁻¹ * a p.1 (y (σ p.1))))⁻¹).prod) := by
        rw [map_list_prod, List.map_map]; rfl
      have hs : (List.map (fun p : I × MulAut S =>
          (p.2 ((y p.1)⁻¹ * a p.1 (y (σ p.1))))⁻¹) [(s, 1)]).prod =
          ((y s)⁻¹ * a s (y (σ s)))⁻¹ := by simp
      rw [key, key2, hs, MulAut.mul_apply, ← mul_assoc, ← map_mul, ← h1]
      exact e

/-- **Lemma `L2`, explicit form.**  For `d` a representative of its `σ`-cycle, the derivative
`D(d) = y(d)⁻¹ a_d(y(σ d))` equals `y(d)⁻¹ θ(y(d)) ∏ₖ θₖ(D(k))⁻¹` where `k` runs through the
other points of the cycle of `d` (each exactly once, in a fixed order) and `D(k) = y(k)⁻¹ a_k(y(σ k))`.
The data `θ, θₖ ∈ MulAut S` do not depend on `y`. -/
theorem cycle_word (σ : Equiv.Perm I) (a : I → MulAut S) (δ : I → I)
    (h1 : ∀ s, σ.SameCycle s (δ s)) (h2 : ∀ s, δ (σ s) = δ s) (d : I) (hd : δ d = d) :
    ∃ (θ : MulAut S) (ks : List (I × MulAut S)), (ks.map Prod.fst).Nodup ∧
      (∀ k, k ∈ ks.map Prod.fst ↔ δ k = d ∧ k ≠ d) ∧
      ∀ y : I → S, (y d)⁻¹ * a d (y (σ d)) = (y d)⁻¹ * θ (y d) *
        (ks.map fun p => (p.2 ((y p.1)⁻¹ * a p.1 (y (σ p.1))))⁻¹).prod := by
  have hδ : ∀ j x, δ ((σ ^ j) x) = δ x := by
    intro j; induction j with
    | zero => simp
    | succ j ih => intro x; rw [pow_succ, Equiv.Perm.mul_apply, ih, h2]
  set p := Function.minimalPeriod σ d with hp
  have hper : Function.IsPeriodicPt σ (orderOf σ) d := by
    show σ^[orderOf σ] d = d
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  have hppos : 0 < p := hper.minimalPeriod_pos (orderOf_pos σ)
  have hpow : (σ ^ p) d = d := by
    have := Function.iterate_minimalPeriod (f := σ) (x := d)
    rwa [Equiv.Perm.iterate_eq_pow] at this
  have hinj : ∀ i < p, ∀ j < p, (σ ^ i) d = (σ ^ j) d → i = j := by
    intro i hi j hj hij
    have := Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := d)
    simp only [Equiv.Perm.iterate_eq_pow] at this
    exact this hi hj hij
  obtain ⟨θ0, ks0, hks0, hy⟩ := exists_cycle_unroll σ a (p - 1) (σ d)
  have hσm : (σ ^ (p - 1)) (σ d) = d := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hppos]; exact hpow
  have hsh : ∀ i, (σ ^ i) (σ d) = (σ ^ (i + 1)) d := fun i => by rw [pow_succ]; rfl
  refine ⟨a d * θ0, ks0.map (fun p => (p.1, a d * p.2)), ?_, ?_, fun y => ?_⟩
  · simp only [List.map_map, Function.comp_def]
    have : ks0.map (fun x => x.1) = cyclePath σ (p - 1) (σ d) := hks0
    rw [this]
    refine nodup_cyclePath σ _ _ fun i hi j hj hij => ?_
    rw [hsh, hsh] at hij
    have := hinj (i + 1) (by omega) (j + 1) (by omega) hij
    omega
  · intro k
    simp only [List.map_map, Function.comp_def]
    have : ks0.map (fun x => x.1) = cyclePath σ (p - 1) (σ d) := hks0
    rw [this, mem_cyclePath]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hsh]
      refine ⟨by rw [hδ, hd], fun h => ?_⟩
      have := hinj (i + 1) (by omega) 0 (by omega) (by simpa using h)
      omega
    · rintro ⟨hk, hkd⟩
      have hs : σ.SameCycle d k := by
        have := h1 k
        rw [hk] at this
        exact this.symm
      obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
      have hmod : (σ ^ (n % p)) d = k := by
        have := (Function.isPeriodicPt_minimalPeriod σ d).iterate_mod_apply n
        simp only [Equiv.Perm.iterate_eq_pow] at this
        rw [this]; exact hn
      have hlt : n % p < p := Nat.mod_lt _ hppos
      have h0 : n % p ≠ 0 := fun h => hkd (by rw [← hmod, h]; rfl)
      refine ⟨n % p - 1, by omega, ?_⟩
      rw [hsh, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]; exact hmod
  · have h1' := hy y
    rw [hσm] at h1'
    rw [h1']
    simp only [map_mul, map_list_prod, List.map_map, MulAut.mul_apply, map_inv,
      Function.comp_def]
    simp [mul_assoc]

/-- The static data of the elimination. -/
structure ElimData {L : ℕ} (σ : Fin L → Equiv.Perm I) (a : Fin L → I → MulAut S) (r : I → ℕ)
    (t : I) where
  /-- cycle representative -/
  δ : Fin L → I → I
  /-- the index `i(s)` for which `s` is a non-representative of `σ_{i(s)}` -/
  ι : I → Fin L
  hδ1 : ∀ j s, (σ j).SameCycle s (δ j s)
  hδ2 : ∀ j s, δ j (σ j s) = δ j s
  hδmin : ∀ j s, r (δ j s) ≤ r s
  hι : ∀ s, s ≠ t → δ (ι s) s ≠ s
  hr : Function.Injective r
  hrt : ∀ s, r t ≤ r s
  θ : Fin L → I → MulAut S
  ks : Fin L → I → List (I × MulAut S)
  hks_nodup : ∀ j d, ((ks j d).map Prod.fst).Nodup
  hks_mem : ∀ j d k, δ j d = d → (k ∈ (ks j d).map Prod.fst ↔ δ j k = d ∧ k ≠ d)
  hks_val : ∀ j d, δ j d = d → ∀ y : I → S,
    (y d)⁻¹ * a j d (y (σ j d)) = (y d)⁻¹ * θ j d (y d) *
      ((ks j d).map fun p => (p.2 ((y p.1)⁻¹ * a j p.1 (y (σ j p.1))))⁻¹).prod

namespace ElimData

open scoped Classical

variable {L : ℕ} {σ : Fin L → Equiv.Perm I} {a : Fin L → I → MulAut S} {r : I → ℕ} {t : I}
  (E : ElimData σ a r t)

/-- The *special* slots `(i(s), s)`, `s ≠ t`: the derivative there is eliminated. -/
def Sp (q : Fin L × I) : Prop := q.2 ≠ t ∧ q.1 = E.ι q.2

instance : DecidablePred E.Sp := fun q => by unfold Sp; infer_instance

/-- The free coordinates: all slots that are not special. -/
abbrev Var : Type u := {q : Fin L × I // ¬ E.Sp q}

/-- The value at a slot (for `y : Fin L → I → S`): `y_j(s)` at a representative, and the derivative
`D_j(s) = y_j(s)⁻¹ a_{j,s}(y_j(σ_j s))` at a non-representative; the value at `inr s` is the
parameter `twDeriv y s`. -/
noncomputable def val (y : Fin L → I → S) : Fin L × I ⊕ {s : I // s ≠ t} → S
  | Sum.inl q => if E.δ q.1 q.2 = q.2 then y q.1 q.2
      else (y q.1 q.2)⁻¹ * a q.1 q.2 (y q.1 (σ q.1 q.2))
  | Sum.inr s => twDeriv σ a y s.1

/-- The colouring: non-representative slots `(j, s)` have colour `j`. -/
def col (q : Fin L × I) : Option ℕ := if E.δ q.1 q.2 = q.2 then none else some q.1

/-- **Counting** (NS12): there are at least `n + 2D` non-representative non-special slots, namely
`|K'| = L n - ∑ cyc - (n-1) ≥ n + 2D + 1`. -/
theorem card_nonrep_var (D : ℕ)
    (hcyc : 2 * Fintype.card I + ∑ j, cycCount (σ j) + 2 * D ≤ L * Fintype.card I) :
    Fintype.card I + 2 * D ≤ Nat.card {v : E.Var // (E.col v.1).isSome} := by
  have hn : 1 ≤ Fintype.card I := Fintype.card_pos_iff.2 ⟨t⟩
  have e1 : Nat.card {v : E.Var // (E.col v.1).isSome} =
      Nat.card {q : Fin L × I // ¬ E.Sp q ∧ E.δ q.1 q.2 ≠ q.2} := by
    refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun q : Fin L × I => ¬ E.Sp q)
      (fun q => (E.col q).isSome)).trans (Equiv.subtypeEquivRight fun q => ?_))
    simp [col]
  have e2 : Nat.card {p : Fin L × I // E.δ p.1 p.2 = p.2} = ∑ j, cycCount (σ j) :=
    card_cycle_reps σ E.δ E.hδ1 E.hδ2
  rw [e1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at e2
  set F := Finset.univ.filter (fun q : Fin L × I => ¬ E.Sp q ∧ E.δ q.1 q.2 ≠ q.2)
  set R := Finset.univ.filter (fun q : Fin L × I => E.δ q.1 q.2 = q.2)
  set P := Finset.univ.filter (fun q : Fin L × I => E.Sp q)
  have hcov : (Finset.univ : Finset (Fin L × I)) ⊆ F ∪ P ∪ R := by
    intro q _
    by_cases h : E.δ q.1 q.2 = q.2
    · simp [R, h]
    · by_cases hs : E.Sp q
      · simp [P, hs]
      · simp [F, hs, h]
  have hP : P.card ≤ Fintype.card I - 1 := by
    have : P ⊆ (Finset.univ.erase t).image (fun s => (E.ι s, s)) := by
      intro q hq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨q.2, hq.1, by rw [← hq.2]⟩
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have h1 := Finset.card_le_card hcov
  have h2 := (Finset.card_union_le (F ∪ P) R).trans
    (Nat.add_le_add_right (Finset.card_union_le F P) _)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
  omega

end ElimData

private theorem exists_min_rank (σ : Equiv.Perm I) (r : I → ℕ) (s : I) :
    ∃ e, σ.SameCycle s e ∧ ∀ e', σ.SameCycle s e' → r e ≤ r e' := by
  classical
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun e => σ.SameCycle s e) r ⟨s, by simpa using Equiv.Perm.SameCycle.refl σ s⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hmin
  exact ⟨e, he, hmin⟩

/-- Existence of the static data from the ordering lemma output. -/
theorem exists_elimData {L : ℕ} (hL : 0 < L) (σ : Fin L → Equiv.Perm I) (a : Fin L → I → MulAut S)
    (r : I → ℕ) (hr : Function.Injective r) (t : I) (hrt : ∀ s, r t ≤ r s)
    (hlow : ∀ s, s ≠ t → ∃ j, r (σ j s) < r s ∨ r ((σ j)⁻¹ s) < r s) :
    Nonempty (ElimData σ a r t) := by
  classical
  let δ : Fin L → I → I := fun j s => (exists_min_rank (σ j) r s).choose
  have hδ1 : ∀ j s, (σ j).SameCycle s (δ j s) := fun j s =>
    (exists_min_rank (σ j) r s).choose_spec.1
  have hδm : ∀ j s e', (σ j).SameCycle s e' → r (δ j s) ≤ r e' := fun j s =>
    (exists_min_rank (σ j) r s).choose_spec.2
  have hδ2 : ∀ j s, δ j (σ j s) = δ j s := by
    intro j s
    have hs : (σ j).SameCycle s (σ j s) := ⟨1, by simp⟩
    apply hr
    apply le_antisymm
    · have := hδm j s (δ j (σ j s)) (hs.trans (hδ1 j (σ j s)))
      have h2 := hδm j (σ j s) (δ j s) (hs.symm.trans (hδ1 j s))
      omega
    · have := hδm j s (δ j (σ j s)) (hs.trans (hδ1 j (σ j s)))
      have h2 := hδm j (σ j s) (δ j s) (hs.symm.trans (hδ1 j s))
      omega
  have hδmin : ∀ j s, r (δ j s) ≤ r s := fun j s => hδm j s s ⟨0, by simp⟩
  have hι : ∀ s, ∃ j, s ≠ t → δ j s ≠ s := by
    intro s
    by_cases hs : s = t
    · exact ⟨⟨0, hL⟩, fun h => absurd hs h⟩
    · obtain ⟨j, hj⟩ := hlow s hs
      refine ⟨j, fun _ h => ?_⟩
      rcases hj with hj | hj
      · have := hδm j s (σ j s) ⟨1, by simp⟩
        rw [h] at this; omega
      · have := hδm j s ((σ j)⁻¹ s) ⟨-1, by simp⟩
        rw [h] at this; omega
  have hcw : ∀ j d, δ j d = d → ∃ (θ : MulAut S) (ks : List (I × MulAut S)),
      (ks.map Prod.fst).Nodup ∧ (∀ k, k ∈ ks.map Prod.fst ↔ δ j k = d ∧ k ≠ d) ∧
      ∀ y : I → S, (y d)⁻¹ * a j d (y (σ j d)) = (y d)⁻¹ * θ (y d) *
        (ks.map fun p => (p.2 ((y p.1)⁻¹ * a j p.1 (y (σ j p.1))))⁻¹).prod :=
    fun j d h => cycle_word (σ j) (a j) (δ j) (hδ1 j) (hδ2 j) d h
  refine ⟨{
    δ := δ
    ι := fun s => (hι s).choose
    hδ1 := hδ1
    hδ2 := hδ2
    hδmin := hδmin
    hι := fun s => (hι s).choose_spec
    hr := hr
    hrt := hrt
    θ := fun j d => if h : δ j d = d then (hcw j d h).choose else 1
    ks := fun j d => if h : δ j d = d then (hcw j d h).choose_spec.choose else []
    hks_nodup := ?_
    hks_mem := ?_
    hks_val := ?_ }⟩
  · intro j d
    by_cases h : δ j d = d
    · simp only [dif_pos h]; exact (hcw j d h).choose_spec.choose_spec.1
    · simp [dif_neg h]
  · intro j d k h
    simp only [dif_pos h]; exact (hcw j d h).choose_spec.choose_spec.2.1 k
  · intro j d h y
    simp only [dif_pos h]; exact (hcw j d h).choose_spec.choose_spec.2.2 y

end NikolovSegal.RelComm
