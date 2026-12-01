module

public import LeanEval.Ore.Sporadic.Co2.Obs

/-!
# Depth-first refutation of transporters along a stabiliser chain

A node `(k, M)` stands for the set of `c` with `c r = r2 c` and `c b_j = g b_j` for `j < k`, where
`M` is the column array of `g`.  `refute` returns `true` only if this set is empty.
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

variable {D : VecData}

@[expose] def leafNeq (d : ℕ) (R R2 M : List ℕ) : Bool :=
  (List.range d).any fun i => nzD d ((mmL R M).getD i 0 ^^^ (mmL M R2).getD i 0)

@[expose] def imgs (bs : List ℕ) (k : ℕ) (M : List ℕ) : List ℕ := (bs.take k).map (vm M)

/-- `ps` are (codes of) the images of the first `k` base points; `M` is only forced when needed. -/
@[expose] def refute (d : ℕ) (Mt R R2 : List ℕ) (bs : List ℕ) (Ts : List (List (List ℕ)))
    (n m : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, k, M, ps =>
    obsAt d Mt R R2 (bs.take k) ps n ||
      (if k = m then leafNeq d R R2 M else
        (Ts.getD k []).all fun T =>
          refute d Mt R R2 bs Ts n m f (k + 1) (mmL T M) (ps ++ [vm M (vm T (bs.getD k 0))]))

theorem imgs_length (bs : List ℕ) (k : ℕ) (M : List ℕ) (h : k ≤ bs.length) :
    (imgs bs k M).length = k := by
  simp [imgs]; omega

theorem imgs_getD (bs : List ℕ) (k : ℕ) (M : List ℕ) {j : ℕ} (hj : j < k) (h : k ≤ bs.length) :
    (imgs bs k M).getD j 0 = vm M (bs.getD j 0) := by
  have hjb : j < bs.length := by omega
  simp only [imgs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hj, if_true,
    List.getElem?_eq_getElem hjb, Option.map_some, Option.getD_some]

/-- Base vectors as vectors. -/
@[expose] def bvec (D : VecData) (bs : List ℕ) (j : ℕ) : Fin D.d → ZMod 2 := toVecD D.d (bs.getD j 0)

/-- The facts on the chain used by the search. -/
structure ChainFacts (D : VecData) (bs : List ℕ) (Ts : List (List (List ℕ))) (m : ℕ) : Prop where
  hd : D.d ≤ 64
  cover : ∀ k < m, ∀ g : J D, g ∈ Chain.L (bvec D bs) k →
    ∃ T ∈ Ts.getD k [], ∃ t : J D, RepL D T t ∧ t ∈ Chain.L (bvec D bs) k ∧
      t • bvec D bs k = g • bvec D bs k
  base : ∀ g : J D, g ∈ Chain.L (bvec D bs) m → g = 1

theorem leafNeq_sound {R R2 M : List ℕ} {r r2 g : J D} (hr : RepL D R r) (hr2 : RepL D R2 r2)
    (hg : RepL D M g) (h : g * r = r2 * g) : leafNeq D.d R R2 M = false := by
  by_contra hne
  simp only [leafNeq, Bool.not_eq_false, List.any_eq_true, List.mem_range] at hne
  obtain ⟨i, hi, hx⟩ := hne
  have h1 : RepL D (mmL R M) (g * r) := hg.mul hr
  have h2 : RepL D (mmL M R2) (r2 * g) := hr2.mul hg
  have e : rowsMatrix D.d (mmL R M).toArray = rowsMatrix D.d (mmL M R2).toArray := by
    rw [h1.2, h2.2, h]
  have hz := nzD_sound hx
  apply hz
  funext j
  have ej := congrFun (congrFun e ⟨i, hi⟩) j
  simp only [rowsMatrix_apply, List.getElem?_toArray, ← List.getD_eq_getElem?_getD] at ej
  rw [toVecD_xor]
  simp only [Pi.add_apply, ej]
  have : ∀ z : ZMod 2, z + z = 0 := fun z => by
    fin_cases z <;> decide
  exact this _


theorem forall₂_take_ps {bs : List ℕ} {k : ℕ} {c : J D} {ps : List ℕ} (hlen : ps.length = k)
    (hbs : k ≤ bs.length)
    (h : ∀ j < k, c • bvec D bs j = toVecD D.d (ps.getD j 0)) :
    List.Forall₂ (fun x p => c • toVecD D.d x = toVecD D.d p) (bs.take k) ps := by
  rw [List.forall₂_iff_get]
  have hl : (bs.take k).length = ps.length := by rw [List.length_take]; omega
  refine ⟨hl, fun i h1 h2 => ?_⟩
  have hik : i < k := by omega
  have := h i hik
  simp only [bvec, List.getD_eq_getElem _ _ (show i < bs.length by omega),
    List.getD_eq_getElem _ _ h2] at this
  simpa [List.get_eq_getElem, List.getElem_take] using this

theorem refute_sound {Mr : Array ℕ} {Mt : List ℕ} (hMt : Mt.toArray = transposeRows D.d Mr)
    (hMl : Mt.length = D.d)
    (hM : ∀ g : J D, (mat D g)ᵀ * rowsMatrix D.d Mr * mat D g = rowsMatrix D.d Mr)
    {R R2 : List ℕ} {r r2 : J D} (hr : RepL D R r) (hr2 : RepL D R2 r2)
    {bs : List ℕ} {Ts : List (List (List ℕ))} {m : ℕ} (CF : ChainFacts D bs Ts m)
    (hbs : m ≤ bs.length) (n : ℕ) :
    ∀ f k (M ps : List ℕ), k ≤ m → ps.length = k →
      refute D.d Mt R R2 bs Ts n m f k M ps = true →
      ∀ g : J D, RepL D M g → (∀ j < k, toVecD D.d (ps.getD j 0) = g • bvec D bs j) →
        ∀ c : J D, c * r = r2 * c →
        (∀ j < k, c • bvec D bs j = g • bvec D bs j) → False := by
  intro f
  induction f with
  | zero => intro k M ps _ _ h; simp [refute] at h
  | succ f ih =>
    intro k M ps hkm hlen h g hg hps c hc hj
    simp only [refute, Bool.or_eq_true] at h
    rcases h with h | h
    · have := obsAt_sound CF.hd hMt hMl hM hr hr2 hc
        (forall₂_take_ps (bs := bs) hlen (by omega) (fun j hj' => by rw [hj j hj', hps j hj'])) n
      rw [this] at h
      exact Bool.false_ne_true h
    · have hgc : g⁻¹ * c ∈ Chain.L (bvec D bs) k := by
        refine Chain.mem_L.2 fun j hjk => ?_
        rw [mul_smul, hj j hjk, inv_smul_smul]
      by_cases hk : k = m
      · subst hk
        simp only [if_true] at h
        have h1 : g⁻¹ * c = 1 := CF.base _ hgc
        have h2 : c = g := by
          have := congrArg (fun x => g * x) h1
          simpa using this
        subst h2
        have := leafNeq_sound hr hr2 hg hc
        rw [this] at h
        exact Bool.false_ne_true h
      · simp only [if_neg hk, List.all_eq_true] at h
        have hk' : k < m := lt_of_le_of_ne hkm hk
        obtain ⟨T, hT, t, ht, htL, htk⟩ := CF.cover k hk' _ hgc
        refine ih (k + 1) (mmL T M) (ps ++ [vm M (vm T (bs.getD k 0))]) (by omega)
          (by simp [hlen]) (h T hT) (g * t) (hg.mul ht) ?_ c hc ?_
        · intro j hjk
          rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hj' | rfl
          · rw [List.getD_append ps _ 0 j (by omega), mul_smul, Chain.mem_L.1 htL j hj']
            exact hps j hj'
          · rw [← hlen]
            simp only [List.getD_append_right ps _ 0 ps.length le_rfl, Nat.sub_self,
              List.getD_cons_zero, mul_smul]
            have e1 : t • bvec D bs ps.length = toVecD D.d (vm T (bs.getD ps.length 0)) := by
              simp only [bvec]; rw [ht.act]
            rw [e1, hg.act]
        · intro j hjk
          rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hj' | rfl
          · rw [mul_smul, Chain.mem_L.1 htL j hj', hj j hj']
          · rw [mul_smul, htk, ← mul_smul, mul_inv_cancel_left]

end CFSG.LeanEval.Ore.Co2M
