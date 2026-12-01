module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Index.Rep

/-!
# T1: merging consecutive twisted commutators into one block (NS12 Lemma 4.6, iterated)

If `F` reduces to the single block `[(a, b)]` then `F · T_{a',b'}` reduces to a single block,
either `[(a'a, b')]` (`Rep.step_first`) or `[(a, b'b)]` (`Rep.step_second`).  Iterating along
a list gives `rep_run_first` and `rep_run_second`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Index`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Lemma 4.6.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

variable {S : Type u} [Group S]

namespace Rep

variable {X : Type u} {F : X → S}

/-- Generic merging step, given merging data for `T_{c₁} T_{c₂}`. -/
theorem step_of_merge {c₁ c₂ c₃ : MulAut S × MulAut S}
    (M : (S × S) × (S × S) ≃ (S × S) × (S × S)) (A B : S × S → S)
    (hM : ∀ pq : (S × S) × (S × S), twistComm c₁.1 c₁.2 pq.1.1 pq.1.2 *
        twistComm c₂.1 c₂.2 pq.2.1 pq.2.2 =
      A (M pq).1 * twistComm c₃.1 c₃.2 (M pq).2.1 (M pq).2.2 * B (M pq).1)
    (h : Rep [c₁] F) :
    Rep [c₃] (fun p : X × (S × S) => F p.1 * twistComm c₂.1 c₂.2 p.2.1 p.2.2) := by
  obtain ⟨U, f, P, Q, hf⟩ := h
  choose φ hφ using fun u : U => exists_mul_twistComm c₂.1 c₂.2 (Q u)
  let E : (U × LDom [c₁]) × (S × S) ≃ (U × (S × S)) × LDom [c₃] :=
    ⟨fun r => ((r.1.1, (M (r.1.2.1, φ r.1.1 r.2)).1), ((M (r.1.2.1, φ r.1.1 r.2)).2, PUnit.unit)),
     fun s => ((s.1.1, ((M.symm (s.1.2, s.2.1)).1, PUnit.unit)),
        (φ s.1.1).symm (M.symm (s.1.2, s.2.1)).2),
     fun r => by
       obtain ⟨⟨u, y, ⟨⟩⟩, p⟩ := r
       simp,
     fun s => by
       obtain ⟨⟨u, ν⟩, t, ⟨⟩⟩ := s
       simp⟩
  refine ⟨U × (S × S), (Equiv.prodCongr f (Equiv.refl _)).trans E, fun v => P v.1 * A v.2,
    fun v => B v.2 * passAut c₂.1 c₂.2 (Q v.1), fun p => ?_⟩
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.refl_apply, E, Equiv.coe_fn_mk]
  rw [hf p.1]
  change _ = _ * (twistComm c₃.1 c₃.2 _ _ * 1) * _
  have h1 := hM ((f p.1).2.1, φ (f p.1).1 p.2)
  have h2 := hφ (f p.1).1 p.2
  calc _ = P (f p.1).1 * (lprod [c₁] (f p.1).2 * (Q (f p.1).1 * twistComm c₂.1 c₂.2 p.2.1 p.2.2))
      := by simp only [mul_assoc]
    _ = P (f p.1).1 * (twistComm c₁.1 c₁.2 (f p.1).2.1.1 (f p.1).2.1.2 *
        twistComm c₂.1 c₂.2 (φ (f p.1).1 p.2).1 (φ (f p.1).1 p.2).2) *
        passAut c₂.1 c₂.2 (Q (f p.1).1) := by
      rw [h2]; change _ * (twistComm _ _ _ _ * 1 * _) = _; simp only [mul_one, mul_assoc]
    _ = _ := by rw [h1]; simp only [mul_one, mul_assoc]

/-- Merging step, first form: `[(a, b)] ⟶ [(a'a, b')]`. -/
theorem step_first {a b : MulAut S} (a' b' : MulAut S) (h : Rep [(a, b)] F) :
    Rep [(a' * a, b')] (fun p : X × (S × S) => F p.1 * twistComm a' b' p.2.1 p.2.2) := by
  obtain ⟨M, A, B, hM⟩ := exists_merge_first a b a' b'
  exact step_of_merge (c₁ := (a, b)) (c₂ := (a', b')) (c₃ := (a' * a, b')) M A B hM h

/-- Merging step, second form: `[(a, b)] ⟶ [(a, b'b)]`. -/
theorem step_second {a b : MulAut S} (a' b' : MulAut S) (h : Rep [(a, b)] F) :
    Rep [(a, b' * b)] (fun p : X × (S × S) => F p.1 * twistComm a' b' p.2.1 p.2.2) := by
  obtain ⟨M, A, B, hM⟩ := exists_merge_second a b a' b'
  exact step_of_merge (c₁ := (a, b)) (c₂ := (a', b')) (c₃ := (a, b' * b)) M A B hM h

/-- `lprod` of a one-element block reduces to that block. -/
theorem lprod_single (c : MulAut S × MulAut S) : Rep [c] (lprod [c]) :=
  ⟨PUnit, ⟨fun x => (PUnit.unit, x), fun r => r.2, fun _ => rfl, fun r => by
    obtain ⟨⟨⟩, r⟩ := r; rfl⟩, fun _ => 1, fun _ => 1, fun x => by simp⟩

/-- Appending a single twisted commutator on the right, first form. -/
theorem snoc_first {l : List (MulAut S × MulAut S)} {a b : MulAut S} (a' b' : MulAut S)
    (h : Rep [(a, b)] (lprod l)) : Rep [(a' * a, b')] (lprod (l ++ [(a', b')])) := by
  have h1 := step_first a' b' h
  obtain ⟨e, he⟩ := ldom_append l [(a', b')]
  let e' : LDom (l ++ [(a', b')]) ≃ LDom l × (S × S) :=
    e.trans (Equiv.prodCongr (Equiv.refl _) ⟨fun x => x.1, fun p => (p, PUnit.unit),
      fun x => by obtain ⟨x, ⟨⟩⟩ := x; rfl, fun _ => rfl⟩)
  convert h1.comp_equiv e' using 1
  funext x
  rw [he]
  change lprod l (e x).1 * (twistComm a' b' (e x).2.1.1 (e x).2.1.2 * 1) = _
  rw [mul_one]
  rfl

/-- Appending a single twisted commutator on the right, second form. -/
theorem snoc_second {l : List (MulAut S × MulAut S)} {a b : MulAut S} (a' b' : MulAut S)
    (h : Rep [(a, b)] (lprod l)) : Rep [(a, b' * b)] (lprod (l ++ [(a', b')])) := by
  have h1 := step_second a' b' h
  obtain ⟨e, he⟩ := ldom_append l [(a', b')]
  let e' : LDom (l ++ [(a', b')]) ≃ LDom l × (S × S) :=
    e.trans (Equiv.prodCongr (Equiv.refl _) ⟨fun x => x.1, fun p => (p, PUnit.unit),
      fun x => by obtain ⟨x, ⟨⟩⟩ := x; rfl, fun _ => rfl⟩)
  convert h1.comp_equiv e' using 1
  funext x
  rw [he]
  change lprod l (e x).1 * (twistComm a' b' (e x).2.1.1 (e x).2.1.2 * 1) = _
  rw [mul_one]
  rfl

end Rep

/-- A run `c, m₁, …, m_k` of twisted commutators merges into one block, with first
automorphism `a_k ⋯ a₁ a₀` (NS12 Lemma 4.6, first form, iterated). -/
theorem rep_run_first (c : MulAut S × MulAut S) (m : List (MulAut S × MulAut S)) :
    ∃ b ∈ (c :: m).map Prod.snd,
      Rep [(((m.map Prod.fst).reverse.prod * c.1), b)] (lprod (c :: m)) := by
  induction m using List.reverseRecOn with
  | nil => exact ⟨c.2, by simp, by simpa using Rep.lprod_single c⟩
  | append_singleton m d ih =>
    obtain ⟨b, hb, h⟩ := ih
    refine ⟨d.2, by simp, ?_⟩
    have := Rep.snoc_first d.1 d.2 h
    simpa [mul_assoc] using this

/-- A run `c, m₁, …, m_k` of twisted commutators merges into one block, with first
automorphism `a₀` and second `b_k ⋯ b₁ b₀` (NS12 Lemma 4.6, second form, iterated). -/
theorem rep_run_second (c : MulAut S × MulAut S) (m : List (MulAut S × MulAut S)) :
    Rep [(c.1, (m.map Prod.snd).reverse.prod * c.2)] (lprod (c :: m)) := by
  induction m using List.reverseRecOn with
  | nil => simpa using Rep.lprod_single c
  | append_singleton m d ih =>
    have := Rep.snoc_second d.1 d.2 ih
    simpa [mul_assoc] using this

end NikolovSegal.KeyThm.T1
