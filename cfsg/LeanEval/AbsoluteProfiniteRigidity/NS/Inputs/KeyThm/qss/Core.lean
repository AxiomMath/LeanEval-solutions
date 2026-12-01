module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.LemmaU
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.CoreGraph
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.CoreTri
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.CoreProd

/-! # The core twisted-commutator theorem on a permutation-twisted direct power (node `kt-qss`) -/

public section

namespace NikolovSegal.KeyThm.QSS

universe u

section Block

variable {I : Type u}

theorem adj_symm (σ τ : Equiv.Perm I) : Symmetric (Adj σ τ) := by
  intro s t h
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem conn_symm (σ τ : Equiv.Perm I) {s t : I} (h : Conn σ τ s t) : Conn σ τ t s := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hh ih => exact Relation.ReflTransGen.head (adj_symm σ τ hh) ih

theorem conn_trans (σ τ : Equiv.Perm I) {s t r : I} (h : Conn σ τ s t) (h' : Conn σ τ t r) :
    Conn σ τ s r := Relation.ReflTransGen.trans h h'

theorem conn_perm_left (σ τ : Equiv.Perm I) (s : I) : Conn σ τ s (σ s) :=
  Relation.ReflTransGen.single (Or.inl rfl)

theorem conn_perm_right (σ τ : Equiv.Perm I) (s : I) : Conn σ τ s (τ s) :=
  Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl rfl)))

end Block

variable {S : Type u} [Group S] {I : Type u} [Fintype I] [DecidableEq I]

/-- **Core.**  Every `κ : I → S` is a product of `D` twisted-commutator slots. -/
theorem core_twisted {D : ℕ}
    (hS : ∀ (α β : Fin D → MulAut S) (g : S), ∃ x y : Fin D → S,
      g = prodFin fun i => (x i)⁻¹ * (y i)⁻¹ * α i (x i) * β i (y i))
    (σ τ : Fin D → Equiv.Perm I) (a b : Fin D → I → MulAut S) (κ : I → S) :
    ∃ x y : Fin D → I → S, ∀ s,
      κ s = prodFin fun i => TSys (σ i) (τ i) (a i) (b i) (x i) (y i) s := by
  classical
  -- blocks
  let Blk : Fin D → I → I → Prop := fun i s t => Conn (σ i) (τ i) s t
  have blk_symm : ∀ i s t, Blk i s t → Blk i t s := fun i s t h => conn_symm _ _ h
  have blk_trans : ∀ i s t r, Blk i s t → Blk i t r → Blk i s r := fun i s t r h h' => conn_trans _ _ h h'
  have blk_refl : ∀ i s, Blk i s s := fun i s => Relation.ReflTransGen.refl
  let Hyp : I → I → Prop := fun s t => ∃ i, Blk i s t
  have hHyp_symm : Symmetric Hyp := fun s t ⟨i, h⟩ => ⟨i, blk_symm i s t h⟩
  obtain ⟨IsRt, d, -, hrtuniq, hd0, hpred, hlip⟩ := exists_depth Hyp hHyp_symm
  -- block roots
  have hmin : ∀ i s, ∃ r, Blk i s r ∧ ∀ t, Blk i s t → d r ≤ d t := by
    intro i s
    obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun t => Blk i s t) d
      ⟨s, by simp [blk_refl]⟩
    exact ⟨r, by simpa using hr, fun t ht => hmin t (by simpa using ht)⟩
  let rootOf : Fin D → I → I := fun i s =>
    @Classical.epsilon I ⟨s⟩ (fun r => Blk i s r ∧ ∀ t, Blk i s t → d r ≤ d t)
  have hroot_spec : ∀ i s, Blk i s (rootOf i s) ∧ ∀ t, Blk i s t → d (rootOf i s) ≤ d t := by
    intro i s
    exact Classical.epsilon_spec (hmin i s)
  have hroot_eq : ∀ i s t, Blk i s t → rootOf i s = rootOf i t := by
    intro i s t hst
    have : (fun r => Blk i s r ∧ ∀ t', Blk i s t' → d r ≤ d t') =
        (fun r => Blk i t r ∧ ∀ t', Blk i t t' → d r ≤ d t') := by
      funext r
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨blk_trans _ _ _ _ (blk_symm _ _ _ hst) h1,
          fun t' ht' => h2 t' (blk_trans _ _ _ _ hst ht')⟩
      · rintro ⟨h1, h2⟩
        exact ⟨blk_trans _ _ _ _ hst h1, fun t' ht' => h2 t' (blk_trans _ _ _ _ (blk_symm _ _ _ hst) ht')⟩
    simp only [rootOf, this]
  have hroot_zero : ∀ i s, d s = 0 → rootOf i s = s := by
    intro i s hs
    have h1 := (hroot_spec i s).2 s (blk_refl i s)
    have h2 : IsRt (rootOf i s) := (hd0 _).1 (by omega)
    have h3 : IsRt s := (hd0 _).1 hs
    exact hrtuniq _ _ h3 h2 (Relation.ReflTransGen.single ⟨i, (hroot_spec i s).1⟩) |>.symm
  -- designated slot
  have hisl : ∀ u, ∃ o : Option (Fin D), (d u = 0 → o = none) ∧
      (d u ≠ 0 → ∃ i s', o = some i ∧ Blk i s' u ∧ d s' + 1 = d u) := by
    intro u
    by_cases h : d u = 0
    · exact ⟨none, fun _ => rfl, fun h' => absurd h h'⟩
    · obtain ⟨s', ⟨i, hi⟩, hs'⟩ := hpred u h
      exact ⟨some i, fun h' => absurd h' h, fun _ => ⟨i, s', rfl, hi, hs'⟩⟩
  choose isl hisl0 hisl1 using hisl
  have hdes : ∀ i u, isl u = some i → d u ≠ 0 ∧ rootOf i u ≠ u ∧ d (rootOf i u) + 1 = d u := by
    intro i u hu
    have hne : d u ≠ 0 := by
      intro h0
      rw [hisl0 u h0] at hu
      exact absurd hu (by simp)
    obtain ⟨i', s', ho, hb, hs'⟩ := hisl1 u hne
    rw [hu] at ho
    have hii : i = i' := Option.some.inj ho
    subst hii
    have h1 : d (rootOf i u) ≤ d s' := (hroot_spec i u).2 s' (blk_symm _ _ _ hb)
    have h2 : d u ≤ d (rootOf i u) + 1 :=
      hlip (rootOf i u) u ⟨i, blk_symm _ _ _ (hroot_spec i u).1⟩
    have h3 : d (rootOf i u) + 1 = d u := by omega
    refine ⟨hne, fun h => ?_, h3⟩
    rw [h] at h3; omega
  -- Lemma U data
  have hU : ∀ (i : Fin D) (k : I) (p : I → S), ∃ t : MulAut S × MulAut S × S, ∀ ξ η : S,
      ∃ x y : I → S,
        (∀ s, Conn (σ i) (τ i) k s → s ≠ k → TSys (σ i) (τ i) (a i) (b i) x y s = p s) ∧
        TSys (σ i) (τ i) (a i) (b i) x y k = twistComm t.1 t.2.1 ξ η * t.2.2 := by
    intro i k p
    obtain ⟨a', b', W, h⟩ := lemmaU (σ i) (τ i) (a i) (b i) k p
    exact ⟨(a', b', W), h⟩
  choose Ud hUd using hU
  let pblk : Fin D → I → (I → S) → I → S := fun i k w u =>
    if Blk i k u ∧ isl u = some i then w u else 1
  let cg : (I → S) → Fin D → I → S → S := fun w i s c =>
    if rootOf i s = s then (Ud i s (pblk i s w)).2.2 else if isl s = some i then c else 1
  let Φ : (I → S) → I → S → S := fun w s c =>
    if d s = 0 then c else prodFin fun i => cg w i s c
  have hbij : ∀ w s, Function.Bijective (Φ w s) := by
    intro w s
    by_cases hs : d s = 0
    · simp only [Φ, if_pos hs]; exact Function.bijective_id
    · obtain ⟨j, -, hj, -⟩ := hisl1 s hs
      have : Φ w s = fun c => prodFin (Function.update (fun i => cg w i s 1) j c) := by
        funext c
        simp only [Φ, if_neg hs]
        congr 1
        funext i
        by_cases hij : i = j
        · subst hij
          have := (hdes i s hj).2.1
          simp [cg, Function.update_self, this, hj]
        · have hne : isl s ≠ some i := by
            rw [hj]; intro h; exact hij (Option.some.inj h).symm
          simp [cg, Function.update_of_ne hij, hne]
      rw [this]
      exact prodFin_update_bijective D _ j
  have hdep : ∀ w w' s, (∀ u, d s < d u → w u = w' u) → ∀ c, Φ w s c = Φ w' s c := by
    intro w w' s hww c
    simp only [Φ]
    split_ifs with hs
    · rfl
    · congr 1
      funext i
      simp only [cg]
      split_ifs with hr
      · have : pblk i s w = pblk i s w' := by
          funext u
          simp only [pblk]
          split_ifs with hu
          · obtain ⟨hb, hl⟩ := hu
            have h1 := (hdes i u hl).2.2
            have h2 : rootOf i s = rootOf i u := hroot_eq i s u hb
            rw [← h2, hr] at h1
            exact hww u (by omega)
          · rfl
        rw [this]
      all_goals rfl
  haveI : Nonempty S := ⟨1⟩
  obtain ⟨w, hw⟩ := tri_solve d Φ hbij hdep κ
  -- root equations
  have hroots : ∀ r : I, ∃ ξ η : Fin D → S, κ r = prodFin fun i =>
      twistComm (Ud i r (pblk i r w)).1 (Ud i r (pblk i r w)).2.1 (ξ i) (η i) *
        (Ud i r (pblk i r w)).2.2 :=
    fun r => root_solve hS _ _ _ _
  choose ξ' η' hξη using hroots
  let ξ : Fin D → I → S := fun i k => if d k = 0 then ξ' k i else 1
  let η : Fin D → I → S := fun i k => if d k = 0 then η' k i else 1
  have hxy : ∀ i k, ∃ x y : I → S,
      (∀ s, Conn (σ i) (τ i) k s → s ≠ k → TSys (σ i) (τ i) (a i) (b i) x y s = pblk i k w s) ∧
      TSys (σ i) (τ i) (a i) (b i) x y k = twistComm (Ud i k (pblk i k w)).1
        (Ud i k (pblk i k w)).2.1 (ξ i k) (η i k) * (Ud i k (pblk i k w)).2.2 :=
    fun i k => hUd i k (pblk i k w) (ξ i k) (η i k)
  choose xb yb hxb using hxy
  refine ⟨fun i s => xb i (rootOf i s) s, fun i s => yb i (rootOf i s) s, fun s => ?_⟩
  have hval : ∀ i s, TSys (σ i) (τ i) (a i) (b i) (fun s => xb i (rootOf i s) s)
      (fun s => yb i (rootOf i s) s) s =
      if rootOf i s = s then twistComm (Ud i s (pblk i s w)).1 (Ud i s (pblk i s w)).2.1
          (ξ i s) (η i s) * (Ud i s (pblk i s w)).2.2
      else if isl s = some i then w s else 1 := by
    intro i s
    have e1 : rootOf i (σ i s) = rootOf i s := (hroot_eq i s (σ i s) (conn_perm_left _ _ s)).symm
    have e2 : rootOf i (τ i s) = rootOf i s := (hroot_eq i s (τ i s) (conn_perm_right _ _ s)).symm
    have : TSys (σ i) (τ i) (a i) (b i) (fun s => xb i (rootOf i s) s)
        (fun s => yb i (rootOf i s) s) s =
        TSys (σ i) (τ i) (a i) (b i) (xb i (rootOf i s)) (yb i (rootOf i s)) s := by
      simp only [TSys, e1, e2]
    rw [this]
    by_cases hr : rootOf i s = s
    · rw [if_pos hr]
      have := (hxb i (rootOf i s)).2
      rw [hr] at this ⊢
      exact this
    · rw [if_neg hr]
      have hk := (hxb i (rootOf i s)).1 s (blk_symm _ _ _ (hroot_spec i s).1) (Ne.symm hr)
      rw [hk]
      simp only [pblk]
      have hb : Blk i (rootOf i s) s := blk_symm _ _ _ (hroot_spec i s).1
      by_cases hl : isl s = some i
      · simp [hb, hl]
      · simp [hb, hl]
  by_cases hs : d s = 0
  · have hr : ∀ i, rootOf i s = s := fun i => hroot_zero i s hs
    have := hξη s
    rw [this]
    congr 1
    funext i
    rw [hval, if_pos (hr i)]
    simp [ξ, η, hs]
  · have := hw s
    simp only [Φ, if_neg hs] at this
    rw [← this]
    congr 1
    funext i
    rw [hval]
    simp only [cg]
    split_ifs with h1
    · simp [ξ, η, hs, twistComm]
    all_goals rfl

end NikolovSegal.KeyThm.QSS
