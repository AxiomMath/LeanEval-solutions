module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs

/-!
# Almost simple quotients (node R6a): independence of socles

Purely group-theoretic lemmas (no topology, no finiteness unless stated).
`ASQ T K` packages "`G ⧸ T` is almost simple with socle `K ⧸ T`".
-/

public section

namespace NikolovSegal

universe u

variable {G : Type u} [Group G]

/-- `G ⧸ T` is almost simple with socle `K ⧸ T`, expressed without quotients. -/
structure ASQ (T K : Subgroup G) : Prop where
  normal_T : T.Normal
  normal_K : K.Normal
  le : T ≤ K
  /-- every normal subgroup above `T` is `T` or contains `K` -/
  minimal : ∀ X : Subgroup G, X.Normal → T ≤ X → X = T ∨ K ≤ X
  /-- `K ⧸ T` is non-abelian -/
  nonabelian : ∃ a ∈ K, ∃ b ∈ K, a * b * a⁻¹ * b⁻¹ ∉ T
  /-- `K ⧸ T` has trivial centralizer in `G ⧸ T` -/
  centralizer : ∀ x : G, (∀ k ∈ K, x * k * x⁻¹ * k⁻¹ ∈ T) → x ∈ T

lemma comm_mem_inf {A B : Subgroup G} [A.Normal] [B.Normal] {a b : G} (ha : a ∈ A)
    (hb : b ∈ B) : a * b * a⁻¹ * b⁻¹ ∈ A ⊓ B := by
  refine ⟨?_, ?_⟩
  · have : b * a⁻¹ * b⁻¹ ∈ A := Subgroup.Normal.conj_mem ‹A.Normal› _ (A.inv_mem ha) b
    simpa [mul_assoc] using A.mul_mem ha this
  · have : a * b * a⁻¹ ∈ B := Subgroup.Normal.conj_mem ‹B.Normal› _ hb a
    exact B.mul_mem this (B.inv_mem hb)

lemma ASQ.false_of_comm {T K A B : Subgroup G} (h : ASQ T K) (hA : K ≤ A ⊔ T)
    (hB : K ≤ B ⊔ T) (hc : ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ * b⁻¹ ∈ T) : False := by
  haveI := h.normal_T
  obtain ⟨a, ha, b, hb, hab⟩ := h.nonabelian
  apply hab
  obtain ⟨x, hx, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hA ha)
  obtain ⟨y, hy, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hB hb)
  have hxy := hc x hx y hy
  rw [← QuotientGroup.eq_one_iff] at hxy ⊢
  have ht' : (t : G ⧸ T) = 1 := (QuotientGroup.eq_one_iff t).2 ht
  have hu' : (u : G ⧸ T) = 1 := (QuotientGroup.eq_one_iff u).2 hu
  simpa [ht', hu'] using hxy

/-- **R6a-1.** Unpacking `IsAlmostSimpleQuot`. -/
theorem exists_asq_of_isAlmostSimpleQuot {T : Subgroup G} (hT : IsAlmostSimpleQuot T) :
    ∃ (_ : T.Normal) (S : Subgroup (G ⧸ T)), S.Normal ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Subgroup.centralizer (S : Set (G ⧸ T)) = ⊥ ∧
      ASQ T (S.comap (QuotientGroup.mk' T)) := by
  unfold IsAlmostSimpleQuot IsAlmostSimple at hT
  obtain ⟨hN, S, hSn, hSs, hSnc, hSc⟩ := hT
  refine ⟨hN, S, hSn, hSs, hSnc, hSc, ?_⟩
  have hker : ∀ x : G, x ∈ T ↔ (x : G ⧸ T) = 1 := fun x => (QuotientGroup.eq_one_iff x).symm
  have hcent : ∀ q : G ⧸ T, (∀ s ∈ S, s * q = q * s) → q = 1 := by
    intro q hq
    have : q ∈ Subgroup.centralizer (S : Set (G ⧸ T)) := fun s hs => hq s hs
    rw [hSc] at this
    simpa using this
  refine ⟨hN, hSn.comap _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [Subgroup.mem_comap, (hker x).1 hx]
  · intro X hX hTX
    have hY : (X.map (QuotientGroup.mk' T)).Normal := hX.map (QuotientGroup.mk' T) (QuotientGroup.mk'_surjective T)
    haveI := hY
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((X.map (QuotientGroup.mk' T)).subgroupOf S)
        with h | h
    · left
      refine le_antisymm (fun x hx => ?_) hTX
      rw [hker]
      apply hcent
      intro s hs
      have hy : (x : G ⧸ T) ∈ X.map (QuotientGroup.mk' T) := ⟨x, hx, rfl⟩
      have hc := comm_mem_inf (A := X.map (QuotientGroup.mk' T)) (B := S) hy hs
      have : (⟨(x : G ⧸ T) * s * (x : G ⧸ T)⁻¹ * s⁻¹, hc.2⟩ : S) ∈
          (X.map (QuotientGroup.mk' T)).subgroupOf S := hc.1
      rw [h] at this
      have h1 : (x : G ⧸ T) * s * (x : G ⧸ T)⁻¹ * s⁻¹ = 1 := by
        simpa using congrArg Subtype.val (Subgroup.mem_bot.1 this)
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
      exact h1.symm
    · right
      intro x hx
      have hxS : (x : G ⧸ T) ∈ S := hx
      have : (⟨(x : G ⧸ T), hxS⟩ : S) ∈ (X.map (QuotientGroup.mk' T)).subgroupOf S := by
        rw [h]; trivial
      obtain ⟨x', hx', hxx⟩ := this
      have : x'⁻¹ * x ∈ T := by
        rw [hker]
        simp only [QuotientGroup.mk'_apply] at hxx
        simp [hxx]
      have := X.mul_mem (X.inv_mem hx') (hTX this) 
      simpa using X.mul_mem hx' (hTX ‹x'⁻¹ * x ∈ T›)
  · by_contra hcon
    push Not at hcon
    apply hSnc
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (a : G ⧸ T)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (b : G ⧸ T)
    have hgK : g ∈ S.comap (QuotientGroup.mk' T) := by simp [hg]
    have hkK : k ∈ S.comap (QuotientGroup.mk' T) := by simp [hk]
    have := hcon g hgK k hkK
    rw [hker] at this
    apply Subtype.ext
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at this
    simp only [Subgroup.coe_mul]
    rw [← hg, ← hk]
    simpa [mul_inv_eq_iff_eq_mul] using this
  · intro x hx
    rw [hker]
    apply hcent
    intro s hs
    obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective s
    have hkK : k ∈ S.comap (QuotientGroup.mk' T) := by simp [hk, hs]
    have := hx k hkK
    rw [hker] at this
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at this
    rw [mul_inv_eq_iff_eq_mul] at this
    rw [← hk]
    exact this.symm

/-- **R6a-2.** If `derivedSeries G ℓ ≤ T` then `T` cannot be the kernel of an almost simple
quotient (the socle is perfect). -/
theorem ASQ.not_derivedSeries_le {T K : Subgroup G} (h : ASQ T K) (ℓ : ℕ) :
    ¬ derivedSeries G ℓ ≤ T := by
  haveI := h.normal_T
  induction ℓ with
  | zero =>
    intro hle
    obtain ⟨a, ha, b, hb, hab⟩ := h.nonabelian
    exact hab (hle (by simp))
  | succ n ih =>
    intro hle
    have hnorm : (derivedSeries G n ⊔ T).Normal := inferInstance
    rcases h.minimal _ hnorm le_sup_right with h1 | h1
    · apply ih
      exact le_trans le_sup_left h1.le
    · refine h.false_of_comm (A := derivedSeries G n) (B := derivedSeries G n) h1 h1 ?_
      intro a ha b hb
      apply hle
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator ha hb

lemma normal_finset_inf {n : ℕ} (T : Fin n → Subgroup G) (hT : ∀ i, (T i).Normal)
    (I : Finset (Fin n)) : (I.inf T).Normal := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (inferInstance : (⊤ : Subgroup G).Normal)
  | insert a I ha ih =>
    rw [Finset.inf_insert]
    haveI := hT a
    haveI := ih
    infer_instance

/-- **R6a-3.** Independence of socles: if `T i` are distinct kernels of almost simple quotients
with socles `K i`, and `E` is a normal subgroup with `E ≤ K i` and `E ⊔ T i = K i` for all `i`,
then `E` maps onto `∏ K i ⧸ T i`. -/
theorem ASQ.exists_mem_of_forall {n : ℕ} {T K : Fin n → Subgroup G} (h : ∀ i, ASQ (T i) (K i))
    (hinj : Function.Injective T) (E : Subgroup G) [E.Normal]
    (hE : ∀ i, E ≤ K i ∧ E ⊔ T i = K i) (s : Fin n → G) (hs : ∀ i, s i ∈ K i) :
    ∃ x ∈ E, ∀ i, x⁻¹ * s i ∈ T i := by
  classical
  have hTn : ∀ i, (T i).Normal := fun i => (h i).normal_T
  have key : ∀ I : Finset (Fin n), ∀ j, j ∉ I → K j ≤ (E ⊓ I.inf T) ⊔ T j := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro j _
      simp only [Finset.inf_empty, inf_top_eq]
      exact (hE j).2.ge
    | insert i I hi ih =>
      intro j hj
      have hji : j ≠ i := fun e => hj (by rw [e]; exact Finset.mem_insert_self i I)
      have hjI : j ∉ I := fun e => hj (Finset.mem_insert_of_mem e)
      have ih' := ih j hjI
      haveI := normal_finset_inf T hTn I
      haveI := hTn i
      haveI := hTn j
      haveI := (h j).normal_K
      have hEI : (E ⊓ I.inf T).Normal := inferInstance
      have hn : ((E ⊓ I.inf T) ⊓ T i ⊔ T j).Normal := inferInstance
      have heq : E ⊓ (T i ⊓ I.inf T) = (E ⊓ I.inf T) ⊓ T i := by ac_rfl
      rw [Finset.inf_insert, heq]
      rcases (h j).minimal _ hn le_sup_right with h1 | h1
      · exfalso
        have hA : (E ⊓ I.inf T) ⊓ T i ≤ T j := le_trans le_sup_left h1.le
        have hTiTj : T i ≤ T j := by
          intro t ht
          apply (h j).centralizer
          intro k hk
          obtain ⟨e, he, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (ih' hk)
          have hc := comm_mem_inf (A := T i) (B := E ⊓ I.inf T) ht he
          have hc' : t * e * t⁻¹ * e⁻¹ ∈ T j := hA (by
            refine ⟨hc.2, hc.1⟩)
          haveI := hTn j
          rw [← QuotientGroup.eq_one_iff] at hc' ⊢
          have hu' : (u : G ⧸ T j) = 1 := (QuotientGroup.eq_one_iff u).2 hu
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at hc' ⊢
          simp [hu', hc'] 
        rcases (h i).minimal (T j) (hTn j) hTiTj with h2 | h2
        · exact hji (hinj h2)
        · obtain ⟨a, ha, b, hb, hab⟩ := (h j).nonabelian
          have hEj : E ≤ T j := le_trans (hE i).1 h2
          have hKj : K j ≤ T j := by rw [← (hE j).2]; exact sup_le hEj le_rfl
          have ha' := hKj ha
          have hb' := hKj hb
          exact hab (mul_mem (mul_mem (mul_mem ha' hb') (inv_mem ha')) (inv_mem hb'))
      · intro x hx
        exact h1 hx
  have main : ∀ I : Finset (Fin n), ∃ x ∈ E, ∀ i ∈ I, x⁻¹ * s i ∈ T i := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert j I hj ih =>
      obtain ⟨x, hxE, hx⟩ := ih
      haveI := hTn j
      have hxK : x⁻¹ * s j ∈ K j := (K j).mul_mem ((K j).inv_mem ((hE j).1 hxE)) (hs j)
      obtain ⟨y, hy, z, hz, hyz⟩ :=
        Subgroup.mem_sup_of_normal_right.1 (key I j (by simpa using hj) |> fun hh => hh hxK)
      refine ⟨x * y, E.mul_mem hxE hy.1, ?_⟩
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hiI
      · have : (x * y)⁻¹ * s i = z := by
          rw [mul_inv_rev, mul_assoc, ← hyz, inv_mul_cancel_left]
        rw [this]; exact hz
      · have hyi : y ∈ T i := (Finset.inf_le (f := T) hiI) hy.2
        have : (x * y)⁻¹ * s i = y⁻¹ * (x⁻¹ * s i) := by rw [mul_inv_rev, mul_assoc]
        rw [this]
        exact (T i).mul_mem ((T i).inv_mem hyi) (hx i hiI)
  obtain ⟨x, hxE, hx⟩ := main Finset.univ
  exact ⟨x, hxE, fun i => hx i (Finset.mem_univ i)⟩

/-- **R6a-4.** If an almost simple kernel `T` contains a finite intersection of almost simple
kernels `T i`, and all the quotients `G ⧸ K i` have derived length `≤ ℓ`, then `T = T i` for
some `i`. -/
theorem ASQ.exists_eq_of_iInf_le {n : ℕ} {T K : Fin n → Subgroup G} (h : ∀ i, ASQ (T i) (K i))
    {T₀ K₀ : Subgroup G} (h₀ : ASQ T₀ K₀) (ℓ : ℕ) (hℓ : ∀ i, derivedSeries G ℓ ≤ K i)
    (hle : (⨅ i, T i) ≤ T₀) : ∃ i, T i = T₀ := by
  classical
  by_contra hne
  push Not at hne
  haveI := h₀.normal_T
  have hnle : ∀ i, ¬ T i ≤ T₀ := by
    intro i hi
    rcases (h i).minimal _ h₀.normal_T hi with h2 | h2
    · exact hne i h2.symm
    · exact h₀.not_derivedSeries_le ℓ ((hℓ i).trans h2)
  have hK : ∀ i, K₀ ≤ T i ⊔ T₀ := by
    intro i
    haveI := (h i).normal_T
    rcases h₀.minimal (T i ⊔ T₀) inferInstance le_sup_right with h1 | h1
    · exact absurd (le_sup_left.trans h1.le) (hnle i)
    · exact h1
  have key : ∀ I : Finset (Fin n), K₀ ≤ I.inf T ⊔ T₀ := by
    intro I
    induction I using Finset.induction_on with
    | empty => intro x _; simp
    | insert i I hi ih =>
      haveI := (h i).normal_T
      haveI := normal_finset_inf T (fun i => (h i).normal_T) I
      rw [Finset.inf_insert]
      rcases h₀.minimal ((T i ⊓ I.inf T) ⊔ T₀) inferInstance le_sup_right with h1 | h1
      · exfalso
        refine h₀.false_of_comm (A := I.inf T) (B := T i) ih (hK i) ?_
        intro a ha b hb
        have := comm_mem_inf (A := I.inf T) (B := T i) ha hb
        exact le_sup_left.trans h1.le (by rw [inf_comm]; exact this)
      · exact h1
  have := (key Finset.univ).trans (sup_le (fun x hx => hle (Subgroup.mem_iInf.2 fun i => (Finset.inf_le (f := T) (Finset.mem_univ i)) hx)) le_rfl)
  obtain ⟨a, ha, b, hb, hab⟩ := h₀.nonabelian
  have ha' := this ha
  have hb' := this hb
  exact hab (mul_mem (mul_mem (mul_mem ha' hb') (inv_mem ha')) (inv_mem hb'))

end NikolovSegal
