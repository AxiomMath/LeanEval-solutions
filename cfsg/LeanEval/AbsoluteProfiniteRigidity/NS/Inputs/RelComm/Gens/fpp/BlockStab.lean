module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.G0

/-! # `fppThm`: some `y i` moves a block (NS12 "Reductions")

For `N = T₁ × ⋯ × T_m` with a `G`-invariant block system `β`, the set of `g` mapping every `T i`
to a factor of the same block is a normal subgroup (`blockStab`).  If it contains all `y i`, it is
`G` (`FppHyp.eq_top_of_le_normal`), so every block product would be normal in `G`, contradicting
minimality of `N` (`false_of_blockStab_eq_top`).  Hence some `y i` moves a block
(`exists_not_mem_blockStab`). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

theorem normal_finG0 : (finG0 G).Normal :=
  ⟨fun n hn g => by
    unfold finG0 at hn ⊢
    simp only [Subgroup.mem_iInf] at hn ⊢
    intro T hT
    obtain ⟨hTn, _⟩ := hT
    exact hTn.conj_mem n (hn T ⟨hTn, ‹_›⟩) g⟩

/-- The nonabelian simple factors `T i` are pairwise distinct. -/
theorem factors_injective {m : ℕ} (T : Fin m → Subgroup G)
    (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) : Function.Injective T := by
  intro i j h
  by_contra hij
  apply hnab i
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : (b : G) ∈ T j := h ▸ b.2
  exact Subtype.ext (hcomm i j hij a a.2 b hb)

/-- The subgroup of elements mapping each factor `T i` to a factor in the same block. -/
def blockStab {m d : ℕ} (T : Fin m → Subgroup G) (β : Fin m → Fin d)
    (hinj : Function.Injective T)
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, cjSub x (T i) = T j) : Subgroup G where
  carrier := {g | ∀ i, ∃ j, cjSub g (T i) = T j ∧ β j = β i}
  one_mem' := fun i => ⟨i, cj_one _, rfl⟩
  mul_mem' := by
    intro g h hg hh i
    obtain ⟨j, hj, hβ⟩ := hh i
    obtain ⟨j', hj', hβ'⟩ := hg j
    exact ⟨j', by rw [← cj_cj, hj, hj'], hβ'.trans hβ⟩
  inv_mem' := by
    intro g hg i
    obtain ⟨k, hk⟩ := hconj g⁻¹ i
    obtain ⟨j, hj, hβ⟩ := hg k
    have h1 : cjSub g (T k) = T i := by rw [← hk, cj_cj, mul_inv_cancel, cj_one]
    have : j = i := hinj (hj.symm.trans h1)
    subst this
    exact ⟨k, hk, hβ.symm⟩

theorem mem_blockStab {m d : ℕ} {T : Fin m → Subgroup G} {β : Fin m → Fin d}
    {hinj : Function.Injective T} {hconj : ∀ (x : G) (i : Fin m), ∃ j, cjSub x (T i) = T j} {g : G} :
    g ∈ blockStab T β hinj hconj ↔ ∀ i, ∃ j, cjSub g (T i) = T j ∧ β j = β i := Iff.rfl

theorem blockStab_normal {m d : ℕ} {T : Fin m → Subgroup G} {β : Fin m → Fin d}
    (hinj : Function.Injective T) (hconj : ∀ (x : G) (i : Fin m), ∃ j, cjSub x (T i) = T j)
    (hβi : BlockInvariant T β) : (blockStab T β hinj hconj).Normal := by
  refine ⟨fun n hn h i => ?_⟩
  obtain ⟨k, hk⟩ := hconj h⁻¹ i
  obtain ⟨l, hl, hβl⟩ := hn k
  obtain ⟨p, hp⟩ := hconj h l
  have e1 : cjSub (h * n * h⁻¹) (T i) = T p := by
    rw [← cj_cj, ← cj_cj, hk, hl, hp]
  have e2 : cjSub h (T k) = T i := by rw [← hk, cj_cj, mul_inv_cancel, cj_one]
  exact ⟨p, e1, hβi h l k p i hβl hp e2⟩

/-- If `y` moves no block (as `movedBlocks`), it lies in `blockStab`. -/
theorem mem_blockStab_of_movedBlocks_eq_zero {m d : ℕ} {T : Fin m → Subgroup G}
    {β : Fin m → Fin d} (hinj : Function.Injective T)
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, cjSub x (T i) = T j) {g : G}
    (h : movedBlocks T β g = 0) : g ∈ blockStab T β hinj hconj := by
  intro i
  obtain ⟨j, hj⟩ := hconj g i
  refine ⟨j, hj, ?_⟩
  by_contra hne
  have : IsEmpty {c : Fin d // ∃ i j, β i = c ∧ (T i).map (MulAut.conj g).toMonoidHom = T j ∧
      β j ≠ c} := by
    rcases Nat.card_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (not_infinite_iff_finite.2 inferInstance)
  exact this.false ⟨β i, i, j, rfl, hj, hne⟩

/-- Conversely, if `g ∉ blockStab` then `g` moves at least one block. -/
theorem one_le_movedBlocks_of_not_mem {m d : ℕ} {T : Fin m → Subgroup G}
    {β : Fin m → Fin d} (hinj : Function.Injective T)
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, cjSub x (T i) = T j) {g : G}
    (h : g ∉ blockStab T β hinj hconj) : 1 ≤ movedBlocks T β g :=
  Nat.one_le_iff_ne_zero.2 fun h0 => h (mem_blockStab_of_movedBlocks_eq_zero hinj hconj h0)

/-- If every element of `G` preserves every block, a block product would be a proper nontrivial
normal subgroup of the minimal normal subgroup `N`. -/
theorem false_of_blockStab_eq_top {m d : ℕ} (N : Subgroup G)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (T : Fin m → Subgroup G) (hT : ∀ i, T i ≤ N) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hsup : (⨆ i, T i) = N) (β : Fin m → Fin d) (hd : 2 ≤ d) (hβ : Function.Surjective β)
    (hall : ∀ g : G, ∀ i, ∃ j, cjSub g (T i) = T j ∧ β j = β i) : False := by
  obtain ⟨i0, hi0⟩ := hβ ⟨0, by omega⟩
  obtain ⟨j0, hj0⟩ := hβ ⟨1, by omega⟩
  set S : Subgroup G := ⨆ (i : Fin m) (_ : β i = ⟨0, by omega⟩), T i with hS
  have hTS : ∀ i, β i = ⟨0, by omega⟩ → T i ≤ S := fun i hi =>
    le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  have hSN : S ≤ N := iSup_le fun i => iSup_le fun _ => hT i
  have hSn : S.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have key : S ≤ S.comap (MulAut.conj g).toMonoidHom := by
      refine iSup_le fun i => iSup_le fun hi => ?_
      intro x hx
      obtain ⟨j, hj, hβj⟩ := hall g i
      have : g * x * g⁻¹ ∈ cjSub g (T i) := by
        rw [mem_cj]; simpa [mul_assoc] using hx
      rw [hj] at this
      exact hTS j (hβj.trans hi) this
    exact key hn
  have hne : S ≠ ⊥ := by
    intro h
    apply hnab i0
    have : T i0 = ⊥ := le_bot_iff.1 (h ▸ hTS i0 hi0)
    rw [this]; infer_instance
  have hSeq : S = N := (hmin S hSn hSN).resolve_left hne
  have hjS : T j0 ≤ S := hSeq ▸ (hsup ▸ le_iSup T j0)
  have hcen : S ≤ ⨅ a : T j0, Subgroup.centralizer {(a : G)} := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    have hij : j0 ≠ i := by
      rintro rfl
      rw [hj0] at hi
      have := congrArg Fin.val hi
      simp at this
    refine le_iInf fun a x hx => ?_
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    exact hcomm j0 i hij _ a.2 x hx
  apply hnab j0
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  have := Subgroup.mem_iInf.1 (hcen (hjS b.2)) a
  rw [Subgroup.mem_centralizer_iff] at this
  exact this a rfl

/-- Some `y i` moves a block of the factors of a minimal normal subgroup. -/
theorem exists_not_mem_blockStab [Finite G] {r : ℕ} {y : Fin r → G} (hy : FppHyp y)
    (N : Subgroup G)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    {m d : ℕ} (T : Fin m → Subgroup G) (hT : ∀ i, T i ≤ N) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hsup : (⨆ i, T i) = N)
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, cjSub x (T i) = T j)
    (β : Fin m → Fin d) (hd : 2 ≤ d) (hβ : Function.Surjective β) (hβi : BlockInvariant T β) :
    ∃ i, y i ∉ blockStab T β (factors_injective T hnab hcomm) hconj := by
  by_contra hcon
  push Not at hcon
  haveI := blockStab_normal (factors_injective T hnab hcomm) hconj hβi
  have htop := hy.eq_top_of_le_normal _ hcon
  exact false_of_blockStab_eq_top N hmin T hT hnab hcomm hsup β hd hβ fun g =>
    (mem_blockStab).1 (htop ▸ Subgroup.mem_top g)

/-- A non-abelian minimal normal subgroup of `G` inside `G₀` has at least two simple factors. -/
theorem two_le_factors [Finite G] (N : Subgroup G) [hNn : N.Normal] (hNne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hG0 : N ≤ finG0 G)
    (hnab : ¬ IsMulCommutative N) {m : ℕ} (T : Fin m → Subgroup G)
    (hsimp : ∀ i, IsSimpleGroup (T i)) (hsup : (⨆ i, T i) = N) : 2 ≤ m := by
  by_contra hm
  push Not at hm
  rcases Nat.lt_or_ge m 1 with h0 | h1
  · have : m = 0 := by omega
    subst this
    apply hNne
    rw [← hsup]; simp
  · have : m = 1 := by omega
    subst this
    have hT0 : T 0 = N := by rw [← hsup]; exact (iSup_unique (f := T)).symm
    have hcn : ¬ ⁅N, N⁆ ≤ ⊥ := by
      intro h
      apply hnab
      refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
      have := h (Subgroup.commutator_mem_commutator a.2 b.2)
      rw [Subgroup.mem_bot] at this
      exact commutatorElement_eq_one_iff_mul_comm.1 this
    obtain ⟨M, hbM, hMN, hinv⟩ := not_simple_of_le_finG0 hNn (Subgroup.normal_bot) (bot_lt_iff_ne_bot.2 hNne)
      hG0 (fun M hM _ hMN => by
        rcases hmin M hM hMN with h | h
        · exact Or.inl h
        · exact Or.inr h) hcn
    haveI : (M.subgroupOf (T 0)).Normal := by
      refine ⟨fun n hn g => ?_⟩
      have hn' : (n : G) ∈ M := hn
      exact hinv g (hT0 ▸ g.2) n hn'
    rcases (hsimp 0).eq_bot_or_eq_top_of_normal (M.subgroupOf (T 0)) with h | h
    · apply hbM.ne
      symm
      rw [eq_bot_iff]
      intro x hx
      have hxT : x ∈ T 0 := hT0 ▸ hMN.le hx
      have : (⟨x, hxT⟩ : T 0) ∈ M.subgroupOf (T 0) := hx
      rw [h] at this
      simpa using this
    · apply hMN.ne
      apply le_antisymm hMN.le
      intro x hx
      have hxT : x ∈ T 0 := hT0 ▸ hx
      have : (⟨x, hxT⟩ : T 0) ∈ M.subgroupOf (T 0) := h ▸ Subgroup.mem_top _
      exact this

end NikolovSegal.RelComm
