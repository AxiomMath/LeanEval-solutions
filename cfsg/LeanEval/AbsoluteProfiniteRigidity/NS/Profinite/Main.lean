module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.Commutator
public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.NormalModG0
public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.Semisimple

/-!
# Strong completeness from the four inputs (node R7)
-/

public section

namespace NikolovSegal

universe u

/-- A normal subgroup of finite index, not the whole group, lies in a normal subgroup with simple
quotient. -/
theorem exists_simple_quotient {G : Type u} [Group G] (L : Subgroup G) [L.Normal]
    [L.FiniteIndex] (hL : L ≠ ⊤) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, L ≤ K ∧ IsSimpleGroup (G ⧸ K) := by
  classical
  have hex : ∃ n, ∃ K : Subgroup G, K.Normal ∧ L ≤ K ∧ K ≠ ⊤ ∧ K.index = n :=
    ⟨L.index, L, inferInstance, le_rfl, hL, rfl⟩
  obtain ⟨K, hKn, hLK, hKt, hKi⟩ := Nat.find_spec hex
  have hmin : ∀ K' : Subgroup G, K'.Normal → L ≤ K' → K' ≠ ⊤ → Nat.find hex ≤ K'.index :=
    fun K' h1 h2 h3 => Nat.find_min' hex ⟨K', h1, h2, h3, rfl⟩
  refine ⟨K, hKn, hLK, ?_⟩
  haveI : K.FiniteIndex := Subgroup.finiteIndex_of_le hLK
  haveI : Nontrivial (G ⧸ K) := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply hKt
    ext g
    simp only [Subgroup.mem_top, iff_true]
    exact (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim _ _)
  refine ⟨fun N hN => ?_⟩
  have hK'n : (N.comap (QuotientGroup.mk' K)).Normal := hN.comap _
  have hKK' : K ≤ N.comap (QuotientGroup.mk' K) := by
    intro g hg
    simp [(QuotientGroup.eq_one_iff g).2 hg, N.one_mem]
  by_cases hK't : N.comap (QuotientGroup.mk' K) = ⊤
  · right
    ext x
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have : g ∈ N.comap (QuotientGroup.mk' K) := by rw [hK't]; trivial
    simpa using this
  · left
    have h1 := hmin _ hK'n (hLK.trans hKK') hK't
    have h2 : (N.comap (QuotientGroup.mk' K)).index ∣ K.index := Subgroup.index_dvd_of_le hKK'
    have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    have h3 : (N.comap (QuotientGroup.mk' K)).index = K.index :=
      Nat.le_antisymm (Nat.le_of_dvd hpos h2) (hKi ▸ h1)
    have h4 : K.relIndex (N.comap (QuotientGroup.mk' K)) = 1 := by
      have := Subgroup.relIndex_mul_index hKK'
      rw [h3] at this
      exact (Nat.mul_eq_right (by omega)).1 this
    have hK'K : N.comap (QuotientGroup.mk' K) ≤ K := Subgroup.relIndex_eq_one.1 h4
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    constructor
    · intro hx
      have : g ∈ N.comap (QuotientGroup.mk' K) := hx
      simpa using hK'K this
    · intro hx
      have : (QuotientGroup.mk g : G ⧸ K) = 1 := by simpa using hx
      rw [this]; exact N.one_mem

/-- Dichotomy for normal subgroups above a simple-quotient kernel. -/
theorem eq_or_eq_top_of_simple {G : Type u} [Group G] (K : Subgroup G) [K.Normal]
    [IsSimpleGroup (G ⧸ K)] (M : Subgroup G) [M.Normal] (hKM : K ≤ M) : M = K ∨ M = ⊤ := by
  haveI : (M.map (QuotientGroup.mk' K)).Normal := Subgroup.Normal.map inferInstance _
    (QuotientGroup.mk'_surjective K)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (M.map (QuotientGroup.mk' K)) with h | h
  · left
    refine le_antisymm (fun g hg => ?_) hKM
    have : QuotientGroup.mk' K g ∈ M.map (QuotientGroup.mk' K) := ⟨g, hg, rfl⟩
    rw [h] at this
    simpa using this
  · right
    ext g
    simp only [Subgroup.mem_top, iff_true]
    have : QuotientGroup.mk' K g ∈ M.map (QuotientGroup.mk' K) := by rw [h]; trivial
    obtain ⟨m, hm, hmg⟩ := this
    have : m⁻¹ * g ∈ K := by
      rw [← QuotientGroup.eq]; exact hmg
    have := M.mul_mem hm (hKM this)
    simpa using this

theorem isMulCommutative_quotient_of_commutator_le {G : Type u} [Group G] (K : Subgroup G)
    [K.Normal] (h : commutator G ≤ K) : IsMulCommutative (G ⧸ K) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  show (QuotientGroup.mk a : G ⧸ K) * QuotientGroup.mk b = QuotientGroup.mk b * QuotientGroup.mk a
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have := h (Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹) (Subgroup.mem_top a⁻¹))
  simpa [commutatorElement_def, mul_assoc] using this

instance profG0_normal_main {G : Type u} [Group G] [TopologicalSpace G] : (profG0 G).Normal := by
  refine ⟨fun n hn g => ?_⟩
  simp only [profG0, Subgroup.mem_iInf] at hn ⊢
  intro T hT hAS
  obtain ⟨hTn, _⟩ := hAS
  exact hTn.conj_mem n (hn T hT ⟨hTn, ‹_›⟩) g

/-- **R7a.** In a topologically finitely generated profinite group, a dense normal subgroup of
finite index is everything. -/
theorem eq_top_of_dense (hB : CommWidthBound.{u}) (hC : RelCommBound.{u})
    (hP : PowerWidthSimple.{u}) (hO : OutDerivedBound.{u})
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {d : ℕ} (hG : TopFG G d)
    (L : Subgroup G) [L.Normal] [L.FiniteIndex] (hL : Dense (L : Set G)) : L = ⊤ := by
  by_contra hne
  obtain ⟨K, hKn, hLK, hKs⟩ := exists_simple_quotient L hne
  haveI := hKn
  haveI : K.FiniteIndex := Subgroup.finiteIndex_of_le hLK
  have hKd : Dense (K : Set G) := hL.mono hLK
  have hKt : K ≠ ⊤ := by
    intro h
    haveI : Subsingleton (G ⧸ K) := by
      rw [h]; exact QuotientGroup.subsingleton_quotient_top
    exact not_subsingleton _ ‹Subsingleton (G ⧸ K)›
  by_cases hcomm : IsMulCommutative (G ⧸ K)
  · -- abelian quotient: `G' ≤ K`
    have hc : commutator G ≤ K := by
      rw [commutator_def, Subgroup.commutator_le]
      intro g₁ _ g₂ _
      have hc : (QuotientGroup.mk g₁ : G ⧸ K) * QuotientGroup.mk g₂ =
          QuotientGroup.mk g₂ * QuotientGroup.mk g₁ := hcomm.is_comm.comm _ _
      rw [← commutatorElement_eq_one_iff_mul_comm] at hc
      exact (QuotientGroup.eq_one_iff _).1
        ((map_commutatorElement (QuotientGroup.mk' K) g₁ g₂).trans hc)
    exact hKt (eq_top_of_dense_of_commutator_le hB hG K hKd hc)
  · have h1 : K ⊔ commutator G = ⊤ := by
      rcases eq_or_eq_top_of_simple K (K ⊔ commutator G) le_sup_left with h | h
      · exact absurd (isMulCommutative_quotient_of_commutator_le K
          (h ▸ le_sup_right)) hcomm
      · exact h
    have h2 : K ⊔ profG0 G ≠ ⊤ := fun h =>
      hKt (eq_top_of_sup_commutator_of_sup_profG0 hC hG K h1 h)
    have h3 : profG0 G ≤ K := by
      rcases eq_or_eq_top_of_simple K (K ⊔ profG0 G) le_sup_left with h | h
      · exact h ▸ le_sup_right
      · exact absurd h h2
    exact false_of_profG0_le hP hO hG K hKd hKs hcomm h3

/-- **R7.** Strong completeness (Nikolov–Segal 2007 I, Thm 1.1) from the four inputs. -/
theorem isOpen_of_finiteIndex (hB : CommWidthBound.{u}) (hC : RelCommBound.{u})
    (hP : PowerWidthSimple.{u}) (hO : OutDerivedBound.{u})
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    (hG : ∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤)
    (H : Subgroup G) [H.FiniteIndex] : IsOpen (H : Set G) := by
  obtain ⟨S, hS⟩ := hG
  have hTop : TopFG G S.card := ⟨S, le_rfl, hS⟩
  set N := H.normalCore with hNdef
  haveI : N.Normal := Subgroup.normalCore_normal H
  haveI : N.FiniteIndex := inferInstance
  set M := N.topologicalClosure with hMdef
  have hMopen : IsOpen (M : Set G) := isOpen_topologicalClosure_of_finiteIndex N
  have hMclosed : IsClosed (M : Set G) := Subgroup.isClosed_topologicalClosure N
  obtain ⟨d', hd'⟩ := topFG_of_isOpen hTop M hMopen
  haveI : CompactSpace M := isCompact_iff_compactSpace.1 hMclosed.isCompact
  have hNM : N ≤ M := Subgroup.le_topologicalClosure N
  haveI : (N.subgroupOf M).Normal := inferInstance
  haveI : (N.subgroupOf M).FiniteIndex := inferInstance
  have hdense : Dense ((N.subgroupOf M : Subgroup M) : Set M) := by
    rw [Topology.IsInducing.subtypeVal.dense_iff]
    have himg : Subtype.val '' ((N.subgroupOf M : Subgroup M) : Set M) = (N : Set G) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hNM hx⟩, hx, rfl⟩
    have hcl : closure (N : Set G) = M := Subgroup.topologicalClosure_coe.symm
    intro x
    have hx : (x : G) ∈ closure (N : Set G) := by rw [hcl]; exact x.2
    convert hx using 2
  have htop := eq_top_of_dense hB hC hP hO hd' (N.subgroupOf M) hdense
  have hMN : M ≤ N := by
    intro x hx
    have : (⟨x, hx⟩ : M) ∈ N.subgroupOf M := by rw [htop]; trivial
    exact this
  exact Subgroup.isOpen_mono (hMN.trans (Subgroup.normalCore_le H)) hMopen

end NikolovSegal
