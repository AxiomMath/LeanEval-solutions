module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Induction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Curves
public import StacksFrontier.Topology.Dimension.UnionDimension

set_option maxSynthPendingDepth 3

/-!
# Good tuples of sections (Bertini): construction for `exists_good_tuple`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Bertini KLOS.Bertini.Tuple

universe u

namespace KLOS.P648.Hodge.GoodTuple

variable {k : Type u} [Field k] [Infinite k]

/-- **Fubini for "dense" predicates.**  `Q₁` is Zariski dense on `V^c` (it meets the nonvanishing
locus of every polynomial function that is not identically zero) and for each `t ∈ Q₁`, `Q t` is
general on `V`; then `Q₁ (tail s) ∧ Q (tail s) (s 0)` is dense on `V^{c+1}`. -/
theorem dense_cons {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {c : ℕ}
    (Q₁ : (Fin c → V) → Prop)
    (h₁ : ∀ φ : (Fin c → V) → k, IsPolyFn φ → (∃ s, φ s ≠ 0) → ∃ s, φ s ≠ 0 ∧ Q₁ s)
    (Q : (Fin c → V) → V → Prop) (h₂ : ∀ t, Q₁ t → IsGeneral (k := k) (Q t))
    {φ : (Fin (c + 1) → V) → k} (hφ : IsPolyFn φ) (hne : ∃ s, φ s ≠ 0) :
    ∃ s : Fin (c + 1) → V, φ s ≠ 0 ∧ Q₁ (Fin.tail s) ∧ Q (Fin.tail s) (s 0) := by
  obtain ⟨s₁, hs₁⟩ := hne
  have hs₁' : s₁ = Fin.cons (s₁ 0) (Fin.tail s₁) := (Fin.cons_self_tail s₁).symm
  set y₁ := s₁ 0
  set t₁ := Fin.tail s₁
  have hψ : IsPolyFn (k := k) (fun t : Fin c → V => φ (Fin.cons y₁ t)) := by
    have := hφ.comp_affine (consRight (k := k) V c) (Fin.cons y₁ 0)
    refine this.imp fun F hF t => ?_
    have e : (Fin.cons y₁ t : Fin (c + 1) → V) = consRight (k := k) V c t + Fin.cons y₁ 0 := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consRight]
    show φ (Fin.cons y₁ t) = _
    rw [e]; exact hF t
  obtain ⟨t₀, ht₀, hQ₁⟩ := h₁ _ hψ ⟨t₁, by rw [← hs₁']; exact hs₁⟩
  have hχ : IsPolyFn (k := k) (fun y : V => φ (Fin.cons y t₀)) := by
    have := hφ.comp_affine (consLeft (k := k) V c t₀) (Fin.cons 0 t₀)
    refine this.imp fun F hF y => ?_
    have e : (Fin.cons y t₀ : Fin (c + 1) → V) = consLeft (k := k) V c t₀ y + Fin.cons 0 t₀ := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consLeft]
    show φ (Fin.cons y t₀) = _
    rw [e]; exact hF y
  obtain ⟨y₀, hy₀, hQ⟩ := (h₂ t₀ hQ₁).exists_polyFn_ne_zero hχ ⟨y₁, ht₀⟩
  exact ⟨Fin.cons y₀ t₀, hy₀, by simpa using hQ₁, by simpa using hQ⟩

section TopDim

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [QuasiSober X]

/-- If `T` is irreducible and closed of dimension `0` and `S` is closed with `T ⊄ S`, then
`T ∩ S` is empty. -/
theorem inter_eq_empty_of_dim_zero {T S : Set X} (hTc : IsClosed T) (hT : IsIrreducible T)
    (hS : IsClosed S) (hne : ¬ T ⊆ S) (hd : topologicalKrullDim T = 0) : T ∩ S = ∅ := by
  by_contra hne'
  obtain ⟨x, hxT, hxS⟩ := Set.nonempty_iff_ne_empty.2 hne'
  let Tc : IrreducibleCloseds X := ⟨T, hT, hTc⟩
  let A : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hAT : A < Tc := by
    refine lt_of_le_of_ne ?_ ?_
    · exact closure_minimal (Set.singleton_subset_iff.2 hxT) hTc
    · intro h
      apply hne
      have : (Tc : Set X) = closure {x} := by rw [← h]; rfl
      intro y hy
      have hy' : y ∈ closure {x} := by rw [← this]; exact hy
      exact (closure_minimal (Set.singleton_subset_iff.2 hxS) hS) hy'
  have hh : (Order.height Tc : WithBot ℕ∞) = topologicalKrullDim T :=
    (Stacks.Algebraization.CurveThroughPoints.topologicalKrullDim_eq_height Tc).symm
  have h0 : Order.height Tc = 0 := by
    rw [hd] at hh
    exact_mod_cast hh
  have hA0 : Order.height A < ⊤ :=
    lt_of_le_of_lt (Order.height_mono hAT.le) (by rw [h0]; exact ENat.coe_lt_top 0)
  have := Order.height_strictMono hAT hA0
  rw [h0] at this
  exact absurd this (by simp)

theorem dim_le_of_subset' {Y U : Set X} (h : Y ⊆ U) :
    topologicalKrullDim Y ≤ topologicalKrullDim U :=
  (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- Cutting a closed set `U` of dimension `< N` by a closed `Z` containing none of the irreducible
pieces `Y` of `U` gives a set of dimension `< N - 1`. -/
theorem dim_inter_lt {n : ℕ} (hX : topologicalKrullDim X ≤ n) {U Z : Set X} {S : Set (Set X)}
    (hSfin : S.Finite) (hS : ∀ Y ∈ S, IsClosed Y ∧ IsIrreducible Y ∧ Y ⊆ U) (hUS : U ⊆ ⋃₀ S)
    (hUc : IsClosed U) (hZ : IsClosed Z) (hZY : ∀ Y ∈ S, ¬ Y ⊆ Z) (N : ℕ)
    (hUN : topologicalKrullDim U < (N : WithBot ℕ∞)) :
    topologicalKrullDim (U ∩ Z : Set X) < ((N - 1 : ℕ) : WithBot ℕ∞) := by
  have key : ∀ Y ∈ S, Y ∩ Z = ∅ ∨ (2 ≤ N ∧ topologicalKrullDim (Y ∩ Z : Set X) ≤ ((N - 2 : ℕ) : WithBot ℕ∞)) := by
    intro Y hY
    obtain ⟨hYc, hYi, hYU⟩ := hS Y hY
    have hdY : topologicalKrullDim Y < (N : WithBot ℕ∞) := lt_of_le_of_lt (dim_le_of_subset' hYU) hUN
    have hYne : Y.Nonempty := hYi.nonempty
    have hnb : topologicalKrullDim Y ≠ ⊥ := by
      intro h
      rw [topologicalKrullDim_eq_bot_iff_isEmpty] at h
      haveI := h
      obtain ⟨y, hy⟩ := hYne
      exact h.false ⟨y, hy⟩
    have hdYn : topologicalKrullDim Y ≤ (n : WithBot ℕ∞) :=
      (dim_le_of_subset' (Set.subset_univ Y)).trans (by
        have : topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X :=
          IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph
        rw [this]; exact hX)
    obtain ⟨e, he⟩ : ∃ e : ℕ, topologicalKrullDim Y = (e : WithBot ℕ∞) := by
      generalize topologicalKrullDim Y = a at hnb hdYn
      induction a using WithBot.recBotCoe with
      | bot => exact absurd rfl hnb
      | coe a =>
        induction a using ENat.recTopCoe with
        | top => exact absurd (top_le_iff.1 (WithBot.coe_le_coe.1 hdYn)) (ENat.coe_ne_top n)
        | coe a => exact ⟨a, rfl⟩
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · left
      exact inter_eq_empty_of_dim_zero hYc hYi hZ (hZY Y hY) (by rw [he, h0]; rfl)
    · right
      have heN : e < N := by rw [he] at hdY; exact_mod_cast hdY
      refine ⟨by omega, ?_⟩
      have := topologicalKrullDim_inter_le hYc hYi hZ (hZY Y hY) hpos he
      refine this.trans ?_
      exact_mod_cast (by omega : e - 1 ≤ N - 2)
  by_cases hall : ∀ Y ∈ S, Y ∩ Z = ∅
  · have : (U ∩ Z : Set X) = ∅ := by
      refine Set.eq_empty_of_subset_empty fun x hx => ?_
      obtain ⟨Y, hY, hxY⟩ := hUS hx.1
      have := hall Y hY
      exact (Set.eq_empty_iff_forall_notMem.1 this x) ⟨hxY, hx.2⟩
    rw [this]
    have : IsEmpty (∅ : Set X) := inferInstance
    rw [(topologicalKrullDim_eq_bot_iff_isEmpty _).2 this]
    exact WithBot.bot_lt_coe _
  · push Not at hall
    obtain ⟨Y0, hY0, hne0⟩ := hall
    have hN2 : 2 ≤ N := by
      rcases key Y0 hY0 with h | h
      · exact absurd h (Set.nonempty_iff_ne_empty.1 hne0)
      · exact h.1
    have hle : topologicalKrullDim (U ∩ Z : Set X) ≤ ((N - 2 : ℕ) : WithBot ℕ∞) := by
      haveI : Fintype S := hSfin.fintype
      refine topologicalKrullDim_le_of_subset_biUnion (A := fun Y : S => (Y : Set X)) Finset.univ
        (hUc.inter hZ) (fun Y => (hS Y.1 Y.2).1) ?_ ?_
      · intro x hx
        obtain ⟨Y, hY, hxY⟩ := hUS hx.1
        exact Set.mem_biUnion (Finset.mem_univ (⟨Y, hY⟩ : S)) hxY
      · intro Y _
        have : (U ∩ Z) ∩ (Y : Set X) = (Y : Set X) ∩ Z := by
          ext x; constructor
          · rintro ⟨⟨_, hz⟩, hy⟩; exact ⟨hy, hz⟩
          · rintro ⟨hy, hz⟩; exact ⟨⟨(hS Y.1 Y.2).2.2 hy, hz⟩, hy⟩
        rw [this]
        rcases key Y.1 Y.2 with h | h
        · rw [h]
          have : IsEmpty (∅ : Set X) := inferInstance
          rw [(topologicalKrullDim_eq_bot_iff_isEmpty _).2 this]
          exact bot_le
        · exact h.2
    exact lt_of_le_of_lt hle (by exact_mod_cast (by omega : N - 2 < N - 1))

end TopDim

section DenseB

open Stacks.Chow Stacks.Ample Stacks.SectionsVanishingOnSubscheme

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {L : X.Modules} [IsInvertibleModule X L]

/-- A general member of `V_m(P)` contains none of finitely many irreducible closed sets which miss
`P`. -/
theorem isGeneral_avoid [TopologicalSpace.NoetherianSpace X] (P : Set X) (hPf : P.Finite)
    (hPc : ∀ x ∈ P, IsClosed {x}) (m : ℤ) (hm : KLOS.Bertini.Step.GoodDeg f L P m)
    [FiniteDimensional k (VS f L P m)] (S : Set (Set X)) (hSfin : S.Finite)
    (hS : ∀ Y ∈ S, IsClosed Y ∧ IsIrreducible Y ∧ Disjoint Y P) :
    IsGeneral (k := k) (V := VS f L P m)
      (fun s => ∀ Y ∈ S, ¬ Y ⊆ KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec s)) := by
  haveI : Finite S := hSfin.to_subtype
  have h1 : ∀ Y : S, IsGeneral (k := k) (V := VS f L P m)
      (fun s => ¬ Y.1 ⊆ KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec s)) := by
    intro Y
    obtain ⟨hYc, hYi, hYP⟩ := hS Y.1 Y.2
    let D : X.IdealSheafData :=
      Scheme.IdealSheafData.vanishingIdeal (⟨Y.1, hYc⟩ : TopologicalSpace.Closeds X)
    have hD : (D.support : Set X) = Y.1 := Scheme.IdealSheafData.coe_support_vanishingIdeal _
    obtain ⟨η, hη⟩ := QuasiSober.sober hYi.closure isClosed_closure
    have hcl : closure {η} = Y.1 := by rw [hη.def, hYc.closure_eq]
    have hηY : η ∈ Y.1 := hcl ▸ subset_closure rfl
    have hPcl : IsClosed P := by
      have : P = ⋃ y ∈ P, {y} := (Set.biUnion_of_singleton P).symm
      rw [this]; exact hPf.isClosed_biUnion hPc
    have hηP : η ∈ (Scheme.IdealSheafData.vanishingIdeal
        (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)).support.compl := by
      intro hmem
      have hsupp := Scheme.IdealSheafData.coe_support_vanishingIdeal
        (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)
      have h2 : η ∈ ((Scheme.IdealSheafData.vanishingIdeal
        (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)).support : Set X) := hmem
      rw [hsupp] at h2
      have : η ∈ closure P := h2
      rw [hPcl.closure_eq] at this
      exact Set.disjoint_left.1 hYP hηY this
    obtain ⟨h, -⟩ := hm
    obtain ⟨t, ht⟩ := KLOS.Bertini.Step.exists_sec_notMem_zeroLocus _ m h η hηP
    have := KLOS.Bertini.Step.isGeneral_not_subset_zeroLocus_aux (f := f) (L := L) P m D
      ⟨t, fun hsub => ht (hsub (by rw [hD]; exact hηY))⟩
    rw [hD] at this
    exact this
  have := IsGeneral.forall_finite h1
  exact this.mono fun s hs Y hY => hs ⟨Y, hY⟩

/-- The base-locus avoidance condition is dense on tuples. -/
theorem dense_B [Infinite k] [TopologicalSpace.NoetherianSpace X] {n : ℕ}
    (hX : topologicalKrullDim X ≤ (n : WithBot ℕ∞)) (P : Set X) (hPf : P.Finite)
    (hPc : ∀ x ∈ P, IsClosed {x}) (m : ℤ) (hm : KLOS.Bertini.Step.GoodDeg f L P m)
    [FiniteDimensional k (VS f L P m)] (B : Set X) (hBc : IsClosed B) (hPB : Disjoint P B)
    (hB : topologicalKrullDim B < ((n - 1 : ℕ) : WithBot ℕ∞)) :
    ∀ c : ℕ, ∀ φ : (Fin c → VS f L P m) → k, IsPolyFn φ → (∃ s, φ s ≠ 0) →
      ∃ s, φ s ≠ 0 ∧ topologicalKrullDim
        ((⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s i))) ∩ B : Set X) <
          ((n - 1 - c : ℕ) : WithBot ℕ∞) := by
  intro c
  induction c with
  | zero =>
    intro φ _ hne
    obtain ⟨s, hs⟩ := hne
    refine ⟨s, hs, ?_⟩
    have : ((⋂ i : Fin 0, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s i))) ∩ B : Set X) = B := by
      rw [Set.iInter_of_empty, Set.univ_inter]
    rw [this]
    simpa using hB
  | succ c ih =>
    intro φ hφ hne
    let Q₁ : (Fin c → VS f L P m) → Prop := fun t => topologicalKrullDim
        ((⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (t i))) ∩ B : Set X) <
          ((n - 1 - c : ℕ) : WithBot ℕ∞)
    let Q : (Fin c → VS f L P m) → VS f L P m → Prop := fun t y => topologicalKrullDim
        (((⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (t i))) ∩ B) ∩
          KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec y) : Set X) <
          ((n - 1 - (c + 1) : ℕ) : WithBot ℕ∞)
    have h₂ : ∀ t, Q₁ t → IsGeneral (k := k) (Q t) := by
      intro t ht
      set U : Set X := (⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (t i))) ∩ B with hU
      have hUc : IsClosed U := by
        refine (isClosed_iInter fun i => ?_).inter hBc
        exact (Stacks.Chow.zeroSchemeOfSection X (tensorPowModule X L m) (sec (t i))).support.isClosed
      obtain ⟨S, hSf, hScl, hSirr, hUS⟩ :=
        TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hUc
      have hYU : ∀ Y ∈ S, Y ⊆ U := fun Y hY x hx => hUS ▸ ⟨Y, hY, hx⟩
      have hgen := isGeneral_avoid P hPf hPc m hm S hSf (fun Y hY => ⟨hScl Y hY, hSirr Y hY,
        Set.disjoint_of_subset_left (fun x hx => (hYU Y hY hx).2) hPB.symm⟩)
      refine hgen.mono fun y hy => ?_
      have := dim_inter_lt hX hSf (fun Y hY => ⟨hScl Y hY, hSirr Y hY, hYU Y hY⟩)
        (fun x hx => by rw [hUS] at hx; exact hx) hUc
        (Stacks.Chow.zeroSchemeOfSection X (tensorPowModule X L m) (sec y)).support.isClosed hy
        (n - 1 - c) ht
      have e2 : n - 1 - c - 1 = n - 1 - (c + 1) := by omega
      rw [e2] at this
      exact this
    obtain ⟨s, hs, h1, h2⟩ := dense_cons Q₁ ih Q h₂ hφ hne
    refine ⟨s, hs, ?_⟩
    have hT : (⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s i))) =
        KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s 0)) ∩
          ⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (Fin.tail s i)) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.tail]
      exact ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun h i => Fin.cases h.1 h.2 i⟩
    rw [hT]
    have : ((KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s 0)) ∩
        ⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (Fin.tail s i))) ∩ B : Set X) =
        (((⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (Fin.tail s i))) ∩ B) ∩
          KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s 0)) : Set X) := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    rw [this]
    exact h2

/-- `V_m(P)` is finite-dimensional. -/
theorem finiteDimensional_VS [IsProper f] (P : Set X) (m : ℤ) :
    FiniteDimensional k (VS f L P m) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f
      (Stacks.Ample.tensorPowModule X L m)) := by
    have : (Stacks.Ample.tensorPowModule X L m).IsCoherent :=
      Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
    have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
      (Stacks.Ample.tensorPowModule X L m)
    exact LinearEquiv.finiteDimensional
      (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm
  exact Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective

/-- Over an infinite field, a dense predicate and a general one have a common solution. -/
theorem exists_dense_general [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (S R : V → Prop) (hS : IsGeneral (k := k) S)
    (hR : ∀ φ : V → k, IsPolyFn φ → (∃ s, φ s ≠ 0) → ∃ s, φ s ≠ 0 ∧ R s) :
    ∃ s, S s ∧ R s := by
  obtain ⟨F, hF, hSF⟩ := hS
  have hne : ∃ s : V, MvPolynomial.eval (coords s) F ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hF
    refine MvPolynomial.funext fun c => ?_
    have := hcon ((Module.finBasis k V).equivFun.symm c)
    have hc : coords ((Module.finBasis k V).equivFun.symm c) = c := by
      funext i; simp [coords, Finsupp.single_apply]
    rw [hc] at this
    simpa using this
  obtain ⟨s, hs, hRs⟩ := hR _ (isPolyFn_eval F) hne
  exact ⟨s, hSF s hs, hRs⟩

theorem dim_lt_zero_empty {T : Set X} (h : topologicalKrullDim T < ((0 : ℕ) : WithBot ℕ∞)) :
    T = ∅ := by
  have hb : topologicalKrullDim T = ⊥ := by
    generalize topologicalKrullDim T = a at h
    induction a using WithBot.recBotCoe with
    | bot => rfl
    | coe a => exact absurd (WithBot.coe_lt_coe.1 h) (by simp)
  rw [topologicalKrullDim_eq_bot_iff_isEmpty] at hb
  exact Set.eq_empty_of_isEmpty T

/-- **The tuple in Bertini's theorem, in the vocabulary of `Bertini/Tuple`.** -/
theorem exists_stacks_tuple [CharZero k] [IsProper f] (hX : NPVar X k f) {d : ℕ}
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) (hL : Scheme.Modules.IsAmple X L)
    (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x}) (B : Set X) (hBc : IsClosed B)
    (hPB : Disjoint P B) (hB : topologicalKrullDim B < (d : WithBot ℕ∞)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ t : Fin d → VS f L P m,
      (∀ j, j ≤ d → IsIrreducible (⋂ (i : Fin d) (_ : i.val < j),
          KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (t i))) ∧
        topologicalKrullDim (⋂ (i : Fin d) (_ : i.val < j),
          KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (t i)) : Set X) =
            ((d + 1 - j : ℕ) : WithBot ℕ∞)) ∧
      ((⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (t i))) ∩ B : Set X) = ∅ ∧
      P ⊆ ⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (t i)) := by
  haveI : Infinite k := CharZero.infinite k
  haveI : IsNoetherian X := isNoetherian_of_isProjectiveHom hX.proj
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  have hdX' : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞) := hdX
  obtain ⟨m₀, hm₀⟩ := KLOS.Bertini.Tuple.exists_isGeneral_good hX hdX' hL P hPf hPc
  have hL' : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL
  obtain ⟨n₀, hn₀⟩ := KLOS.Bertini.Step.exists_goodDeg f L hL' P
  obtain ⟨m, hmm⟩ : ∃ m : ℕ, max (max m₀ n₀) 1 ≤ (m : ℤ) :=
    ⟨(max (max m₀ n₀) 1).toNat, Int.self_le_toNat _⟩
  have hm1 : (1 : ℤ) ≤ m := le_trans (le_max_right _ _) hmm
  have hm2 : m₀ ≤ (m : ℤ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmm
  have hm3 : n₀ ≤ (m : ℤ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmm
  haveI : FiniteDimensional k (VS f L P m) := finiteDimensional_VS P m
  -- the general part: GI and the right dimension for every initial segment
  let Pj : (j : ℕ) → (Fin j → VS f L P m) → Prop := fun j t =>
    GI f (tupleIdeal (tensorPowModule X L m) fun i => sec (t i)) ∧
      topologicalKrullDim (⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (t i)) : Set X) =
        ((d + 1 - j : ℕ) : WithBot ℕ∞)
  have hgen : ∀ j : Fin (d + 1), IsGeneral (k := k) (V := Fin d → VS f L P m)
      (fun t => Pj j.1 (fun i : Fin j.1 => t (Fin.castLE (by have := j.2; omega) i))) := by
    intro j
    have hj : j.1 ≤ d := by have := j.2; omega
    have h1 := hm₀ m hm2 j.1 (by have := j.2; omega)
    refine IsGeneral.comap_surj (k := k)
      (LinearMap.funLeft k (VS f L P m) (Fin.castLE hj))
      (LinearMap.funLeft_surjective_of_injective k _ _ (Fin.castLE_injective hj)) h1
  have hS := IsGeneral.forall_finite hgen
  have hdense := dense_B (f := f) (L := L) (n := d + 1) hdX'.le P hPf hPc m
    (hn₀ m hm3) B hBc hPB (by simpa using hB) d
  obtain ⟨t, hSt, hRt⟩ := exists_dense_general _ _ hS hdense
  refine ⟨m, by exact_mod_cast hm1, t, ?_, ?_, ?_⟩
  · intro j hj
    have hjj : j < d + 1 := by omega
    obtain ⟨hGI, hdim⟩ := hSt ⟨j, hjj⟩
    have hset : (⋂ (i : Fin d) (_ : i.val < j),
        KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (t i))) =
        ⋂ i : Fin j, KLOS.Bertini.zeroLocus (tensorPowModule X L m)
          (sec (t (Fin.castLE hj i))) := by
      ext x
      simp only [Set.mem_iInter]
      constructor
      · intro h i; exact h _ (by simp)
      · intro h i hi; exact h ⟨i.val, hi⟩
    rw [hset]
    refine ⟨?_, hdim⟩
    have := GI.isIrreducible hGI
    rwa [← iInter_zeroLocus_eq_support] at this
  · exact dim_lt_zero_empty (by simpa using hRt)
  · intro x hx
    exact Set.mem_iInter.2 fun i =>
      KLOS.Bertini.Tuple.Proved.mem_zeroLocus_of_mem_VS f L P m (t i) x hx


end DenseB

end KLOS.P648.Hodge.GoodTuple

end
