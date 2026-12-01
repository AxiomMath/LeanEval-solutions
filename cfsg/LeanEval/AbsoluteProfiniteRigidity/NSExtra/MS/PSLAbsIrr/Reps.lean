module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.ClassNumber
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.IsoTypesL
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.IsoTypesLift

/-!
# Overlay: `exists_reps'` and `scheme_absIrred'`

`PSL.isoTypes_le`, `classNumber_le`, `exists_reps`, `scheme_absIrred` re-derived from our
primed leaf lemmas (`isoTypes_L_le_nonabelian'`, `isoTypes_lift_le_nonabelian'`,
`classNumber_quot_le_nonabelian'`).

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open NikolovSegal.MS.PSL CFSG.LocalAnalysis.ComponentInitial.LinearFlag Matrix

/-- **B, non-abelian case**, from the primed leaf lemmas. -/
theorem isoTypes_le_nonabelian' (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ, ∀ n : ℕ,
    3 ≤ n → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ∃ I : Set (Subgroup (projectiveSL n K)), I ⊆ absIrredFamily n K ∧
        Nat.card I ≤ Fintype.card K ^ (c * n) ∧
        ∀ L ∈ absIrredFamily n K, ¬ (∀ x ∈ L, ∀ y ∈ L, x * y = y * x) →
          ∃ L' ∈ I, Nonempty (lift L ≃* lift L') := by
  classical
  obtain ⟨c1, h1⟩ := isoTypes_L_le_nonabelian' hCFSG
  obtain ⟨c2, h2⟩ := isoTypes_lift_le_nonabelian' hCFSG
  refine ⟨c1 + c2, fun n hn K _ _ _ => ?_⟩
  obtain ⟨S, hS, hSc, hSr⟩ := h1 n hn K
  choose J hJ hJc hJr using fun L₀ => h2 n hn K L₀
  have hSfin : S.Finite := Set.toFinite S
  refine ⟨⋃ L₀ ∈ S, J L₀, Set.iUnion₂_subset fun L₀ _ => hJ L₀, ?_, ?_⟩
  · have hfin : ∀ L₀, (J L₀).Finite := fun L₀ => Set.toFinite _
    have heq : (⋃ L₀ ∈ S, J L₀) =
        ↑(hSfin.toFinset.biUnion fun L₀ => (hfin L₀).toFinset) := by
      ext x; simp
    rw [Nat.card_coe_set_eq, heq, Set.ncard_coe_finset]
    have hb : ∀ L₀ ∈ hSfin.toFinset, ((hfin L₀).toFinset).card ≤ Fintype.card K ^ (c2 * n) := by
      intro L₀ _
      rw [← Set.ncard_eq_toFinset_card _ (hfin L₀), ← Nat.card_coe_set_eq]
      exact hJc L₀
    refine (Finset.card_biUnion_le_card_mul _ _ _ hb).trans ?_
    have hS' : hSfin.toFinset.card ≤ Fintype.card K ^ (c1 * n) := by
      rw [← Set.ncard_eq_toFinset_card _ hSfin, ← Nat.card_coe_set_eq]
      exact hSc
    calc _ ≤ Fintype.card K ^ (c1 * n) * Fintype.card K ^ (c2 * n) := Nat.mul_le_mul hS' le_rfl
      _ = _ := by rw [← pow_add]; congr 1; ring
  · intro L hL hc
    obtain ⟨L₀, h0, he⟩ := hSr L hL hc
    obtain ⟨L', hL', hi⟩ := hJr L₀ L hL hc he
    exact ⟨L', Set.mem_biUnion h0 hL', hi⟩

/-- **B** (isomorphism types, CFSG).  There is `I ⊆ D` with `≤ |K|^{cn}` members such that every
member of `D` has lift isomorphic to the lift of a member of `I`.

Sketch: `H = lift L ≥ Z = scalars`, `H/Z ≅ L` is `T^k` (`T` non-abelian simple) or elementary
abelian `r^a`.  Abelian case: `H` is of symplectic type (`H' ≤ Z`, `Z = μ_{gcd}`), `r^a`-extension
classes are few (P. Hall: extraspecial × cyclic; `r^a = n`-ish), `≤ |K|^{cn}`.  Non-abelian:
`k ≤ log₂ n` (tensor decomposition / rank bound), `T` from the CFSG catalogue with `|T| ≤ |K|^{n²}`;
element orders of `GL_n(K)` (`p'`-orders `< |K|^n`) bound the rank of Lie type `T` and alternating
degree `≤ 3n+3` (2/3-ranks, `LieC.card_le_pow_of_exponent`); then `T^k` has `≤ |K|^{cn}` choices
(also with the central extension by `Z ≤ K^×`: Schur multiplier orders `≤ |T|`-bounded, counted by
`|H²(T^k, Z)|` — finitely many iso types of central extensions with prescribed `Z`). -/
theorem isoTypes_le' (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ∃ I : Set (Subgroup (projectiveSL n K)), I ⊆ absIrredFamily n K ∧
        Nat.card I ≤ Fintype.card K ^ (c * n) ∧
        ∀ L ∈ absIrredFamily n K, ∃ L' ∈ I, Nonempty (lift L ≃* lift L') := by
  classical
  obtain ⟨c1, h1⟩ := isoTypes_le_comm
  obtain ⟨c2, h2⟩ := isoTypes_le_nonabelian' hCFSG
  refine ⟨max c1 c2 + 1, fun n hn K _ _ _ => ?_⟩
  obtain ⟨I1, hI1, hc1, hr1⟩ := h1 n hn K
  obtain ⟨I2, hI2, hc2, hr2⟩ := h2 n hn K
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  refine ⟨I1 ∪ I2, Set.union_subset hI1 hI2, ?_, ?_⟩
  · have hf : (I1 ∪ I2).Finite := Set.toFinite _
    rw [Nat.card_coe_set_eq] at hc1 hc2 ⊢
    refine (Set.ncard_union_le _ _).trans ?_
    have e1 : Fintype.card K ^ (c1 * n) ≤ Fintype.card K ^ (max c1 c2 * n) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (le_max_left _ _))
    have e2 : Fintype.card K ^ (c2 * n) ≤ Fintype.card K ^ (max c1 c2 * n) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (le_max_right _ _))
    have e3 : 2 * Fintype.card K ^ (max c1 c2 * n) ≤ Fintype.card K ^ ((max c1 c2 + 1) * n) := by
      calc 2 * Fintype.card K ^ (max c1 c2 * n)
          ≤ Fintype.card K ^ n * Fintype.card K ^ (max c1 c2 * n) := by
            gcongr
            calc 2 ≤ Fintype.card K := hq
              _ = Fintype.card K ^ 1 := (pow_one _).symm
              _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
        _ = _ := by rw [← pow_add]; congr 1; ring
    omega
  · intro L hL
    by_cases hc : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x
    · obtain ⟨L', hL', hi⟩ := hr1 L hL hc
      exact ⟨L', Or.inl hL', hi⟩
    · obtain ⟨L', hL', hi⟩ := hr2 L hL hc
      exact ⟨L', Or.inr hL', hi⟩

/-- **C, non-abelian case** (CFSG).  `L ≅ T^k`; `k(Ĺ) ≤ |Z| k(L)` with `|Z| ≤ |K|`. -/
theorem classNumber_le_nonabelian' (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], ∀ L ∈ absIrredFamily n K,
      ¬ (∀ x ∈ L, ∀ y ∈ L, x * y = y * x) →
      Nat.card (ConjClasses (lift L)) ≤ Fintype.card K ^ (c * n) := by
  obtain ⟨c, hc⟩ := classNumber_quot_le_nonabelian' hCFSG
  refine ⟨c + 1, fun n hn K _ _ _ L hL hnc => ?_⟩
  let f : lift L →* L :=
    (((CFSG.LocalAnalysis.ComponentInitial.LinearFlag.proj n K).comp (lift L).subtype).codRestrict L
      fun x => x.2)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨g, hg⟩ := CFSG.LocalAnalysis.ComponentInitial.LinearFlag.proj_surjective n K y.1
    exact ⟨⟨g, by show proj n K g ∈ L; rw [hg]; exact y.2⟩, Subtype.ext hg⟩
  have hker : Nat.card f.ker ≤ Fintype.card K := by
    have hmem : ∀ z : f.ker, (z.1 : lift L).1 ∈
        CFSG.LocalAnalysis.ComponentInitial.LinearFlag.scalars n K := by
      intro z
      have h1 := z.2
      rw [MonoidHom.mem_ker] at h1
      have h2 : (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.proj n K) (z.1 : lift L).1 = 1 :=
        congrArg Subtype.val h1
      rw [← MonoidHom.mem_ker, CFSG.LocalAnalysis.ComponentInitial.LinearFlag.ker_proj] at h2
      exact h2
    have hinj : Function.Injective (fun z : f.ker => (⟨(z.1 : lift L).1, hmem z⟩ :
        CFSG.LocalAnalysis.ComponentInitial.LinearFlag.scalars n K)) := by
      intro a b hab
      have hab' := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext hab')
    refine (Nat.card_le_card_of_injective _ hinj).trans ?_
    have := CFSG.LocalAnalysis.ComponentInitial.LinearFlag.card_scalars_dvd (K := K)
      (n := n) (by omega)
    exact (Nat.le_of_dvd (by have := Fintype.one_lt_card (α := K); simp [Nat.card_eq_fintype_card]; omega) this).trans
      (by simp [Nat.card_eq_fintype_card])
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  calc Nat.card (ConjClasses (lift L)) ≤ Nat.card f.ker * Nat.card (ConjClasses L) :=
        card_conjClasses_le_ker_mul f hf
    _ ≤ Fintype.card K * Fintype.card K ^ (c * n) :=
        Nat.mul_le_mul hker (hc n hn K L hL hnc)
    _ ≤ Fintype.card K ^ (n) * Fintype.card K ^ (c * n) :=
        Nat.mul_le_mul_right _ (by
          calc Fintype.card K = Fintype.card K ^ 1 := (pow_one _).symm
            _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega))
    _ = Fintype.card K ^ ((c + 1) * n) := by rw [← pow_add]; congr 1; ring

/-- **C** (class numbers, CFSG).  `k(Ĺ) ≤ |K|^{cn}` for `L ∈ D`.

Sketch: `k(H) ≤ |Z|·k(H/Z)`-type bound (`k(H) ≤ |Z| k(H/Z)`), `|Z| ≤ |K|`; `k(T^k) = k(T)^k` and
per-family bounds `k(T) ≤ (2q')^{rank}` (Lie type, `k(G(q')) ≤ c q'^{rank}`; Fulman–Guralnick),
`k(A_m) ≤ 2^m` (partitions), combined with the rank bounds of **B** (`q'^{rank} ≤ c|K|^n`).
Elementary abelian case: `k = |H/Z|·…` bounded by `|H| ≤ |K|^{cn}`. -/
theorem classNumber_le' (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], ∀ L ∈ absIrredFamily n K,
      Nat.card (ConjClasses (lift L)) ≤ Fintype.card K ^ (c * n) := by
  obtain ⟨c1, h1⟩ := classNumber_le_comm
  obtain ⟨c2, h2⟩ := classNumber_le_nonabelian' hCFSG
  refine ⟨max c1 c2, fun n hn K _ _ _ L hL => ?_⟩
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  by_cases hc : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x
  · exact (h1 n hn K L hL hc).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (le_max_left _ _)))
  · exact (h2 n hn K L hL hc).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (le_max_right _ _)))


/-- **Class representatives** for the absolutely irreducible family: from the counts **A**, **B**,
**C**, the members of `absIrredFamily n K` fall into `≤ |K|^{cn}` `conjAut`-orbits. -/
theorem exists_reps' (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ, ∀ n : ℕ,
    3 ≤ n → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ∃ R0 : Finset (Subgroup (projectiveSL n K)), R0.card ≤ Fintype.card K ^ (c * n) ∧
        ∀ L ∈ absIrredFamily n K, ∃ r ∈ R0, ∃ A : Matrix.GeneralLinearGroup (Fin n) K,
          r.map (conjAut n K A).toMonoidHom = L := by
  classical
  obtain ⟨cB, hB⟩ := isoTypes_le' hCFSG
  obtain ⟨cC, hC⟩ := classNumber_le' hCFSG
  refine ⟨cB + cC, fun n hn K _ _ _ => ?_⟩
  obtain ⟨I, hID, hIc, hIiso⟩ := hB n hn K
  have hR : ∀ L' : Subgroup (projectiveSL n K), ∃ R : Set (Subgroup (projectiveSL n K)),
      L' ∈ I → R ⊆ absIrredFamily n K ∧ Nat.card R ≤ Fintype.card K ^ (cC * n) ∧
        ∀ L ∈ absIrredFamily n K, Nonempty (lift L ≃* lift L') →
          ∃ r ∈ R, ∃ A : Matrix.GeneralLinearGroup (Fin n) K,
            r.map (conjAut n K A).toMonoidHom = L := by
    intro L'
    by_cases h : L' ∈ I
    · obtain ⟨R, hRS, hRc, hRr⟩ := modules_le_classNumber (n := n) (K := K) (lift L')
        {L | L ∈ absIrredFamily n K ∧ Nonempty (lift L ≃* lift L')}
        (fun L hL => hL.1) (fun L hL => hL.2)
      refine ⟨R, fun _ => ⟨fun r hr => (hRS hr).1, hRc.trans (hC n hn K L' (hID h)), ?_⟩⟩
      intro L hL hi
      exact hRr L ⟨hL, hi⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose R hR using hR
  have hfin : ∀ L', (R L').Finite := fun _ => Set.toFinite _
  have hIfin : I.Finite := Set.toFinite _
  let R0 : Finset (Subgroup (projectiveSL n K)) :=
    hIfin.toFinset.biUnion (fun L' => (hfin L').toFinset)
  have hR0 : R0.card ≤ Fintype.card K ^ ((cB + cC) * n) := by
    calc R0.card ≤ ∑ L' ∈ hIfin.toFinset, ((hfin L').toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _L' ∈ hIfin.toFinset, Fintype.card K ^ (cC * n) := by
          apply Finset.sum_le_sum
          intro L' hL'
          have := (hR L' ((hIfin.mem_toFinset).1 hL')).2.1
          rwa [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (hfin L')] at this
      _ = Nat.card I * Fintype.card K ^ (cC * n) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hIfin]
      _ ≤ Fintype.card K ^ (cB * n) * Fintype.card K ^ (cC * n) := by
          gcongr
      _ = _ := by rw [← pow_add, ← add_mul]
  refine ⟨R0, hR0, fun L hL => ?_⟩
  obtain ⟨L', hL', hiso⟩ := hIiso L hL
  obtain ⟨r, hr, A, hA⟩ := (hR L' hL').2.2 L hL hiso
  refine ⟨r, ?_, A, hA⟩
  simp only [R0, Finset.mem_biUnion, Set.Finite.mem_toFinset]
  exact ⟨L', hL', by simpa using hr⟩

/-- **Scheme 3** (C6, C7, C5, C8, S: absolutely irreducible; deep leaf), from the counts
**A**, **B**, **C**: `X L = N(L)`, representatives = normalizers of the `conjAut`-class
representatives found above. -/
theorem scheme_absIrred' (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ, ∀ n : ℕ,
    3 ≤ n → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      HasScheme {L : Subgroup (projectiveSL n K) | IsCharSimpleSub L ∧ L ≠ ⊤ ∧
        IsSemisimpleRep (lift L) ∧ IsScalarCommutant (lift L)} (Fintype.card K ^ (c * n)) := by
  classical
  obtain ⟨cB, hB⟩ := isoTypes_le' hCFSG
  obtain ⟨cC, hC⟩ := classNumber_le' hCFSG
  refine ⟨cB + cC, fun n hn K _ _ _ => ?_⟩
  obtain ⟨I, hID, hIc, hIiso⟩ := hB n hn K
  haveI : IsSimpleGroup (projectiveSL n K) := isSimpleGroup_projectiveSL' hn
  have hR : ∀ L' : Subgroup (projectiveSL n K), ∃ R : Set (Subgroup (projectiveSL n K)),
      L' ∈ I → R ⊆ absIrredFamily n K ∧ Nat.card R ≤ Fintype.card K ^ (cC * n) ∧
        ∀ L ∈ absIrredFamily n K, Nonempty (lift L ≃* lift L') →
          ∃ r ∈ R, ∃ A : Matrix.GeneralLinearGroup (Fin n) K,
            r.map (conjAut n K A).toMonoidHom = L := by
    intro L'
    by_cases h : L' ∈ I
    · obtain ⟨R, hRS, hRc, hRr⟩ := modules_le_classNumber (n := n) (K := K) (lift L')
        {L | L ∈ absIrredFamily n K ∧ Nonempty (lift L ≃* lift L')}
        (fun L hL => hL.1) (fun L hL => hL.2)
      refine ⟨R, fun _ => ⟨fun r hr => (hRS hr).1, hRc.trans (hC n hn K L' (hID h)), ?_⟩⟩
      intro L hL hi
      exact hRr L ⟨hL, hi⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose R hR using hR
  have hfin : ∀ L', (R L').Finite := fun _ => Set.toFinite _
  have hIfin : I.Finite := Set.toFinite _
  let R0 : Finset (Subgroup (projectiveSL n K)) :=
    hIfin.toFinset.biUnion (fun L' => (hfin L').toFinset)
  have hR0 : R0.card ≤ Fintype.card K ^ ((cB + cC) * n) := by
    calc R0.card ≤ ∑ L' ∈ hIfin.toFinset, ((hfin L').toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _L' ∈ hIfin.toFinset, Fintype.card K ^ (cC * n) := by
          apply Finset.sum_le_sum
          intro L' hL'
          have := (hR L' ((hIfin.mem_toFinset).1 hL')).2.1
          rwa [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (hfin L')] at this
      _ = Nat.card I * Fintype.card K ^ (cC * n) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hIfin]
      _ ≤ Fintype.card K ^ (cB * n) * Fintype.card K ^ (cC * n) := by
          gcongr
      _ = _ := by rw [← pow_add, ← add_mul]
  refine ⟨fun L : Subgroup (projectiveSL n K) => Subgroup.normalizer (L : Set (projectiveSL n K)),
    ?_, ?_, (fun r : Subgroup (projectiveSL n K) => Subgroup.normalizer (r : Set _)) ''
      (R0 : Set (Subgroup (projectiveSL n K))), ?_, ?_⟩
  · rintro L ⟨⟨hbot, _⟩, htop, -, -⟩
    refine ⟨Subgroup.le_normalizer, fun h => ?_⟩
    haveI : L.Normal := Subgroup.normalizer_eq_top_iff.1 h
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with h1 | h1
    · exact hbot h1
    · exact htop h1
  · intro α L _ hα
    beta_reduce
    rw [Subgroup.map_equiv_normalizer_eq, hα]
  · have h1 : Set.ncard ((fun r : Subgroup (projectiveSL n K) => Subgroup.normalizer (r : Set (projectiveSL n K))) ''
        (R0 : Set (Subgroup (projectiveSL n K)))) ≤ R0.card := by
      refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset]
    rw [Nat.card_coe_set_eq]
    exact h1.trans hR0
  · intro L hL
    obtain ⟨L', hL', hiso⟩ := hIiso L hL
    obtain ⟨r, hr, A, hA⟩ := (hR L' hL').2.2 L hL hiso
    refine ⟨Subgroup.normalizer (r : Set _), ⟨r, ?_, rfl⟩, conjAut n K A, ?_⟩
    · simp only [R0, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨L', hL', by simpa using hr⟩
    · show (Subgroup.normalizer (r : Set _)).map (conjAut n K A).toMonoidHom =
        Subgroup.normalizer (L : Set _)
      rw [Subgroup.map_equiv_normalizer_eq, hA]


end NikolovSegal.MS.APR
