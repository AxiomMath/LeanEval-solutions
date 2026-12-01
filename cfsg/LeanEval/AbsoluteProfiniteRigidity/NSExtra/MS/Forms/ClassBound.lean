module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilySp
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilySU
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilyOmega
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.MinIndex
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.Families
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.Engine
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived
public import CFSG.Adapters.TauCetiLieModels
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.OutClassical
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.LieMinIndexSp
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.LieMinIndexU
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.LieMinIndexOOdd
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.LieMinIndexOPlus
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.LieMinIndexOMinus

/-!
# Forms families: `ClassBoundT` (`Classical/Families.lean` leaves)

`BLUEPRINT-MSForms.md` §5.
* `classBoundT_stated_large`: `PSU_n` (`n ≥ 5`), `PSp_{2n}` (`n ≥ 3`), `PΩ_{2n+1}` (`n ≥ 3`),
  `PΩ⁺_{2n}` (`n ≥ 5`), `PΩ⁻_{2n}` (`n ≥ 4`): natural schemes (`statedSp_hasScheme` …) +
  `MS.classBoundConst_of_scheme` + `MS.classBoundT_of_classBoundConst` with a min-index bound.
* `classBoundT_stated_small`: `n ≤ 4`: bounded dimension, engine
  `MS.LieC.classBoundT_of_linearModel` with the conjugation representation `S → GL(M_ι(K))`.
* `classBoundT_twistedA_forms` … : statements, via the corpus models
  `CFSG.Models.lieModel_twistedA` etc. (`CFSG/Adapters/TauCetiLieModels.lean`; as in
  `NSExtra/T1/Outer/ClassNumberPoly.lean`).

**References.** Mann–Shalev, as used in Nikolov–Segal, Ann. Math. 165 (2007) (arXiv 1102.3037); minimal indices: Landazuri–Seitz, J. Algebra 32 (1974), and Liebeck–Shalev / Kleidman–Liebeck Ch. 5.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open CFSG.Open TauCeti

universe u

/-- Arithmetic: `|Out| · |K|^(c n) ≤ m^(4(4c+5))` from `Q^n' ≤ 4 m²`. -/
theorem classBoundT_arith {c n n' f Q kk m O : ℕ} (hQ : 2 ≤ Q) (hn' : 2 ≤ n') (hnn : n ≤ 2 * n')
    (hf : f ≤ Q) (hK : kk ≤ Q ^ 2) (hqm : Q ^ n' ≤ 4 * m ^ 2) (hm : 2 ≤ m)
    (hO : O ≤ 24 * (n + 1) * f) : O * kk ^ (c * n) ≤ m ^ (4 * (4 * c + 5)) := by
  have h1 : kk ^ (c * n) ≤ Q ^ (4 * c * n') := by
    calc kk ^ (c * n) ≤ (Q ^ 2) ^ (c * n) := Nat.pow_le_pow_left hK _
      _ = Q ^ (2 * (c * n)) := by rw [← pow_mul]
      _ ≤ Q ^ (4 * c * n') := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h24 : 24 ≤ Q ^ 5 := by
    calc 24 ≤ 2 ^ 5 := by norm_num
      _ ≤ Q ^ 5 := Nat.pow_le_pow_left hQ 5
  have hn1 : n + 1 ≤ Q ^ (2 * n') := by
    calc n + 1 ≤ 2 * n' + 1 := by omega
      _ ≤ 2 ^ (2 * n') := Nat.lt_two_pow_self
      _ ≤ Q ^ (2 * n') := Nat.pow_le_pow_left hQ _
  have h2 : O ≤ Q ^ (5 * n') := by
    calc O ≤ 24 * (n + 1) * f := hO
      _ ≤ Q ^ 5 * Q ^ (2 * n') * Q ^ 1 := by
          gcongr
          simpa using hf
      _ = Q ^ (5 + 2 * n' + 1) := by rw [← pow_add, ← pow_add]
      _ ≤ Q ^ (5 * n') := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : O * kk ^ (c * n) ≤ (Q ^ n') ^ (4 * c + 5) := by
    calc O * kk ^ (c * n) ≤ Q ^ (5 * n') * Q ^ (4 * c * n') := Nat.mul_le_mul h2 h1
      _ = (Q ^ n') ^ (4 * c + 5) := by rw [← pow_add, ← pow_mul]; congr 1; ring
  have hm4 : 4 * m ^ 2 ≤ m ^ 4 := by
    have h4 : 4 ≤ m ^ 2 := by nlinarith
    calc 4 * m ^ 2 ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ h4
      _ = m ^ 4 := by ring
  calc O * kk ^ (c * n) ≤ (Q ^ n') ^ (4 * c + 5) := h3
    _ ≤ (m ^ 4) ^ (4 * c + 5) := Nat.pow_le_pow_left (hqm.trans hm4) _
    _ = m ^ (4 * (4 * c + 5)) := by rw [← pow_mul]

/-- Every proper subgroup has index at least `minMaxIndex`. -/
theorem minMaxIndex_le_index {T : Type} [Group T] [Finite T] (H : Subgroup T) (hH : H ≠ ⊤) :
    RandomGeneration.minMaxIndex T ≤ H.index := by
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have hmem : M.index ∈ (fun M : Subgroup T => M.index) '' {M | IsCoatom M} := ⟨M, hM, rfl⟩
  exact (Nat.sInf_le hmem).trans (Nat.le_of_dvd
    (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (Subgroup.index_dvd_of_le hHM))

/-- Assembly: a natural scheme, an `|Out|` bound and a minimal index bound give `ClassBoundT`. -/
theorem classBoundT_tail (hCFSG : TauCeti.ClassificationStatement.{u}) {T : Type} [Group T]
    [Finite T] (hs : IsSimpleGroup T) {G : Type} [Group G] (e : ULift.{u} G ≃* T)
    {c c0 n n' f Q kk : ℕ}
    (hsch : HasScheme {L : Subgroup T | IsCharSimpleSub L ∧ L ≠ ⊤} (kk ^ (c * n)))
    (hc : c ≤ c0) (hout : (MulAut.conj (G := T)).range.index ≤ 24 * (n + 1) * f)
    (hQ : 2 ≤ Q) (hn' : 2 ≤ n') (hnn : n ≤ 2 * n') (hf : f ≤ Q) (hK : kk ≤ Q ^ 2)
    (hqm : Q ^ n' ≤ 4 * RandomGeneration.minMaxIndex T ^ 2) :
    ClassBoundT.{u} (4 * (4 * c0 + 5)) (ULift.{u} G) := by
  haveI := hs.toNontrivial
  have hm2 := RandomGeneration.two_le_minMaxIndex T
  have hconst : ClassBoundConst.{u} ((24 * (n + 1) * f) * kk ^ (c * n)) (ULift.{u} G) := by
    rintro A _ _ S' hS' ⟨e'⟩
    have hnab : ¬ IsMulCommutative T := by
      intro hT
      apply hS'.2.2.1
      refine IsMulCommutative.mk (Std.Commutative.mk fun a b => ?_)
      apply (e'.trans e).injective
      simp only [map_mul]
      exact hT.is_comm.comm _ _
    obtain ⟨R, hR, hcl⟩ := classBoundConst_of_scheme.{u}
      (NikolovSegal.outDerivedBound_of_classification hCFSG) hs hnab hsch A S' hS'
      ⟨e'.trans e⟩
    exact ⟨R, hR.trans (Nat.mul_le_mul_right _ hout), hcl⟩
  have hB := classBoundT_arith (c := c) (n := n) (n' := n') (f := f) (Q := Q) (kk := kk)
    (m := RandomGeneration.minMaxIndex T) (O := 24 * (n + 1) * f) hQ hn' hnn hf hK hqm hm2 le_rfl
  refine classBoundT_of_classBoundConst hconst (m := RandomGeneration.minMaxIndex T) ?_
    (hB.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))
  intro H hH
  have := minMaxIndex_le_index (H.map (e : ULift.{u} G →* T)) (fun h => hH (by
    rw [← Subgroup.comap_map_eq_self_of_injective (f := (e : ULift.{u} G →* T)) e.injective H, h, Subgroup.comap_top]))
  rwa [Subgroup.index_map_equiv] at this

/-- A finite field of cardinality `p ^ g` (`p` prime, `g ≠ 0`) has characteristic `p`. -/
theorem charP_of_card_eq_pow {K : Type} [Field K] [Fintype K] {p g : ℕ} (hp : p.Prime)
    (hg : g ≠ 0) (h : Fintype.card K = p ^ g) : CharP K p := by
  have h0 : ((p : K)) ^ g = 0 := by
    have := FiniteField.cast_card_eq_zero K
    rw [h] at this
    simpa using this
  exact (CharP.charP_iff_prime_eq_zero hp).2 ((pow_eq_zero_iff hg).1 h0)

/-- If `T` is not simple, `ClassBoundT` holds vacuously for any group isomorphic to it. -/
theorem classBoundT_of_not_simple {G T : Type} [Group G] [Group T] (e : ULift.{u} G ≃* T)
    (hs : ¬ IsSimpleGroup T) (C : ℕ) : ClassBoundT.{u} C (ULift.{u} G) := by
  rintro A _ _ S' hS' ⟨e'⟩
  haveI := hS'.2.1
  exact absurd (MulEquiv.isSimpleGroup (e'.trans e).symm) hs

/-- A prime power `p ^ f` with `f ≥ 1` is at least `2`. -/
theorem two_le_pow_of_prime {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) : 2 ≤ p ^ f :=
  hp.two_le.trans (Nat.le_self_pow (by omega) p)

/-- For a prime `p`, `f ≤ p ^ f`. -/
theorem le_pow_of_prime {p f : ℕ} (hp : p.Prime) : f ≤ p ^ f :=
  (Nat.lt_pow_self hp.one_lt).le

/-- The symplectic family. -/
theorem classBoundT_sp (hCFSG : TauCeti.ClassificationStatement.{u}) {c c0 : ℕ} (hc : c ≤ c0)
    (hsch : ∀ n : ℕ, 3 ≤ n → ∀ (K : Type) [Field K] [Fintype K],
      IsSimpleGroup (StatedProj (StatedSp n K)) →
      HasScheme {L : Subgroup (StatedProj (StatedSp n K)) | IsCharSimpleSub L ∧ L ≠ ⊤}
        (Fintype.card K ^ (c * n)))
    {G : Type} [Group G] {n p f : ℕ} (hm : StatedClassicalModel G .PSp n p f) (hn : 3 ≤ n) :
    ClassBoundT.{u} (4 * (4 * c0 + 5)) (ULift.{u} G) := by
  obtain ⟨hadm, K, hF, hfin, hk, ⟨e⟩⟩ := hm
  letI : Field K := hF
  haveI := hfin
  letI : Fintype K := Fintype.ofFinite K
  have hkc : Fintype.card K = p ^ f := by rw [← Nat.card_eq_fintype_card]; exact hk
  have e' : ULift.{u} G ≃* StatedProj (StatedSp n K) := MulEquiv.ulift.trans e
  by_cases hs : IsSimpleGroup (StatedProj (StatedSp n K))
  · have hout := NikolovSegal.KeyThm.T1.outer_psp (G := StatedProj (StatedSp n K)) (L := f)
      ⟨hadm, K, hF, hfin, hk, ⟨MulEquiv.refl _⟩⟩ le_rfl
    refine classBoundT_tail hCFSG hs e' (hsch n hn K hs) hc hout (Q := p ^ f) (n' := n)
      (two_le_pow_of_prime hadm.1 hadm.2.1) (by omega) (by omega) (le_pow_of_prime hadm.1)
      (by rw [hkc]; exact Nat.le_self_pow (by norm_num) _) ?_
    rw [← hkc]
    exact RandomGeneration.psp_card_pow_le_minMaxIndex K n (by omega)
  · exact classBoundT_of_not_simple e' hs _

/-- The unitary family. -/
theorem classBoundT_su (hCFSG : TauCeti.ClassificationStatement.{u}) {c c0 : ℕ} (hc : c ≤ c0)
    (hsch : ∀ (n p f : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p] [Fintype K],
      Fintype.card K = (p ^ f) ^ 2 → 1 ≤ f → 5 ≤ n →
      IsSimpleGroup (StatedProj (StatedSU n (p ^ f) K)) →
      HasScheme {L : Subgroup (StatedProj (StatedSU n (p ^ f) K)) | IsCharSimpleSub L ∧ L ≠ ⊤}
        (Fintype.card K ^ (c * n)))
    {G : Type} [Group G] {n p f : ℕ} (hm : StatedClassicalModel G .PSU n p f) (hn : 5 ≤ n) :
    ClassBoundT.{u} (4 * (4 * c0 + 5)) (ULift.{u} G) := by
  obtain ⟨hadm, K, hF, hfin, hk, ⟨e⟩⟩ := hm
  letI : Field K := hF
  haveI := hfin
  letI : Fintype K := Fintype.ofFinite K
  have hkc : Fintype.card K = (p ^ f) ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hk
  have e' : ULift.{u} G ≃* StatedProj (StatedSU n (p ^ f) K) := MulEquiv.ulift.trans e
  haveI : Fact p.Prime := ⟨hadm.1⟩
  haveI : CharP K p := charP_of_card_eq_pow (g := f * 2) hadm.1 (by have := hadm.2.1; omega)
    (by rw [hkc, pow_mul])
  by_cases hs : IsSimpleGroup (StatedProj (StatedSU n (p ^ f) K))
  · have hout := NikolovSegal.KeyThm.T1.outer_psu (G := StatedProj (StatedSU n (p ^ f) K))
      (L := f) ⟨hadm, K, hF, hfin, hk, ⟨MulEquiv.refl _⟩⟩ le_rfl
    refine classBoundT_tail hCFSG hs e' (hsch n p f K hkc hadm.2.1 hn hs) hc hout (Q := p ^ f)
      (n' := n - 1) (two_le_pow_of_prime hadm.1 hadm.2.1) (by omega) (by omega)
      (le_pow_of_prime hadm.1) hkc.le ?_
    exact RandomGeneration.psu_card_pow_le_minMaxIndex K n (p ^ f) (by omega) hkc
  · exact classBoundT_of_not_simple e' hs _

/-- The odd orthogonal family. -/
theorem classBoundT_omegaOdd (hCFSG : TauCeti.ClassificationStatement.{u}) {c c0 : ℕ}
    (hc : c ≤ c0)
    (hsch : ∀ (n : ℕ) (K : Type) [Field K] [Fintype K], 3 ≤ n → (2 : K) ≠ 0 →
      IsSimpleGroup (StatedProj (StatedOmega (StatedQuadOdd n K))) →
      HasScheme {L : Subgroup (StatedProj (StatedOmega (StatedQuadOdd n K))) |
        IsCharSimpleSub L ∧ L ≠ ⊤} (Fintype.card K ^ (c * n)))
    {G : Type} [Group G] {n p f : ℕ} (hm : StatedClassicalModel G .POmegaOdd n p f)
    (hn : 3 ≤ n) : ClassBoundT.{u} (4 * (4 * c0 + 5)) (ULift.{u} G) := by
  have hm' := hm
  obtain ⟨hadm, K, hF, hfin, hk, ⟨e⟩⟩ := hm
  letI : Field K := hF
  haveI := hfin
  letI : Fintype K := Fintype.ofFinite K
  have hkc : Fintype.card K = p ^ f := by rw [← Nat.card_eq_fintype_card]; exact hk
  have e' : ULift.{u} G ≃* StatedProj (StatedOmega (StatedQuadOdd n K)) := MulEquiv.ulift.trans e
  haveI : Fact p.Prime := ⟨hadm.1⟩
  haveI : CharP K p := charP_of_card_eq_pow hadm.1 (by have := hadm.2.1; omega) hkc
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : p ∣ 2 := by
      have := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
      exact this
    exact hadm.2.2.2 ((Nat.prime_dvd_prime_iff_eq hadm.1 Nat.prime_two).1 this)
  by_cases hs : IsSimpleGroup (StatedProj (StatedOmega (StatedQuadOdd n K)))
  · have hout := NikolovSegal.KeyThm.T1.outer_pOmegaOdd
      (G := StatedProj (StatedOmega (StatedQuadOdd n K))) (L := f)
      ⟨hadm, K, hF, hfin, hk, ⟨MulEquiv.refl _⟩⟩ le_rfl
    refine classBoundT_tail hCFSG hs e' (hsch n K hn h2 hs) hc hout (Q := p ^ f) (n' := n)
      (two_le_pow_of_prime hadm.1 hadm.2.1) (by omega) (by omega) (le_pow_of_prime hadm.1)
      (by rw [hkc]; exact Nat.le_self_pow (by norm_num) _) ?_
    rw [← hkc]
    exact RandomGeneration.pomegaOdd_card_pow_le_minMaxIndex K n hn
      (by rw [ringChar.eq K p]; exact hadm.2.2.2)
  · exact classBoundT_of_not_simple e' hs _

/-- The `Ω⁺` family. -/
theorem classBoundT_omegaPlus (hCFSG : TauCeti.ClassificationStatement.{u}) {c c0 : ℕ}
    (hc : c ≤ c0)
    (hsch : ∀ (n : ℕ) (K : Type) [Field K] [Fintype K], 5 ≤ n →
      IsSimpleGroup (StatedProj (StatedOmega (StatedQuadPlus n K))) →
      HasScheme {L : Subgroup (StatedProj (StatedOmega (StatedQuadPlus n K))) |
        IsCharSimpleSub L ∧ L ≠ ⊤} (Fintype.card K ^ (c * n)))
    {G : Type} [Group G] {n p f : ℕ} (hm : StatedClassicalModel G .POmegaPlus n p f)
    (hn : 5 ≤ n) : ClassBoundT.{u} (4 * (4 * c0 + 5)) (ULift.{u} G) := by
  obtain ⟨hadm, K, hF, hfin, hk, ⟨e⟩⟩ := hm
  letI : Field K := hF
  haveI := hfin
  letI : Fintype K := Fintype.ofFinite K
  have hkc : Fintype.card K = p ^ f := by rw [← Nat.card_eq_fintype_card]; exact hk
  have e' : ULift.{u} G ≃* StatedProj (StatedOmega (StatedQuadPlus n K)) := MulEquiv.ulift.trans e
  by_cases hs : IsSimpleGroup (StatedProj (StatedOmega (StatedQuadPlus n K)))
  · have hout := NikolovSegal.KeyThm.T1.outer_pOmegaPlus
      (G := StatedProj (StatedOmega (StatedQuadPlus n K))) (L := f)
      ⟨hadm, K, hF, hfin, hk, ⟨MulEquiv.refl _⟩⟩ le_rfl
    refine classBoundT_tail hCFSG hs e' (hsch n K hn hs) hc hout (Q := p ^ f) (n' := n)
      (two_le_pow_of_prime hadm.1 hadm.2.1) (by omega) (by omega) (le_pow_of_prime hadm.1)
      (by rw [hkc]; exact Nat.le_self_pow (by norm_num) _) ?_
    rw [← hkc]
    exact RandomGeneration.pomegaPlus_card_pow_le_minMaxIndex K n (by omega)
  · exact classBoundT_of_not_simple e' hs _

/-- The `Ω⁻` family. -/
theorem classBoundT_omegaMinus (hCFSG : TauCeti.ClassificationStatement.{u}) {c c0 : ℕ}
    (hc : c ≤ c0)
    (hsch : ∀ (n : ℕ) (K : Type) [Field K] [Fintype K] (b c' : K), 4 ≤ n →
      (∀ s : K, s ^ 2 + b * s + c' ≠ 0) →
      IsSimpleGroup (StatedProj (StatedOmega (StatedQuadMinus n K b c'))) →
      HasScheme {L : Subgroup (StatedProj (StatedOmega (StatedQuadMinus n K b c'))) |
        IsCharSimpleSub L ∧ L ≠ ⊤} (Fintype.card K ^ (c * n)))
    {G : Type} [Group G] {n p f : ℕ} (hm : StatedClassicalModel G .POmegaMinus n p f)
    (hn : 4 ≤ n) : ClassBoundT.{u} (4 * (4 * c0 + 5)) (ULift.{u} G) := by
  obtain ⟨hadm, K, hF, hfin, hk, b, c', hirr, ⟨e⟩⟩ := hm
  letI : Field K := hF
  haveI := hfin
  letI : Fintype K := Fintype.ofFinite K
  have hkc : Fintype.card K = p ^ f := by rw [← Nat.card_eq_fintype_card]; exact hk
  have e' : ULift.{u} G ≃* StatedProj (StatedOmega (StatedQuadMinus n K b c')) :=
    MulEquiv.ulift.trans e
  by_cases hs : IsSimpleGroup (StatedProj (StatedOmega (StatedQuadMinus n K b c')))
  · have hout := NikolovSegal.KeyThm.T1.outer_pOmegaMinus
      (G := StatedProj (StatedOmega (StatedQuadMinus n K b c'))) (L := f)
      ⟨hadm, K, hF, hfin, hk, b, c', hirr, ⟨MulEquiv.refl _⟩⟩ le_rfl
    refine classBoundT_tail hCFSG hs e' (hsch n K b c' hn hirr hs) hc hout (Q := p ^ f)
      (n' := n) (two_le_pow_of_prime hadm.1 hadm.2.1) (by omega) (by omega)
      (le_pow_of_prime hadm.1) (by rw [hkc]; exact Nat.le_self_pow (by norm_num) _) ?_
    rw [← hkc]
    exact RandomGeneration.pomegaMinus_card_pow_le_minMaxIndex K n hn b c' hirr
  · exact classBoundT_of_not_simple e' hs _

/-- The forms families in large rank. -/
theorem classBoundT_stated_large (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C : ℕ,
    ∀ (G : Type) [Group G] (t : StatedLieTag) (n p f : ℕ), StatedClassicalModel G t n p f →
      ((t = .PSU ∧ 5 ≤ n) ∨ (t = .PSp ∧ 3 ≤ n) ∨ (t = .POmegaOdd ∧ 3 ≤ n) ∨
        (t = .POmegaPlus ∧ 5 ≤ n) ∨ (t = .POmegaMinus ∧ 4 ≤ n)) →
      ClassBoundT C (ULift.{u} G) := by
  have h0 := classification_down hCFSG
  obtain ⟨c1, h1⟩ := statedSp_hasScheme h0
  obtain ⟨c2, h2⟩ := statedSU_hasScheme h0
  obtain ⟨c3, h3⟩ := statedOmegaOdd_hasScheme h0
  obtain ⟨c4, h4⟩ := statedOmegaPlus_hasScheme h0
  obtain ⟨c5, h5⟩ := statedOmegaMinus_hasScheme h0
  refine ⟨4 * (4 * (c1 + c2 + c3 + c4 + c5) + 5), fun G _ t n p f hm hcase => ?_⟩
  rcases hcase with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · exact classBoundT_su hCFSG (c := c2) (by omega) h2 hm hn
  · exact classBoundT_sp hCFSG (c := c1) (by omega) h1 hm hn
  · exact classBoundT_omegaOdd hCFSG (c := c3) (by omega) (fun n K _ _ hn h2' hs => h3 n K hn h2' hs) hm hn
  · exact classBoundT_omegaPlus hCFSG (c := c4) (by omega) (fun n K _ _ hn hs => h4 n K hn hs) hm hn
  · exact classBoundT_omegaMinus hCFSG (c := c5) (by omega)
      (fun n K _ _ b c' hn hirr hs => h5 n K b c' hn hirr hs) hm hn

end NikolovSegal.MS.Forms
