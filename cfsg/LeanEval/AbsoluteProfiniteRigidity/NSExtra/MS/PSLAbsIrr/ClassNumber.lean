module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.AbsIrred
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.ClassSDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.TensorPieces
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.AschLinSDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.AltBounds
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.ClassSN6A
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.QSEmbed
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.SimpleLie
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.ClassNumberPoly

/-!
# Overlay: class numbers of non-abelian absolutely irreducible `L ≤ PSL_n(q)`

Overlay for `NikolovSegal.MS.PSL.classNumber_quot_le_nonabelian`
(`NS/Inputs/MS/Classical/AbsIrred.lean`).  We prove it (as `classNumber_quot_le_nonabelian'`) from sorried
leaf lemmas, each with its own board task:

* `exists_prod_simple_of_absIrred` : `L ≅ ∏ T_i`, `T_i` non-abelian simple (proved);
* `classNumber_le_of_quasisimple` : the CFSG core `k(Q/Z(Q)) ≤ q^{cm}`;
* `card_conjClasses_pi` : `k(∏ T_i) = ∏ k(T_i)`.

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
* Class numbers of finite classical groups: Fulman–Guralnick, *Bounds on the number and sizes of conjugacy classes in finite Chevalley groups with applications to derangements*, Trans. AMS 364 (2012), 3023–3070; Liebeck–Pyber, *Upper bounds for the number of conjugacy classes of a finite group*, J. Algebra 198 (1997), 538–562.
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open NikolovSegal.MS.PSL

/-- `k(∏ T_i) = ∏ k(T_i)`. -/
theorem card_conjClasses_pi {ι : Type} [Fintype ι] (T : ι → Type) [∀ i, Group (T i)]
    [∀ i, Finite (T i)] :
    Nat.card (ConjClasses (∀ i, T i)) = ∏ i, Nat.card (ConjClasses (T i)) := by
  have h : Function.Bijective
      (fun (c : ConjClasses (∀ i, T i)) (i : ι) => ConjClasses.map (Pi.evalMonoidHom T i) c) := by
    constructor
    · intro c d hcd
      obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
      obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective d
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      have : ∀ i, ∃ g : T i, g * a i * g⁻¹ = b i := fun i => by
        have := congrFun hcd i
        exact isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp this)
      choose g hg using this
      exact ⟨g, funext fun i => by simpa using hg i⟩
    · intro g
      choose a ha using fun i => ConjClasses.mk_surjective (g i)
      exact ⟨ConjClasses.mk a, funext fun i => (ha i).symm ▸ rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ h), Nat.card_pi]

/-- Structure of non-abelian members of the family: `L ≅ ∏ T_i` with `T_i` non-abelian simple
(an internal direct product, from `IsCharSimpleSub`). -/
theorem exists_prod_simple_of_absIrred {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {L : Subgroup (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL n K)}
    (hL : L ∈ absIrredFamily n K) (hnc : ¬ (∀ x ∈ L, ∀ y ∈ L, x * y = y * x)) :
    ∃ (k : ℕ) (T : Fin k → Type) (_ : ∀ i, Group (T i)) (_ : ∀ i, Finite (T i)),
      (∀ i, IsSimpleGroup (T i)) ∧ (∀ i, ¬ IsMulCommutative (T i)) ∧
      Nonempty (L ≃* (∀ i, T i)) := by
  obtain ⟨-, hcs⟩ := hL.1
  rcases hcs with ⟨hab, -⟩ | ⟨m, T, -, hsp⟩
  · exact absurd (fun x hx y hy => hab.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩ |> congrArg Subtype.val) hnc
  · have hcomm : Pairwise fun i j : Fin m => ∀ (x : T i) (y : T j),
        Commute ((T i).subtype x) ((T j).subtype y) :=
      fun i j hij x y => hsp.comm i j hij x x.2 y y.2
    let φ := MonoidHom.noncommPiCoprod (fun i => (T i).subtype) hcomm
    have hrange : φ.range = L := by
      rw [MonoidHom.noncommPiCoprod_range]
      simpa [Subgroup.range_subtype] using hsp.sup
    haveI : Finite L := inferInstance
    haveI : ∀ i, Finite (T i) := fun i => inferInstance
    have hsurj : Function.Surjective (φ.rangeRestrict) := φ.rangeRestrict_surjective
    have hcard : Nat.card (∀ i, T i) = Nat.card φ.range := by
      rw [Nat.card_pi, hrange, hsp.card]
    have hbij := hsurj.bijective_of_nat_card_le hcard.le
    refine ⟨m, fun i => T i, inferInstance, inferInstance, hsp.simple, hsp.nonab, ?_⟩
    exact ⟨((MulEquiv.ofBijective φ.rangeRestrict hbij).trans (MulEquiv.subgroupCongr hrange)).symm⟩

/-- A natural number is at most `Q ^ (C * m)` for `Q ≥ 2`, `m ≥ 1`. -/
theorem le_pow_mul_of_two_le {Q : ℕ} (hQ : 2 ≤ Q) (C : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    C ≤ Q ^ (C * m) :=
  ((Nat.lt_two_pow_self (n := C)).le.trans (Nat.pow_le_pow_left hQ C)).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right C hm))

/-- If `Γ` is perfect then `Γ / Z(Γ)` nontrivial implies it is non-abelian. -/
theorem not_comm_quot_center {Γ : Type*} [Group Γ] (hperf : commutator Γ = ⊤)
    [Nontrivial (Γ ⧸ Subgroup.center Γ)] :
    ¬ ∀ a b : Γ ⧸ Subgroup.center Γ, a * b = b * a := by
  intro hcomm
  have hle : commutator Γ ≤ Subgroup.center Γ := by
    refine Subgroup.commutator_le.2 fun g₁ _ g₂ _ => ?_
    rw [← QuotientGroup.eq_one_iff]
    have := map_commutatorElement (QuotientGroup.mk' (Subgroup.center Γ)) g₁ g₂
    simp only [QuotientGroup.mk'_apply] at this
    rw [this]
    exact commutatorElement_eq_one_iff_mul_comm.2 (hcomm _ _)
  have htop : ∀ g : Γ, g ∈ Subgroup.center Γ := fun g => hle (hperf ▸ Subgroup.mem_top g)
  have hsub : Subsingleton (Γ ⧸ Subgroup.center Γ) :=
    ⟨fun a b => by
      induction a using QuotientGroup.induction_on with | _ a => ?_
      induction b using QuotientGroup.induction_on with | _ b => ?_
      rw [(QuotientGroup.eq_one_iff a).2 (htop a), (QuotientGroup.eq_one_iff b).2 (htop b)]⟩
  exact not_nontrivial_iff_subsingleton.2 hsub inferInstance

/-- **CFSG core, one tensor factor.**  If `T` is a non-abelian simple quotient `Q / Z(Q)` of a
quasisimple absolutely irreducible `Q ≤ SL_m(K)` then `k(T) ≤ |K|^{c m}`.  By the classification:
alternating `A_N` (`N ≤ 3m+3`, `k(G) ≤ 96 · 2^N`); sporadic (finitely many); Lie type
(`lieClassNumberPoly`: `k ≤ q'^{648 (r+1)}`, and `q'^{r+1} ≤ |K|^{10(m+4)}` by
`lie_fieldOrder_pow_le`, using `Q/Z(Q) ↪ PSL_m(K)`). -/
theorem classNumber_le_of_quasisimple (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c : ℕ, ∀ (m : ℕ), 2 ≤ m → ∀ (K : Type) [Field K] [Fintype K],
    ∀ Q ∈ RandomGeneration.ClassS.QS K m, ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T →
      Nonempty ((Q ⧸ Subgroup.center Q) ≃* T) →
      Nat.card (ConjClasses T) ≤ Fintype.card K ^ (c * m) := by
  classical
  obtain ⟨CL, cL, hCL⟩ := NikolovSegal.KeyThm.T1.lieClassNumberPoly
  set S : ℕ := ∑ s : TauCeti.SporadicName,
    Nat.card (ConjClasses (TauCeti.CFSGIndex.sporadic s).Group) with hS
  refine ⟨CL + 30 * cL + S + 44, fun m hm K _ _ Q hQ T _ _ hT ⟨f⟩ => ?_⟩
  haveI : Finite (Matrix.SpecialLinearGroup (Fin m) K) :=
    Finite.of_injective (fun g : Matrix.SpecialLinearGroup (Fin m) K =>
      (g : Matrix (Fin m) (Fin m) K)) Subtype.val_injective
  haveI : Finite Q := inferInstance
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hQq := RandomGeneration.ClassS.quasi_of_slQuasi hQ.1
  haveI : Nontrivial T := hT.toNontrivial
  haveI : Nontrivial (Q ⧸ Subgroup.center Q) := f.toEquiv.nontrivial
  have hab : ¬ ∀ x y : T, x * y = y * x := fun h =>
    not_comm_quot_center hQq.1 fun a b => f.injective (by rw [map_mul, map_mul]; exact h _ _)
  have hmono : ∀ c' : ℕ, c' ≤ CL + 30 * cL + S + 44 → Fintype.card K ^ (c' * m) ≤
      Fintype.card K ^ ((CL + 30 * cL + S + 44) * m) := fun c' h =>
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m h)
  obtain ⟨i, ⟨e⟩⟩ := (TauCeti.classificationStatement_iff.mp hCFSG) T
  cases i with
  | cyclic p hp =>
    exact absurd (fun x y => e.injective (by rw [map_mul, map_mul, mul_comm])) hab
  | alternating N hN =>
    have e' : (Q ⧸ Subgroup.center Q) ≃* alternatingGroup (Fin N) := f.trans e
    have hN3 : N ≤ 5 * m + 4 := by
      by_cases h9 : 9 ≤ N
      · exact alt_degree_le' Q hQ.1 N h9 e'
      · omega
    have h1 : Nat.card (ConjClasses T) ≤ Nat.card (ConjClasses Q) := by
      refine Nat.card_le_card_of_surjective (ConjClasses.map
        ((f : (Q ⧸ Subgroup.center Q) →* T).comp (QuotientGroup.mk' (Subgroup.center Q))))
        (ConjClasses.map_surjective (f.surjective.comp (QuotientGroup.mk'_surjective _)))
    have h2 := classNumber_alt_le' N hN Q hQq e'
    have h3 : (Nat.card (ConjClasses T) : ℝ) ≤ 2 ^ (44 * m) := by
      refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
      have hN' : (N : ℝ) ≤ 7 * m := by
        have : (N : ℝ) ≤ 5 * m + 4 := by exact_mod_cast hN3
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      calc (96 : ℝ) * 2 ^ N ≤ 2 ^ 7 * 2 ^ (7 * m) := by
            apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
            exact pow_le_pow_right₀ (by norm_num)
              (by exact_mod_cast (by exact_mod_cast hN' : (N : ℝ) ≤ ((7 * m : ℕ) : ℝ)))
        _ ≤ 2 ^ (44 * m) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : Nat.card (ConjClasses T) ≤ 2 ^ (44 * m) := by exact_mod_cast h3
    refine h4.trans ((Nat.pow_le_pow_left hq2 _).trans ?_)
    refine (hmono 44 (by omega)).trans' ?_
    exact le_of_eq (by ring_nf)
  | lie d =>
    obtain ⟨φ, hφ⟩ := exists_injective_quotCenter_projectiveSL Q hQ.2
    have hlie := lie_fieldOrder_pow_le (n := m) d hab e (φ.comp (f.symm : T →* _))
      (hφ.comp f.symm.injective)
    haveI : Finite d.Group := Finite.of_equiv T e.toEquiv
    have hk : Nat.card (ConjClasses T) = Nat.card (ConjClasses d.Group) := card_conjClasses_congr e
    have hm4 : 10 * (m + 4) ≤ 30 * m := by omega
    have h1 : Nat.card (ConjClasses T) ≤
        CL * Fintype.card K ^ (30 * m * cL) := by
      rw [hk]
      refine (hCL d).trans (Nat.mul_le_mul_left _ ?_)
      calc d.fieldOrder ^ (cL * (NikolovSegal.T1.untwistedRank d.1 + 1))
          = (d.fieldOrder ^ (NikolovSegal.T1.untwistedRank d.1 + 1)) ^ cL := by
            rw [← pow_mul, mul_comm]
        _ ≤ (Fintype.card K ^ (10 * (m + 4))) ^ cL := Nat.pow_le_pow_left hlie _
        _ ≤ (Fintype.card K ^ (30 * m)) ^ cL :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hm4) _
        _ = _ := by rw [← pow_mul]
    have h2 : CL ≤ Fintype.card K ^ (CL * m) := le_pow_mul_of_two_le hq2 CL (m := m) (by omega)
    refine h1.trans ((Nat.mul_le_mul_right _ h2).trans ?_)
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by omega) ?_
    have : CL * m + 30 * m * cL ≤ (CL + 30 * cL + S + 44) * m := by nlinarith
    exact this
  | sporadic s =>
    haveI : Finite (TauCeti.CFSGIndex.sporadic s).Group := Finite.of_equiv T e.toEquiv
    have hk := card_conjClasses_congr e
    have h1 : Nat.card (ConjClasses T) ≤ S := by
      rw [hk]
      exact Finset.single_le_sum (f := fun s : TauCeti.SporadicName =>
        Nat.card (ConjClasses (TauCeti.CFSGIndex.sporadic s).Group)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s)
    refine h1.trans ((le_pow_mul_of_two_le hq2 S (m := m) (by omega)).trans ?_)
    exact hmono S (by omega)

/-- For naturals `≥ 2`, the sum is at most the product. -/
theorem sum_le_prod_of_two_le {ι : Type*} (s : Finset ι) (m : ι → ℕ) (h : ∀ i ∈ s, 2 ≤ m i) :
    ∑ i ∈ s, m i ≤ ∏ i ∈ s, m i ∧ (∏ i ∈ s, m i = 1 → ∑ i ∈ s, m i = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have ha2 := h a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    by_cases hP : ∏ i ∈ s, m i = 1
    · rw [hP, ih2 hP]; exact ⟨by simp, fun h1 => by omega⟩
    · have hP0 : ∏ i ∈ s, m i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => by
        have := h i (Finset.mem_insert_of_mem hi); omega
      have hP2 : 2 ≤ ∏ i ∈ s, m i := by omega
      refine ⟨by nlinarith, ?_⟩
      intro h1
      exfalso
      have : 2 ≤ m a * ∏ i ∈ s, m i := by nlinarith
      omega

/-- **CFSG core + main.**  Class number bound for non-abelian `L` in `absIrredFamily n K`: from the
tensor decomposition `L ≅ ∏ Q_i/Z(Q_i)` (`Q_i ≤ SL_{m_i}`, `∏ m_i = n`), `k(L) = ∏ k(Q_i/Z)` and
`k(Q_i/Z) ≤ q^{c m_i}`, so `k(L) ≤ q^{c Σ m_i} ≤ q^{c n}`. Overlay of
`PSL.classNumber_quot_le_nonabelian`. -/
theorem classNumber_quot_le_nonabelian' (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], ∀ L ∈ absIrredFamily n K,
      ¬ (∀ x ∈ L, ∀ y ∈ L, x * y = y * x) →
      Nat.card (ConjClasses L) ≤ Fintype.card K ^ (c * n) := by
  obtain ⟨c, hc⟩ := classNumber_le_of_quasisimple hCFSG
  refine ⟨c, fun n hn K _ _ _ L hL hnc => ?_⟩
  obtain ⟨k, T, _, _, hT, hnab, ⟨e⟩⟩ := exists_prod_simple_of_absIrred hL hnc
  obtain ⟨m, Q, hm2, hprod, hQ, ⟨f⟩⟩ := exists_tensor_pieces_of_absIrred' hL k T hT hnab e
  haveI : ∀ i, Finite (Q i ⧸ Subgroup.center (Q i)) := fun i => inferInstance
  rw [card_conjClasses_congr f, card_conjClasses_pi]
  have hk : ∀ i : Fin k, Nat.card (ConjClasses (Q i ⧸ Subgroup.center (Q i))) ≤
      Fintype.card K ^ (c * m i) := fun i =>
    hc (m i) (hm2 i) K (Q i) (hQ i) _ (hQ i).1.2 ⟨MulEquiv.refl _⟩
  calc _ ≤ ∏ i : Fin k, Fintype.card K ^ (c * m i) := Finset.prod_le_prod' fun i _ => hk i
    _ = Fintype.card K ^ (c * ∑ i, m i) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ Fintype.card K ^ (c * n) := by
        refine Nat.pow_le_pow_right Fintype.card_pos ?_
        refine Nat.mul_le_mul_left _ ?_
        rw [← hprod]
        exact (sum_le_prod_of_two_le Finset.univ m fun i _ => hm2 i).1

end NikolovSegal.MS.APR
