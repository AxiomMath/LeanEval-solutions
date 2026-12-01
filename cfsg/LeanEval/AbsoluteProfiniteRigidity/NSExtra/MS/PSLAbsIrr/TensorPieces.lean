module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.AbsIrred
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TensorSplit
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.ComponentsOfPerfect
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Abs3Basic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.ClassSDefs

/-!
# Tensor pieces of a non-abelian absolutely irreducible `L ≅ T^k`

Ingredients for `exists_tensor_pieces_of_absIrred` (`ClassNumber.lean`):
* `pi_simple_factor_equiv`: a product of simple groups isomorphic to `T^k` has all factors `≅ T`;
* `quotCenter_isTensorOf`: for `D` a tensor product of quasisimple `Q'_i`, `D/Z(D) ≅ ∏ Q'_i/Z(Q'_i)`;
* `exists_components_of_absIrred`: `L ≅ T^k` lifts to `k` commuting quasisimple subgroups of `GL_n(K)`.

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
* Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984) (class `C₇`); Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, LMS Lecture Notes 129 (1990), §4.4 (tensor product subgroups).
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open NikolovSegal.MS.Forms NikolovSegal.MS.Forms.AbsIrr

/-- A product of simple groups isomorphic to `T^k` has all factors isomorphic to `T`. -/
theorem pi_simple_factor_equiv {ι : Type} [Fintype ι] {k : ℕ} (S : ι → Type)
    [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)] (T : Type) [Group T] [IsSimpleGroup T]
    (φ : (∀ i, S i) ≃* (Fin k → T)) (i : ι) : Nonempty (S i ≃* T) := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : S i)
  let ι₀ : S i →* (∀ j, S j) := MonoidHom.mulSingle S i
  have hne : φ (ι₀ g) ≠ 1 := fun h => hg (by
    have := φ.injective (h.trans (map_one φ).symm)
    simpa [ι₀] using congrFun this i)
  obtain ⟨j, hj⟩ : ∃ j, φ (ι₀ g) j ≠ 1 := by
    by_contra hcon
    exact hne (funext fun j => not_not.mp fun h => hcon ⟨j, h⟩)
  let f : S i →* T := (Pi.evalMonoidHom (fun _ : Fin k => T) j).comp (φ.toMonoidHom.comp ι₀)
  have hfg : f g ≠ 1 := hj
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
    · exact h
    · exact absurd (by rw [← MonoidHom.mem_ker, h]; trivial) hfg
  have hsurj : Function.Surjective f := by
    have hnorm : f.range.Normal := by
      refine ⟨fun x hx t => ?_⟩
      obtain ⟨y, rfl⟩ := hx
      set a : ∀ l, S l := φ.symm (Pi.mulSingle j t)
      refine ⟨a i * y * (a i)⁻¹, ?_⟩
      have h1 : ι₀ (a i * y * (a i)⁻¹) = a * ι₀ y * a⁻¹ := by
        ext l
        by_cases hl : l = i
        · subst hl; simp [ι₀]
        · simp [ι₀, hl]
      have h2 : f (a i * y * (a i)⁻¹) = φ (a * ι₀ y * a⁻¹) j := by
        simp only [f, MonoidHom.comp_apply, h1]; rfl
      rw [h2]
      simp [a]; rfl
    haveI := hnorm
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.range with h | h
    · exact absurd (by
        have : f g ∈ f.range := ⟨g, rfl⟩
        rw [h] at this; exact this) hfg
    · exact fun t => by
        have : t ∈ f.range := by rw [h]; trivial
        exact this
  exact ⟨MulEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

section CentralProduct

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Group (A i)]

/-- In a central product of pairwise commuting images, if `∏ f i (a i)` commutes with `f j b`
then so does `f j (a j)`. -/
theorem cp_commute (f : ∀ i, A i →* G)
    (hc : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y)) (a : ∀ i, A i) (j : ι) (b : A j)
    (h : Commute (MonoidHom.noncommPiCoprod f hc a) (f j b)) : Commute (f j (a j)) (f j b) := by
  have ha : a = Pi.mulSingle j (a j) * Function.update a j 1 := by
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  have hP : MonoidHom.noncommPiCoprod f hc (Function.update a j 1) ∈
      Subgroup.centralizer (Set.range (f j)) := by
    show Finset.univ.noncommProd (fun i => f i (Function.update a j 1 i))
      (fun _ _ _ _ h => hc h _ _) ∈ _
    refine Subgroup.noncommProd_mem _ (fun _ _ _ _ h => hc h _ _) ?_
    intro i _
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi, Subgroup.mem_centralizer_iff]
      rintro _ ⟨c, rfl⟩
      exact (hc (Ne.symm hi) c _).eq
  have hPa : MonoidHom.noncommPiCoprod f hc a = f j (a j) *
      MonoidHom.noncommPiCoprod f hc (Function.update a j 1) := by
    calc _ = MonoidHom.noncommPiCoprod f hc (Pi.mulSingle j (a j) * Function.update a j 1) :=
          congrArg _ ha
      _ = _ := by rw [map_mul, MonoidHom.noncommPiCoprod_mulSingle]
  rw [hPa] at h
  set y := MonoidHom.noncommPiCoprod f hc (Function.update a j 1)
  have h1 : f j b * y = y * f j b := (Subgroup.mem_centralizer_iff.1 hP) _ ⟨b, rfl⟩
  have h2 := h.eq
  show f j (a j) * f j b = f j b * f j (a j)
  apply mul_right_cancel (b := y)
  calc f j (a j) * f j b * y = f j (a j) * (f j b * y) := mul_assoc _ _ _
    _ = f j (a j) * (y * f j b) := by rw [h1]
    _ = f j (a j) * y * f j b := (mul_assoc _ _ _).symm
    _ = f j b * (f j (a j) * y) := h2
    _ = f j b * f j (a j) * y := (mul_assoc _ _ _).symm

/-- Central product: if the `f i` are injective with pairwise commuting images, then
`X / Z(X) ≅ ∏ A i / Z(A i)` for `X` the subgroup generated by the images. -/
theorem central_product_quot (f : ∀ i, A i →* G) (hinj : ∀ i, Function.Injective (f i))
    (hc : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y)) :
    Nonempty ((MonoidHom.noncommPiCoprod f hc).range ⧸
      Subgroup.center (MonoidHom.noncommPiCoprod f hc).range ≃*
      (∀ i, A i ⧸ Subgroup.center (A i))) := by
  set P := MonoidHom.noncommPiCoprod f hc with hPdef
  let Φ : (∀ i, A i) →* P.range ⧸ Subgroup.center P.range :=
    (QuotientGroup.mk' _).comp P.rangeRestrict
  have hΦ : Function.Surjective Φ :=
    (QuotientGroup.mk'_surjective _).comp P.rangeRestrict_surjective
  let Ψ : (∀ i, A i) →* ∀ i, A i ⧸ Subgroup.center (A i) :=
    Pi.monoidHom fun i => (QuotientGroup.mk' _).comp (Pi.evalMonoidHom A i)
  have hΨ : Function.Surjective Ψ := by
    intro y
    refine ⟨fun i => (QuotientGroup.mk_surjective (y i)).choose, funext fun i => ?_⟩
    exact (QuotientGroup.mk_surjective (y i)).choose_spec
  have hker : Φ.ker = Ψ.ker := by
    ext a
    have hΨ' : ∀ j, Ψ a j = (QuotientGroup.mk (a j) : A j ⧸ Subgroup.center (A j)) := fun j => rfl
    simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, hΨ']
    simp only [Φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      QuotientGroup.eq_one_iff]
    constructor
    · intro hz j
      rw [Subgroup.mem_center_iff]
      intro b
      have hmem : f j b ∈ P.range := ⟨Pi.mulSingle j b, by
        rw [hPdef, MonoidHom.noncommPiCoprod_mulSingle]⟩
      have := congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨f j b, hmem⟩)
      have hco : Commute (P a) (f j b) := this.symm
      have h3 := (cp_commute f hc a j b hco).eq
      rw [← map_mul, ← map_mul] at h3
      exact (hinj j h3).symm
    · intro h
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨c, rfl⟩ := P.rangeRestrict_surjective g
      apply Subtype.ext
      show P c * P a = P a * P c
      rw [← map_mul, ← map_mul]
      congr 1
      funext i
      exact Subgroup.mem_center_iff.1 (h i) (c i)
  exact ⟨((QuotientGroup.quotientKerEquivOfSurjective Φ hΦ).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective Ψ hΨ)))⟩

end CentralProduct

/-- An isomorphism of groups induces an isomorphism of the central quotients. -/
theorem quotCenter_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nonempty (G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H) := by
  refine ⟨QuotientGroup.congr _ _ e ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (MulEquivClass.apply_mem_center_iff e).2 hy
  · intro h
    exact ⟨e.symm x, (MulEquivClass.apply_mem_center_iff e.symm).2 h, by simp⟩

section Slots

variable {F : Type} [Field F] {k : ℕ} (m : Fin k → ℕ)

/-- `M ↦ tensorEmbed m i M` as a monoid hom on matrices. -/
noncomputable def tensorEmbedHom (i : Fin k) :
    Matrix (Fin (m i)) (Fin (m i)) F →* Matrix (∀ j, Fin (m j)) (∀ j, Fin (m j)) F where
  toFun := tensorEmbed m i
  map_one' := tensorEmbed_one i
  map_mul' M N := (tensorEmbed_mul i M N).symm

/-- The `i`-th slot embedding `SL_{m i} → GL (∏ Fin (m j))`. -/
noncomputable def slotHom (i : Fin k) :
    Matrix.SpecialLinearGroup (Fin (m i)) F →* GL (∀ j, Fin (m j)) F :=
  (Units.map (tensorEmbedHom (F := F) m i)).comp Matrix.SpecialLinearGroup.toGL

/-- The matrix of `slotHom m i s` is `tensorEmbed m i s`. -/
theorem slotHom_val (i : Fin k) (s : Matrix.SpecialLinearGroup (Fin (m i)) F) :
    ((slotHom m i s : GL (∀ j, Fin (m j)) F) : Matrix _ _ F) =
      tensorEmbed m i (s : Matrix (Fin (m i)) (Fin (m i)) F) := rfl

/-- Matrices acting in distinct tensor slots commute. -/
theorem tensorEmbed_comm {i j : Fin k} (hij : i ≠ j) (M : Matrix (Fin (m i)) (Fin (m i)) F)
    (N : Matrix (Fin (m j)) (Fin (m j)) F) :
    tensorEmbed m i M * tensorEmbed m j N = tensorEmbed m j N * tensorEmbed m i M := by
  classical
  rw [tcc_tensorEmbed_eq, tcc_tensorEmbed_eq, tccKron_mul, tccKron_mul]
  congr 1
  funext l
  by_cases hi : l = i
  · subst hi; simp [Function.update_of_ne hij]
  · by_cases hj : l = j
    · subst hj; simp [Function.update_of_ne hi]
    · simp [Function.update_of_ne hi, Function.update_of_ne hj]

/-- `slotHom` images in distinct slots commute. -/
theorem slotHom_commute {i j : Fin k} (hij : i ≠ j) (x : Matrix.SpecialLinearGroup (Fin (m i)) F)
    (y : Matrix.SpecialLinearGroup (Fin (m j)) F) : Commute (slotHom m i x) (slotHom m j y) := by
  apply Units.ext
  exact tensorEmbed_comm m hij _ _

/-- Matrix entry of `tensorEmbed m i M` at basis vectors differing from the base point only in slot `i`. -/
theorem tensorEmbed_apply_update (hpos : ∀ j, 0 < m j) (i : Fin k)
    (M : Matrix (Fin (m i)) (Fin (m i)) F) (a b : Fin (m i)) :
    tensorEmbed m i M (Function.update (fun j => (⟨0, hpos j⟩ : Fin (m j))) i a)
      (Function.update (fun j => (⟨0, hpos j⟩ : Fin (m j))) i b) = M a b := by
  classical
  simp only [tensorEmbed, Function.update_self]
  rw [Finset.prod_eq_one, mul_one]
  intro j hj
  have hne := Finset.ne_of_mem_erase hj
  simp [Function.update_of_ne hne]

/-- `slotHom m i` is injective. -/
theorem slotHom_injective (hpos : ∀ j, 0 < m j) (i : Fin k) :
    Function.Injective (slotHom (F := F) m i) := by
  intro s t h
  have h' : tensorEmbed m i (s : Matrix (Fin (m i)) (Fin (m i)) F) =
      tensorEmbed m i (t : Matrix (Fin (m i)) (Fin (m i)) F) := congrArg Units.val h
  ext a b
  have := congrFun (congrFun h' (Function.update (fun j => (⟨0, hpos j⟩ : Fin (m j))) i a))
    (Function.update (fun j => (⟨0, hpos j⟩ : Fin (m j))) i b)
  rwa [tensorEmbed_apply_update m hpos, tensorEmbed_apply_update m hpos] at this

/-- For commuting slot subgroups `Q i`, the tensor subgroup is the range of the product of the slot embeddings. -/
theorem tensorSub_eq_range (Q : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (m i)) F))
    (hc : Pairwise fun i j => ∀ (x : Q i) (y : Q j),
      Commute (((slotHom m i).comp (Q i).subtype) x) (((slotHom m j).comp (Q j).subtype) y)) :
    tensorSub m Q = (MonoidHom.noncommPiCoprod (fun i => (slotHom m i).comp (Q i).subtype) hc).range := by
  rw [MonoidHom.noncommPiCoprod_range]
  apply le_antisymm
  · rw [tensorSub, Subgroup.closure_le]
    rintro g ⟨i, s, hs, hg⟩
    refine Subgroup.mem_iSup_of_mem i ⟨⟨s, hs⟩, Units.ext hg.symm⟩
  · refine iSup_le fun i => ?_
    rintro _ ⟨s, rfl⟩
    exact Subgroup.subset_closure ⟨i, s, s.2, rfl⟩

end Slots

/-- For `D` a tensor product of quasisimple `Q'_i` (`IsTensorOf`), `D / Z(D) ≅ ∏ Q'_i / Z(Q'_i)`,
and `|ι| = ∏ m_i`. -/
theorem quotCenter_isTensorOf {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F] [Finite F]
    {k : ℕ} (m : Fin k → ℕ) (Q' : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (m i)) F))
    (hQ' : ∀ i, Q' i ∈ RandomGeneration.ClassS.QS F (m i)) (D : Subgroup (GL ι F))
    (hD : IsTensorOf D m Q') :
    Fintype.card ι = ∏ i, m i ∧
      Nonempty ((D ⧸ Subgroup.center D) ≃* (∀ i, Q' i ⧸ Subgroup.center (Q' i))) := by
  have hsim := tcc_sim_of_isTensorOf hD
  refine ⟨?_, ?_⟩
  · obtain ⟨e, -⟩ := hD
    rw [Fintype.card_congr e]
    simp
  have hpos : ∀ j, 0 < m j := by
    intro j
    by_contra h0
    have h0 : m j = 0 := Nat.eq_zero_of_not_pos h0
    haveI : IsEmpty (Fin (m j)) := by rw [h0]; infer_instance
    haveI : Subsingleton (Matrix.SpecialLinearGroup (Fin (m j)) F) :=
      ⟨fun a b => by ext x; exact isEmptyElim x⟩
    haveI : IsSimpleGroup (Q' j ⧸ Subgroup.center (Q' j)) := (hQ' j).1.2
    haveI : Subsingleton (Q' j) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    haveI : Subsingleton (Q' j ⧸ Subgroup.center (Q' j)) :=
      QuotientGroup.mk_surjective.subsingleton
    exact not_subsingleton _ ‹_›
  obtain ⟨P, Q, h1, h2, hDeq⟩ := hsim
  let e0 : tensorSub m Q' ≃* D :=
    (Subgroup.equivMapOfInjective _ (simHom P Q h1 h2) (simHom_injective P Q h1 h2)).trans
      (MulEquiv.subgroupCongr hDeq.symm)
  obtain ⟨c1⟩ := quotCenter_congr e0.symm
  have hc : Pairwise fun i j => ∀ (x : Q' i) (y : Q' j),
      Commute (((slotHom m i).comp (Q' i).subtype) x) (((slotHom m j).comp (Q' j).subtype) y) :=
    fun i j hij x y => slotHom_commute m hij _ _
  have hEq := tensorSub_eq_range m Q' hc
  obtain ⟨c2⟩ := quotCenter_congr (MulEquiv.subgroupCongr hEq)
  obtain ⟨c3⟩ := central_product_quot (fun i => (slotHom m i).comp (Q' i).subtype)
    (fun i => (slotHom_injective m hpos i).comp (Q' i).subtype_injective) hc
  exact ⟨c1.trans (c2.trans c3)⟩

section Components

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped Matrix

/-- The images of the coordinate embeddings generate a product of groups. -/
theorem iSup_range_mulSingle_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
    [∀ i, Group (T i)] : ⨆ i, (MonoidHom.mulSingle T i).range = ⊤ := by
  set S := ⨆ i, (MonoidHom.mulSingle T i).range
  have key : ∀ s : Finset ι, ∀ x : ∀ i, T i, (∀ i ∉ s, x i = 1) → x ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      have : x = 1 := funext fun i => hx i (by simp)
      rw [this]; exact S.one_mem
    | insert a s ha ih =>
      intro x hx
      have hx' : x = Pi.mulSingle a (x a) * Function.update x a 1 := by
        ext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      rw [hx']
      refine S.mul_mem (Subgroup.mem_iSup_of_mem a ⟨x a, rfl⟩) (ih _ fun i hi => ?_)
      by_cases hia : i = a
      · subst hia; simp
      · rw [Function.update_of_ne hia]
        exact hx i (by simp [hia, hi])
  exact eq_top_iff.2 fun x _ => key Finset.univ x (by simp)

/-- A nonabelian simple group has trivial centre. -/
theorem center_eq_bot_of_simple_nonab {T : Type*} [Group T] [IsSimpleGroup T]
    (hnab : ¬ IsMulCommutative T) : Subgroup.center T = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T) with h | h
  · exact h
  · exfalso
    apply hnab
    refine ⟨⟨fun a b => ?_⟩⟩
    have : a ∈ Subgroup.center T := h ▸ trivial
    exact (Subgroup.mem_center_iff.mp this b).symm

/-- Central elements of `SL_n(K)` are scalar matrices. -/
theorem sl_center_scalar {n : ℕ} {K : Type} [Field K] {c : Matrix.SpecialLinearGroup (Fin n) K}
    (hc : c ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)) :
    ∃ r : K, (c : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) r := by
  obtain ⟨u, -, hu⟩ := (scalars_eq_center n K).ge hc
  exact ⟨u, hu⟩

/-- A scalar matrix acts as scalar multiplication on vectors. -/
theorem scalar_mulVec' {n : ℕ} {K : Type} [Field K] (r : K) (v : Fin n → K) :
    (Matrix.scalar (Fin n) r : Matrix (Fin n) (Fin n) K) *ᵥ v = r • v := by
  rw [Matrix.scalar_apply]
  ext i
  simp [Matrix.mulVec_diagonal]

/-- `SL_n(K) → GL_n(K)` is injective. -/
theorem toGL_injective' {n : ℕ} {K : Type} [Field K] :
    Function.Injective (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin n) K →* _) := by
  intro x y h
  have := congrArg (fun u : GL (Fin n) K => (u : Matrix (Fin n) (Fin n) K)) h
  exact Subtype.ext (by simpa using this)

/-- The image in `GL_n(K)` of a perfect subgroup of `SL_n(K)` with simple central quotient is a quasisimple subgroup. -/
theorem isQuasisimpleSub_map_toGL {n : ℕ} {K : Type} [Field K]
    {Q : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)} (hP : ⁅Q, Q⁆ = Q)
    (hS : IsSimpleGroup (Q ⧸ Subgroup.center Q)) :
    IsQuasisimpleSub (Q.map (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin n) K →* _)) := by
  refine ⟨by rw [← Subgroup.map_commutator, hP], ?_⟩
  obtain ⟨c⟩ := quotCenter_congr (Subgroup.equivMapOfInjective Q _ toGL_injective')
  exact c.symm.isSimpleGroup

/-- `L ≅ ∏ T_i` (non-abelian simple `T_i`), absolutely irreducible, lifts to `k` commuting
quasisimple subgroups of `GL_n(K)` generating an absolutely irreducible group `D` with
`D / Z(D) ≅ ∏ T_i`. -/
theorem exists_components_of_absIrred {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {L : Subgroup (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL n K)}
    (hL : L ∈ NikolovSegal.MS.PSL.absIrredFamily n K)
    (k : ℕ) (T : Fin k → Type) [∀ i, Group (T i)] [∀ i, Finite (T i)]
    (hT : ∀ i, IsSimpleGroup (T i)) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (e : L ≃* (∀ i, T i)) :
    ∃ Q : Fin k → Subgroup (GL (Fin n) K), (∀ i, IsQuasisimpleSub (Q i)) ∧
      (∀ i j, i ≠ j → ∀ a ∈ Q i, ∀ b ∈ Q j, a * b = b * a) ∧
      NikolovSegal.MS.Forms.IsIrred (⨆ i, Q i) ∧ NikolovSegal.MS.Forms.IsScalarCommutant (⨆ i, Q i) ∧
      Nonempty ((⨆ i, Q i : Subgroup (GL (Fin n) K)) ⧸ Subgroup.center (⨆ i, Q i : Subgroup (GL (Fin n) K))
        ≃* (∀ i, T i)) := by
  classical
  haveI := hT
  obtain ⟨-, -, hss, hsc⟩ := hL
  set SL := Matrix.SpecialLinearGroup (Fin n) K
  set φ : SL →* GL (Fin n) K := Matrix.SpecialLinearGroup.toGL with hφ
  have hφinj : Function.Injective φ := toGL_injective'
  have hφval : ∀ x : SL, ((φ x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (x : Matrix _ _ K) :=
    fun x => rfl
  set H := NikolovSegal.MS.PSL.lift L with hH
  have hmapH : H.map (proj n K) = L :=
    Subgroup.map_comap_eq_self_of_surjective (proj_surjective n K) L
  -- the simple factors
  let g : (∀ i, T i) →* projectiveSL n K := L.subtype.comp e.symm.toMonoidHom
  have hginj : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  let f : ∀ i, T i →* projectiveSL n K := fun i => g.comp (MonoidHom.mulSingle T i)
  have hfinj : ∀ i, Function.Injective (f i) := fun i =>
    hginj.comp (fun a b hab => by simpa using congrFun hab i)
  let Ti : Fin k → Subgroup (projectiveSL n K) := fun i => (f i).range
  have hTsup : (⨆ i, Ti i) = L := by
    have : (⨆ i, Ti i) = (⨆ i, (MonoidHom.mulSingle T i).range).map g := by
      rw [Subgroup.map_iSup]
      refine iSup_congr fun i => ?_
      simp only [Ti, f, MonoidHom.range_eq_map, Subgroup.map_map]
    rw [this, iSup_range_mulSingle_eq_top, Subgroup.map_top, MonoidHom.range_eq_map]
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩; exact (e.symm y).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, trivial, by simp [g]⟩
  have hTle : ∀ i, Ti i ≤ H.map (proj n K) := fun i => by
    rw [hmapH, ← hTsup]; exact le_iSup Ti i
  have hTsimp : ∀ i, IsSimpleGroup (Ti i) := fun i =>
    (MonoidHom.ofInjective (hfinj i)).symm.isSimpleGroup
  have hTnab : ∀ i, ¬ IsMulCommutative (Ti i) := fun i hc => hnab i (by
    refine ⟨⟨fun a b => ?_⟩⟩
    have := hc.is_comm.comm (MonoidHom.ofInjective (hfinj i) a) (MonoidHom.ofInjective (hfinj i) b)
    exact (MonoidHom.ofInjective (hfinj i)).injective (by simpa using this))
  have hTcomm : ∀ i j, i ≠ j → ∀ a ∈ Ti i, ∀ b ∈ Ti j, a * b = b * a := by
    rintro i j hij _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp only [f, MonoidHom.comp_apply, ← map_mul]
    congr 1
    exact (Pi.mulSingle_commute (f := T) hij x y).eq
  obtain ⟨Q, hQ, hc, hD, hdec⟩ := AbsIrr.cop_generic (proj n K)
    (fun x hx => scalars_le_center n K (by rw [← ker_proj]; exact hx)) H Ti hTle hTsimp hTnab hTcomm
    (by rw [hmapH]; exact hTsup)
  set N := ⁅H, H⁆ with hN
  have hDeq : (⨆ i, (Q i).map φ) = N.map φ := by
    rw [← Subgroup.map_iSup, hD]
  -- transfer of the representation-theoretic properties
  have hinvH : ∀ W : Submodule K (Fin n → K), NikolovSegal.MS.Forms.IsInvSub (N.map φ) W →
      NikolovSegal.MS.Forms.IsInvSub (H.map φ) W := by
    intro W hW
    rintro _ ⟨h, hh, rfl⟩ v hv
    obtain ⟨d, hd, c, hcm, rfl⟩ := hdec h hh
    obtain ⟨r, hr⟩ := sl_center_scalar hcm
    rw [hφval, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hr, scalar_mulVec']
    exact hW (φ d) ⟨d, hd, rfl⟩ _ (W.smul_mem _ hv)
  have hirrH : NikolovSegal.MS.Forms.IsIrred (H.map φ) := by
    refine NikolovSegal.MS.Forms.isIrred_of_semisimple_scalarComm ?_ ?_
    · intro W hW
      obtain ⟨W', hW', hc⟩ := hss W (fun h hh v hv => hW (φ h) ⟨h, hh, rfl⟩ v hv)
      exact ⟨W', by rintro _ ⟨x, hx, rfl⟩ v hv; exact hW' x hx v hv, hc⟩
    · intro X hX
      exact hsc X (fun h hh => hX (φ h) ⟨h, hh, rfl⟩)
  have hscH : NikolovSegal.MS.Forms.IsScalarCommutant (N.map φ) := by
    intro X hX
    refine hsc X fun h hh => ?_
    obtain ⟨d, hd, c, hcm, rfl⟩ := hdec h hh
    obtain ⟨r, hr⟩ := sl_center_scalar hcm
    have h1 : X * (d : Matrix (Fin n) (Fin n) K) = (d : Matrix (Fin n) (Fin n) K) * X :=
      hX (φ d) ⟨d, hd, rfl⟩
    have h2 : X * (c : Matrix (Fin n) (Fin n) K) = (c : Matrix (Fin n) (Fin n) K) * X := by
      rw [hr]; exact (Matrix.scalar_commute r (fun _ => Commute.all _ _) X).eq.symm
    rw [Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  -- the centre quotient
  have hcentL : ∀ z ∈ Subgroup.center L, z = 1 := by
    intro z hz
    have hz' := (MulEquivClass.apply_mem_center_iff e).2 hz
    apply e.injective
    funext i
    have : (e z) i ∈ Subgroup.center (T i) := by
      rw [Subgroup.mem_center_iff]
      intro b
      have := congrFun (Subgroup.mem_center_iff.1 hz' (Pi.mulSingle i b)) i
      simpa using this
    rw [center_eq_bot_of_simple_nonab (hnab i)] at this
    simpa using this
  let ψ : N →* L := ((proj n K).comp N.subtype).codRestrict L fun x => by
    have : (x : SL) ∈ H := AbsIrr.cop_comm_le H x.2
    exact this
  have hψsurj : Function.Surjective ψ := by
    intro y
    have : (y : projectiveSL n K) ∈ H.map (proj n K) := by rw [hmapH]; exact y.2
    obtain ⟨h, hh, hy⟩ := this
    obtain ⟨d, hd, c, hcm, rfl⟩ := hdec h hh
    refine ⟨⟨d, hd⟩, Subtype.ext ?_⟩
    have hc1 : proj n K c = 1 := by
      rw [← MonoidHom.mem_ker, ker_proj]; exact (scalars_eq_center n K).ge hcm
    rw [← hy, map_mul, hc1, mul_one]
    rfl
  have hker : ψ.ker = Subgroup.center N := by
    ext ⟨x, hx⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h y
      have h1 : proj n K x = 1 := congrArg Subtype.val h
      exact Subtype.ext (Subgroup.mem_center_iff.mp
        (scalars_le_center n K (by rw [← ker_proj]; exact h1)) y)
    · intro h
      have hz : ψ ⟨x, hx⟩ ∈ Subgroup.center L := by
        rw [Subgroup.mem_center_iff]
        intro b
        obtain ⟨y, rfl⟩ := hψsurj b
        rw [← map_mul, ← map_mul]
        exact congrArg ψ (h y)
      exact hcentL _ hz
  have hNL : Nonempty (N ⧸ Subgroup.center N ≃* L) :=
    ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψsurj)⟩
  obtain ⟨c1⟩ := hNL
  obtain ⟨c2⟩ := quotCenter_congr (Subgroup.equivMapOfInjective N φ hφinj)
  refine ⟨fun i => (Q i).map φ, fun i => isQuasisimpleSub_map_toGL (hQ i).1 (hQ i).2, ?_, ?_⟩
  · rintro i j hij _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, hc i j hij a ha b hb]
  rw [hDeq]
  refine ⟨?_, hscH, ⟨c2.symm.trans (c1.trans e)⟩⟩
  intro W hW
  exact hirrH W (hinvH W hW)

end Components

/-- The tensor pieces (see `ClassNumber.lean`): `L ≅ ∏ Q'_i / Z(Q'_i)` with `Q'_i ∈ QS K (m_i)`,
`m_i ≥ 2`, `∏ m_i = n`. -/
theorem exists_tensor_pieces_of_absIrred' {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {L : Subgroup (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL n K)}
    (hL : L ∈ NikolovSegal.MS.PSL.absIrredFamily n K)
    (k : ℕ) (T : Fin k → Type) [∀ i, Group (T i)] [∀ i, Finite (T i)]
    (hT : ∀ i, IsSimpleGroup (T i)) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (e : L ≃* (∀ i, T i)) :
    ∃ (m : Fin k → ℕ) (Q : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (m i)) K)),
      (∀ i, 2 ≤ m i) ∧ ∏ i, m i = n ∧ (∀ i, Q i ∈ RandomGeneration.ClassS.QS K (m i)) ∧
      Nonempty (L ≃* (∀ i, Q i ⧸ Subgroup.center (Q i))) := by
  have hn : Nonempty (Fin n) := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso; apply hL.1.1
      haveI : Subsingleton (Matrix.SpecialLinearGroup (Fin 0) K) :=
        ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
      haveI : Subsingleton (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL 0 K) :=
        QuotientGroup.mk_surjective.subsingleton
      exact Subsingleton.elim _ _
    · exact ⟨⟨0, h⟩⟩
  obtain ⟨Q, hQ, hc, hI, hS, ⟨f⟩⟩ := exists_components_of_absIrred hL k T hT hnab e
  obtain ⟨m, Q', h2, hQS, hsim⟩ := tensor_split k Q hQ hc hI hS
  obtain ⟨hcard, ⟨g⟩⟩ := quotCenter_isTensorOf m Q' hQS _ hsim
  exact ⟨m, Q', h2, by simpa using hcard.symm, hQS, ⟨e.trans (f.symm.trans g)⟩⟩

end NikolovSegal.MS.APR
