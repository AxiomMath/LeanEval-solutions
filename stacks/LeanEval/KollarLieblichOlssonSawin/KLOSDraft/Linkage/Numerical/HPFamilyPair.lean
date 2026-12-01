module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.StepAFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.StepABasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic

set_option maxSynthPendingDepth 3

/-!
# Fibres of a pair pencil `⟨s, t⟩ ⊂ |E|` (algebra of the members `div (t - c s) + E`)

For `s, t ∈ L(E)` with `IsPair`, the members of the pencil `k(t/s)` over the `k`-rational places
`u = c` (`u = t/s`) are the effective divisors `A c = div (t - c s) + E`; they have no common
component, and any two prime divisors in the support of `A c` lie over the same place of `k(u)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS

universe u

namespace KLOS.HPL

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u}
  [Field k] [Algebra k X.functionField]

/-- The section `t - c s`. -/
def tl (s t : X.functionField) (c : k) : X.functionField := t - c • s

/-- The member `div (t - c s) + E` of the pencil. -/
def A (E : Div X) (s t : X.functionField) (c : k) : Div X := divisorOf (tl s t c) + E

/-- The member `div s + E` at infinity. -/
def Ainf (E : Div X) (s : X.functionField) : Div X := divisorOf s + E

section Pos

variable (E : Div X) (y : CodimOne X)

/-- `a = 0` or `a` vanishes along `y` as a section of `𝒪(E)`. -/
def Pos (a : X.functionField) : Prop := a = 0 ∨ 0 < X.ord a y.1 + E y

variable {E y}

theorem Pos.add {a b : X.functionField} (ha : Pos E y a) (hb : Pos E y b) : Pos E y (a + b) := by
  by_cases hab : a + b = 0
  · exact Or.inl hab
  right
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · simp at hab
    · simpa using hb
  rcases hb with rfl | hb
  · simpa using ha
  haveI := AlgebraicGeometry.isDiscreteValuationRing_stalk_of_coheight_eq_one y.2
  have := Scheme.ord_add (x := y.1) hab
  rw [min_le_iff] at this
  omega

theorem Pos.smul (hκ : IsConstantField X k) {a : X.functionField} (ha : Pos E y a) (c : k) : Pos E y (c • a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  rcases ha with rfl | ha
  · left; simp
  right
  have := congrFun (divisorOf_smul k hκ hc a) y
  simp only [divisorOf] at this
  rw [this]; exact ha

end Pos

section Pair

variable {E : Div X} {s t : X.functionField}
  (hst : HP647.IsPair k E s t)
include hst

theorem s_ne_zero : s ≠ 0 := fun h => by
  have := hst.li.ne_zero 0
  simp [h] at this

theorem t_ne_zero : t ≠ 0 := fun h => by
  have := hst.li.ne_zero 1
  simp [h] at this

theorem tl_ne_zero (c : k) : tl s t c ≠ 0 := by
  intro h
  have h2 := LinearIndependent.pair_iff.1 hst.li c (-1) (by
    simp only [tl, sub_eq_zero] at h
    rw [h]; simp)
  simp at h2

omit hst in
theorem tl_zero (s t : X.functionField) : tl s t (0 : k) = t := by simp [tl]

theorem effective_A (hκ : IsConstantField X k) (c : k) : (A E s t c).IsEffective := by
  intro y
  have h : tl s t c ∈ L k E := by
    unfold tl
    exact Submodule.sub_mem _ hst.mem_t (Submodule.smul_mem _ _ hst.mem_s)
  rw [mem_L k hκ] at h
  rcases h with h | h
  · exact absurd h (tl_ne_zero hst c)
  · exact h y

theorem effective_Ainf (hκ : IsConstantField X k) : (Ainf E s).IsEffective := by
  intro y
  have h : s ∈ L k E := hst.mem_s
  rw [mem_L k hκ] at h
  rcases h with h | h
  · exact absurd h (s_ne_zero hst)
  · exact h y

theorem not_pos_pos_of_pos {y : CodimOne X} (hs : Pos E y s) (ht : Pos E y t) : False := by
  have := hst.mobile y
  rcases hs with h | h
  · exact s_ne_zero hst h
  rcases ht with h' | h'
  · exact t_ne_zero hst h'
  exact this ⟨h, h'⟩

theorem pos_tl_of_pos {y : CodimOne X} {c : k} (h : 0 < A E s t c y) : Pos E y (tl s t c) :=
  Or.inr h

theorem Ainf_eq_zero_of_pos (hκ : IsConstantField X k) {y : CodimOne X} {c : k} (h : 0 < A E s t c y) : Ainf E s y = 0 := by
  by_contra hne
  have hge := effective_Ainf hst hκ y
  have hpos : 0 < Ainf E s y := lt_of_le_of_ne hge (Ne.symm hne)
  have hps : Pos E y s := Or.inr hpos
  refine not_pos_pos_of_pos hst hps ?_
  have : t = tl s t c + c • s := by simp [tl]
  rw [this]
  exact (pos_tl_of_pos hst h).add (hps.smul hκ c)

theorem A_ne_of_pos (hκ : IsConstantField X k) {y : CodimOne X} {c c' : k} (hne : c ≠ c') (h : 0 < A E s t c y) (h' : 0 < A E s t c' y) :
    False := by
  have hs : Pos E y s := by
    have h1 : Pos E y (tl s t c') := pos_tl_of_pos hst h'
    have h2 : Pos E y (-(tl s t c)) := by
      have := (pos_tl_of_pos hst h).smul hκ (-1 : k)
      simpa using this
    have hsub : tl s t c' + -(tl s t c) = (c - c') • s := by
      simp only [tl]; rw [sub_smul]; abel
    have h3 : Pos E y ((c - c') • s) := hsub ▸ h1.add h2
    have hcc : (c - c')⁻¹ • ((c - c') • s) = s := by
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
    rw [← hcc]
    exact h3.smul hκ _
  refine not_pos_pos_of_pos hst hs ?_
  have : t = tl s t c + c • s := by simp [tl]
  rw [this]
  exact (pos_tl_of_pos hst h).add (hs.smul hκ c)

end Pair

section Places

variable {E : Div X} {s t : X.functionField}

theorem transcendental_u (hk : ∀ a : X.functionField, IsAlgebraic k a →
    a ∈ Set.range (algebraMap k X.functionField)) (hst : HP647.IsPair k E s t) :
    Transcendental k (t / s) :=
  StepA.transcendental_div hk hst.li

theorem g_eq (hst : HP647.IsPair k E s t) (c : k) :
    t / s - algebraMap k X.functionField c = tl s t c / s := by
  have := s_ne_zero hst
  simp only [tl, Algebra.smul_def]
  field_simp

theorem g_ne_zero (hst : HP647.IsPair k E s t) (c : k) :
    t / s - algebraMap k X.functionField c ≠ 0 := by
  rw [g_eq hst c]
  exact div_ne_zero (tl_ne_zero hst c) (s_ne_zero hst)

theorem ord_g (hst : HP647.IsPair k E s t) (c : k) (y : CodimOne X) :
    X.ord (t / s - algebraMap k X.functionField c) y.1 = A E s t c y - Ainf E s y := by
  rw [g_eq hst c, div_eq_mul_inv, Scheme.ord_mul (tl_ne_zero hst c) (inv_ne_zero (s_ne_zero hst)),
    ord_inv (s_ne_zero hst)]
  simp only [A, Ainf, divisorOf, Pi.add_apply]
  ring

theorem exists_pos (hκ : IsConstantField X k) (hk : ∀ a : X.functionField, IsAlgebraic k a →
    a ∈ Set.range (algebraMap k X.functionField)) (hst : HP647.IsPair k E s t) (c : k) :
    ∃ y : CodimOne X, 0 < A E s t c y := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ y, A E s t c y = 0 := fun y =>
    le_antisymm (hcon y) (effective_A hst hκ c y)
  have hne := g_ne_zero hst c
  have hinv : (t / s - algebraMap k X.functionField c)⁻¹ ∈ Set.range (algebraMap k X.functionField) := by
    refine (hκ _).1 (Or.inl fun y => ?_)
    have := ord_g hst c y
    have h2 := effective_Ainf hst hκ y
    simp only [divisorOf, Pi.zero_apply]
    rw [ord_inv hne, this, hz y]
    omega
  obtain ⟨r, hr⟩ := hinv
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact hne hr.symm
  have : t / s = algebraMap k X.functionField (r⁻¹ + c) := by
    rw [map_add, map_inv₀, hr, inv_inv]; ring
  exact transcendental_u hk hst (this ▸ isAlgebraic_algebraMap _)

theorem ord_g_pos (hκ : IsConstantField X k) (hst : HP647.IsPair k E s t) {c : k}
    {y : CodimOne X} (h : 0 < A E s t c y) :
    0 < X.ord (t / s - algebraMap k X.functionField c) y.1 := by
  rw [ord_g hst c y, Ainf_eq_zero_of_pos hst hκ h]
  omega

theorem ord_u_nonneg (hκ : IsConstantField X k)
    (hst : HP647.IsPair k E s t) {c : k} {y : CodimOne X} (h : 0 < A E s t c y) :
    0 ≤ X.ord (t / s) y.1 := by
  have hg := ord_g_pos hκ hst h
  have hu : t / s = (t / s - algebraMap k X.functionField c) + algebraMap k X.functionField c := by
    ring
  have hu0 : t / s ≠ 0 := div_ne_zero (t_ne_zero hst) (s_ne_zero hst)
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, sub_zero] at hg
    omega
  · haveI := AlgebraicGeometry.isDiscreteValuationRing_stalk_of_coheight_eq_one y.2
    have h1 := Scheme.ord_add (x := y.1) (f := t / s - algebraMap k X.functionField c)
      (g := algebraMap k X.functionField c) (hu ▸ hu0)
    have h2 := ord_algebraMap_eq_zero k hκ hc y.1
    rw [← hu] at h1
    rw [min_le_iff] at h1
    omega

theorem u_mem_pairField : t / s ∈ HP647.pairField (k := k) s t :=
  IntermediateField.subset_adjoin k {t / s} rfl

theorem g_mem_pairField (c : k) :
    t / s - algebraMap k X.functionField c ∈ HP647.pairField (k := k) s t :=
  sub_mem u_mem_pairField (algebraMap_mem _ c)

theorem isVertical_of_pos (hκ : IsConstantField X k) (hst : HP647.IsPair k E s t) {c : k}
    {y : CodimOne X} (h : 0 < A E s t c y) : IsVertical (HP647.pairField (k := k) s t) y := by
  rw [StepA.isVertical_iff]
  refine ⟨(t / s - algebraMap k X.functionField c)⁻¹, inv_mem (g_mem_pairField c),
    inv_ne_zero (g_ne_zero hst c), ?_⟩
  rw [ord_inv (g_ne_zero hst c)]
  have := ord_g_pos hκ hst h
  omega

theorem dval_u_nonneg (hκ : IsConstantField X k) (hst : HP647.IsPair k E s t) {c : k}
    {y : CodimOne X} (h : 0 < A E s t c y) : 0 ≤ (StepA.dvalAt hκ y).ord (t / s) := by
  rw [StepA.dvalAt_ord]; exact ord_u_nonneg hκ hst h

theorem idealI_eq (hκ : IsConstantField X k) (hk : ∀ a : X.functionField, IsAlgebraic k a →
    a ∈ Set.range (algebraMap k X.functionField)) (hst : HP647.IsPair k E s t) {c : k}
    {y : CodimOne X} (h : 0 < A E s t c y) :
    StepA.DVal.idealI (StepA.dvalAt hκ y) (transcendental_u hk hst) (dval_u_nonneg hκ hst h) =
      Ideal.span {Polynomial.X - Polynomial.C c} := by
  have hmax : (Ideal.span {Polynomial.X - Polynomial.C c}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C c)
  have hle : Ideal.span {Polynomial.X - Polynomial.C c} ≤
      StepA.DVal.idealI (StepA.dvalAt hκ y) (transcendental_u hk hst) (dval_u_nonneg hκ hst h) := by
    rw [Ideal.span_singleton_le_iff_mem]
    refine (StepA.DVal.mem_idealI _ _ _).2 (Or.inr ?_)
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, StepA.dvalAt_ord]
    exact ord_g_pos hκ hst h
  haveI := StepA.DVal.isPrime_idealI (StepA.dvalAt hκ y) (transcendental_u hk hst)
    (dval_u_nonneg hκ hst h)
  exact (hmax.eq_of_le (Ideal.IsPrime.ne_top') hle).symm

theorem pencilRing_eq_of_pos (hκ : IsConstantField X k) (hk : ∀ a : X.functionField, IsAlgebraic k a →
    a ∈ Set.range (algebraMap k X.functionField)) (hst : HP647.IsPair k E s t) {c : k}
    {y y' : CodimOne X} (h : 0 < A E s t c y) (h' : 0 < A E s t c y') :
    pencilRing (HP647.pairField (k := k) s t) y.1 = pencilRing (HP647.pairField (k := k) s t) y'.1 := by
  rw [StepA.pencilRing_eq_iff]
  intro a haF ha0
  obtain ⟨Q1, Q2, hQ⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := t / s) a).1 haF
  obtain ⟨j, hj⟩ := StepA.DVal.exists_ord_rat_fin (transcendental_u hk hst)
    (Polynomial.irreducible_X_sub_C c) ha0 hQ
  have e1 := hj (StepA.dvalAt hκ y) (dval_u_nonneg hκ hst h) (idealI_eq hκ hk hst h)
  have e2 := hj (StepA.dvalAt hκ y') (dval_u_nonneg hκ hst h') (idealI_eq hκ hk hst h')
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, StepA.dvalAt_ord] at e1 e2
  have p1 := ord_g_pos hκ hst h
  have p2 := ord_g_pos hκ hst h'
  rw [e1, e2]
  constructor
  · intro H; nlinarith
  · intro H; nlinarith

end Places

end KLOS.HPL

end
