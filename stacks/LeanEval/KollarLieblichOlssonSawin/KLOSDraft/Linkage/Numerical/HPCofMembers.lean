module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.HPFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.HPFamilyPair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.HPFamilyAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.CofLemmas

set_option maxSynthPendingDepth 3

/-!
# Cofiniteness of the irreducible members of the pair pencils `HPLin f H`

Every vertical prime divisor `y` of the pair pencil `k(u)`, `u = t/s`, lies over a closed point of
`ℙ¹_k` (an irreducible polynomial `P` in `u`, or the point at infinity).  If the fibre through `y`
is irreducible, the fibre divisor `div (s^d P(u)) + d E` equals `n [y]`, so `n [y] ~ d E`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS

universe u

namespace KLOS.HPL

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u}
  [Field k] [Algebra k X.functionField]

section Basic

variable {E : Div X} {s t : X.functionField}

theorem ord_u_eq (hst : HP647.IsPair k E s t) (y : CodimOne X) :
    X.ord (t / s) y.1 = A E s t (0 : k) y - Ainf E s y := by
  have := ord_g hst (0 : k) y
  rw [map_zero, sub_zero] at this
  exact this

theorem A0_eq_zero_of_Ainf_pos (hκ : IsConstantField X k) (hst : HP647.IsPair k E s t)
    {y : CodimOne X} (h : 0 < Ainf E s y) : A E s t (0 : k) y = 0 := by
  have hmob := hst.mobile y
  have e := effective_A hst hκ (0 : k) y
  by_contra hne
  have hpos : 0 < A E s t (0 : k) y := lt_of_le_of_ne e (Ne.symm hne)
  apply hmob
  refine ⟨by simpa [Ainf] using h, ?_⟩
  simpa [A, tl_zero] using hpos

theorem Ainf_pos_iff (hκ : IsConstantField X k) (hst : HP647.IsPair k E s t) (y : CodimOne X) :
    0 < Ainf E s y ↔ X.ord (t / s) y.1 < 0 := by
  have h0 := ord_u_eq (k := k) hst y
  have e := effective_A hst hκ (0 : k) y
  have ei := effective_Ainf hst hκ y
  constructor
  · intro h
    rw [h0, A0_eq_zero_of_Ainf_pos hκ hst h]
    omega
  · intro h
    omega

theorem ord_u_eq_neg (hκ : IsConstantField X k) (hst : HP647.IsPair k E s t) (y : CodimOne X)
    (h : 0 < Ainf E s y) : X.ord (t / s) y.1 = - Ainf E s y := by
  rw [ord_u_eq (k := k) hst y, A0_eq_zero_of_Ainf_pos hκ hst h]
  ring

theorem pairField_swap (s t : X.functionField) :
    HP647.pairField (k := k) t s = HP647.pairField (k := k) s t := by
  have key : ∀ a b : X.functionField,
      HP647.pairField (k := k) a b ≤ HP647.pairField (k := k) b a := by
    intro a b
    unfold HP647.pairField
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have h1 : b / a = (a / b)⁻¹ := (inv_div a b).symm
    have h2 : a / b ∈ IntermediateField.adjoin k {a / b} :=
      IntermediateField.subset_adjoin k {a / b} rfl
    show b / a ∈ IntermediateField.adjoin k {a / b}
    rw [h1]
    exact inv_mem h2
  exact le_antisymm (key t s) (key s t)

theorem _root_.KLOS.HP647.IsPair.swap (hst : HP647.IsPair k E s t) : HP647.IsPair k E t s where
  mem_s := hst.mem_t
  mem_t := hst.mem_s
  li := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have := LinearIndependent.pair_iff.1 hst.li b a (by simpa [add_comm] using h)
    exact ⟨this.2, this.1⟩
  mobile y h := hst.mobile y ⟨h.2, h.1⟩
  relClosed a ha := by
    rw [pairField_swap] at ha ⊢
    exact hst.relClosed a ha

end Basic

theorem ord_eq_zero_of_not_vertical {F : IntermediateField k X.functionField} {y : CodimOne X}
    (hy : ¬ IsVertical F y) {a : X.functionField} (haF : a ∈ F) (ha0 : a ≠ 0) :
    X.ord a y.1 = 0 := by
  rw [StepA.isVertical_iff] at hy
  push Not at hy
  have h1 := hy a haF ha0
  have h2 := hy a⁻¹ (F.inv_mem haF) (inv_ne_zero ha0)
  rw [ord_inv ha0] at h2
  omega

theorem aeval_mem_pairField {s t : X.functionField} (P : Polynomial k) :
    Polynomial.aeval (t / s) P ∈ HP647.pairField (k := k) s t :=
  IntermediateField.algebra_adjoin_le_adjoin k {t / s} (Polynomial.aeval_mem_adjoin_singleton k _)

theorem pencilRing_eq_of_idealI (hκ : IsConstantField X k)
    (hk : ∀ a : X.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k X.functionField))
    {E : Div X} {s t : X.functionField} (hst : HP647.IsPair k E s t) {y y' : CodimOne X}
    {P : Polynomial k} (hP : Irreducible P)
    (hnn : 0 ≤ (StepA.dvalAt hκ y).ord (t / s)) (hnn' : 0 ≤ (StepA.dvalAt hκ y').ord (t / s))
    (hI : StepA.DVal.idealI (StepA.dvalAt hκ y) (transcendental_u hk hst) hnn =
      Ideal.span {P})
    (hI' : StepA.DVal.idealI (StepA.dvalAt hκ y') (transcendental_u hk hst) hnn' =
      Ideal.span {P}) :
    pencilRing (HP647.pairField (k := k) s t) y.1 =
      pencilRing (HP647.pairField (k := k) s t) y'.1 := by
  rw [StepA.pencilRing_eq_iff]
  intro a haF ha0
  obtain ⟨Q1, Q2, hQ⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := t / s) a).1 haF
  obtain ⟨j, hj⟩ := StepA.DVal.exists_ord_rat_fin (transcendental_u hk hst) hP ha0 hQ
  have e1 := hj (StepA.dvalAt hκ y) hnn hI
  have e2 := hj (StepA.dvalAt hκ y') hnn' hI'
  have p1 := StepA.DVal.ord_aeval_gen_pos (StepA.dvalAt hκ y) (transcendental_u hk hst) hnn hP hI
  have p2 := StepA.DVal.ord_aeval_gen_pos (StepA.dvalAt hκ y') (transcendental_u hk hst) hnn' hP hI'
  simp only [StepA.dvalAt_ord] at e1 e2 p1 p2
  rw [e1, e2]
  constructor
  · intro H; nlinarith
  · intro H; nlinarith

theorem exists_lin_of_finite_type (hκ : IsConstantField X k)
    (hk : ∀ a : X.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k X.functionField))
    {E : Div X} {s t : X.functionField} (hst : HP647.IsPair k E s t) {y : CodimOne X}
    (hy : IsVertical (HP647.pairField (k := k) s t) y) (hnn : 0 ≤ X.ord (t / s) y.1)
    (hsub : ∀ y' : CodimOne X, IsVertical (HP647.pairField (k := k) s t) y' →
      pencilRing (HP647.pairField (k := k) s t) y'.1 =
        pencilRing (HP647.pairField (k := k) s t) y.1 → y' = y) :
    ∃ n d : ℕ, 1 ≤ n ∧ 1 ≤ d ∧ LinEquiv X (n • primeDiv y) (d • E) := by
  have hs0 := s_ne_zero hst
  have ht0 := t_ne_zero hst
  have hu0 : t / s ≠ 0 := div_ne_zero ht0 hs0
  have hu : Transcendental k (t / s) := transcendental_u hk hst
  have hvnn : 0 ≤ (StepA.dvalAt hκ y).ord (t / s) := hnn
  have hne : StepA.DVal.idealI (StepA.dvalAt hκ y) hu hvnn ≠ ⊥ := by
    intro hbot
    have hall := (StepA.DVal.eq_bot_iff_ord_zero (StepA.dvalAt hκ y) hu hvnn).1 hbot
    have hy' := (StepA.isVertical_iff _ y).1 hy
    obtain ⟨a, haF, ha0, hneg⟩ := hy'
    obtain ⟨Q1, Q2, hQ⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := t / s) a).1 haF
    obtain ⟨hQ1, hQ2, hs⟩ := (StepA.dvalAt hκ y).rat_ord_split hu ha0 hQ
    have e1 := hall Q1 hQ1
    have e2 := hall Q2 hQ2
    have hneg' : (StepA.dvalAt hκ y).ord a < 0 := hneg
    omega
  obtain ⟨P, hPirr, hI⟩ := StepA.DVal.exists_irreducible_generator (StepA.dvalAt hκ y) hu hvnn hne
  have hP0 : P ≠ 0 := hPirr.ne_zero
  have hdpos : 0 < P.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hPirr)
  obtain ⟨d, hd⟩ : ∃ d, d = P.natDegree := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Polynomial.aeval (t / s) P := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := hg ▸ StepA.DVal.aeval_ne_zero hu hP0
  have hgF : g ∈ HP647.pairField (k := k) s t := hg ▸ aeval_mem_pairField P
  have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPirr
  have hcoef : ∀ y' : CodimOne X, X.ord (s ^ d * g) y'.1 + (d : ℤ) * E y' =
      if y' = y then X.ord g y.1 else 0 := by
    intro y'
    have hexp : X.ord (s ^ d * g) y'.1 + (d : ℤ) * E y' =
        (d : ℤ) * Ainf E s y' + X.ord g y'.1 := by
      rw [Scheme.ord_mul (pow_ne_zero _ hs0) hg0, ord_pow' hs0]
      simp only [Ainf, divisorOf, Pi.add_apply]; ring
    rw [hexp]
    have hAeff := effective_Ainf hst hκ y'
    have hiff := Ainf_pos_iff hκ hst y'
    by_cases hv' : IsVertical (HP647.pairField (k := k) s t) y'
    · by_cases hneg : X.ord (t / s) y'.1 < 0
      · have hpos := hiff.2 hneg
        have hAeq := ord_u_eq_neg hκ hst y' hpos
        have hpole := (StepA.dvalAt hκ y').ord_aeval_pole hu hneg d P hd.symm hP0
        have hne' : y' ≠ y := fun h => by subst h; omega
        rw [if_neg hne']
        simp only [StepA.dvalAt_ord] at hpole
        rw [← hg] at hpole
        rw [hpole, hAeq]; ring
      · push Not at hneg
        have hA0 : Ainf E s y' = 0 := by
          have : ¬ 0 < Ainf E s y' := fun h => by have := hiff.1 h; omega
          omega
        have hnnv : 0 ≤ (StepA.dvalAt hκ y').ord (t / s) := hneg
        have hgnn : 0 ≤ X.ord g y'.1 := by
          have := (StepA.dvalAt hκ y').aeval_zero_or_nonneg hu0 hnnv P
          rw [← hg] at this
          rcases this with h | h
          · exact absurd h hg0
          · exact h
        by_cases hyy : y' = y
        · subst hyy; simp [hA0]
        · rw [if_neg hyy]
          have hz : X.ord g y'.1 = 0 := by
            by_contra hne2
            have hpos : 0 < X.ord g y'.1 := lt_of_le_of_ne hgnn (Ne.symm hne2)
            have hPmem : P ∈ StepA.DVal.idealI (StepA.dvalAt hκ y') hu hnnv :=
              (StepA.DVal.mem_idealI _ _ _).2 (Or.inr (by rw [← hg] at *; exact hpos))
            have hI' : StepA.DVal.idealI (StepA.dvalAt hκ y') hu hnnv = Ideal.span {P} := by
              haveI := StepA.DVal.isPrime_idealI (StepA.dvalAt hκ y') hu hnnv
              exact (hmax.eq_of_le Ideal.IsPrime.ne_top'
                ((Ideal.span_singleton_le_iff_mem _).2 hPmem)).symm
            exact hyy (hsub y' hv'
              (pencilRing_eq_of_idealI hκ hk hst hPirr hvnn hnnv hI hI').symm)
          rw [hA0, hz]; ring
    · have hgord := ord_eq_zero_of_not_vertical hv' hgF hg0
      have huord := ord_eq_zero_of_not_vertical hv' (u_mem_pairField (k := k)) hu0
      have hyy : y' ≠ y := fun h => hv' (by rw [h]; exact hy)
      have hA0 : Ainf E s y' = 0 := by
        have : ¬ 0 < Ainf E s y' := fun h => by have := hiff.1 h; omega
        omega
      rw [if_neg hyy, hgord, hA0]; ring
  have hgy : 0 < X.ord g y.1 := by
    have := StepA.DVal.ord_aeval_gen_pos (StepA.dvalAt hκ y) hu hvnn hPirr hI
    rw [← hg] at this
    exact this
  refine ⟨(X.ord g y.1).toNat, d, by omega, by omega, ?_⟩
  refine ⟨s ^ d * g, mul_ne_zero (pow_ne_zero _ hs0) hg0, fun x => ?_⟩
  have h1 := hcoef x
  have h2 : (((X.ord g y.1).toNat • primeDiv y - d • E) x : ℤ) =
      ((X.ord g y.1).toNat : ℤ) * (if x = y then 1 else 0) - (d : ℤ) * E x := by
    simp [primeDiv, Pi.single_apply]
  rw [h2]
  split_ifs at h1 ⊢ with h3 <;> omega

theorem exists_lin_of_vertical (hκ : IsConstantField X k)
    (hk : ∀ a : X.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k X.functionField))
    {E : Div X} {s t : X.functionField} (hst : HP647.IsPair k E s t) {y : CodimOne X}
    (hy : IsVertical (HP647.pairField (k := k) s t) y)
    (hsub : ∀ y' : CodimOne X, IsVertical (HP647.pairField (k := k) s t) y' →
      pencilRing (HP647.pairField (k := k) s t) y'.1 =
        pencilRing (HP647.pairField (k := k) s t) y.1 → y' = y) :
    ∃ n d : ℕ, 1 ≤ n ∧ 1 ≤ d ∧ LinEquiv X (n • primeDiv y) (d • E) := by
  by_cases h : 0 ≤ X.ord (t / s) y.1
  · exact exists_lin_of_finite_type hκ hk hst hy h hsub
  · have hs0 := s_ne_zero hst
    have ht0 := t_ne_zero hst
    have hinv : s / t = (t / s)⁻¹ := (inv_div t s).symm
    have hnn : 0 ≤ X.ord (s / t) y.1 := by
      rw [hinv, ord_inv (div_ne_zero ht0 hs0)]
      omega
    refine exists_lin_of_finite_type hκ hk hst.swap ?_ hnn ?_
    · rw [pairField_swap]; exact hy
    · simp only [pairField_swap]; exact hsub

theorem linEquiv_nsmul {D D' : Div X} (h : LinEquiv X D D') (n : ℕ) :
    LinEquiv X (n • D) (n • D') := by
  induction n with
  | zero => simpa using LinEquiv.refl (0 : Div X)
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

end KLOS.HPL

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem hpLin_cofiniteMembers_proof (hX : NPVar X k f) (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {H : CodimOne X} (hH : IsAmpleDiv (primeDiv H))
    {𝒟 : Set (Set (CodimOne X))} (h𝒟 : 𝒟 ∈ HPLin f H) :
    ∃ Ex : Set (Set (CodimOne X)), Ex.Finite ∧ ∀ D ∈ 𝒟, D ∉ Ex →
      ∃ y, D = {y} ∧ LinSimilarAmple (primeDiv y) (primeDiv H) := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  have hκ : IsConstantField X k := HP647.isConstantField_of_npVar hX
  obtain ⟨m, E, s, t, hm, hE, hEq, hst, rfl⟩ := h𝒟
  set F : PencilField f := HP647.pairField (k := k) s t with hFdef
  have htr := HPL.transcendental_u hX.algClosed hst
  have hF : F.IsPencil f := StepA.trdeg_adjoin_simple htr
  have hrc : F.IsRelClosed f := hst.relClosed
  have hbad := finite_reducible hX F hF hrc
  refine ⟨Pcore.memberOf f F '' {y | pVertical f F y ∧ ¬ (pComponents f F y).Subsingleton},
    hbad.image _, ?_⟩
  intro D hD hnot
  obtain ⟨y, hy, rfl⟩ := (Pcore.mem_pTPencil_iff F D).1 hD
  have hsub : (pComponents f F y).Subsingleton := by
    by_contra h
    exact hnot ⟨y, ⟨hy, h⟩, rfl⟩
  refine ⟨y, Pcore.memberOf_eq_singleton F hy hsub, ?_⟩
  obtain ⟨n, d', hn, hd1, hlin⟩ := HPL.exists_lin_of_vertical hκ hX.algClosed hst hy
    (fun y' hy' hr => hsub ⟨hy', hr⟩ ⟨hy, rfl⟩)
  have hlin2 : LinEquiv X (n • primeDiv y) ((d' * m) • primeDiv H) :=
    hlin.trans (by rw [mul_smul]; exact HPL.linEquiv_nsmul hE d')
  have hdm : 0 < d' * m := Nat.mul_pos hd1 hm
  refine ⟨HPL.isAmpleDiv_of_linEquiv hH hn hdm hlin2, hH, (n : ℤ), ((d' * m : ℕ) : ℤ),
    by omega, by exact_mod_cast hdm.ne', ?_⟩
  rw [natCast_zsmul, natCast_zsmul]
  exact hlin2

end KLOS

end
