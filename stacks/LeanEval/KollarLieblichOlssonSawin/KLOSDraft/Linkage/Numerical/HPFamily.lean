module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.HPFamilyNum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.TPencilProof

set_option maxSynthPendingDepth 3

/-!
# The family `HPLin f H` of linear pair pencils (book 6.4.7, Example) for L-num

`hpFamily_good` and `exists_numEq_family` cannot live in `External.lean`: `Pencils.Degree.Nodes`
(which provides `HP_proportional`, ...) already imports it.  We use the subfamily `HPLin f H` of
`HPFamily`-type pencils spanned by two sections of a divisor `E ~ m H` (book 6.4.7: "general
pencils in `|mH|`"): its members are `algTPencil k(t/s)` for `s, t ∈ L(E)` forming a non-composite
mobile pair.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]

/-- Linear pencils in `|E|`, `E ~ m H` `ℚ`-Cartier: the t-pencils `algTPencil k(t/s)` for a pair
`s, t ∈ L(E)` (independent, mobile, `k(t/s)` algebraically closed in `K(X)`). -/
def HPLin (f : X ⟶ Spec (.of k)) (H : CodimOne X) : Set (Set (Set (CodimOne X))) :=
  letI := functionFieldAlgebra f
  {𝒟 | ∃ (m : ℕ) (E : Div X) (s t : X.functionField), 1 ≤ m ∧ LinEquiv X E (m • primeDiv H) ∧
    IsQCartier E ∧ HP647.IsPair k E s t ∧ 𝒟 = algTPencil (HP647.pairField (k := k) s t)}

section Good

variable {f : X ⟶ Spec (.of k)} [IsProper f]

theorem HPLin.mem_HP (hX : NPVar X k f) {H : CodimOne X} {𝒟 : Set (Set (CodimOne X))}
    (h𝒟 : 𝒟 ∈ HPLin f H) : 𝒟 ∈ HP f (primeDiv H) ∧ IsAlgTPencil f 𝒟 := by
  letI := functionFieldAlgebra f
  obtain ⟨m, E, s, t, hm, hE, hEq, hst, rfl⟩ := h𝒟
  obtain ⟨hHP, hpen, -⟩ := HP647.pairPencil_mem_HP hX (primeDiv H) E m hm hE hEq s t hst
  exact ⟨hHP, _, hpen, rfl⟩

/-- **Book 6.4.7**: the family `HPLin f H` of linear pencils is compatible, complete and ample. -/
theorem hpLin_good (hX : NPVar X k f) (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {H : CodimOne X} (hH : IsAmpleDiv (primeDiv H)) :
    IsCompatibleFamily (HPLin f H) ∧ IsCompleteFamily (HPLin f H) ∧
      IsAmpleFamily (HPLin f H) := by
  letI := functionFieldAlgebra f
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨L, hLi, hL⟩ := HP_proportional hX d hd hdX (primeDiv H) hH
    intro 𝒟 h𝒟 𝒟' h𝒟'
    obtain ⟨p, q, hp, hq, hpq⟩ := hL 𝒟 (HPLin.mem_HP hX h𝒟).1
    obtain ⟨p', q', hp', hq', hpq'⟩ := hL 𝒟' (HPLin.mem_HP hX h𝒟').1
    refine ⟨p' * q, p * q', Nat.mul_pos hp' hq, Nat.mul_pos hp hq', fun c hc B B' hB hB' hdisj => ?_⟩
    have h1 := hpq B hB c hc (hdisj.mono_right Set.subset_union_left)
    have h2 := hpq' B' hB' c hc (hdisj.mono_right Set.subset_union_right)
    calc ((p' * q : ℕ) : ℕ∞) * tDeg 𝒟 c = (p' : ℕ∞) * ((q : ℕ∞) * tDeg 𝒟 c) := by
          push_cast; ring
      _ = (p' : ℕ∞) * ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞) := by rw [h1]
      _ = (p : ℕ∞) * ((p' * (cycleDegree k f L c).toNat : ℕ) : ℕ∞) := by push_cast; ring
      _ = (p : ℕ∞) * ((q' : ℕ∞) * tDeg 𝒟' c) := by rw [h2]
      _ = ((p * q' : ℕ) : ℕ∞) * tDeg 𝒟' c := by push_cast; ring
  · intro Z
    obtain ⟨S, E, m, hm, hE, hEq, ⟨Mo⟩⟩ := HP647.exists_veryAmple_for_HP hX (primeDiv H) hH
    obtain ⟨s, t, hst, hgp⟩ := HP647.exists_pair_general hX (by rw [hdX]; exact_mod_cast (by omega : 2 ≤ d + 1)) E Z ⟨S, ⟨Mo⟩⟩
    obtain ⟨-, hpen, hbase⟩ := HP647.pairPencil_mem_HP hX (primeDiv H) E m hm hE hEq s t hst
    refine ⟨_, ⟨m, E, s, t, hm, hE, hEq, hst, rfl⟩, HP647.pairBase E s t, ?_, hgp⟩
    rw [← hbase]
    exact isTPencilWith_pTPencil hX _ hpen
  · intro p q hp hq hpq
    obtain ⟨E, m, hm, hE, hEq, s, t, hst, hpB, hqB⟩ := HP647.exists_pair_separating_family hX
      (by rw [hdX]; exact_mod_cast (by omega : 2 ≤ d + 1)) (primeDiv H) hH p q hp hq hpq
    obtain ⟨-, hpen, hbase⟩ := HP647.pairPencil_mem_HP hX (primeDiv H) E m hm hE hEq s t hst
    refine ⟨_, ⟨m, E, s, t, hm, hE, hEq, hst, rfl⟩, HP647.pairBase E s t, ?_, hpB, hqB⟩
    rw [← hbase]
    exact isTPencilWith_pTPencil hX _ hpen

/-- **Proof of book 6.3.4 ("algebraic pencils have numerically equivalent fibres")**, for the
linear pencils `HPLin f H`: there are infinitely many members `{y}` (prime, `~sa H`), pairwise
numerically equivalent in the sense of `AmpleDegEq`. -/
theorem exists_numEq_family (hX : NPVar X k f) (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    {H : CodimOne X} (hH : IsAmpleDiv (primeDiv H)) {𝒟 : Set (Set (CodimOne X))}
    (h𝒟 : 𝒟 ∈ HPLin f H) :
    ∃ Λ : Set (CodimOne X), Λ.Infinite ∧
      (∀ y ∈ Λ, {y} ∈ 𝒟 ∧ LinSimilarAmple (primeDiv y) (primeDiv H)) ∧
      ∀ y ∈ Λ, ∀ y' ∈ Λ, AmpleDegEq f d y y' := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  have hκ : IsConstantField X k := HP647.isConstantField_of_npVar hX
  obtain ⟨m, E, s, t, hm, hE, hEq, hst, rfl⟩ := h𝒟
  set F : PencilField f := HP647.pairField (k := k) s t with hFdef
  have htr := HPL.transcendental_u hX.algClosed hst
  have hF : F.IsPencil f := StepA.trdeg_adjoin_simple htr
  have hrc : F.IsRelClosed f := hst.relClosed
  have hbad := finite_reducible hX F hF hrc
  choose yc hyc using fun c : k => HPL.exists_pos hκ hX.algClosed hst c
  have hinj : Function.Injective yc := by
    intro c c' h
    by_contra hne
    exact HPL.A_ne_of_pos hst hκ hne (hyc c) (h ▸ hyc c')
  set G : Set k := {c | ¬ (pVertical f F (yc c) ∧ ¬ (pComponents f F (yc c)).Subsingleton)} with hG
  have hGinf : G.Infinite := by
    have hfin : Gᶜ.Finite := by
      refine (hbad.preimage hinj.injOn).subset ?_
      intro c hc
      simpa [hG] using hc
    simpa using hfin.infinite_compl
  have hvert : ∀ c y, 0 < HPL.A E s t c y → pVertical f F y := fun c y h =>
    HPL.isVertical_of_pos hκ hst h
  have huniq : ∀ c ∈ G, ∀ y, 0 < HPL.A E s t c y → y = yc c := by
    intro c hc y hy
    have hsub : (pComponents f F (yc c)).Subsingleton := by
      by_contra hns
      exact hc ⟨hvert c _ (hyc c), hns⟩
    exact hsub ⟨hvert c y hy, HPL.pencilRing_eq_of_pos hκ hX.algClosed hst hy (hyc c)⟩
      ⟨hvert c _ (hyc c), rfl⟩
  have hsubs : ∀ c ∈ G, (pComponents f F (yc c)).Subsingleton := by
    intro c hc
    by_contra hns
    exact hc ⟨hvert c _ (hyc c), hns⟩
  have hAc : ∀ c ∈ G, ∀ y, HPL.A E s t c y =
      if y = yc c then HPL.A E s t c (yc c) else 0 := by
    intro c hc y
    split_ifs with h
    · rw [h]
    · by_contra hne
      exact h (huniq c hc y (lt_of_le_of_ne (HPL.effective_A hst hκ c y) (Ne.symm hne)))
  have hrel : ∀ c ∈ G, ∀ c' ∈ G, c ≠ c' → ∀ (L : X.Modules)
      [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
      HPL.A E s t c (yc c) * degree k f d L (yc c) =
        HPL.A E s t c' (yc c') * degree k f d L (yc c') := by
    intro c hc c' hc' hne L _
    refine HPL.degree_rel hX d hdX L (hinj.ne hne) (HPL.tl s t c / HPL.tl s t c') ?_
    intro z
    have h1 := HPL.tl_ne_zero hst c
    have h2 := HPL.tl_ne_zero hst c'
    rw [div_eq_mul_inv, Scheme.ord_mul h1 (inv_ne_zero h2), ord_inv h2]
    have e1 : X.ord (HPL.tl s t c) z.1 = HPL.A E s t c z - E z := by simp [HPL.A, divisorOf]
    have e2 : X.ord (HPL.tl s t c') z.1 = HPL.A E s t c' z - E z := by simp [HPL.A, divisorOf]
    rw [e1, e2, hAc c hc z, hAc c' hc' z]
    split_ifs <;> ring
  obtain ⟨L0, hL0i, hL0⟩ := NPVar.exists_ample hX
  obtain ⟨c0, hc0⟩ := hGinf.nonempty
  set N : ℤ := HPL.A E s t c0 (yc c0) * degree k f d L0 (yc c0) with hN
  have hbound : ∀ c ∈ G, HPL.A E s t c (yc c) ≤ N := by
    intro c hc
    have hp := DegFacts.degree_pos' hX d hdX L0 hL0 (yc c)
    by_cases h : c = c0
    · subst h
      nlinarith [hyc c]
    · have := hrel c hc c0 hc0 h L0
      nlinarith [hyc c]
  obtain ⟨j, hjmem, hjinf⟩ : ∃ j ∈ Finset.range (N.toNat + 1),
      {c ∈ G | (HPL.A E s t c (yc c)).toNat = j}.Infinite := by
    by_contra hcon
    push Not at hcon
    apply hGinf
    have hfin : (⋃ j ∈ ((Finset.range (N.toNat + 1) : Finset ℕ) : Set ℕ),
        {c | c ∈ G ∧ (HPL.A E s t c (yc c)).toNat = j}).Finite :=
      (Finset.range (N.toNat + 1)).finite_toSet.biUnion fun j hj => hcon j hj
    refine hfin.subset fun c hc => ?_
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range]
    refine ⟨(HPL.A E s t c (yc c)).toNat, ?_, hc, rfl⟩
    have := hbound c hc
    omega
  obtain ⟨cj, hcj⟩ := hjinf.nonempty
  have hj1 : 1 ≤ j := by
    have := hyc cj
    have := hcj.2
    omega
  have hAj : ∀ c ∈ {c ∈ G | (HPL.A E s t c (yc c)).toNat = j},
      HPL.A E s t c = j • primeDiv (yc c) := by
    rintro c ⟨hc, hcj'⟩
    funext z
    rw [hAc c hc z]
    have hge := hyc c
    by_cases hz : z = yc c
    · subst hz
      simp only [if_true, Pi.smul_apply, primeDiv, Pi.single_eq_same, smul_eq_mul, nsmul_eq_mul]
      omega
    · simp [primeDiv, Pi.single_apply, hz]
  have hlinA : ∀ c : k, LinEquiv X (HPL.A E s t c) (m • primeDiv H) := by
    intro c
    refine LinEquiv.trans ?_ hE
    exact ⟨HPL.tl s t c, HPL.tl_ne_zero hst c, fun x => by simp [HPL.A, divisorOf]⟩
  refine ⟨yc '' {c ∈ G | (HPL.A E s t c (yc c)).toNat = j}, hjinf.image hinj.injOn, ?_, ?_⟩
  · rintro _ ⟨c, hcj', rfl⟩
    refine ⟨?_, ?_⟩
    · exact (Pcore.mem_pTPencil_iff F _).2
        ⟨yc c, hvert c _ (hyc c), (Pcore.memberOf_eq_singleton F (hvert c _ (hyc c))
          (hsubs c hcj'.1)).symm⟩
    · have hlin : LinEquiv X (j • primeDiv (yc c)) (m • primeDiv H) := by
        rw [← hAj c hcj']; exact hlinA c
      refine ⟨HPL.isAmpleDiv_of_linEquiv hH hj1 hm hlin, hH, (j : ℤ), (m : ℤ), by omega, by omega, ?_⟩
      rw [natCast_zsmul, natCast_zsmul]
      exact hlin
  · rintro _ ⟨c, hcj', rfl⟩ _ ⟨c', hc'j', rfl⟩ L _ hL
    by_cases hcc : c = c'
    · subst hcc; rfl
    have h := hrel c hcj'.1 c' hc'j'.1 hcc L
    have e : HPL.A E s t c (yc c) = HPL.A E s t c' (yc c') := by
      have := hcj'.2
      have := hc'j'.2
      have := hyc c
      have := hyc c'
      omega
    rw [e] at h
    exact mul_left_cancel₀ (ne_of_gt (hyc c')) h

end Good

end KLOS

end
