module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Irred.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Irred.Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.OrdFacts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.GenReducedGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.GenReducedFibre

set_option maxSynthPendingDepth 3

/-!
# Finitely many vertical divisors are not generically reduced (book 6.1.10, char 0)

Same affine-model argument as `finite_reducible`, with generic reducedness of the fibre
(`GenReducedGeneric`, Stacks 0578) in place of generic irreducibility.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.GenRed

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]

section Ord

variable [Algebra k X.functionField] [IsNormal X] {B : Subalgebra k X.functionField} {q : Ideal B} {y : X}

/-- Elements of `B` outside `q` have order `0` at `y`, if `𝒪_{X,y} = B_q`. -/
theorem ord_nonneg_of_mem (hq : q.IsPrime) (hy : coheight y = 1)
    (hloc : ∀ x : X.functionField, x ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range ↔
      ∃ b c : B, c ∉ q ∧ x * (c : X.functionField) = b)
    {t : B} (ht0 : (t : X.functionField) ≠ 0) : 0 ≤ X.ord (t : X.functionField) y := by
  have hone : (1 : B) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one _).2 h)
  exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy ht0).1
    ((hloc _).2 ⟨t, 1, hone, by simp⟩)

theorem ord_eq_zero_of_notMem (hq : q.IsPrime) (hy : coheight y = 1)
    (hloc : ∀ x : X.functionField, x ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range ↔
      ∃ b c : B, c ∉ q ∧ x * (c : X.functionField) = b)
    {t : B} (ht : t ∉ q) : X.ord (t : X.functionField) y = 0 := by
  have ht0 : (t : X.functionField) ≠ 0 := by
    intro h
    apply ht
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.zero_mem
  have h1 := ord_nonneg_of_mem hq hy hloc ht0
  have hmem : (t : X.functionField)⁻¹ ∈
      (algebraMap (X.presheaf.stalk y) X.functionField).range :=
    (hloc _).2 ⟨1, t, ht, by rw [inv_mul_cancel₀ ht0]; rfl⟩
  have h2 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy (inv_ne_zero ht0)).1 hmem
  rw [ord_inv ht0] at h2
  omega

theorem one_le_ord_of_mem (hq : q.IsPrime) (hy : coheight y = 1)
    (hloc : ∀ x : X.functionField, x ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range ↔
      ∃ b c : B, c ∉ q ∧ x * (c : X.functionField) = b)
    {t : B} (ht : t ∈ q) (ht0 : (t : X.functionField) ≠ 0) : 1 ≤ X.ord (t : X.functionField) y := by
  have h1 := ord_nonneg_of_mem hq hy hloc ht0
  by_contra hlt
  have h0 : X.ord (t : X.functionField) y = 0 := by omega
  have hmem : (t : X.functionField)⁻¹ ∈
      (algebraMap (X.presheaf.stalk y) X.functionField).range := by
    refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy (inv_ne_zero ht0)).2 ?_
    rw [ord_inv ht0, h0]; norm_num
  obtain ⟨b, c, hc, hbc⟩ := (hloc _).1 hmem
  apply hc
  have : c = t * b := by
    apply Subtype.ext
    push_cast
    rw [← hbc, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
  rw [this]
  exact q.mul_mem_right _ ht

theorem exists_mem_ord_eq_one (hq : q.IsPrime) (hy : coheight y = 1)
    (hloc : ∀ x : X.functionField, x ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range ↔
      ∃ b c : B, c ∉ q ∧ x * (c : X.functionField) = b)
    {π : X.functionField} (hπ0 : π ≠ 0) (hπ : X.ord π y = 1) :
    ∃ b : B, (b : X.functionField) ≠ 0 ∧ X.ord (b : X.functionField) y = 1 := by
  have hmem : π ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range :=
    (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hπ0).2 (by omega)
  obtain ⟨b, c, hc, hbc⟩ := (hloc _).1 hmem
  have hc0 : (c : X.functionField) ≠ 0 := by
    intro h
    apply hc
    have : c = 0 := Subtype.ext h
    rw [this]; exact q.zero_mem
  have hb0 : (b : X.functionField) ≠ 0 := by
    rw [← hbc]; exact mul_ne_zero hπ0 hc0
  refine ⟨b, hb0, ?_⟩
  rw [← hbc, Scheme.ord_mul hπ0 hc0, hπ, ord_eq_zero_of_notMem hq hy hloc hc]
  norm_num

theorem two_le_ord_of_mem_map [IsDiscreteValuationRing (X.presheaf.stalk y)]
    (hq : q.IsPrime) (hy : coheight y = 1)
    (hloc : ∀ x : X.functionField, x ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range ↔
      ∃ b c : B, c ∉ q ∧ x * (c : X.functionField) = b)
    {A : Type*} [CommRing A] (φ : A →+* B) (p : Ideal A)
    (hgen : ∀ a ∈ p, (φ a : X.functionField) = 0 ∨ 2 ≤ X.ord (φ a : X.functionField) y)
    {e : B} (he : e ∈ p.map φ) : (e : X.functionField) = 0 ∨ 2 ≤ X.ord (e : X.functionField) y := by
  unfold Ideal.map at he
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨a, ha, rfl⟩ := he
    exact hgen a ha
  | zero => left; rfl
  | add e₁ e₂ _ _ h₁ h₂ =>
    by_cases hs : ((e₁ + e₂ : B) : X.functionField) = 0
    · left; exact hs
    right
    push_cast at hs ⊢
    rcases h₁ with h₁ | h₁
    · rcases h₂ with h₂ | h₂
      · exact absurd (by rw [h₁, h₂, add_zero]) hs
      · rw [h₁, zero_add]; rw [h₁, zero_add] at hs; exact h₂
    · rcases h₂ with h₂ | h₂
      · rw [h₂, add_zero]; rw [h₂, add_zero] at hs; exact h₁
      · exact le_trans (le_min h₁ h₂) (Scheme.ord_add hs)
  | smul r e _ h =>
    by_cases hs : ((r • e : B) : X.functionField) = 0
    · left; exact hs
    right
    have hs' : ((r * e : B) : X.functionField) ≠ 0 := by simpa using hs
    push_cast at hs'
    have hr0 : (r : X.functionField) ≠ 0 := left_ne_zero_of_mul hs'
    have he0 : (e : X.functionField) ≠ 0 := right_ne_zero_of_mul hs'
    have h2 := h.resolve_left he0
    have h1 := ord_nonneg_of_mem hq hy hloc hr0
    simp only [smul_eq_mul]
    push_cast
    rw [Scheme.ord_mul hr0 he0]
    omega

end Ord

section Main

variable {f : X ⟶ Spec (.of k)}

theorem finite_not_genReduced_aux (hX : NPVar X k f) [IsProper f] :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 →
      {y : CodimOne X | IsVertical F y ∧ ¬ IsGenReduced F y}.Finite := by
  letI := functionFieldAlgebra f
  intro F hF
  haveI := hX.charZero
  haveI : IsNormal X := Pcore.instNormal hX
  obtain ⟨A, B, hAB, hA, hB, hAF, hFr, hBK, Z, hZ, Q, hQinj, hQ⟩ :=
    Irred.exists_affine_model hX F hF
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : Algebra.FiniteType k B := ⟨(Subalgebra.fg_top B).mpr hB⟩
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨a, ha0, hsub⟩ := exists_ne_zero_basicOpen_subset A B hAB hA F hAF hFr hB
  -- vertical ⇒ the contracted prime is nonzero
  have hcomap : ∀ y ∉ Z, ∀ a : A, a ∈ (Q y).comap (Subalgebra.inclusion hAB) ↔
      ((a : X.functionField) = 0 ∨ (a : X.functionField)⁻¹ ∉ pencilRing F y.1) := by
    intro y hy a
    obtain ⟨hp, -, hloc⟩ := hQ y hy
    rw [Ideal.mem_comap, Irred.mem_iff_inv_notMem B.val.toRingHom Subtype.val_injective (Q y) hp
      (↑(algebraMap (X.presheaf.stalk y.1) X.functionField).range) hloc]
    have haF : (a : X.functionField)⁻¹ ∈ F := F.inv_mem (hAF a.2)
    have : (a : X.functionField)⁻¹ ∈ pencilRing F y.1 ↔
        (a : X.functionField)⁻¹ ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range := by
      simp [pencilRing, Subring.mem_inf, haF]
    have e : B.val.toRingHom (Subalgebra.inclusion hAB a) = (a : X.functionField) := rfl
    rw [e, SetLike.mem_coe, ← this]
  have hne : ∀ y ∉ Z, IsVertical F y → (Q y).comap (Subalgebra.inclusion hAB) ≠ ⊥ := by
    intro y hy hv hbot
    apply hv
    refine le_antisymm inf_le_left fun x hx => ?_
    obtain ⟨a, haA, c, hcA, hc0, rfl⟩ := hFr x hx
    obtain ⟨hp, -, hloc⟩ := hQ y hy
    have hcinv : (c : X.functionField)⁻¹ ∈ pencilRing F y.1 := by
      have hn : (⟨c, hcA⟩ : A) ∉ (Q y).comap (Subalgebra.inclusion hAB) := by
        rw [hbot]
        intro h
        exact hc0 (congrArg Subtype.val (Ideal.mem_bot.mp h))
      rw [hcomap y hy] at hn
      push Not at hn
      exact hn.2
    have haO : a ∈ pencilRing F y.1 := by
      refine Subring.mem_inf.mpr ⟨hAF haA, ?_⟩
      exact (hloc a).mpr ⟨⟨a, hAB haA⟩, 1,
        fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
    rw [div_eq_mul_inv]
    exact Subring.mul_mem _ haO hcinv
  set T : Set (Ideal B) := ⋃ p ∈ {p : Ideal A | p.IsPrime ∧ p ≠ ⊥ ∧ a ∈ p},
    {q : Ideal B | q.IsPrime ∧ Ideal.height q = 1 ∧ q.comap (Subalgebra.inclusion hAB) = p}
    with hT
  have hTfin : T.Finite :=
    (Irred.finite_primes_containing A hA F hAF hFr hF a ha0).biUnion fun p hp =>
      Irred.finite_heightOne_over A B hAB hB p hp.2.1
  have key : ∀ y : CodimOne X, y ∉ Z → IsVertical F y → ¬ IsGenReduced F y → Q y ∈ T := by
    intro y hyZ hv hn
    obtain ⟨hp, h1, hloc⟩ := hQ y hyZ
    have hy1 : coheight y.1 = 1 := y.2
    set q := Q y with hqdef
    set p : Ideal A := q.comap (Subalgebra.inclusion hAB) with hpdef
    haveI hpp : p.IsPrime := Ideal.comap_isPrime _ _
    have hpne : p ≠ ⊥ := hne y hyZ hv
    refine Set.mem_biUnion (x := p) ⟨hpp, hpne, ?_⟩ ⟨hp, h1, rfl⟩
    by_contra hap
    have hred : (⟨p, hpp⟩ : PrimeSpectrum A) ∈ Algebra.geometricallyReducedFibreLocus A B :=
      hsub (show (⟨p, hpp⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a from hap)
    haveI := Pcore.dvr_stalk hX y
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one y
    obtain ⟨b, hb0, hbord⟩ := exists_mem_ord_eq_one hp hy1 hloc hπ0 hπ
    have hbq : b ∈ q := by
      by_contra hbq
      have := ord_eq_zero_of_notMem hp hy1 hloc hbq
      omega
    -- the minimal primes over `pB`
    have hMfin : (p.map (Subalgebra.inclusion hAB)).minimalPrimes.Finite :=
      Ideal.finite_minimalPrimes_of_isNoetherianRing B _
    have hqmin : q ∈ (p.map (Subalgebra.inclusion hAB)).minimalPrimes :=
      Irred.mem_minimalPrimes_map A B hAB p hpne q hp h1 rfl
    obtain ⟨c, hcJ, hcq⟩ : ∃ c : B, c ∉ q ∧
        ∀ q' ∈ (p.map (Subalgebra.inclusion hAB)).minimalPrimes, q' ≠ q → c ∈ q' := by
      have hJ : ¬ (∏ q' ∈ hMfin.toFinset.erase q, q') ≤ q := by
        intro hle
        obtain ⟨q', hq', hq'le⟩ := (Ideal.IsPrime.prod_le hp).1 hle
        rw [Finset.mem_erase] at hq'
        have hq'm := hMfin.mem_toFinset.1 hq'.2
        exact hq'.1 (le_antisymm hq'le (hqmin.2 hq'm.1 hq'le))
      obtain ⟨c, hcJ, hcq⟩ := SetLike.not_le_iff_exists.1 hJ
      refine ⟨c, hcq, fun q' hq' hne' => ?_⟩
      have : q' ∈ hMfin.toFinset.erase q := Finset.mem_erase.2 ⟨hne', hMfin.mem_toFinset.2 hq'⟩
      exact (Ideal.prod_le_inf.trans (Finset.inf_le this)) hcJ
    have hrad : c * b ∈ (p.map (Subalgebra.inclusion hAB)).radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro q' hq'
      by_cases hqq : q' = q
      · rw [hqq]; exact Ideal.mul_mem_left q _ hbq
      · exact Ideal.mul_mem_right _ q' (hcq q' hq' hqq)
    obtain ⟨n, hn'⟩ := hrad
    obtain ⟨s, hs, hsm⟩ := exists_mul_mem_of_pow_mem p hred (c * b) n hn'
    -- order bound for elements of `p B`
    have hgen : ∀ a' ∈ p, ((Subalgebra.inclusion hAB a' : B) : X.functionField) = 0 ∨
        2 ≤ X.ord ((Subalgebra.inclusion hAB a' : B) : X.functionField) y.1 := by
      intro a' ha'
      by_cases h0 : ((Subalgebra.inclusion hAB a' : B) : X.functionField) = 0
      · exact Or.inl h0
      right
      have h1' := one_le_ord_of_mem hp hy1 hloc (t := Subalgebra.inclusion hAB a') ha' h0
      by_contra hlt
      have h2 : X.ord ((Subalgebra.inclusion hAB a' : B) : X.functionField) y.1 = 1 := by omega
      exact hn ⟨((Subalgebra.inclusion hAB a' : B) : X.functionField), hAF a'.2, h0, h2⟩
    have hbound := two_le_ord_of_mem_map hp hy1 hloc (Subalgebra.inclusion hAB).toRingHom p hgen
      (e := Subalgebra.inclusion hAB s * (c * b)) hsm
    have hsq : Subalgebra.inclusion hAB s ∉ q := hs
    have hs0 : ((Subalgebra.inclusion hAB s : B) : X.functionField) ≠ 0 := by
      intro h
      apply hsq
      have : Subalgebra.inclusion hAB s = 0 := Subtype.ext h
      rw [this]; exact q.zero_mem
    have hc0 : (c : X.functionField) ≠ 0 := by
      intro h
      apply hcJ
      have : c = 0 := Subtype.ext h
      rw [this]; exact q.zero_mem
    have hordS := ord_eq_zero_of_notMem hp hy1 hloc hsq
    have hordC := ord_eq_zero_of_notMem hp hy1 hloc hcJ
    have hcb0 : (c : X.functionField) * (b : X.functionField) ≠ 0 := mul_ne_zero hc0 hb0
    have hval : X.ord (((Subalgebra.inclusion hAB s * (c * b) : B)) : X.functionField) y.1 = 1 := by
      push_cast
      rw [Scheme.ord_mul hs0 hcb0, Scheme.ord_mul hc0 hb0, hordS, hordC, hbord]
      norm_num
    have hne0 : (((Subalgebra.inclusion hAB s * (c * b) : B)) : X.functionField) ≠ 0 := by
      push_cast
      exact mul_ne_zero hs0 hcb0
    rcases hbound with h | h
    · exact hne0 h
    · omega
  have hSfin : ({y : CodimOne X | y ∉ Z ∧ Q y ∈ T}).Finite :=
    Set.Finite.of_finite_image (f := Q) (hTfin.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2))
      (hQinj.mono fun y hy => hy.1)
  refine (hZ.union hSfin).subset ?_
  rintro y ⟨hv, hn⟩
  by_cases hyZ : y ∈ Z
  · exact Or.inl hyZ
  · exact Or.inr ⟨hyZ, key y hyZ hv hn⟩

end Main

end KLOS.GenRed

end
