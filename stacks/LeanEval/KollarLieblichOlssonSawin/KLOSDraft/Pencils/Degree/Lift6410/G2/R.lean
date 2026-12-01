module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.G2.P
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreMultOne
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreMultOneAlg

set_option maxSynthPendingDepth 3

/-!
# G2, task R: reducedness of the fibres of `Z ∩ U → Spec A`, and its transfer to the stalk

* (R1) generic reducedness for the quotient `B ⧸ 𝔮` by a prime meeting `A` in `0` (char 0):
  Stacks 0578 in ring form applied to `A → B ⧸ 𝔮`; compare `KLOS.Lift6410.FM1.generic_mem_reduced`
  (the case `𝔮 = 0`) in `FibreMultOneGeneric.lean`.
* (R2) from a reduced fibre `(B ⧸ 𝔮) ⊗_A κ(p)` to a reduced `𝒪_{X,w} / (J_w + (a₁))`, using
  `KLOS.Lift6410.FM1.map_eq_zero_of_pow_mem` (`FibreMultOneAlg.lean`) for `B ⧸ 𝔮`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open scoped TensorProduct

universe u

namespace KLOS.Lift6410.G2


open Algebra in
theorem generic_mem_reduced_domain (D T F : Type u) [CommRing D] [IsDomain D] [CommRing T]
    [IsDomain T] [Algebra D T] [Field F] [Algebra D F] [IsFractionRing D F] [CharZero F]
    (hinj : Function.Injective (algebraMap D T)) :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ geometricallyReducedFibreLocus D T := by
  let L := FractionRing T
  have hinjL : Function.Injective (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq D T L]
    exact (IsFractionRing.injective T L).comp hinj
  letI : Algebra F L := (IsFractionRing.lift hinjL).toAlgebra
  haveI : IsScalarTower D F L := IsScalarTower.of_algebraMap_eq fun d =>
    (IsFractionRing.lift_algebraMap hinjL d).symm
  let ψ : F ⊗[D] T →ₐ[F] L :=
    Algebra.TensorProduct.lift (Algebra.ofId F L) (IsScalarTower.toAlgHom D T L)
      (fun _ _ => Commute.all _ _)
  have hψ : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr fun t ht => ?_
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors D)
      (TensorProduct.mk D F T 1) t
    have h1 : ψ (s • t) = 0 := by
      rw [AlgHom.map_smul_of_tower, ht, smul_zero]
    have h2 : ψ (s • t) = algebraMap T L b := by
      rw [hs]
      simp [ψ]
    have hb : b = 0 := (IsFractionRing.injective T L) (by rw [← h2, h1, map_zero])
    have h3 : s • t = 0 := by rw [hs]; simp [hb]
    have hu : IsUnit (algebraMap D F s) := IsLocalization.map_units F s
    rw [Submonoid.smul_def, ← algebraMap_smul F (s : D) t] at h3
    exact (hu.smul_eq_zero).mp h3
  haveI : IsReduced (F ⊗[D] T) := isReduced_of_injective ψ.toRingHom hψ
  exact KLOS.Lift6410.FM1.mem_locus_bot_of_isGeometricallyReduced D T F fun L _ _ =>
    Algebra.isReduced_tensorProduct_of_isSeparableExtension_or_isSeparablyGenerated
      (k := F) (K := L) (S := F ⊗[D] T) (Or.inl (Algebra.isSeparableExtension_of_perfectField F L))

/-- (R1) Stacks 0578 for `A → B ⧸ 𝔮`, `𝔮 ∩ A = 0`, char `0`: for all primes `p` of `A` outside a
basic open `D(a)`, the fibre `(B ⧸ 𝔮) ⊗_A κ(p)` is reduced.  (The generic fibre is the domain
`S⁻¹(B ⧸ 𝔮)` over the perfect field `F`, hence geometrically reduced.) -/
theorem exists_basicOpen_reduced_quot {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    (A B : Subalgebra k K) (hAB : A ≤ B) (hA : A.FG) (hB : B.FG) (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c)
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮.comap (Subalgebra.inclusion hAB) = ⊥) :
    letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
    ∃ a : A, a ≠ 0 ∧ ∀ (p : Ideal A) [p.IsPrime], a ∉ p → IsReduced ((B ⧸ 𝔮) ⊗[A] p.ResidueField) := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  letI := KLOS.Irred.algAF A F hAF
  haveI : IsFractionRing A F := KLOS.Irred.algAF_isFractionRing A F hAF hFrac
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  haveI : Algebra.FiniteType A B := KLOS.Irred.finiteType_of_le A B hAB hB
  haveI : Algebra.FiniteType A (B ⧸ 𝔮) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  haveI : Algebra.FiniteType k A := ⟨(Subalgebra.fg_top A).mpr hA⟩
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hinj : Function.Injective (algebraMap A (B ⧸ 𝔮)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : Subalgebra.inclusion hAB a ∈ 𝔮 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; exact ha
    have h2 : a ∈ 𝔮.comap (Subalgebra.inclusion hAB) := this
    rw [h𝔮] at h2
    exact Ideal.mem_bot.mp h2
  obtain ⟨a, ha, hsub⟩ := Algebra.exists_basicOpen_subset_geometricallyReducedFibreLocus A (B ⧸ 𝔮)
    (generic_mem_reduced_domain A (B ⧸ 𝔮) F hinj)
  refine ⟨a, ha, fun p _ hap => ?_⟩
  exact hsub (show (⟨p, inferInstance⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a from hap) _
    (Ideal.ker_algebraMap_residueField _)


variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- (R2) Transfer to the stalk.  Setting: an affine model `B = secSub f U ⊇ A`, points `z, w, y ∈ U`
(`z ⤳ w`, `y ⤳ w`), `p = (secQ y) ∩ A` a maximal ideal, `a₁ ∈ p` such that `a₁` divides every element
of `p` in `𝒪_{X,w}`.  If the fibre `(B ⧸ secQ z) ⊗_A κ(p)` is reduced then
`𝒪_{X,w} / (J_w + (a₁))` is reduced (it is a localisation of that fibre at `secQ w`). -/

theorem exists_stalk_lift (U : X.Opens) [Nonempty U] (w : X) (hwU : w ∈ U) :
    letI := functionFieldAlgebra f
    ∃ β : KLOS.Irred.secSub f U →+* X.presheaf.stalk w,
      ∀ b, algebraMap (X.presheaf.stalk w) X.functionField (β b) = (b : X.functionField) := by
  letI := KLOS.Irred.secAlgebra f U
  letI := functionFieldAlgebra f
  letI := X.presheaf.algebra_section_stalk (⟨w, hwU⟩ : U)
  refine ⟨(algebraMap Γ(X, U) (X.presheaf.stalk w)).comp
    (KLOS.Irred.secEquiv f U).symm.toRingEquiv.toRingHom, fun b => ?_⟩
  obtain ⟨g, rfl⟩ := (KLOS.Irred.secEquiv f U).surjective b
  show algebraMap (X.presheaf.stalk w) X.functionField (algebraMap Γ(X, U) (X.presheaf.stalk w)
    ((KLOS.Irred.secEquiv f U).symm (KLOS.Irred.secEquiv f U g))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact Scheme.algebraMap_germ_eq_germToFunctionField X hwU g

theorem isReduced_stalk_quot (U : X.Opens) (hU : IsAffineOpen U) (z w y : X) (hzU : z ∈ U)
    (hwU : w ∈ U) (hyU : y ∈ U) (hzw : w ∈ closure ({z} : Set X)) (hyw : w ∈ closure ({y} : Set X)) :
    letI := functionFieldAlgebra f
    haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
    ∀ (A : Subalgebra k X.functionField) (hAB : A ≤ KLOS.Irred.secSub f U)
      (p : Ideal A) (hp : p = (KLOS.Irred.secQ f U hU y hyU).comap (Subalgebra.inclusion hAB))
      [p.IsMaximal]
      (hred : letI : Algebra A (KLOS.Irred.secSub f U) := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
        haveI := KLOS.Irred.secQ_isPrime f U hU z hzU
        IsReduced ((KLOS.Irred.secSub f U ⧸ KLOS.Irred.secQ f U hU z hzU) ⊗[A] p.ResidueField))
      (a₁ : A) (_ : a₁ ∈ p) (a₁' : X.presheaf.stalk w)
      (_ : algebraMap (X.presheaf.stalk w) X.functionField a₁' = (a₁ : X.functionField))
      (_ : ∀ a ∈ p, ∃ r : X.presheaf.stalk w,
        algebraMap (X.presheaf.stalk w) X.functionField r * (a₁ : X.functionField) = (a : X.functionField)),
      IsReduced (X.presheaf.stalk w ⧸
        (IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w ⊔ Ideal.span {a₁'})) := by
  letI := functionFieldAlgebra f
  haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
  intro A hAB p hp hmax hred a₁ ha₁ a₁' h1 h2
  letI : Algebra A (KLOS.Irred.secSub f U) := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI hQz := KLOS.Irred.secQ_isPrime f U hU z hzU
  haveI hQw := KLOS.Irred.secQ_isPrime f U hU w hwU
  have inj : Function.Injective (algebraMap (X.presheaf.stalk w) X.functionField) :=
    Scheme.stalkSpecializes_injective _
  obtain ⟨β, hβ⟩ := exists_stalk_lift (f := f) U w hwU
  set I : Ideal (X.presheaf.stalk w) :=
    IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w ⊔ Ideal.span {a₁'} with hI
  have hunit : ∀ c : KLOS.Irred.secSub f U, c ∉ KLOS.Irred.secQ f U hU w hwU → IsUnit (β c) := by
    intro c hc
    have hc0 : (c : X.functionField) ≠ 0 := fun h => hc (by
      have : c = 0 := Subtype.ext h
      rw [this]; exact Ideal.zero_mem _)
    obtain ⟨u, hu⟩ := (KLOS.Irred.secQ_stalk f U hU w hwU (c : X.functionField)⁻¹).2
      ⟨1, c, hc, by simp [inv_mul_cancel₀ hc0]⟩
    refine isUnit_iff_exists_inv.2 ⟨u, ?_⟩
    apply inj
    rw [map_mul, hβ, hu, map_one, mul_inv_cancel₀ hc0]
  -- `Qy ≤ Qw`
  have hyQ : KLOS.Irred.secQ f U hU y hyU ≤ KLOS.Irred.secQ f U hU w hwU := by
    intro b hb
    by_contra hbw
    have hb0 : (b : X.functionField) ≠ 0 := fun h => hbw (by
      have : b = 0 := Subtype.ext h
      rw [this]; exact Ideal.zero_mem _)
    obtain ⟨u, hu⟩ := (KLOS.Irred.secQ_stalk f U hU w hwU (b : X.functionField)⁻¹).2
      ⟨1, b, hbw, by simp [inv_mul_cancel₀ hb0]⟩
    have hmem : (b : X.functionField)⁻¹ ∈
        (algebraMap (X.presheaf.stalk y) X.functionField).range :=
      Scheme.range_algebraMap_stalk_le_of_specializes (specializes_iff_mem_closure.mpr hyw)
        ⟨u, hu⟩
    obtain ⟨b', c', hc', hbc'⟩ := (KLOS.Irred.secQ_stalk f U hU y hyU _).1 hmem
    apply hc'
    have : c' = b * b' := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul]
      rw [← hbc']
      field_simp
    rw [this]
    exact Ideal.mul_mem_right _ _ hb
  have hpq : p ≤ (KLOS.Irred.secQ f U hU w hwU).comap (Subalgebra.inclusion hAB) := by
    rw [hp]; exact Ideal.comap_mono hyQ
  have hpeq : p = (KLOS.Irred.secQ f U hU w hwU).comap (Subalgebra.inclusion hAB) :=
    hmax.eq_of_le (Ideal.comap_isPrime _ _).ne_top hpq
  -- ring hom on the quotient
  have hker : ∀ b ∈ KLOS.Irred.secQ f U hU z hzU, β b ∈
      IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w := by
    intro b hb
    rw [mem_stalk_integralComponentAt_iff (f := f) U z w hzU hwU hU]
    refine ⟨b, hb, 1, fun h => hQw.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
    rw [hβ]; simp
  let β' : (KLOS.Irred.secSub f U ⧸ KLOS.Irred.secQ f U hU z hzU) →+*
      (X.presheaf.stalk w ⧸ I) :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp β) (fun b hb => by
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (hker b hb))
  have hβ' : ∀ b, β' (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk I (β b) := fun b =>
    Ideal.Quotient.lift_mk _ _ _
  -- key claim
  have key : ∀ (g : KLOS.Irred.secSub f U) (n : ℕ), (β g) ^ (n + 1) ∈ I → β g ∈ I := by
    intro g n hg
    obtain ⟨r, hr, t', ht', hrt⟩ := Submodule.mem_sup.mp hg
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ht'
    obtain ⟨b', hb', c', hc', hrc⟩ :=
      (mem_stalk_integralComponentAt_iff (f := f) U z w hzU hwU hU r).1 hr
    obtain ⟨g2, c2, hc2, hg2⟩ := (KLOS.Irred.secQ_stalk f U hU w hwU
      (algebraMap (X.presheaf.stalk w) X.functionField t)).1 ⟨t, rfl⟩
    have e1 : (g : X.functionField) ^ (n + 1) =
        algebraMap (X.presheaf.stalk w) X.functionField r +
          algebraMap (X.presheaf.stalk w) X.functionField t * (a₁ : X.functionField) := by
      have := congrArg (algebraMap (X.presheaf.stalk w) X.functionField) hrt
      rw [map_pow, hβ, map_add, map_mul, h1] at this
      exact this.symm
    have e2 : ((c2 * c' : KLOS.Irred.secSub f U) : X.functionField) * (g : X.functionField) ^ (n + 1)
        = (c2 : X.functionField) * (b' : X.functionField) +
          (g2 : X.functionField) * (c' : X.functionField) * (a₁ : X.functionField) := by
      rw [e1, Subalgebra.coe_mul, ← hrc, ← hg2]; ring
    set aB : KLOS.Irred.secSub f U := Subalgebra.inclusion hAB a₁ with haB
    have e3 : (c2 * c') * g ^ (n + 1) = c2 * b' + g2 * c' * aB := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_add, SubmonoidClass.coe_pow]
      rw [haB]
      simpa using e2
    have hx : (Ideal.Quotient.mk (KLOS.Irred.secQ f U hU z hzU) ((c2 * c') * g)) ^ (n + 1) ∈
        p.map (algebraMap A (KLOS.Irred.secSub f U ⧸ KLOS.Irred.secQ f U hU z hzU)) := by
      have : ((c2 * c') * g) ^ (n + 1) = (c2 * c') ^ n * (c2 * b' + g2 * c' * aB) := by
        rw [← e3]; ring
      rw [← map_pow, this, map_mul, map_add, map_mul (Ideal.Quotient.mk _) c2 b',
        (Ideal.Quotient.eq_zero_iff_mem.mpr hb'), mul_zero, zero_add]
      refine Ideal.mul_mem_left _ _ ?_
      have : Ideal.Quotient.mk (KLOS.Irred.secQ f U hU z hzU) (g2 * c' * aB) =
          algebraMap A (KLOS.Irred.secSub f U ⧸ KLOS.Irred.secQ f U hU z hzU) a₁ *
            Ideal.Quotient.mk (KLOS.Irred.secQ f U hU z hzU) (g2 * c') := by
        rw [mul_comm, map_mul]; rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha₁)
    have hzero := KLOS.Lift6410.FM1.map_eq_zero_of_pow_mem (A := A) p hred β'
      (fun a ha => by
        show β' (Ideal.Quotient.mk _ (Subalgebra.inclusion hAB a)) = 0
        rw [hβ', Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨r, hr⟩ := h2 a ha
        have : β (Subalgebra.inclusion hAB a) = r * a₁' := by
          apply inj
          rw [hβ, map_mul, h1, hr]; rfl
        rw [this]
        exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
      (fun a ha => by
        show IsUnit (β' (Ideal.Quotient.mk _ (Subalgebra.inclusion hAB a)))
        rw [hβ']
        refine (hunit _ ?_).map _
        intro hq
        apply ha
        rw [hpeq]; exact hq)
      _ _ hx
    rw [hβ', Ideal.Quotient.eq_zero_iff_mem, map_mul] at hzero
    obtain ⟨v, hv⟩ := (hunit (c2 * c') (fun h => by
      rcases hQw.mem_or_mem h with h | h
      · exact hc2 h
      · exact hc' h)).exists_left_inv
    have := Ideal.mul_mem_left I v hzero
    rwa [← mul_assoc, hv, one_mul] at this
  refine ⟨fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hx
  obtain ⟨s0, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  obtain ⟨gB, cB, hcB, hgc⟩ := (KLOS.Irred.secQ_stalk f U hU w hwU
    (algebraMap (X.presheaf.stalk w) X.functionField s0)).1 ⟨s0, rfl⟩
  have hs0 : s0 * β cB = β gB := by
    apply inj
    rw [map_mul, hβ, hβ, hgc]
  have hg : (β gB) ^ (n + 1) ∈ I := by
    rw [← hs0, mul_pow]
    exact Ideal.mul_mem_right _ _ (I.pow_mem_of_pow_mem hn (Nat.le_succ n))
  have h3 := key gB n hg
  rw [← hs0] at h3
  obtain ⟨v, hv⟩ := (hunit cB hcB).exists_right_inv
  have := Ideal.mul_mem_right v I h3
  rw [mul_assoc, hv, mul_one] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mpr this

end KLOS.Lift6410.G2

end
