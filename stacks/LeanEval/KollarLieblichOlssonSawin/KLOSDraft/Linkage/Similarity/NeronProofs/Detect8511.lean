module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.Restrict
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

set_option maxSynthPendingDepth 3

/-!
# The rank-one criterion (book 8.5.11): assembly from the restriction bridge
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

section Aux

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  (V : X.Opens) (hV : (V : Set X) = {x | IsRegularLocalRing (X.presheaf.stalk x)})
  {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [CompactSpace C]
  (ι : C ⟶ X) [IsClosedImmersion ι] (hCV : Set.range ι ⊆ V)

/-- `divWeil` is additive. -/
theorem divWeil_add (D₁ D₂ : Div X) (h₁ : Function.support D₁ |>.Finite)
    (h₂ : Function.support D₂ |>.Finite) (h : Function.support (D₁ + D₂) |>.Finite) :
    divWeil (D₁ + D₂) h = divWeil D₁ h₁ + divWeil D₂ h₂ := by
  refine Subtype.ext (funext fun Z => ?_)
  obtain ⟨b, rfl⟩ := (codimOneEquivPrimeDivisor X).surjective Z
  exact (divWeil_apply _ h b).trans (by
    show _ = (divWeil D₁ h₁).val _ + (divWeil D₂ h₂).val _
    rw [divWeil_apply, divWeil_apply]; rfl)

theorem divWeil_zsmul (m : ℤ) (D : Div X) (h : Function.support D |>.Finite)
    (h' : Function.support (m • D) |>.Finite) :
    divWeil (m • D) h' = m • divWeil D h := by
  refine Subtype.ext (funext fun Z => ?_)
  obtain ⟨b, rfl⟩ := (codimOneEquivPrimeDivisor X).surjective Z
  exact (divWeil_apply _ h' b).trans (by
    show _ = m * (divWeil D h).val _
    rw [divWeil_apply]; rfl)

theorem coheight_genericPoint_eq_zero' (Y : Scheme.{u}) [IrreducibleSpace Y] :
    coheight (genericPoint Y) = 0 :=
  Order.coheight_eq_zero.2 fun b _ => Scheme.le_iff_specializes.2 (genericPoint_specializes b)

variable {x : CodimOne X} {r : ℕ} {pts : Fin r → CodimOne C}
  (hpts : closure {x.1} ∩ Set.range ι = ι '' Set.range fun i => (pts i).1)

include hpts in
/-- A divisor whose support meets `ι(C)` in the finite set `ι '' pts` cannot contain `ι(C)` in a
component. -/
theorem not_range_subset (E : Div X)
    (hEs : Div.supp E ∩ Set.range ι = closure {x.1} ∩ Set.range ι)
    (b : CodimOne X) (hb : E b ≠ 0) : ¬ Set.range ι ⊆ closure {b.1} := by
  intro hsub
  have hbsupp : closure {b.1} ⊆ Div.supp E := by
    intro z hz
    exact Set.mem_biUnion (show b ∈ Function.support E from hb) hz
  have h1 : ι (genericPoint C) ∈ closure {x.1} ∩ Set.range ι := by
    rw [← hEs]
    exact ⟨hbsupp (hsub ⟨_, rfl⟩), _, rfl⟩
  rw [hpts] at h1
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h1
  have := ι.isClosedEmbedding.injective hi
  have h2 : coheight (pts i).1 = 1 := (pts i).2
  have h3 : (pts i).1 = genericPoint C := this
  rw [h3, coheight_genericPoint_eq_zero'] at h2
  exact absurd h2 (by norm_num)

include hV hCV hpts in
theorem rho_data (hinj : Function.Injective pts) (E : Div X) (hE : Function.support E |>.Finite)
    (hE0 : 0 ≤ E) (hEs : Div.supp E ∩ Set.range ι = closure {x.1} ∩ Set.range ι) :
    ∃ y : V.toScheme.picardGroup,
      (haveI := isIntegral_V V hV
       haveI := isDominant_V V hV
       picardToWeilDivisorClassGroup V.toScheme y =
        weilDivisorClassRestrictEquiv V (two_le_codim V hV)
          (divWeil E hE : weilDivisorClassGroup X)) ∧
      ∃ ρ : Fin r → ℤ, (∀ i, 1 ≤ ρ i) ∧
        picardToWeilDivisorClassGroup C (Stacks.SheafOfModules.pullbackPicardHom
          (IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV)) y) =
          ∑ i, ρ i • ptClass (pts i) := by
  classical
  obtain ⟨y, hy1, W, hW, hy2⟩ := restrict_to_curve V hV ι hCV E hE hE0
    (fun b hb => not_range_subset ι hpts E hEs b hb)
  refine ⟨y, hy1, fun i => ∑ b ∈ hE.toFinset, E b * ((KLOS.intersMult ι (pts i).1 b.1).toNat : ℤ),
    ?_, ?_⟩
  · intro i
    have h1 : ι (pts i).1 ∈ closure {x.1} ∩ Set.range ι := by
      rw [hpts]; exact ⟨(pts i).1, ⟨i, rfl⟩, rfl⟩
    rw [← hEs] at h1
    obtain ⟨hmem, -⟩ := h1
    simp only [Div.supp, Set.mem_iUnion] at hmem
    obtain ⟨b, hb, hbi⟩ := hmem
    have hb' : b ∈ hE.toFinset := (Set.Finite.mem_toFinset _).2 hb
    have hspec : b.1 ⤳ ι (pts i).1 := specializes_iff_mem_closure.2 hbi
    have hEb : 1 ≤ E b := by
      have : (0:ℤ) ≤ E b := hE0 b
      have hne : E b ≠ 0 := hb
      omega
    have hpos := (intersMult_pos_X V hV ι hCV b
      (not_range_subset ι hpts E hEs b hb) (pts i) hspec).2
    calc (1 : ℤ) ≤ E b * ((KLOS.intersMult ι (pts i).1 b.1).toNat : ℤ) := by
          have : (1 : ℤ) ≤ ((KLOS.intersMult ι (pts i).1 b.1).toNat : ℤ) := by exact_mod_cast hpos
          nlinarith
      _ ≤ _ := Finset.single_le_sum (f := fun b => E b * ((KLOS.intersMult ι (pts i).1 b.1).toNat : ℤ))
          (fun b _ => mul_nonneg (show (0:ℤ) ≤ E b from hE0 b) (by positivity)) hb'
  · rw [hy2]
    have hWeq : W = ∑ i, (∑ b ∈ hE.toFinset, E b *
        ((KLOS.intersMult ι (pts i).1 b.1).toNat : ℤ)) •
          (codimOneEquivPrimeDivisor C (pts i)).toWeilDivisor := by
      refine Subtype.ext (funext fun Z => ?_)
      have hsm : ∀ (n : ℤ) (w : WeilDivisor C) (Z : PrimeDivisor C),
          (n • w).val Z = n * w.val Z := fun n w Z => rfl
      rw [AddSubgroup.val_finset_sum]
      simp only [Finset.sum_apply, hsm]
      by_cases hZ : ∃ i, Z = codimOneEquivPrimeDivisor C (pts i)
      · obtain ⟨i, rfl⟩ := hZ
        rw [Finset.sum_eq_single i]
        · rw [hW, PrimeDivisor.toWeilDivisor_val_self, mul_one]
          simp
        · intro j _ hji
          rw [PrimeDivisor.toWeilDivisor_val_of_ne, mul_zero]
          intro h
          exact hji (hinj ((codimOneEquivPrimeDivisor C).injective h)).symm
        · simp
      · push Not at hZ
        rw [Finset.sum_eq_zero]
        · rw [hW]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbE : E b ≠ 0 := (Set.Finite.mem_toFinset _).1 hb
          have hns : ¬ b.1 ⤳ ι Z.genericPoint := by
            intro hsp
            have h1 : ι Z.genericPoint ∈ Div.supp E ∩ Set.range ι := by
              refine ⟨?_, _, rfl⟩
              simp only [Div.supp, Set.mem_iUnion]
              exact ⟨b, hbE, specializes_iff_mem_closure.1 hsp⟩
            rw [hEs, hpts] at h1
            obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h1
            have := ι.isClosedEmbedding.injective hi
            exact hZ i (PrimeDivisor.genericPoint_injective (by simpa using this.symm))
          rw [intersMult_eq_zero_of_not_specializes ι _ _ hns]
          simp
        · intro i _
          rw [PrimeDivisor.toWeilDivisor_val_of_ne (fun h => hZ i h), mul_zero]
    rw [hWeq]
    simp [ptClass, map_sum]

end Aux

/-- The linear algebra of the rank-one criterion. -/
theorem final_alg {r : ℕ} (hr : 0 < r) (ρ ρ' a₀ : Fin r → ℤ) (h1 : ∀ i, 1 ≤ ρ i)
    (h1' : ∀ i, 1 ≤ ρ' i) (c₁ q₁ c₂ q₂ : ℤ) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (e₁ : q₁ • ρ = c₁ • a₀) (e₂ : q₂ • ρ' = c₂ • a₀) :
    ∃ α β : ℤ, α ≠ 0 ∧ β ≠ 0 ∧ α • ρ = β • ρ' := by
  have key : (c₂ * q₁) • ρ = (c₁ * q₂) • ρ' := by
    calc (c₂ * q₁) • ρ = c₂ • (q₁ • ρ) := mul_smul _ _ _
      _ = c₂ • c₁ • a₀ := by rw [e₁]
      _ = c₁ • c₂ • a₀ := by rw [smul_comm]
      _ = c₁ • (q₂ • ρ') := by rw [e₂]
      _ = (c₁ * q₂) • ρ' := (mul_smul _ _ _).symm
  refine ⟨c₂ * q₁, c₁ * q₂, ?_, ?_, key⟩
  · intro h0
    have h2 : (c₁ * q₂) • ρ' = 0 := by rw [← key, h0, zero_smul]
    have h3 := congrFun h2 ⟨0, hr⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    have h4 : ρ' ⟨0, hr⟩ ≠ 0 := by have := h1' ⟨0, hr⟩; omega
    have h5 : c₁ * q₂ = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h h4
    have hc₁ : c₁ = 0 := by
      rcases mul_eq_zero.mp h5 with h | h
      · exact h
      · exact absurd h hq₂
    have h6 := congrFun e₁ ⟨0, hr⟩
    simp only [Pi.smul_apply, smul_eq_mul, hc₁, zero_mul] at h6
    have h7 : ρ ⟨0, hr⟩ ≠ 0 := by have := h1 ⟨0, hr⟩; omega
    rcases mul_eq_zero.mp h6 with h | h
    · exact hq₁ h
    · exact h7 h
  · intro h0
    have h2 : (c₂ * q₁) • ρ = 0 := by rw [key, h0, zero_smul]
    have h3 := congrFun h2 ⟨0, hr⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    have h4 : ρ ⟨0, hr⟩ ≠ 0 := by have := h1 ⟨0, hr⟩; omega
    have h5 : c₂ * q₁ = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h h4
    have hc₂ : c₂ = 0 := by
      rcases mul_eq_zero.mp h5 with h | h
      · exact h
      · exact absurd h hq₁
    have h6 := congrFun e₂ ⟨0, hr⟩
    simp only [Pi.smul_apply, smul_eq_mul, hc₂, zero_mul] at h6
    have h7 : ρ' ⟨0, hr⟩ ≠ 0 := by have := h1' ⟨0, hr⟩; omega
    rcases mul_eq_zero.mp h6 with h | h
    · exact hq₂ h
    · exact h7 h

section Comb

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  (V : X.Opens) (hV : (V : Set X) = {x | IsRegularLocalRing (X.presheaf.stalk x)})

theorem support_comb_finite (m₁ m₂ : ℤ) (D₁ D₂ : Div X) (h₁ : Function.support D₁ |>.Finite)
    (h₂ : Function.support D₂ |>.Finite) : Function.support (m₁ • D₁ - m₂ • D₂) |>.Finite := by
  refine (h₁.union h₂).subset fun b hb => ?_
  by_contra hcon
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hcon
  apply hb
  simp [hcon.1, hcon.2]

include hV in
theorem class_comb (m₁ m₂ : ℤ) (D₁ D₂ : Div X) (h₁ : Function.support D₁ |>.Finite)
    (h₂ : Function.support D₂ |>.Finite) :
    haveI := isIntegral_V V hV
    haveI := isDominant_V V hV
    weilDivisorClassRestrictEquiv V (two_le_codim V hV)
      (divWeil (m₁ • D₁ - m₂ • D₂) (support_comb_finite m₁ m₂ D₁ D₂ h₁ h₂) :
        weilDivisorClassGroup X) =
    m₁ • weilDivisorClassRestrictEquiv V (two_le_codim V hV)
        (divWeil D₁ h₁ : weilDivisorClassGroup X) -
      m₂ • weilDivisorClassRestrictEquiv V (two_le_codim V hV)
        (divWeil D₂ h₂ : weilDivisorClassGroup X) := by
  have hw : divWeil (m₁ • D₁ - m₂ • D₂) (support_comb_finite m₁ m₂ D₁ D₂ h₁ h₂) =
      m₁ • divWeil D₁ h₁ - m₂ • divWeil D₂ h₂ := by
    refine Subtype.ext (funext fun Z => ?_)
    obtain ⟨b, rfl⟩ := (codimOneEquivPrimeDivisor X).surjective Z
    rw [divWeil_apply]
    show _ = m₁ * (divWeil D₁ h₁).val _ - m₂ * (divWeil D₂ h₂).val _
    rw [divWeil_apply, divWeil_apply]
    rfl
  rw [hw]
  have hc : ∀ (m : ℤ) (w : WeilDivisor X), ((m • w : WeilDivisor X) : weilDivisorClassGroup X) =
      m • (w : weilDivisorClassGroup X) := fun m w => rfl
  have hs : ∀ (w w' : WeilDivisor X), ((w - w' : WeilDivisor X) : weilDivisorClassGroup X) =
      (w : weilDivisorClassGroup X) - (w' : weilDivisorClassGroup X) := fun w w' => rfl
  rw [hs, hc, hc, map_sub, map_zsmul, map_zsmul]

end Comb

/-- **Corollary 8.5.11 (rank-one criterion)**, proved from the restriction bridge. -/
theorem detectsLinSim_of_rank_one_aux {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    (V : X.Opens) (hV : (V : Set X) = {x | IsRegularLocalRing (X.presheaf.stalk x)})
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] (ι : C ⟶ X) [IsClosedImmersion ι]
    [SmoothOfRelativeDimension 1 (ι ≫ f)] (hCV : Set.range ι ⊆ V)
    (hker : ∀ y : V.toScheme.picardGroup,
      Stacks.SheafOfModules.pullbackPicardHom
        (IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV)) y = 0 →
      ∃ n : ℕ, 0 < n ∧ n • y = 0)
    (x : CodimOne X) (r : ℕ) (hr : 0 < r) (pts : Fin r → CodimOne C)
    (hinj : Function.Injective pts)
    (hpts : closure {x.1} ∩ Set.range ι = ι '' Set.range fun i => (pts i).1)
    (hrank : ∃ a₀ : Fin r → ℤ, ∀ a : Fin r → ℤ,
      (∃ q : ℕ, 0 < q ∧ (q : ℤ) • ∑ i, a i • ptClass (pts i) ∈
        ImCl V (IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV))) →
      ∃ c q' : ℤ, q' ≠ 0 ∧ q' • a = c • a₀) :
    DetectsLinSim (Set.range ι) x := by
  haveI : IsNormal X := KLOS.isNormal_of_isNormalScheme hX.normal
  haveI : IsProper f := hX.isProper
  haveI : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  haveI : CompactSpace C := ι.isClosedEmbedding.compactSpace
  haveI : Smooth (ι ≫ f) := SmoothOfRelativeDimension.smooth 1 (ι ≫ f)
  haveI : IsNormal (Spec (.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  haveI : IsNormal C := isNormal_of_smooth (ι ≫ f)
  classical
  intro D' hD'0 hD'fin hD's
  have hsx : Function.support (primeDiv x) = {x} := by
    simp [primeDiv, Pi.support_single_of_ne]
  have hfin_x : (Function.support (primeDiv x)).Finite := by rw [hsx]; exact Set.finite_singleton x
  have h0_x : 0 ≤ primeDiv x := fun b => by
    simp only [primeDiv, Pi.single_apply]; split_ifs <;> simp
  have hsupp_x : Div.supp (primeDiv x) ∩ Set.range ι = closure {x.1} ∩ Set.range ι := by
    simp [Div.supp, hsx]
  obtain ⟨y', hy'1, ρ', hρ'1, hy'2⟩ := rho_data V hV ι hCV hpts hinj D' hD'fin hD'0 hD's
  obtain ⟨y, hy1, ρ, hρ1, hy2⟩ := rho_data V hV ι hCV hpts hinj (primeDiv x) hfin_x h0_x hsupp_x
  obtain ⟨a₀, ha₀⟩ := hrank
  have mem : ∀ (y : V.toScheme.picardGroup) (ρ : Fin r → ℤ),
      picardToWeilDivisorClassGroup C (Stacks.SheafOfModules.pullbackPicardHom
        (IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV)) y) =
        ∑ i, ρ i • ptClass (pts i) →
      ∃ q : ℕ, 0 < q ∧ (q : ℤ) • ∑ i, ρ i • ptClass (pts i) ∈
        ImCl V (IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV)) :=
    fun y ρ h => ⟨1, one_pos, by rw [Nat.cast_one, one_smul]; exact ⟨y, h⟩⟩
  obtain ⟨c₁, q₁, hq₁, e₁⟩ := ha₀ ρ (mem y ρ hy2)
  obtain ⟨c₂, q₂, hq₂, e₂⟩ := ha₀ ρ' (mem y' ρ' hy'2)
  obtain ⟨α, β, hα, hβ, hαβ⟩ := final_alg hr ρ ρ' a₀ hρ1 hρ'1 c₁ q₁ c₂ q₂ hq₁ hq₂ e₁ e₂
  set g := IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV) with hg
  have hz0 : Stacks.SheafOfModules.pullbackPicardHom g (α • y - β • y') = 0 := by
    apply picardToWeilDivisorClassGroup_injective C
    refine Eq.trans ?_ (map_zero (picardToWeilDivisorClassGroup C)).symm
    rw [map_sub, map_zsmul, map_zsmul]
    erw [map_sub, map_zsmul, map_zsmul]
    rw [hy2, hy'2,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_smul, smul_smul, ← sub_smul]
    have := congrFun hαβ i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, sub_self, zero_smul]
  obtain ⟨n, hn, hnz⟩ := hker _ hz0
  haveI := isIntegral_V V hV
  haveI := isDominant_V V hV
  have hprin : IsPrincipal X (((n : ℤ) * α) • primeDiv x - ((n : ℤ) * β) • D') := by
    rw [isPrincipal_iff_restrict_class_eq_zero V hV _
      (support_comb_finite _ _ _ _ hfin_x hD'fin), class_comb V hV _ _ _ _ hfin_x hD'fin,
      ← hy1, ← hy'1]
    have h0 : picardToWeilDivisorClassGroup V.toScheme (n • (α • y - β • y')) = 0 := by
      rw [hnz]; exact map_zero _
    erw [map_nsmul, map_sub, map_zsmul, map_zsmul] at h0
    rw [mul_smul, mul_smul, ← smul_sub]
    simpa using h0
  refine ⟨(n : ℤ) * β, (n : ℤ) * α, ?_, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast hn.ne') hβ
  · exact mul_ne_zero (by exact_mod_cast hn.ne') hα
  · have := hprin.neg
    unfold LinEquiv
    convert this using 1
    rw [neg_sub]

end KLOS.Lsim

end
