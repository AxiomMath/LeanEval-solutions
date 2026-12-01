module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.TorusOrbit
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.CenterBound
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import CFSG.Adapters.TauCetiExceptional.ReeBridge
public import CFSG.LieType.Ree.SmallReeCenterTrivial
public import CFSG.LieType.Ree.SmallReeCoordinateProduct
public import CFSG.LieType.Ree.ReeGenericPerfect

/-!
# T1-LS: weak Landazuri–Seitz for the Ree groups `²G₂(q)`

In the Ree group `Γ = ²G₂(3^(2a+1))` (the Steinberg fixed points in the adjoint `G₂(K)`), the
centre `{x(0,0,c)}` of the Sylow `3`-subgroup is a copy of `(K,+)`, and the torus element
`h(s)` acts on it by `c ↦ s^(3^a) c`.  The torus-orbit lemma (`TorusOrbit.lean`) then gives
`(q-1)`-quasirandomness of any quasisimple cover.

## Main results

* `torus_conj_addHom`: the torus action `c ↦ s^(3^a) c` on the centre of the Sylow `3`-subgroup.
* `center_eq_bot`: the Ree group `²G₂` is centreless.

## Blueprint

Node `LS-Ree` (`²G₂`) of `BLUEPRINT.md`; uses `LS/TorusOrbit.lean` and is assembled in
`LS/Main.lean`.

## References

* V. Landazuri, G. Seitz, J. Algebra 32 (1974).
* N. Nikolov, D. Segal, Ann. Math. 165 (2007) (arXiv 1102.3037).
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (G₂)*,
  Amer. J. Math. 83 (1961).
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1

universe u

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree

namespace ReeG2

section Group

variable {K : Type} [Field K] [Finite K] [CharP K 3] {a : ℕ}

private instance : CharP K ReeTag.G2.prime := ‹CharP K 3›

/-- The small Ree coordinate element `x(t, b, c)` lies in the Ree group `reeGamma`. -/
theorem coord_mem_reeGamma (hK : Nat.card K = 3 ^ (2 * a + 1)) (t b c : K) :
    (smallReeCoord a K t b c : ModGL ReeTag.G2.tag K) ∈ ReeTag.G2.reeGamma K a :=
  (Subgroup.mem_inf.1 ((ReeTag.bijOn_smallReeCoord hK).1
    (Set.mem_univ (t, b, c)))).2

/-- The small Ree torus element `h(s)` lies in the Ree group `reeGamma`. -/
theorem torus_mem_reeGamma (hK : Nat.card K = 3 ^ (2 * a + 1)) (s : Kˣ) :
    (smallReeTorusElt a K s : ModGL ReeTag.G2.tag K) ∈ ReeTag.G2.reeGamma K a :=
  (Subgroup.mem_inf.1 (ReeTag.smallReeTorusElt_mem hK s)).2

/-- The additive group of `K` inside the Ree group, as `c ↦ x(0,0,c)`. -/
noncomputable def addHom (hK : Nat.card K = 3 ^ (2 * a + 1)) :
    Multiplicative K →* ReeTag.G2.reeGamma K a where
  toFun c := ⟨smallReeCoord a K 0 0 c.toAdd, coord_mem_reeGamma hK _ _ _⟩
  map_one' := Subtype.ext (by
    show smallReeCoord a K 0 0 (Multiplicative.toAdd 1) = 1
    rw [toAdd_one]
    exact smallReeCoord_zero)
  map_mul' c e := Subtype.ext (by
    show smallReeCoord a K 0 0 (Multiplicative.toAdd (c * e)) = _
    rw [toAdd_mul]
    have := smallReeCoord_mul hK (0 : K) 0 c.toAdd 0 0 e.toAdd
    simp only [smallReeSigma_zero, zero_mul, add_zero, sub_zero, mul_zero] at this
    exact this.symm)

/-- The torus element `h(s)` in the Ree group. -/
noncomputable def torusPt (hK : Nat.card K = 3 ^ (2 * a + 1)) (s : Kˣ) : ReeTag.G2.reeGamma K a :=
  ⟨smallReeTorusElt a K s, torus_mem_reeGamma hK s⟩

/-- Conjugating the centre root element `addHom u` by the torus element `h(s)` multiplies `u` by
`s ^ 3 ^ a`. -/
theorem torus_conj_addHom (hK : Nat.card K = 3 ^ (2 * a + 1)) (s : Kˣ) (u : Multiplicative K) :
    torusPt hK s * addHom hK u * (torusPt hK s)⁻¹ =
      addHom hK (.ofAdd (((s ^ 3 ^ a : Kˣ) : K) * u.toAdd)) := by
  refine Subtype.ext ?_
  have := ReeTag.smallReeTorusElt_conj_smallReeCoord hK s 0 0 u.toAdd
  simp only [mul_zero] at this
  rw [Units.val_pow_eq_pow_val]
  exact this

/-- `addHom` is non-trivial: the image of `1` is not the identity. -/
theorem addHom_ne_one (hK : Nat.card K = 3 ^ (2 * a + 1)) : addHom hK (.ofAdd 1) ≠ 1 := by
  intro h
  have h1 := congrArg Subtype.val h
  have h0 : smallReeCoord a K 0 0 1 = smallReeCoord a K 0 0 0 := by
    rw [smallReeCoord_zero]
    exact h1
  have := (ReeTag.bijOn_smallReeCoord hK).2.1 (Set.mem_univ ((0 : K), (0 : K), (1 : K)))
    (Set.mem_univ ((0 : K), (0 : K), (0 : K))) h0
  simp at this

/-- The Ree group `²G₂(3^(2a+1))` has trivial centre. -/
theorem center_eq_bot (hK : Nat.card K = 3 ^ (2 * a + 1)) :
    Subgroup.center (ReeTag.G2.reeGamma K a) = ⊥ := ReeTag.center_reeGamma_G2_eq_bot hK

end Group

section Quotient

/-- A perfect subgroup with trivial centre embeds in its `DerivedCentralQuotient`-model. -/
theorem exists_injective_hom {M : Type} [Group M] (Γ : Subgroup M) (hperf : (⁅Γ, Γ⁆ : Subgroup M) = Γ)
    (hc : Subgroup.center Γ = ⊥) {D : Type} [Group D] (b : DerivedCentralQuotient Γ ≃* D) :
    ∃ ψ : Γ →* D, Function.Injective ψ := by
  let ι : Γ →* (⁅Γ, Γ⁆ : Subgroup M) := Subgroup.inclusion hperf.ge
  refine ⟨b.toMonoidHom.comp ((QuotientGroup.mk' _).comp ι), ?_⟩
  rw [injective_iff_map_eq_one]
  intro x hx
  have h1 : (QuotientGroup.mk' (Subgroup.center (⁅Γ, Γ⁆ : Subgroup M))) (ι x) = 1 := by
    have := (b.map_eq_one_iff).1 hx
    exact this
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff] at h1
  have hx' : x ∈ Subgroup.center Γ := by
    rw [Subgroup.mem_center_iff]
    intro y
    have := congrArg Subtype.val (h1 (ι y))
    exact Subtype.ext this
  rw [hc, Subgroup.mem_bot] at hx'
  exact hx'

end Quotient

section Center

open CFSG.Blueprint.Multiplier CFSG.Assembly.LowTwoRank in
/-- Quasisimple covers of `²G₂(3^(2m+1))` are centreless (Griess: trivial Schur multiplier). -/
theorem center_trivial (m : ℕ) (hm : 1 ≤ m) (hv : (TauCeti.LieTypeIndex.reeG2 m).Valid)
    (S : Type u) [Group S] [Finite S] (hS : IsQuasisimple S)
    (e : S ⧸ Subgroup.center S ≃* TauCeti.ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) :
    Nat.card (Subgroup.center S) = 1 := by
  classical
  have hmodel : CFSG.Models.LieModel (TauCeti.ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩)
      .twistedG2 0 3 (2 * m + 1) :=
    CFSG.Models.lieModel_of_namesTag (t := .twistedG2)
      (p := 3) (f := 2 * m + 1) ⟨Nat.prime_three, by omega, rfl, rfl, odd_two_mul_add_one m,
      by omega⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ (MulEquiv.refl _)
  obtain ⟨hcomm, ⟨g⟩⟩ := CFSG.Milestones.cl_lit_griess_schur_multipliers_all_models _
    .twistedG2 0 3 (2 * m + 1) hmodel
  have hcard : Nat.card (generic .twistedG2 0 3 (2 * m + 1) ×
      exceptional .twistedG2 0 3 (2 * m + 1)) = 1 := by
    have g1 : genericOrders .twistedG2 0 3 (2 * m + 1) = (1, 1) := rfl
    have g2 : exceptionalOrders .twistedG2 0 3 (2 * m + 1) = (1, 1) := rfl
    simp only [generic, exceptional, Nat.card_prod, g1, g2]
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  haveI : Group.IsPerfect S := ⟨hS.1⟩
  haveI : Group.IsPerfect (TauCeti.ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) := ⟨hcomm⟩
  haveI : Finite (TauCeti.ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) := Finite.of_equiv _ e.toEquiv
  let q : S →* (TauCeti.ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) :=
    (e : S ⧸ Subgroup.center S →* _).comp (QuotientGroup.mk' _)
  have hq : Function.Surjective q := e.surjective.comp (QuotientGroup.mk_surjective)
  have hker : q.ker = Subgroup.center S := by
    ext x
    simp [q, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  obtain ⟨_, h, -, -, -, -, e', -⟩ :=
    CFSG.RankThree.PerfectCover.perfect_central_kernel_quotient_of_hopf_multiplier
      q hq hker.le
  haveI : Finite (CFSG.RankThree.PerfectCover.hopfMultiplier
      (TauCeti.ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩)) := by
    haveI : Finite (generic .twistedG2 0 3 (2 * m + 1) ×
        exceptional .twistedG2 0 3 (2 * m + 1)) := Nat.finite_of_card_ne_zero (by rw [hcard]; simp)
    exact Finite.of_equiv _ (g.toEquiv.symm.trans
      (CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess _).toEquiv)
  rw [← hker, ← Nat.card_congr e'.toEquiv]
  have h1 : Nat.card (CFSG.RankThree.PerfectCover.hopfMultiplier
      (TauCeti.ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩)) = 1 := by
    rw [Nat.card_congr ((CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess _).toEquiv.symm.trans
      g.toEquiv)]
    exact hcard
  exact le_antisymm (le_trans (Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective)
    h1.le) Nat.card_pos

end Center

/-- A finite field has a unit of order `|K| - 1` (cyclicity of `Kˣ`). -/
theorem exists_orderOf_units (K : Type) [Field K] [Finite K] :
    ∃ u : Kˣ, orderOf u = Nat.card K - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  exact ⟨g, by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]⟩

/-- `3 ^ n - 1` is coprime to `3 ^ a` for `n ≥ 1`. -/
theorem coprime_pow_sub_one (a n : ℕ) (hn : 1 ≤ n) : Nat.Coprime (3 ^ n - 1) (3 ^ a) := by
  refine Nat.Coprime.pow_right _ ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h
  have h1 : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
  have h2 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have := Nat.dvd_sub h1 h
  rw [show 3 ^ n - (3 ^ n - 1) = 1 by omega] at this
  omega

section Main

open TauCeti in
/-- **Weak Landazuri–Seitz for the Ree groups `²G₂(q)`**. -/
theorem lieQuasirandomWeak_reeG2 (d : TauCeti.ValidLieTypeIndex) (hd : ∃ m, d.1 = .reeG2 m)
    (S : Type u) [Group S] [Finite S] (hS : IsQuasisimple S)
    (e : S ⧸ Subgroup.center S ≃* d.Group) :
    ∃ k : ℕ, IsQuasirandom S k ∧
      (d.fieldOrder : ℝ) ^ (((NikolovSegal.T1.untwistedRank d.1 : ℝ) + 1) / 10) ≤ 10 * k := by
  obtain ⟨idx, hv⟩ := d
  obtain ⟨m, rfl⟩ := hd
  have hm : 1 ≤ m := by
    have h := ((LieTypeIndex.valid_iff _).1 hv).1
    simpa [LieTypeIndex.inStandardRange_iff] using h
  have hZ := center_trivial m hm hv S hS e
  set K := GaloisField 3 (2 * m + 1) with hKdef
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hK : Nat.card K = 3 ^ (2 * m + 1) := GaloisField.card 3 (2 * m + 1) (by omega)
  haveI : CharP K 3 := inferInstance
  haveI : Finite K := inferInstance
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨b⟩ := CFSG.TauCetiBridge.reeG2Bridge m hv K hK
  have hEq : reeFixedGroup .G2 K reeG2Perm
      (fun i => if i ∈ reeG2Long then 3 ^ m else 3 ^ (m + 1)) =
        ReeTag.G2.reeGamma K m := (ReeTag.reeGamma_eq_reeFixedGroup (t := ReeTag.G2)).symm
  haveI : CharP K ReeTag.G2.prime := ‹CharP K 3›
  have hcomm := ReeTag.commutator_reeGamma_eq_top (t := ReeTag.G2) (a := m) hm hK
  have hperf0 : (⁅ReeTag.G2.reeGamma K m, ReeTag.G2.reeGamma K m⁆ : Subgroup _) =
      ReeTag.G2.reeGamma K m := by
    have := Subgroup.map_subtype_commutator (ReeTag.G2.reeGamma K m)
    rw [hcomm, Subgroup.map_top, Subgroup.range_subtype] at this
    exact this.symm
  have hperf : (⁅reeFixedGroup .G2 K reeG2Perm
      (fun i => if i ∈ reeG2Long then 3 ^ m else 3 ^ (m + 1)),
      reeFixedGroup .G2 K reeG2Perm
      (fun i => if i ∈ reeG2Long then 3 ^ m else 3 ^ (m + 1))⁆ : Subgroup _) =
      reeFixedGroup .G2 K reeG2Perm
      (fun i => if i ∈ reeG2Long then 3 ^ m else 3 ^ (m + 1)) := by
    rw [hEq]; exact hperf0
  have hcen : Subgroup.center (reeFixedGroup .G2 K reeG2Perm
      (fun i => if i ∈ reeG2Long then 3 ^ m else 3 ^ (m + 1))) = ⊥ := by
    rw [hEq]; exact center_eq_bot hK
  obtain ⟨ψ0, hψ0⟩ := exists_injective_hom _ hperf hcen b
  let ι := Subgroup.inclusion (hEq.ge : ReeTag.G2.reeGamma K m ≤ _)
  let ψ : ReeTag.G2.reeGamma K m →* _ := ψ0.comp ι
  have hψ : Function.Injective ψ := hψ0.comp (Subgroup.inclusion_injective _)
  obtain ⟨u, hu⟩ := exists_orderOf_units K
  set c : Kˣ := u ^ 3 ^ m with hc
  have hq : 1 ≤ 2 * m + 1 := by omega
  have hco : Nat.Coprime (orderOf u) (3 ^ m) := by
    rw [hu, hK]; exact coprime_pow_sub_one m _ hq
  have hoc : orderOf c = 3 ^ (2 * m + 1) - 1 := by
    rw [hc, Nat.Coprime.orderOf_pow hco, hu, hK]
  let φ : Multiplicative K →* S ⧸ Subgroup.center S :=
    e.symm.toMonoidHom.comp (ψ.comp (addHom hK))
  let t : S ⧸ Subgroup.center S := e.symm (ψ (torusPt hK u))
  have ht : ∀ x, t * φ x * t⁻¹ = φ (.ofAdd ((c : K) * x.toAdd)) := by
    intro x
    have := torus_conj_addHom hK u x
    simp only [φ, t, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← map_inv, ← map_mul]
    rw [this]
  have hφ : φ ≠ 1 := by
    intro h
    have h1 := congrArg (fun f => f (Multiplicative.ofAdd (1 : K))) h
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.one_apply] at h1
    exact addHom_ne_one hK (hψ (by simpa using e.symm.injective (h1.trans (map_one e.symm).symm)))
  have hcop : Nat.Coprime (Nat.card (Subgroup.center S)) (ringChar K) := by
    rw [hZ]; exact Nat.coprime_one_left _
  have hQ := isQuasirandom_of_torus_orbit_cover hS φ t c ht hφ hcop
  refine ⟨orderOf c, hQ, ?_⟩
  have hfo : TauCeti.ValidLieTypeIndex.fieldOrder ⟨.reeG2 m, hv⟩ = 3 ^ (2 * m + 1) := by
    simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_reeG2]
  have hr : NikolovSegal.T1.untwistedRank (.reeG2 m) = 1 := by simp [NikolovSegal.T1.untwistedRank]
  rw [hfo, hr, hoc]
  have h2 : 2 ≤ 3 ^ (2 * m + 1) := by
    calc 2 ≤ 3 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hq
  have hN : (1 : ℝ) ≤ ((3 ^ (2 * m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 ^ (2 * m + 1))
  have h1 : ((3 ^ (2 * m + 1) : ℕ) : ℝ) ^ ((((1 : ℕ) : ℝ) + 1) / 10) ≤
      ((3 ^ (2 * m + 1) : ℕ) : ℝ) ^ (1 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hN
    norm_num
  rw [Real.rpow_one] at h1
  have h3 : 3 ^ (2 * m + 1) ≤ 10 * (3 ^ (2 * m + 1) - 1) := by omega
  have h4 : ((3 ^ (2 * m + 1) : ℕ) : ℝ) ≤ 10 * ((3 ^ (2 * m + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast h3
  linarith

end Main

end ReeG2

end NikolovSegal.KeyThm.T1
