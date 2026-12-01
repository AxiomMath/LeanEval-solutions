module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.CoverQ
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.Transfer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Bridge
public import CFSG.LieType.Steinberg.CentralExt.E6E7Multiplier

/-!
# Node `lf-QS-E67`: the contexts `QCtx` for `E6sc`, `E7sc` (minuscule representation groups)
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.QS

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.Isogeny CFSG.LieType.Steinberg.CentralExt.MinusculeClosed
  CFSG.LieType.CurtisTits CFSG.LieType.Steinberg CFSG.LieType.RootSystem CFSG.LieType.Universal
  CFSG.LieType.Chevalley.ExceptionalCover NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E

universe u

variable {K : Type} [Field K] [Finite K]

theorem rootElt_false_eq (τ : Tag) (i : Fin τ.rank) (c : K) :
    (rootOperatorFamily τ).eltElement (simpleRoot τ i) c = rootElt τ K false i c :=
  Subtype.ext ((rootOperatorFamily τ).eltUnit_simple i c)

theorem rootElt_true_eq (τ : Tag) (i : Fin τ.rank) (c : K) :
    (rootOperatorFamily τ).eltElement (-simpleRoot τ i) c = rootElt τ K true i c :=
  Subtype.ext ((rootOperatorFamily τ).eltUnit_neg_simple i c)

theorem coprime_char_card {n : ℕ} (hn : n ∣ Nat.card K - 1) : Nat.Coprime (ringChar K) n := by
  have hp : (ringChar K).Prime := CharP.char_is_prime K _
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨m, hm⟩ := FiniteField.card K (ringChar K)
  have hcard : Nat.card K = ringChar K ^ (m : ℕ) := by
    rw [Nat.card_eq_fintype_card]; exact hm.2
  have hdvd : ¬ ringChar K ∣ Nat.card K - 1 := by
    intro h
    have h1 : ringChar K ∣ Nat.card K := by rw [hcard]; exact dvd_pow_self _ m.ne_zero
    have h2 : 1 ≤ Nat.card K := Nat.card_pos
    have h3 := Nat.dvd_sub h1 h
    rw [show Nat.card K - (Nat.card K - 1) = 1 by omega] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hdvd (h.trans hn)

theorem minTorus_list {τ : Tag} {D : MinData τ} (hV : D.Valid) (k : Type) [Field k]
    (u : Fin τ.rank → kˣ) :
    minTorus hV k u = (List.ofFn fun a => hV.hm k a (u a)).prod := by
  have h1 : u = (List.ofFn fun a => (Pi.mulSingle a (u a) : Fin τ.rank → kˣ)).prod := by
    rw [List.prod_ofFn, Finset.univ_prod_mulSingle]
  conv_lhs => rw [h1]
  rw [map_list_prod, List.map_ofFn]
  exact congrArg (fun l => List.prod l)
    (congrArg List.ofFn (funext fun a => minTorus_mulSingle hV k a (u a)))

theorem hm_expand {τ : Tag} {D : MinData τ} (hV : D.Valid) (k : Type) [Field k] (a : Fin τ.rank)
    (t : kˣ) :
    hV.hm k a t = hV.xm k (Pi.single a 1) t * hV.xm k (-Pi.single a 1) (-((t⁻¹ : kˣ) : k)) *
      hV.xm k (Pi.single a 1) ((t : k) - 1) * hV.xm k (-Pi.single a 1) 1 *
        hV.xm k (Pi.single a 1) (-1) := by
  rw [MinData.Valid.hm, MinData.Valid.nt, MinData.Valid.nt, mul_inv_rev, mul_inv_rev,
    hV.xm_neg, hV.xm_neg]
  simp only [inv_one, Units.val_one, neg_neg]
  rw [sub_eq_add_neg, hV.xm_add]
  simp only [mul_assoc]

theorem center_pat {τ : Tag} {D : MinData τ} (hV : D.Valid) (hA : TauCeti.IsFiniteType τ.cartan)
    (hct : IsCTGroupDatum (coxeterMatrix (hV.minDatum hA K).isFiniteType).toCoxeterSystem
      (weylAction (hV.minDatum hA K).isFiniteType) (hV.minDatum hA K).roots
      (hV.minDatum hA K).rootGroup (hV.nm K) (hV.torus K))
    (hext : SteinbergExtras (hV.minDatum hA K) (hV.nm K) (hV.torus K))
    (hBU : BruhatExtras (hV.minDatum hA K) (hV.torus K)) {z : hV.minGroup K}
    (hz : z ∈ Subgroup.center (hV.minGroup K)) :
    ∃ u : Fin τ.rank → Kˣ, z = (List.ofFn fun a : Fin τ.rank =>
      hV.xm K (Pi.single a 1) (u a) * hV.xm K (-Pi.single a 1) (-((u a)⁻¹ : Kˣ)) *
        hV.xm K (Pi.single a 1) ((u a : K) - 1) * hV.xm K (-Pi.single a 1) 1 *
          hV.xm K (Pi.single a 1) (-1)).prod := by
  obtain ⟨u, hu⟩ := center_le_range_minTorus hV K hA hct hext hBU hz
  refine ⟨u, ?_⟩
  rw [← hu, minTorus_list]
  exact congrArg (fun l => List.prod l)
    (congrArg List.ofFn (funext fun a => hm_expand hV K a (u a)))

theorem zp_of_center {Z : Type} [Group Z] (hZ : Nat.card Z ∣ Nat.card K - 1) (z : Z)
    (hz : z ^ ringChar K = 1) : z = 1 := by
  have h1 : z ^ Nat.card Z = 1 := pow_card_eq_one'
  have hcop := coprime_char_card (K := K) hZ
  have : z ^ Nat.gcd (ringChar K) (Nat.card Z) = 1 := pow_gcd_eq_one.2 ⟨hz, h1⟩
  rwa [hcop, pow_one] at this

theorem e6_ker : (e6Isogeny K).ker = Subgroup.center ↥(e6Data_valid.minGroup K) := by
  have : Group.IsPerfect ↥(e6Data_valid.minGroup K) := isPerfect_e6 K
  exact le_antisymm (ker_le_center_of_isQuasisimple (isQuasisimple_e6 K) (e6Isogeny_ne_one K))
    (center_le_ker_of_surjective (e6Isogeny_surjective K) center_adjointGroup_eq_bot)

/-- Context for `E6sc`. -/
def e6Ctx (h5 : 5 ≤ Nat.card K) : QCtx .E6 K ↥(e6Data_valid.minGroup K) where
  ι := e6Isogeny K
  surj := e6Isogeny_surjective K
  kerEq := e6_ker
  perf := by
    have : Group.IsPerfect ↥(e6Data_valid.minGroup K) := isPerfect_e6 K
    exact Group.IsPerfect.commutator_eq_top
  closed := fun {E} _ π hπ hc => e6_exists_section_of_central h5 hπ hc
  q := fun sg k t => if sg then e6Data_valid.xm K (-Pi.single k 1) t
    else e6Data_valid.xm K (Pi.single k 1) t
  q_ι := by
    intro sg k t
    cases sg
    · simp only [Bool.false_eq_true, if_false]
      rw [e6Isogeny_xm_single, rootElt_false_eq]
    · simp only [if_true]
      rw [e6Isogeny_xm_neg_single, rootElt_true_eq]
  q_add := by
    intro sg k s t
    cases sg
    · simp only [Bool.false_eq_true, if_false]; exact e6Data_valid.xm_add K _ s t
    · simp only [if_true]; exact e6Data_valid.xm_add K _ s t
  q_zero := by
    intro sg k
    cases sg
    · simp only [Bool.false_eq_true, if_false]; exact e6Data_valid.xm_zero K _
    · simp only [if_true]; exact e6Data_valid.xm_zero K _
  Zp := by
    intro z hz hp
    have hzc : z ∈ Subgroup.center ↥(e6Data_valid.minGroup K) := by rw [← e6_ker (K := K)]; exact hz
    have hcard : Nat.card (Subgroup.center ↥(e6Data_valid.minGroup K)) ∣ Nat.card K - 1 := by
      rw [(card_center_e6 (k := K)).1]; exact Nat.gcd_dvd_right _ _
    have := zp_of_center (K := K) hcard (⟨z, hzc⟩ : Subgroup.center ↥(e6Data_valid.minGroup K))
      (Subtype.ext (by simpa using hp))
    exact congrArg Subtype.val this
  pat := by
    intro z hz
    have hzc : z ∈ Subgroup.center ↥(e6Data_valid.minGroup K) := by rw [← e6_ker (K := K)]; exact hz
    obtain ⟨u, hu⟩ := center_pat e6Data_valid isFiniteType_cartan_E6 (e6Datum_isCTGroupDatum K)
      (e6Datum_steinbergExtras K) (e6Datum_bruhatExtras K) hzc
    exact ⟨u, by simpa using hu⟩

theorem e7_ker : (e7Isogeny K).ker = Subgroup.center ↥(e7Data_valid.minGroup K) := by
  have : Group.IsPerfect ↥(e7Data_valid.minGroup K) := isPerfect_e7 K
  exact le_antisymm (ker_le_center_of_isQuasisimple (isQuasisimple_e7 K) (exists_e7Isogeny_ne_one (k := K)))
    (center_le_ker_of_surjective (e7Isogeny_surjective K) center_adjointGroup_eq_bot)

/-- Context for `E7sc`. -/
def e7Ctx (h5 : 5 ≤ Nat.card K) : QCtx .E7 K ↥(e7Data_valid.minGroup K) where
  ι := e7Isogeny K
  surj := e7Isogeny_surjective K
  kerEq := e7_ker
  perf := by
    have : Group.IsPerfect ↥(e7Data_valid.minGroup K) := isPerfect_e7 K
    exact Group.IsPerfect.commutator_eq_top
  closed := fun {E} _ π hπ hc => e7_exists_section_of_central h5 hπ hc
  q := fun sg k t => if sg then e7Data_valid.xm K (-Pi.single k 1) t
    else e7Data_valid.xm K (Pi.single k 1) t
  q_ι := by
    intro sg k t
    cases sg
    · simp only [Bool.false_eq_true, if_false]
      rw [e7Isogeny_xm_single, rootElt_false_eq]
    · simp only [if_true]
      rw [e7Isogeny_xm_neg_single, rootElt_true_eq]
  q_add := by
    intro sg k s t
    cases sg
    · simp only [Bool.false_eq_true, if_false]; exact e7Data_valid.xm_add K _ s t
    · simp only [if_true]; exact e7Data_valid.xm_add K _ s t
  q_zero := by
    intro sg k
    cases sg
    · simp only [Bool.false_eq_true, if_false]; exact e7Data_valid.xm_zero K _
    · simp only [if_true]; exact e7Data_valid.xm_zero K _
  Zp := by
    intro z hz hp
    have hzc : z ∈ Subgroup.center ↥(e7Data_valid.minGroup K) := by rw [← e7_ker (K := K)]; exact hz
    have hcard : Nat.card (Subgroup.center ↥(e7Data_valid.minGroup K)) ∣ Nat.card K - 1 := by
      rw [(card_center_e7 (k := K)).1]; exact Nat.gcd_dvd_right _ _
    have := zp_of_center (K := K) hcard (⟨z, hzc⟩ : Subgroup.center ↥(e7Data_valid.minGroup K))
      (Subtype.ext (by simpa using hp))
    exact congrArg Subtype.val this
  pat := by
    intro z hz
    have hzc : z ∈ Subgroup.center ↥(e7Data_valid.minGroup K) := by rw [← e7_ker (K := K)]; exact hz
    obtain ⟨u, hu⟩ := center_pat e7Data_valid isFiniteType_cartan_E7 (e7Datum_isCTGroupDatum K)
      (e7Datum_steinbergExtras K) (e7Datum_bruhatExtras K) hzc
    exact ⟨u, by simpa using hu⟩

theorem e_perm_data (τ : Tag) (hτ : IsE τ) : ∃ P : Equiv.Perm (Fin τ.rank), (∀ j, P (P j) = j) ∧
    ∀ ε : ℕ, ∃ b : Bool, ∀ j, exactPerm τ ε j = if b then P j else j := by
  refine ⟨exactPerm τ 1, ex_perm_sq hτ 1, fun ε => ?_⟩
  rcases hτ with rfl | rfl | rfl
  · have h2 : (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ 2 = 1 := by
      change (Equiv.swap (0 : Fin 6) 5 * Equiv.swap 2 4) ^ 2 = 1
      decide
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' ε
    · refine ⟨false, fun j => ?_⟩
      have : (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε = 1 := by
        rw [hm, pow_mul, h2, one_pow]
      simp only [exactPerm, this]; rfl
    · refine ⟨true, fun j => ?_⟩
      have : (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε =
          TwistTag.E6.perm := by
        rw [hm, pow_succ, pow_mul, h2, one_pow, one_mul]
      simp only [exactPerm, this, pow_one]; simp
  · exact ⟨false, fun j => rfl⟩
  · exact ⟨false, fun j => rfl⟩

/-- Transfer along a central cover. -/
theorem catalog_of_ctx {τ : Tag} {Q : Type} [Group Q] (C : QCtx τ K Q) {G : Type}
    [Group G] (e' : G ≃* adjointGroup τ K) {S : Type} [Group S] (hperf : Group.IsPerfect S)
    (e : S ⧸ Subgroup.center S ≃* G) {M : ℕ} (hQ : AutCover Q M) : AutCover S M := by
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_hom_of_quotient C.closed
    (e'.symm.toMonoidHom.comp C.ι)
    (e'.symm.surjective.comp C.surj)
    (by
      intro q hq
      have : C.ι q = 1 := by simpa using hq
      rw [← C.kerEq]; exact this)
    hperf e
  refine autCover_of_cover C.closed C.perf Φ hΦ ?_ hQ
  intro q hq
  have h1 := hΦe q
  rw [MonoidHom.mem_ker.1 hq, QuotientGroup.mk_one, map_one] at h1
  rw [← C.kerEq]
  have : e'.symm (C.ι q) = 1 := by simpa using h1.symm
  simpa using this

open TauCeti in
theorem bridgeE67 (d : ValidLieTypeIndex) (hd : (∃ q, d.1 = .E6 q) ∨ (∃ q, d.1 = .E7 q)) :
    ∃ (τ : Tag) (K : Type) (_ : Field K) (_ : Finite K), (τ = .E6 ∨ τ = .E7) ∧
      Nat.card K = d.fieldOrder ∧ Nonempty (d.Group ≃* adjointGroup τ K) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  have hB := CFSG.TauCetiBridge.Even.chevalleyBridgesAll
  rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ :=
      CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup hB.e6 q hv
    exact ⟨.E6, K, inferInstance, inferInstance, Or.inl rfl,
      hK.trans (LieTypeIndex.fieldOrder_E6 q).symm, ⟨e⟩⟩
  · obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ :=
      CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup hB.e7 q hv
    exact ⟨.E7, K, inferInstance, inferInstance, Or.inr rfl,
      hK.trans (LieTypeIndex.fieldOrder_E7 q).symm, ⟨e⟩⟩

open TauCeti in
/-- (`lf-QS-E67`) Catalogue form for the simply connected `E6`, `E7`: any perfect `S` with
`S / Z(S) ≃ d.Group` has bounded automorphism cover over large fields. -/
theorem qs_E67_catalog_autCover : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex,
    ((∃ q, d.1 = .E6 q) ∨ (∃ q, d.1 = .E7 q)) → ∀ (S : Type) [Group S], Group.IsPerfect S →
      (S ⧸ Subgroup.center S ≃* d.Group) → K₀ < d.fieldOrder → AutCover S M := by
  obtain ⟨P6, h6, hp6⟩ := e_perm_data .E6 (Or.inl rfl)
  obtain ⟨N6, hN6⟩ := autCover_Q P6 (Or.inl rfl) h6 hp6
  obtain ⟨P7, h7, hp7⟩ := e_perm_data .E7 (Or.inr (Or.inl rfl))
  obtain ⟨N7, hN7⟩ := autCover_Q P7 (Or.inr (Or.inl rfl)) h7 hp7
  refine ⟨12, max (N6 * 10) (N7 * 10), fun d hd S _ hperf e hK => ?_⟩
  obtain ⟨τ, K, _, _, hτ, hcard, ⟨e'⟩⟩ := bridgeE67 d hd
  have hKc : 12 < Nat.card K := hcard ▸ hK
  rcases hτ with rfl | rfl
  · exact (catalog_of_ctx (e6Ctx (by omega)) e' hperf e (hN6 K hKc _ (e6Ctx (by omega)))).mono
      (le_max_left _ _)
  · exact (catalog_of_ctx (e7Ctx (by omega)) e' hperf e (hN7 K hKc _ (e7Ctx (by omega)))).mono
      (le_max_right _ _)

open TauCeti in
/-- Universe-polymorphic form (finite `S`). -/
theorem qs_E67_catalog_autCover_univ : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex,
    ((∃ q, d.1 = .E6 q) ∨ (∃ q, d.1 = .E7 q)) → ∀ (S : Type u) [Group S] [Finite S],
      Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) → K₀ < d.fieldOrder →
        AutCover S M := by
  obtain ⟨K₀, M, h⟩ := qs_E67_catalog_autCover
  refine ⟨K₀, M, fun d hd S _ _ hperf e hK => ?_⟩
  haveI : Small.{0} S := inferInstance
  haveI : Finite (Shrink.{0} S) := Finite.of_equiv S (equivShrink S : S ≃ Shrink.{0} S)
  let m : Shrink.{0} S ≃* S := Shrink.mulEquiv
  have hp : Group.IsPerfect (Shrink.{0} S) := by
    haveI := hperf
    exact Group.IsPerfect.ofSurjective (f := m.symm.toMonoidHom) m.symm.surjective
  have e' : Shrink.{0} S ⧸ Subgroup.center (Shrink.{0} S) ≃* d.Group :=
    (QuotientGroup.congr _ _ m (Subgroup.map_center_eq m)).trans e
  exact AutCover.of_mulEquiv m (h d hd (Shrink.{0} S) hp e' hK)

end NikolovSegal.Quasisimple.LargeField.QS
