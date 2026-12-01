module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Lie
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.MinIndex
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.T1.UntwistedRank
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DLiftFactor
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieMinIndexSL2
public import CFSG.LieType.SeitzGeneration.ExcPlaneModel
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.RankThree.Chevalley.SteinbergBIRootSL2Tools
public import CFSG.LocalAnalysis.ComponentInitial.CentralSL2Semilinear
public import CFSG.LieType.Chevalley.GraphFixedData
public import CFSG.LieType.Chevalley.GraphFixedHighestRoot
public import CFSG.LieType.Chevalley.GraphFixedParameterFields
public import CFSG.RankThree.PartOne.KLCE.TwE6Frame
public import CFSG.RankThree.PartOne.KLAY.D4
public import CFSG.LieType.Chevalley.TwistedE6NormalForm
public import CFSG.LieType.Chevalley.OddTrialityAutomorphismNormalForm
public import CFSG.LieType.Chevalley.EvenTrialityAutomorphismNormalForm

/-!
# Minimal index for exceptional and Suzuki–Ree groups, independent of Landazuri–Seitz

`minIndex_exc`: every proper subgroup of `d.Group` (`d` exceptional or Suzuki–Ree, `q > 10`) has
index `≥ q / 2`.  The proof is `LieC.le_index_of_le_index_subgroup` applied to a subgroup `Y` all of
whose proper subgroups have index `≥ q / 2`:

* untwisted `E₆ E₇ E₈ F₄ G₂`, twisted `²E₆ ³D₄`: `Y` = image of a root `SL₂(q)`
  (`CFSG.RankThree.Chevalley.rootSL2`, injective: `rootSL2_injective_of_field`), a quotient of
  `SL₂(q)` by a central subgroup; Galois/Dickson: proper subgroups of `SL₂(q)`, `q > 11`, have
  index `≥ q + 1` (a subgroup `H` with `HZ = SL₂` is `SL₂` by perfectness; else `HZ/Z < PSL₂(q)`
  lies in a Borel/dihedral/`A₄,S₄,A₅`/subfield subgroup);
* Suzuki `Sz(q)`: `Y` = the group itself (min index `q² + 1`, or the Borel-exhaustion argument);
* `²G₂(q)`: `Y ≅ PSL₂(q)`, i.e. `2 × PSL₂(q) ≤ ²G₂(q)` (centraliser of an involution);
* `²F₄(q)`: `Y = Sz(q)` or `SU₃(q)`.
-/

@[expose] public section

namespace NikolovSegal.MS

open TauCeti

universe u

theorem isNonabSimple_ulift' (d : ValidLieTypeIndex) :
    NikolovSegal.Quasisimple.IsNonabSimple (ULift.{u} d.Group) := by
  obtain ⟨hf, hs, hc⟩ := NikolovSegal.Quasisimple.lie_isNonabSimple d
  refine ⟨Finite.of_equiv d.Group MulEquiv.ulift.symm.toEquiv, MulEquiv.isSimpleGroup
    (MulEquiv.ulift (α := d.Group)), fun hc' => hc ⟨⟨fun a b => ?_⟩⟩⟩
  have := hc'.is_comm.comm (ULift.up a) (ULift.up b)
  exact congrArg ULift.down this

section RootSL2

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.RankThree.Chevalley
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- If the root `SL₂` elements `rootSL2 β (uSL (ι c))`, `rootSL2 β (vSL (ι c))` lie in a subgroup
`G`, so does `rootSL2 β (map ι A)` for every `A ∈ SL₂(k)`. -/
theorem rootSL2_map_mem {τ : Tag} {K k : Type} [Field K] [Field k] (ι : k →+* K)
    (β : Fin τ.rank → ℤ) (G : Subgroup (ModGL τ K))
    (hu : ∀ c : k, rootSL2 τ K β (uSL (ι c)) ∈ G) (hv : ∀ c : k, rootSL2 τ K β (vSL (ι c)) ∈ G)
    (A : Matrix.SpecialLinearGroup (Fin 2) k) :
    rootSL2 τ K β (Matrix.SpecialLinearGroup.map ι A) ∈ G := by
  have htop : G.comap ((rootSL2 τ K β).comp (Matrix.SpecialLinearGroup.map ι)) = ⊤ := by
    rw [eq_top_iff, ← sl2_closure_upper_lower (K := k), Subgroup.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_comap]
      change rootSL2 τ K β (Matrix.SpecialLinearGroup.map ι (uSL c)) ∈ G
      rw [map_uSL]; exact hu c
    · rw [SetLike.mem_coe, Subgroup.mem_comap]
      change rootSL2 τ K β (Matrix.SpecialLinearGroup.map ι (vSL c)) ∈ G
      rw [map_vSL]; exact hv c
  have : A ∈ G.comap ((rootSL2 τ K β).comp (Matrix.SpecialLinearGroup.map ι)) := by
    rw [htop]; exact Subgroup.mem_top A
  exact this

theorem rootSL2_mem_adjointGroup' {τ : Tag} {K : Type} [Field K] {β : Fin τ.rank → ℤ}
    (hβ : IsRoot τ β) (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    rootSL2 τ K β A ∈ adjointGroup τ K := by
  obtain ⟨ε, -, hv⟩ := exists_rootSL2_vSL_eq (K := K) hβ
  have := rootSL2_map_mem (RingHom.id K) β (adjointGroup τ K)
    (fun c => by rw [rootSL2_uSL_eq]; exact pinnedX_mem_adjointGroup _ _)
    (fun c => by rw [hv]; exact pinnedX_mem_adjointGroup _ _) A
  have h : Matrix.SpecialLinearGroup.map (RingHom.id K) A = A := by ext i j; simp
  rwa [h] at this

/-- Untwisted case: if `Cat d ≃* adjointGroup τ K` for some field `K` with `|K| = q ≥ 11`,
then `Cat d` has a non-trivial subgroup, an image of `SL₂(K)`, with all proper subgroups of
index `≥ q / 2`. -/
theorem exists_sub_of_adjoint {G : Type*} [Group G] {τ : Tag} {K : Type} [Field K] [Finite K]
    (hK : 11 ≤ Nat.card K) (e : G ≃* adjointGroup τ K) (a : Fin τ.rank) :
    ∃ Y : Subgroup G, Y ≠ ⊥ ∧ ∀ H : Subgroup Y, H ≠ ⊤ → Nat.card K / 2 ≤ H.index := by
  let β : Fin τ.rank → ℤ := Pi.single a 1
  let f0 : Matrix.SpecialLinearGroup (Fin 2) K →* adjointGroup τ K :=
    (rootSL2 τ K β).codRestrict _ (rootSL2_mem_adjointGroup' (IsRoot.basis a))
  refine NikolovSegal.MS.PSL2.exists_sub_of_injective_sl2 hK (e.symm.toMonoidHom.comp f0) ?_
  refine e.symm.injective.comp fun x y h => ?_
  exact rootSL2_injective_of_field β (congrArg Subtype.val h)

/-- Untwisted exceptional types. -/
theorem exists_sub_untwisted (τ : Tag) (a : Fin τ.rank) (c : PrimePower → LieTypeIndex)
    (hB : CFSG.TauCetiBridge.Even.UntwistedBridgeAll τ c) (q : PrimePower) (hv : (c q).Valid)
    (hq : 10 < q.card) :
    ∃ Y : Subgroup (ULift.{u} (ValidLieTypeIndex.Group ⟨c q, hv⟩)), Y ≠ ⊥ ∧
      ∀ H : Subgroup Y, H ≠ ⊤ → q.card / 2 ≤ H.index := by
  obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ := CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup hB q hv
  rw [← hK] at hq ⊢
  exact exists_sub_of_adjoint hq (MulEquiv.ulift.trans e) a

/-- A root `SL₂` over a graph-fixed subfield `k ≤ K` whose root is fixed by the twist lies in
`graphFixedRootGroup`. -/
theorem rootSL2_mem_graphFixedRootGroup (t : TwistTag) {K : Type} [Field K] (σ : K →+* K)
    (k : Subfield K) (hk : ∀ c : k, σ c = c) (β : Fin t.tag.rank → ℤ) (hβ : IsRoot t.tag β)
    (hpos : 0 < height β)
    (htw : ∀ B : Matrix.SpecialLinearGroup (Fin 2) K,
      twistHom t K σ (rootSL2 t.tag K β B) =
        rootSL2 t.tag K β (Matrix.SpecialLinearGroup.map σ B))
    (A : Matrix.SpecialLinearGroup (Fin 2) k) :
    rootSL2 t.tag K β (Matrix.SpecialLinearGroup.map k.subtype A) ∈ graphFixedRootGroup t K σ := by
  obtain ⟨ε, -, hv⟩ := exists_rootSL2_vSL_eq (K := K) hβ
  have hfix : ∀ B : Matrix.SpecialLinearGroup (Fin 2) K,
      Matrix.SpecialLinearGroup.map σ B = B →
      rootSL2 t.tag K β B ∈ twistedFixedGroup t K σ := fun B hB =>
    (mem_twistedFixedGroup_iff_twistHom t K σ).2 ⟨rootSL2_mem_adjointGroup' hβ B, by
      rw [htw, hB]⟩
  refine rootSL2_map_mem k.subtype β _ (fun c => ?_) (fun c => ?_) A
  · have h1 : rootSL2 t.tag K β (uSL (k.subtype c)) ∈ posUnipotent t.tag K := by
      rw [rootSL2_uSL_eq]
      exact (Subgroup.mem_iSup_of_mem β (Subgroup.mem_iSup_of_mem ⟨hβ, hpos⟩
        (Subgroup.subset_closure ⟨_, rfl⟩)))
    refine graphFixedPosUnipotent_le_graphFixedRootGroup t K σ ⟨h1, hfix _ ?_⟩
    rw [map_uSL, show σ (k.subtype c) = k.subtype c from hk c]
  · have h1 : rootSL2 t.tag K β (vSL (k.subtype c)) ∈ negUnipotent t.tag K := by
      rw [hv]
      exact (Subgroup.mem_iSup_of_mem (-β) (Subgroup.mem_iSup_of_mem
        ⟨IsRoot.neg hβ, by rw [height_neg]; omega⟩ (Subgroup.subset_closure ⟨_, rfl⟩)))
    refine graphFixedNegUnipotent_le_graphFixedRootGroup t K σ ⟨h1, hfix _ ?_⟩
    rw [map_vSL, show σ (k.subtype c) = k.subtype c from hk c]

/-- Twisted exceptional types `²E₆`, `³D₄`: the root `SL₂` of a graph-fixed root over the fixed
subfield of order `q` lies in the graph-fixed root group. -/
theorem exists_sub_twisted (t : TwistTag) (c : PrimePower → LieTypeIndex)
    (hB : CFSG.TauCetiBridge.Even.TwistedBridgeAll t c) (q : PrimePower) (hv : (c q).Valid)
    (hq : 10 < q.card) (β : Fin t.tag.rank → ℤ) (hβ : IsRoot t.tag β) (hpos : 0 < height β)
    (htw : ∀ (K : Type) [Field K] (σ : K →+* K) (B : Matrix.SpecialLinearGroup (Fin 2) K),
      twistHom t K σ (rootSL2 t.tag K β B) =
        rootSL2 t.tag K β (Matrix.SpecialLinearGroup.map σ B))
    (hnf : ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K), Nat.card K = q.card ^ t.order →
      (∀ x, σ x = x ^ q.card) →
      Nonempty (CFSG.Blueprint.DerivedCentralQuotient (twistedFixedGroup t K σ.toRingHom) ≃*
        graphFixedRootGroup t K σ.toRingHom)) :
    ∃ Y : Subgroup (ULift.{u} (ValidLieTypeIndex.Group ⟨c q, hv⟩)), Y ≠ ⊥ ∧
      ∀ H : Subgroup Y, H ≠ ⊤ → q.card / 2 ≤ H.index := by
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨K, _, _, hK, -⟩ := CFSG.LieType.SeitzGeneration.exists_field_pow q t.order_pos
  obtain ⟨σ, hσ, -, -, -, k, hkc, hkcard, -⟩ := finite_graph_field_parameter_fields t q.prime_p
    q.exponent_pos K (by rw [hK, PrimePower.card_def])
  have hσ' : ∀ x, σ x = x ^ q.card := fun x => by rw [hσ, PrimePower.card_def]
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨e1⟩ := hnf K σ hK hσ'
  obtain ⟨e2⟩ := hB q hv K hK σ.toRingHom (fun x => hσ' x)
  have hk : ∀ c : k, σ.toRingHom c = c := fun c => by
    have h : (c : K) ∈ (k : Set K) := c.2
    rw [hkc] at h
    exact (hσ c).trans h
  let f0 : Matrix.SpecialLinearGroup (Fin 2) k →* graphFixedRootGroup t K σ.toRingHom :=
    ((rootSL2 t.tag K β).comp (Matrix.SpecialLinearGroup.map k.subtype)).codRestrict _
      (fun A => rootSL2_mem_graphFixedRootGroup t σ.toRingHom k hk β hβ hpos
        (htw K σ.toRingHom) A)
  have hf0 : Function.Injective f0 := fun A B h => by
    have := rootSL2_injective_of_field β (congrArg Subtype.val h)
    ext i j
    exact congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) K =>
      (X : Matrix (Fin 2) (Fin 2) K) i j) this
  let e := e1.symm.trans (e2.trans (MulEquiv.ulift : ULift.{u} (ValidLieTypeIndex.Group ⟨c q, hv⟩) ≃* _).symm)
  have hkq : Nat.card k = q.card := by rw [hkcard, PrimePower.card_def]
  rw [← hkq] at hq ⊢
  exact NikolovSegal.MS.PSL2.exists_sub_of_injective_sl2 hq (e.toMonoidHom.comp f0)
    (e.injective.comp hf0)

end RootSL2

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley in
/-- **Sub-lemma (SL₂ families).**  For `d` of untwisted exceptional type or `²E₆, ³D₄` with
`q > 10` there is a non-trivial subgroup, a quotient of `SL₂(q)`, all of whose proper subgroups
have index `≥ q/2` (indeed `≥ q + 1`). -/
theorem exists_sub_minIndex_sl2 (d : ValidLieTypeIndex) (hd : LieExceptional d)
    (hq : 10 < d.1.fieldOrder) :
    ∃ Y : Subgroup (ULift.{u} d.Group), Y ≠ ⊥ ∧
      ∀ H : Subgroup Y, H ≠ ⊤ → d.1.fieldOrder / 2 ≤ H.index := by
  obtain ⟨d, hv⟩ := d
  cases d with
  | E6 q =>
    have h := LieTypeIndex.fieldOrder_E6 q
    simp only [h] at hq ⊢
    exact exists_sub_untwisted .E6 ⟨0, by decide⟩ _ CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6 q hv hq
  | E7 q =>
    have h := LieTypeIndex.fieldOrder_E7 q
    simp only [h] at hq ⊢
    exact exists_sub_untwisted .E7 ⟨0, by decide⟩ _ CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e7 q hv hq
  | E8 q =>
    have h := LieTypeIndex.fieldOrder_E8 q
    simp only [h] at hq ⊢
    exact exists_sub_untwisted .E8 ⟨0, by decide⟩ _ CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e8 q hv hq
  | F4 q =>
    have h := LieTypeIndex.fieldOrder_F4 q
    simp only [h] at hq ⊢
    exact exists_sub_untwisted .F4 ⟨0, by decide⟩ _ CFSG.TauCetiBridge.Even.chevalleyBridgesAll.f4 q hv hq
  | G2 q =>
    have h := LieTypeIndex.fieldOrder_G2 q
    simp only [h] at hq ⊢
    exact exists_sub_untwisted .G2 ⟨0, by decide⟩ _ CFSG.TauCetiBridge.Even.chevalleyBridgesAll.g2 q hv hq
  | twistedE6 q =>
    have h := LieTypeIndex.fieldOrder_twistedE6 q
    simp only [h] at hq ⊢
    refine exists_sub_twisted .E6 _ CFSG.TauCetiBridge.Even.chevalleyBridgesAll.twistedE6 q hv hq
      CFSG.LieType.Chevalley.e6HighestRoot CFSG.LieType.Chevalley.isRoot_e6HighestRoot
      (by rw [CFSG.LieType.Chevalley.height_e6HighestRoot]; norm_num)
      (fun K _ σ B => CFSG.RankThree.PartOne.KLCE.e6_twist_rootSL2 σ B) ?_
    intro K _ _ σ hK hσ
    rw [PrimePower.card_def] at hK hσ
    obtain ⟨-, -, -, -, -, h6, h7, h8, -, -, -, -, h13, -⟩ :=
      twisted_E6_all_characteristic_exact_automorphism_normal_form q.prime_p q.exponent_pos K
        hK σ hσ
    exact h13
  | trialityD4 q =>
    have h := LieTypeIndex.fieldOrder_trialityD4 q
    simp only [h] at hq ⊢
    refine exists_sub_twisted .D4 _ CFSG.TauCetiBridge.Even.chevalleyBridgesAll.trialityD4 q hv hq
      _ (isRoot_single _ _) (by simp)
      (fun K _ σ B => CFSG.RankThree.PartOne.KLAY.twistHom_rootSL2_two σ B) ?_
    intro K _ _ σ hK hσ
    rw [PrimePower.card_def] at hK hσ
    have hK' : Nat.card K = (q.p ^ q.exponent) ^ 3 := hK
    by_cases h2 : q.p = 2
    · have hK2 : Nat.card K = (2 ^ q.exponent) ^ 3 := h2 ▸ hK'
      have hσ2 : ∀ c, σ c = c ^ (2 ^ q.exponent) := h2 ▸ hσ
      obtain ⟨-, -, -, -, -, -, -, h8⟩ :=
        even_triality_exact_automorphism_normal_form q.exponent_pos K hK2 σ hσ2
      exact h8
    · obtain ⟨-, -, -, -, -, -, -, h8⟩ :=
        odd_triality_exact_automorphism_normal_form q.prime_p h2 q.exponent_pos K hK' σ hσ
      exact h8
  | _ => exact absurd hd (by simp [LieExceptional])

/-- Untwisted rank of the Suzuki–Ree families is `1`. -/
theorem untwistedRank_sr (d : ValidLieTypeIndex) (hd : LieSuzukiRee d) :
    NikolovSegal.T1.untwistedRank d.1 = 1 := by
  obtain ⟨d, hv⟩ := d
  cases d <;> simp_all [LieSuzukiRee, NikolovSegal.T1.untwistedRank]

/-- The only Suzuki–Ree field order in `(10, 27]` is `27`. -/
theorem fieldOrder_eq_27_of_sr (d : ValidLieTypeIndex) (hd : LieSuzukiRee d)
    (hq : 10 < d.1.fieldOrder) (h : d.1.fieldOrder ≤ 27) : d.1.fieldOrder = 27 := by
  revert hd hq h
  obtain ⟨d, -⟩ := d
  intro hd hq h
  simp only at hq h ⊢
  cases d <;> simp only [LieSuzukiRee] at hd <;> try exact absurd hd id
  · rename_i m _
    rw [TauCeti.LieTypeIndex.fieldOrder_suzuki] at hq h ⊢
    rcases m with _ | _ | m
    · norm_num at hq
    · norm_num at hq
    · have : 2 ^ (2 * (m + 1 + 1) + 1) ≥ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · rename_i m _
    rw [TauCeti.LieTypeIndex.fieldOrder_reeG2] at hq h ⊢
    rcases m with _ | _ | m
    · norm_num at hq
    · rfl
    · have : 3 ^ (2 * (m + 1 + 1) + 1) ≥ 3 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · rename_i m _
    rw [TauCeti.LieTypeIndex.fieldOrder_reeF4] at hq h ⊢
    rcases m with _ | _ | m
    · norm_num at hq
    · norm_num at hq
    · have : 2 ^ (2 * (m + 1 + 1) + 1) ≥ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · rw [TauCeti.LieTypeIndex.fieldOrder_tits] at hq
    omega

/-- The order of a Suzuki–Ree group with field order `27` is `27³ (27³+1) (27-1)`. -/
theorem card_ree27 (d : ValidLieTypeIndex) (hs : LieSuzukiRee d) (hd : d.1.fieldOrder = 27) :
    Nat.card d.Group = 10073444472 := by
  obtain ⟨hfin, hsimp, -⟩ := NikolovSegal.Quasisimple.lie_isNonabSimple d
  haveI := hfin
  haveI := hsimp
  have hcard : Nat.card d.Group =
      CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula d.1 :=
    CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds d d.Group ⟨MulEquiv.refl _⟩
  rw [hcard]
  revert hs hd
  obtain ⟨d, -⟩ := d
  intro hs hd
  simp only at hd ⊢
  cases d <;> simp only [LieSuzukiRee] at hs <;> try exact absurd hs id
  · rename_i m _
    rw [TauCeti.LieTypeIndex.fieldOrder_suzuki] at hd
    have : 2 ^ (2 * m + 1) % 2 = 0 := by
      rw [pow_succ]; simp
    omega
  · rename_i m _
    rw [TauCeti.LieTypeIndex.fieldOrder_reeG2] at hd
    have hm : m = 1 := by
      have h3 : (3:ℕ) ^ (2 * m + 1) = 3 ^ 3 := by simpa using hd
      have h := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h3
      omega
    subst hm
    simp [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula, CFSG.Open.orderRee]
  · rename_i m _
    rw [TauCeti.LieTypeIndex.fieldOrder_reeF4] at hd
    have : 2 ^ (2 * m + 1) % 2 = 0 := by
      rw [pow_succ]; simp
    omega
  · rw [TauCeti.LieTypeIndex.fieldOrder_tits] at hd
    omega

/-- **Sub-lemma (`²G₂(27)`).**  Proper subgroups of `²G₂(27)` have index `≥ 13`
(true index `≥ 27³ + 1`).  Proof: a proper subgroup of index `n` of a finite simple group gives
`|G| ≤ n!`, while `|²G₂(27)| = 10073444472 > 12!`. -/
theorem minIndex_ree27 (d : ValidLieTypeIndex) (hs : LieSuzukiRee d) (hd : d.1.fieldOrder = 27)
    (X : Type u) [Group X] [Finite X] (e : X ≃* d.Group) (H : Subgroup X) (hH : H ≠ ⊤) :
    13 ≤ H.index := by
  obtain ⟨-, hsimp, -⟩ := NikolovSegal.Quasisimple.lie_isNonabSimple d
  haveI : IsSimpleGroup X := MulEquiv.isSimpleGroup e
  have h1 := PSL2.card_le_factorial_index H hH
  rw [Nat.card_congr e.toEquiv, card_ree27 d hs hd] at h1
  by_contra hlt
  have h2 : H.index.factorial ≤ (12).factorial := Nat.factorial_le (by omega)
  have : (12).factorial = 479001600 := by decide
  omega

end NikolovSegal.MS
