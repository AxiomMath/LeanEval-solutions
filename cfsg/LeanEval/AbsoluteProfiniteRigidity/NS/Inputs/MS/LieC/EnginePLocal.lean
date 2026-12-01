module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.PLocal

/-!
# Bounded-dimension engine (c): `p`-local, fixed spaces

See `Engine.lean` and `BLUEPRINT-MSLie.md`.
-/

@[expose] public section

namespace NikolovSegal.MS.LieC

open NikolovSegal.RelComm

universe u

variable {A : Type u} [Group A] [Finite A] {S' : Subgroup A}

section Aux

variable {S : Type u} [Group S] {N : ℕ} {K : Type} [Field K]

/-- The representation `ρ ∘ e` of `S'` as endomorphisms of `K^N`. -/
noncomputable def repEnd (D : LinearModel S N K) (e : S' ≃* S) :
    S' →* Module.End K (Fin N → K) :=
  (MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := K) (n := Fin N))).comp
    ((Units.coeHom (Matrix (Fin N) (Fin N) K)).comp (D.ρ.comp e.toMonoidHom))

theorem repEnd_apply (D : LinearModel S N K) (e : S' ≃* S) (s : S') (v : Fin N → K) :
    repEnd D e s v = (D.ρ (e s) : Matrix (Fin N) (Fin N) K).mulVec v := by
  show (Matrix.toLin' (D.ρ (e s) : Matrix (Fin N) (Fin N) K)) v = _
  exact Matrix.toLin'_apply _ _

theorem repEnd_injective (D : LinearModel S N K) (e : S' ≃* S) :
    Function.Injective (repEnd D e) := by
  intro a b h
  apply e.injective
  apply D.inj
  exact Units.ext (Matrix.toLinAlgEquiv'.injective h)

/-- Conjugation by `A` on `S'`, transported to `S`. -/
noncomputable def phiHom [S'.Normal] (e : S' ≃* S) : A →* MulAut S :=
  (MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H := S'))

theorem phiHom_apply [S'.Normal] (e : S' ≃* S) (c : A) (s : S') :
    phiHom e c (e s) = e (MulAut.conjNormal c s) := by
  simp [phiHom, MulAut.congr_apply]

/-- The stabiliser in `S'` of `W`, as a subgroup of `A`. -/
noncomputable def stabA (D : LinearModel S N K) (e : S' ≃* S) (W : Submodule K (Fin N → K)) :
    Subgroup A := (stabS (repEnd D e) W).map S'.subtype

theorem mem_stabA {D : LinearModel S N K} {e : S' ≃* S} {W : Submodule K (Fin N → K)} {x : A} :
    x ∈ stabA D e W ↔ ∃ h : x ∈ S', (⟨x, h⟩ : S') ∈ stabS (repEnd D e) W := by
  simp [stabA]

/-- `X = ⋂ᵢ fᵢ Stab(W) fᵢ⁻¹`. -/
noncomputable def xSub (D : LinearModel S N K) (e : S' ≃* S) (W : Submodule K (Fin N → K))
    (f : Fin 6 → A) : Subgroup A :=
  ⨅ i, (stabA D e W).comap (MulAut.conj (f i)⁻¹).toMonoidHom

theorem mem_xSub {D : LinearModel S N K} {e : S' ≃* S} {W : Submodule K (Fin N → K)}
    {f : Fin 6 → A} {x : A} : x ∈ xSub D e W f ↔ ∀ i, (f i)⁻¹ * x * f i ∈ stabA D e W := by
  simp [xSub, Subgroup.mem_iInf]

theorem natCard_submodule_le (N : ℕ) (K : Type) [Field K] [Fintype K] :
    Finite (Submodule K (Fin N → K)) ∧
      Nat.card (Submodule K (Fin N → K)) ≤ Fintype.card K ^ (N * N) := by
  classical
  have hsurj : Function.Surjective
      (fun g : Fin N → (Fin N → K) => Submodule.span K (Set.range g)) := by
    intro W
    have key : ∃ r, ∃ f : Fin r → (Fin N → K), r ≤ N ∧ Submodule.span K (Set.range f) = W := by
      obtain ⟨f, -, hf, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (W : Set (Fin N → K))
      refine ⟨_, f, ?_, hf.trans (Submodule.span_eq W)⟩
      have h1 : Module.finrank K (Submodule.span K (W : Set (Fin N → K))) = Module.finrank K W := by
        rw [Submodule.span_eq]
      rw [h1]
      simpa using Submodule.finrank_le W
    obtain ⟨r, f, hrN, hf⟩ := key
    let g : Fin N → Fin N → K := fun i => if h : i.1 < r then f ⟨i, h⟩ else 0
    refine ⟨g, ?_⟩
    show Submodule.span K (Set.range g) = W
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : i.1 < r
      · simp only [g, h, dite_true]
        exact hf.le (Submodule.subset_span ⟨_, rfl⟩)
      · simp [g, h]
    · refine hf.symm.le.trans ?_
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨⟨j, by omega⟩, ?_⟩
      simp [g]
  haveI : Finite (Fin N → Fin N → K) := inferInstance
  refine ⟨Finite.of_surjective _ hsurj, ?_⟩
  calc Nat.card (Submodule K (Fin N → K)) ≤ Nat.card (Fin N → Fin N → K) :=
        Nat.card_le_card_of_surjective _ hsurj
    _ = Fintype.card K ^ (N * N) := by
        simp [Nat.card_fun, pow_mul, Nat.card_eq_fintype_card]

theorem index_comap_le_six {G S : Type*} [Group G] [Group S] [Finite S]
    (Γ : Subgroup (MulAut S)) (h : Γ.index ≤ 6) (φ : G →* MulAut S) :
    (Γ.comap φ).index ≤ 6 := by
  haveI : Finite (MulAut S) :=
    Finite.of_injective (fun α : MulAut S => (α : S → S)) (fun a b hab => MulEquiv.ext (congrFun hab))
  have h0 : Γ.relIndex ⊤ ≠ 0 := by
    rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite
  rw [Subgroup.index_comap]
  exact (Subgroup.relIndex_le_of_le_right le_top h0).trans (by rw [Subgroup.relIndex_top_right]; exact h)

theorem exists_reps {G : Type*} [Group G] [Finite G] (H : Subgroup G) (h : H.index ≤ 6) :
    ∃ f : Fin 6 → G, ∀ g : G, ∃ i, (f i)⁻¹ * g ∈ H := by
  classical
  have hc : Nat.card (G ⧸ H) ≤ 6 := h
  let emb : G ⧸ H → Fin 6 := fun q => Fin.castLE hc (Finite.equivFin (G ⧸ H) q)
  have hinj : Function.Injective emb := fun a b hab =>
    (Finite.equivFin _).injective (Fin.castLE_injective hc hab)
  haveI : Nonempty (G ⧸ H) := ⟨QuotientGroup.mk 1⟩
  refine ⟨fun i => (Function.invFun emb i).out, fun g => ?_⟩
  obtain ⟨i, hi⟩ := Function.invFun_surjective hinj (QuotientGroup.mk g)
  refine ⟨i, ?_⟩
  rw [← QuotientGroup.eq]
  simp [hi]

open NikolovSegal.MS.ONS in
/-- Core of the `p`-local case: `M` is the normaliser of `X(W, f)` for some subspace `W` and
`f : Fin 6 → A`. -/
theorem plocal_core {S : Type u} [Group S] {N : ℕ} {K : Type} [Field K] [Fintype K]
    (D : LinearModel S N K) (e : S' ≃* S) (hS : IsASSocle S') {M : Subgroup A}
    (hMc : IsCoatom M) {L : Subgroup A} (hL : IsMinNormalIn L M) (hLS : L ≤ S')
    (hLp : IsPGroup (ringChar K) L) :
    ∃ (W : Submodule K (Fin N → K)) (f : Fin 6 → A),
      M = Subgroup.normalizer (xSub D e W f : Set A) := by
  classical
  haveI hSn : S'.Normal := hS.1
  haveI : IsSimpleGroup S' := hS.2.1
  have hnc : ¬ IsMulCommutative S' := hS.2.2.1
  haveI : Finite S := Finite.of_equiv S' e.toEquiv
  haveI : CharP K (ringChar K) := ringChar.charP K
  haveI hp : Fact (ringChar K).Prime := by
    obtain ⟨n, hpr, -⟩ := FiniteField.card K (ringChar K)
    exact ⟨hpr⟩
  have hinj := repEnd_injective D e
  haveI : Nontrivial (Fin N → K) := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    haveI : Subsingleton (Module.End K (Fin N → K)) := inferInstance
    have : Subsingleton S' := ⟨fun a b => hinj (Subsingleton.elim _ _)⟩
    exact not_subsingleton S' this
  have hL'1 : L.subgroupOf S' ≠ ⊥ := by
    intro h
    rw [Subgroup.subgroupOf_eq_bot] at h
    exact hL.2.1 (h.eq_bot_of_le hLS)
  have hL'p : IsPGroup (ringChar K) (L.subgroupOf S') :=
    hLp.of_equiv (Subgroup.subgroupOfEquivOfLe hLS).symm
  obtain ⟨k, hk⟩ := exists_stabS_ne_top (repEnd D e) (L.subgroupOf S') hnc hinj hL'1 hL'p
  set W := fixSeries (repEnd D e) (L.subgroupOf S') k with hW
  have hLstab : L ≤ stabA D e W := by
    intro l hl
    rw [mem_stabA]
    exact ⟨hLS hl, le_stabS_fixSeries _ _ k (Subgroup.mem_subgroupOf.2 hl)⟩
  have hconj : ∀ c ∈ M, ∀ l ∈ L, c * l * c⁻¹ ∈ L := by
    intro c hc l hl
    have := hL.2.2.1.conj_mem ⟨l, hL.1 hl⟩ (Subgroup.mem_subgroupOf.2 hl) ⟨c, hc⟩
    simpa [Subgroup.mem_subgroupOf] using this
  obtain ⟨Γ, hΓ, hsl⟩ := D.semilin
  let M₀ : Subgroup M := Γ.comap ((phiHom e).comp M.subtype)
  have hM₀ : ∀ c ∈ M₀, ∀ x ∈ stabA D e W, (c : A) * x * (c : A)⁻¹ ∈ stabA D e W := by
    intro c hc x hx
    obtain ⟨hxS, hxT⟩ := mem_stabA.1 hx
    obtain ⟨σ, ψ, -, hψ⟩ := hsl (phiHom e c) hc
    have hcM : (c : A) ∈ M := c.2
    let β : S' → S' := fun s => MulAut.conjNormal (c : A) s
    have hrel : ∀ s v, repEnd D e (β s) (ψ v) = ψ (repEnd D e s v) := by
      intro s v
      rw [repEnd_apply, repEnd_apply]
      have := hψ (e s) v
      rwa [phiHom_apply] at this
    have hβ1 : ∀ l ∈ L.subgroupOf S', β l ∈ L.subgroupOf S' := by
      intro l hl
      rw [Subgroup.mem_subgroupOf] at hl ⊢
      simpa [β, MulAut.conjNormal_apply] using hconj c hcM _ hl
    have hβ2 : ∀ l ∈ L.subgroupOf S', ∃ l' ∈ L.subgroupOf S', β l' = l := by
      intro l hl
      refine ⟨MulAut.conjNormal (c : A)⁻¹ l, ?_, ?_⟩
      · rw [Subgroup.mem_subgroupOf] at hl ⊢
        simpa [MulAut.conjNormal_apply] using hconj _ (M.inv_mem hcM) _ hl
      · apply Subtype.ext
        simp only [β, MulAut.conjNormal_apply]
        group
    have := map_mem_stabS_fixSeries (repEnd D e) (L.subgroupOf S') β ψ hrel hβ1 hβ2 k hxT
    refine mem_stabA.2 ⟨?_, ?_⟩
    · exact hSn.conj_mem _ hxS _
    · exact this
  have h6 : M₀.index ≤ 6 := index_comap_le_six Γ hΓ _
  obtain ⟨f₀, hf₀⟩ := exists_reps M₀ h6
  let f : Fin 6 → A := fun i => (f₀ i : A)
  refine ⟨W, f, ?_⟩
  have key : ∀ m ∈ M, ∀ x ∈ xSub D e W f, m * x * m⁻¹ ∈ xSub D e W f := by
    intro m hm x hx
    rw [mem_xSub] at hx ⊢
    intro i
    obtain ⟨j, hj⟩ := hf₀ ⟨m⁻¹ * f i, M.mul_mem (M.inv_mem hm) (f₀ i).2⟩
    have h1 := hM₀ _ (M₀.inv_mem hj) _ (hx j)
    convert h1 using 1
    simp only [f, Subgroup.coe_inv, Subgroup.coe_mul]
    group
  have hMle : M ≤ Subgroup.normalizer (xSub D e W f : Set A) := by
    intro m hm
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx => key m hm x hx, fun hx => ?_⟩
    have := key m⁻¹ (M.inv_mem hm) _ hx
    simpa [mul_assoc] using this
  have hLX : L ≤ xSub D e W f := by
    intro l hl
    rw [mem_xSub]; intro i
    apply hLstab
    have := hconj (f i)⁻¹ (M.inv_mem (f₀ i).2) l hl
    simpa [f] using this
  have hX1 : xSub D e W f ≠ ⊥ := fun h => hL.2.1 (le_bot_iff.1 (h ▸ hLX))
  have hXS : xSub D e W f ≤ S' := by
    intro x hx
    rw [mem_xSub] at hx
    obtain ⟨hy, -⟩ := mem_stabA.1 (hx 0)
    have := hSn.conj_mem _ hy (f 0)
    have e0 : f 0 * ((f 0)⁻¹ * x * f 0) * (f 0)⁻¹ = x := by group
    rwa [e0] at this
  have hXS' : xSub D e W f ≠ S' := by
    intro h
    apply hk
    rw [eq_top_iff]
    intro s _
    have hs' : f 0 * s * (f 0)⁻¹ ∈ xSub D e W f := by
      rw [h]; exact hSn.conj_mem _ s.2 _
    have := mem_xSub.1 hs' 0
    have e0 : (f 0)⁻¹ * (f 0 * (s : A) * (f 0)⁻¹) * f 0 = s := by group
    rw [e0] at this
    obtain ⟨_, h2⟩ := mem_stabA.1 this
    exact h2
  exact eq_normalizer_of_le hS hMc hXS hX1 hXS' hMle

end Aux

open NikolovSegal.MS.ONS in
/-- (c) `L` a `p`-group, `p = char K`: the fixed-space argument (module docstring).  `M` is
`N_A(X)` for `X = ⋂_{j} m_j Stab(W) m_j⁻¹` determined by a subspace `W ≤ K^N` and coset
representatives `m_j ∈ A` of `M ∩ Γ` in `M` (`≤ 6` of them).  Count
`≤ #(subspaces of K^N) · |A|^6 ≤ |K|^{N²} · |A|^6`. -/
theorem card_fam_plocal_le {S : Type u} [Group S] {N : ℕ} {K : Type} [Field K] [Fintype K]
    (D : LinearModel S N K) (e : S' ≃* S) (hS : IsASSocle S') (t : ℕ) :
    Nat.card {M : Subgroup A // M ∈ Fam S' t ∧ ∃ L : Subgroup A, IsMinNormalIn L M ∧ L ≤ S' ∧
      IsPGroup (ringChar K) L} ≤ Fintype.card K ^ (N * N) * Nat.card A ^ 6 := by
  classical
  obtain ⟨hfin, hsub⟩ := natCard_submodule_le N K
  let Φ : Submodule K (Fin N → K) × (Fin 6 → A) → Subgroup A := fun x =>
    Subgroup.normalizer (xSub D e x.1 x.2 : Set A)
  have hex : ∀ M : {M : Subgroup A // M ∈ Fam S' t ∧ ∃ L : Subgroup A, IsMinNormalIn L M ∧
      L ≤ S' ∧ IsPGroup (ringChar K) L}, ∃ x, Φ x = M.1 := by
    rintro ⟨M, hM, L, hL, hLS, hLp⟩
    obtain ⟨W, f, h⟩ := plocal_core D e hS hM.1 hL hLS hLp
    exact ⟨(W, f), h.symm⟩
  choose g hg using hex
  have hinj : Function.Injective g := fun a b h => Subtype.ext (by rw [← hg a, ← hg b, h])
  calc _ ≤ Nat.card (Submodule K (Fin N → K) × (Fin 6 → A)) :=
        Nat.card_le_card_of_injective g hinj
    _ = Nat.card (Submodule K (Fin N → K)) * Nat.card A ^ 6 := by
        simp [Nat.card_prod, Nat.card_fun]
    _ ≤ _ := Nat.mul_le_mul_right _ hsub

end NikolovSegal.MS.LieC
