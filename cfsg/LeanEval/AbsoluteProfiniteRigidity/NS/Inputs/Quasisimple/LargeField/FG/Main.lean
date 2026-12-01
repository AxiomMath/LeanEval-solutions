module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.FG.Std
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.LieType.SeitzGeneration.ExcPlaneModel

/-!
# Node `lf-FG-main`: `AutCover (adjointGroup τ K) M` for `τ ∈ {F4, G2}`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.FG

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.AutForm

/-- Every automorphism is inner times a member of the standard class (all characteristics). -/
theorem fg_stdForm (t : ReeTag) (K : Type) [Field K] [Finite K] (h4 : 3 < Nat.card K)
    (α : MulAut (adjointGroup t.tag K)) :
    ∃ γ ∈ fg_std t.tag K t.perm, ∃ g : adjointGroup t.tag K, α = MulAut.conj g * γ := by
  have hpr : (ringChar K).Prime := CharP.char_is_prime K _
  haveI : Fact (ringChar K).Prime := ⟨hpr⟩
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  have hn' : Nat.card K = ringChar K ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hn
  have hf : 1 ≤ (n : ℕ) := n.pos
  have viaExact : (∀ σ : K ≃+* K, exactNormalAut t.tag K 1 σ 0 ∈ fg_std t.tag K t.perm) :=
    fun σ => fg_actForm_exactNormalAut t.tag (by cases t; exacts [Or.inr rfl, Or.inl rfl]) K
      t.perm σ
  by_cases h2 : ringChar K = 2
  · have hc2 : CharP K 2 := by rw [← h2]; exact ringChar.charP K
    rw [h2] at hn'
    cases t
    · have hf2 : 2 ≤ (n : ℕ) := by
        by_contra hlt
        have : (n : ℕ) = 1 := by omega
        rw [this] at hn'; omega
      obtain ⟨γ, hγ, g, hg⟩ := af_G2two_std_form hf2 K hn' α
      obtain ⟨σ, rfl⟩ := hγ
      exact ⟨_, viaExact σ, g, hg⟩
    · haveI : CharP K ReeTag.F4.prime := hc2
      obtain ⟨γ, hγ, g, hg⟩ := af_F4two_std_form hf K hn' α
      obtain ⟨k, rfl⟩ := hγ
      exact ⟨_, fg_actForm_exceptional ReeTag.F4 K k, g, hg⟩
  · by_cases h3 : ringChar K = 3
    · have hc3 : CharP K 3 := by rw [← h3]; exact ringChar.charP K
      cases t
      · haveI : CharP K ReeTag.G2.prime := hc3
        rw [h3] at hn'
        obtain ⟨γ, hγ, g, hg⟩ := af_G2three_std_form hf K hn' α
        obtain ⟨k, rfl⟩ := hγ
        exact ⟨_, fg_actForm_exceptional ReeTag.G2 K k, g, hg⟩
      · obtain ⟨γ, hγ, g, hg⟩ := af_oddF4G2_std_form hpr h2 hf K hn' ReeTag.F4.tag (Or.inl rfl) α
        obtain ⟨σ, rfl⟩ := hγ
        exact ⟨_, viaExact σ, g, hg⟩
    · cases t
      · obtain ⟨γ, hγ, g, hg⟩ := af_oddF4G2_std_form hpr h2 hf K hn' ReeTag.G2.tag
          (Or.inr ⟨rfl, h3⟩) α
        obtain ⟨σ, rfl⟩ := hγ
        exact ⟨_, viaExact σ, g, hg⟩
      · obtain ⟨γ, hγ, g, hg⟩ := af_oddF4G2_std_form hpr h2 hf K hn' ReeTag.F4.tag (Or.inl rfl) α
        obtain ⟨σ, rfl⟩ := hγ
        exact ⟨_, viaExact σ, g, hg⟩

theorem fg_stdCover_univ : ∃ L : ℕ, ∀ t : ReeTag, ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K],
    2 < Nat.card K → StdCover (Set.univ : Set (adjointGroup t.tag K)) (fg_std t.tag K t.perm)
      (N * L) := by
  refine ⟨(1 + 2) * 2, fun t => ?_⟩
  obtain ⟨N, hN⟩ := ex_decomp t.tag
  refine ⟨N, fun K _ _ hK => ?_⟩
  obtain ⟨k, sg, g, hg⟩ := hN K
  have hτ : t.tag = .F4 ∨ t.tag = .G2 := by cases t; exacts [Or.inr rfl, Or.inl rfl]
  have hb := fun (sg : Bool) (k : Fin t.tag.rank) =>
    fg_block_sg (K := K) t.perm (fg_perm_invol t) 1 one_pos (by omega) sg k
      (fun lam => by simpa using fg_torus_sg hτ K sg k lam)
  have h1 := StdCover.prod (𝒜 := fg_std t.tag K t.perm) (N := N) (L := (1 + 2) * 2)
    (fun j => MulAut.conj (g j) '' Set.range (rootElt t.tag K (sg j) (k j)))
    (fun j => (hb (sg j) (k j)).conj (g j))
  refine h1.mono_set ?_
  intro x _
  obtain ⟨u, hu⟩ := hg x
  refine ⟨fun j => g j * rootElt t.tag K (sg j) (k j) (u j) * (g j)⁻¹,
    fun j => ⟨_, ⟨u j, rfl⟩, ?_⟩, hu⟩
  simp [MulAut.conj_apply]

theorem fg_autCover_adjoint : ∃ K₀ M : ℕ, ∀ t : ReeTag, ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → AutCover (adjointGroup t.tag K) M := by
  obtain ⟨L, h⟩ := fg_stdCover_univ
  choose N hN using h
  refine ⟨3, (max (N ReeTag.G2) (N ReeTag.F4)) * L, fun t K _ _ hK => ?_⟩
  have hle : N t ≤ max (N ReeTag.G2) (N ReeTag.F4) := by cases t <;> simp
  refine autCover_of_stdCover (fun β => ?_)
    ((hN t K (by omega)).mono_len (Nat.mul_le_mul_right L hle))
  obtain ⟨γ, hγ, g, hg⟩ := fg_stdForm t K hK β
  exact ⟨g, γ, hγ, hg⟩

open TauCeti in
theorem fg_bridge (d : ValidLieTypeIndex) (hd : (∃ q, d.1 = .F4 q) ∨ (∃ q, d.1 = .G2 q)) :
    ∃ (t : ReeTag) (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = d.fieldOrder ∧
      Nonempty (d.Group ≃* adjointGroup t.tag K) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  have hB := CFSG.TauCetiBridge.Even.chevalleyBridgesAll
  rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ :=
      CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup hB.f4 q hv
    exact ⟨.F4, K, inferInstance, inferInstance, hK.trans (LieTypeIndex.fieldOrder_F4 q).symm, ⟨e⟩⟩
  · obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ :=
      CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup hB.g2 q hv
    exact ⟨.G2, K, inferInstance, inferInstance, hK.trans (LieTypeIndex.fieldOrder_G2 q).symm, ⟨e⟩⟩

open TauCeti in
/-- (`lf-FG`) `AutCover` for the catalogue carriers of type `F4`, `G2` over large fields. -/
theorem lie_autCover_FG : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex,
    ((∃ q, d.1 = .F4 q) ∨ (∃ q, d.1 = .G2 q)) → K₀ < d.fieldOrder → AutCover d.Group M := by
  obtain ⟨K₀, M, h⟩ := fg_autCover_adjoint
  refine ⟨K₀, M, fun d hd hK => ?_⟩
  obtain ⟨t, K, _, _, hcard, ⟨e⟩⟩ := fg_bridge d hd
  exact AutCover.of_mulEquiv e.symm (h t K (hcard ▸ hK))

end NikolovSegal.Quasisimple.LargeField.FG
