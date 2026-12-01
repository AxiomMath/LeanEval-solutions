module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Chain

/-! # GENS: transport of `NonabBig` and `GoodChain` along isomorphisms -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

section
variable {G H : Type*} [Group G] [Group H]

theorem natCard_map_equiv (S : Subgroup G) (φ : G ≃* H) :
    Nat.card (S.map φ.toMonoidHom) = Nat.card S :=
  (Nat.card_congr (Subgroup.equivMapOfInjective S φ.toMonoidHom φ.injective).toEquiv).symm

theorem NonabBig.map {N : Subgroup G} (hN : NonabBig N) (φ : G ≃* H) :
    NonabBig (N.map φ.toMonoidHom) := by
  intro n T hTle hsimple hnab hcomm hsup hcard hperm
  have key := hN n (fun i => (T i).map φ.symm.toMonoidHom) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact key
  · intro i x hx
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hTle i ht
    simpa using hy
  · intro i
    exact (Subgroup.equivMapOfInjective (T i) φ.symm.toMonoidHom φ.symm.injective).symm.isSimpleGroup
  · intro i hc
    apply hnab i
    refine isMulCommutative_iff.2 fun a b => Subtype.ext ?_
    have h1 : φ.symm a.1 ∈ (T i).map φ.symm.toMonoidHom := ⟨a.1, a.2, rfl⟩
    have h2 : φ.symm b.1 ∈ (T i).map φ.symm.toMonoidHom := ⟨b.1, b.2, rfl⟩
    have := setLike_mul_comm h1 h2
    have := congrArg φ this
    simpa using this
  · intro i j hij a ha b hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    have := hcomm i j hij a ha b hb
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_mul, ← map_mul, this]
  · rw [← Subgroup.map_iSup, hsup, Subgroup.map_map]
    ext x
    simp [Subgroup.mem_map]
  · rw [← natCard_map_equiv N φ, hcard]
    exact Finset.prod_congr rfl fun i _ => (natCard_map_equiv (T i) φ.symm).symm
  · intro x i
    obtain ⟨j, hj⟩ := hperm (φ x) i
    refine ⟨j, ?_⟩
    rw [Subgroup.map_map, ← hj, Subgroup.map_map]
    congr 1
    ext y
    simp

end

theorem GoodChain.map_equiv {G : Type u} [Group G] {L : Subgroup G} (h : GoodChain G L) :
    ∀ (H : Type u) [Group H] (φ : G ≃* H), GoodChain H (L.map φ.toMonoidHom) := by
  induction h with
  | bot G =>
    intro H _ φ
    rw [Subgroup.map_bot]
    exact GoodChain.bot H
  | step G L N hne hNL hmin hgood _ ih =>
    intro H _ φ
    haveI : Finite H := Finite.of_equiv G φ.toEquiv
    haveI : (N.map φ.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ φ.surjective
    have hq := ih (H ⧸ N.map φ.toMonoidHom)
      (QuotientGroup.congr N (N.map φ.toMonoidHom) φ rfl)
    refine GoodChain.step H (L.map φ.toMonoidHom) (N.map φ.toMonoidHom) ?_
      (Subgroup.map_mono hNL) ?_ ?_ ?_
    · intro h0
      apply hne
      rw [Subgroup.map_eq_bot_iff, (MonoidHom.ker_eq_bot_iff _).2 φ.injective] at h0
      exact le_bot_iff.1 h0
    · intro M hM hMN
      have h1 : M.comap φ.toMonoidHom ≤ N := by
        intro x hx
        obtain ⟨y, hy, hyx⟩ := hMN hx
        have : y = x := φ.injective hyx
        exact this ▸ hy
      have hn : (M.comap φ.toMonoidHom).Normal := Subgroup.Normal.comap hM _
      rcases hmin _ hn h1 with h | h
      · left
        rw [← Subgroup.map_comap_eq_self_of_surjective (f := φ.toMonoidHom) φ.surjective M, h, Subgroup.map_bot]
      · right
        rw [← Subgroup.map_comap_eq_self_of_surjective (f := φ.toMonoidHom) φ.surjective M, h]
    · rcases hgood with h | h
      · left; infer_instance
      · right; exact h.map φ
    · convert hq using 1
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1

end NikolovSegal.RelComm
