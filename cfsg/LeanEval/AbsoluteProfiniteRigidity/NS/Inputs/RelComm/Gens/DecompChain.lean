module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.ChainEquiv

/-! # GENS: chief series inside `G`, and their conversion to `GoodChain`

`GCh B L` says that `L/B` has a `G`-chief series (read from the bottom, over `B`) all of whose
factors are abelian or not bad (in `G/B`). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

/-- `L/B` has a chief series of `G` with good factors, expressed inside `G`. -/
inductive GCh {G : Type u} [Group G] : Subgroup G → Subgroup G → Prop
  | refl (B : Subgroup G) : GCh B B
  | step (B L N : Subgroup G) [B.Normal] [N.Normal] : B < N → N ≤ L →
      (∀ M : Subgroup G, M.Normal → B ≤ M → M ≤ N → M = B ∨ M = N) →
      (IsMulCommutative (N.map (QuotientGroup.mk' B)) ∨ NonabBig (N.map (QuotientGroup.mk' B))) →
      GCh N L → GCh B L

theorem GCh.goodChain {G : Type u} [Group G] [Finite G] {B L : Subgroup G} (h : GCh B L)
    (hB : B.Normal) : GoodChain (G ⧸ B) (L.map (QuotientGroup.mk' B)) := by
  induction h with
  | refl B =>
    have : B.map (QuotientGroup.mk' B) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩; simpa using hx
    rw [this]; exact GoodChain.bot _
  | @step B L N hBn hNn hlt hNL hmin hgood _ ih =>
    haveI := hBn; haveI := hNn
    have hBN : B ≤ N := hlt.le
    have hq := (ih hNn).map_equiv ((G ⧸ B) ⧸ N.map (QuotientGroup.mk' B))
      (QuotientGroup.quotientQuotientEquivQuotient B N hBN).symm
    haveI : (N.map (QuotientGroup.mk' B)).Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective B)
    haveI : Finite (G ⧸ B) := Finite.of_surjective _ (QuotientGroup.mk'_surjective B)
    refine GoodChain.step _ _ (N.map (QuotientGroup.mk' B)) ?_ (Subgroup.map_mono hNL) ?_ hgood ?_
    · intro h0
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h0
      exact (not_le_of_gt hlt) h0
    · intro M hM hMN
      haveI hn : (M.comap (QuotientGroup.mk' B)).Normal := Subgroup.Normal.comap hM _
      have h1 : M.comap (QuotientGroup.mk' B) ≤ N := by
        intro x hx
        have : QuotientGroup.mk' B x ∈ N.map (QuotientGroup.mk' B) := hMN hx
        obtain ⟨y, hy, hyx⟩ := this
        have : y⁻¹ * x ∈ B := by
          rw [← QuotientGroup.eq]; exact hyx
        have := N.mul_mem hy (hBN this)
        simpa using this
      have hBM : B ≤ M.comap (QuotientGroup.mk' B) := by
        intro x hx
        have : QuotientGroup.mk' B x = 1 := (QuotientGroup.eq_one_iff x).2 hx
        rw [Subgroup.mem_comap, this]; exact M.one_mem
      rcases hmin _ hn hBM h1 with h | h
      · left
        rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective B) M, h]
        rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩; simpa using hx
      · right
        rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective B) M, h]
    · convert hq using 1
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1

end NikolovSegal.RelComm
