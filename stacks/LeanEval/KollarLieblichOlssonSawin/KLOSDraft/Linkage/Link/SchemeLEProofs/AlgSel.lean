module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Group

set_option maxSynthPendingDepth 3

/-!
# Choosing a unit with no power in `K · Γ` (book 8.8.2, Case A / Case B, group theory)
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace KLOS.Link.SLE

theorem fg_subgroupOf {Q : Type*} [CommGroup Q] (R M : Subgroup Q) (hR : R.FG) (hRM : R ≤ M) :
    (R.subgroupOf M).FG := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.1 hR
  have hSM : ∀ s ∈ S, s ∈ M := fun s hs => hRM (hS ▸ Subgroup.subset_closure hs)
  refine Subgroup.isMulFG_iff.2 ⟨S.attach.image (fun s => (⟨s.1, hSM s.1 s.2⟩ : M)), ?_⟩
  apply le_antisymm
  · rw [Finset.coe_image, Subgroup.closure_le]
    rintro _ ⟨s, -, rfl⟩
    show s.1 ∈ R
    rw [← hS]; exact Subgroup.subset_closure s.2
  · intro x hx
    have hx' : x.1 ∈ Subgroup.closure (S : Set Q) := hS ▸ hx
    have key : ∀ y ∈ Subgroup.closure (S : Set Q), ∃ hy : y ∈ M,
        (⟨y, hy⟩ : M) ∈ Subgroup.closure ((S.attach.image
          (fun s => (⟨s.1, hSM s.1 s.2⟩ : M)) : Finset M) : Set M) := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem x hx =>
        exact ⟨hSM x hx, Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image.2
          ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))⟩
      | one => exact ⟨one_mem _, one_mem _⟩
      | mul a b _ _ ha hb =>
        obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
        exact ⟨mul_mem ha1 hb1, mul_mem ha2 hb2⟩
      | inv a _ ha =>
        obtain ⟨ha1, ha2⟩ := ha
        exact ⟨inv_mem ha1, inv_mem ha2⟩
    obtain ⟨hy, hy2⟩ := key x.1 hx'
    exact hy2

/-- If `N ∩ K = 1`, `N` has infinite `ℚ`-rank and `Γ` is finitely generated, some `n ∈ N` has no
positive power in `K · Γ`. -/
theorem exists_n_not_pow_mem {G : Type*} [CommGroup G] (N K Γ : Subgroup G) (hΓ : Γ.FG)
    (hNK : N ⊓ K = ⊥) (hN : ¬ QRankFinite N) :
    ∃ n ∈ N, ∀ j : ℕ, 0 < j → n ^ j ∉ K ⊔ Γ := by
  classical
  by_contra hcon
  push Not at hcon
  apply hN
  let q : G →* G ⧸ K := QuotientGroup.mk' K
  let R : Subgroup (G ⧸ K) := Γ.map q
  let M : Subgroup (G ⧸ K) := N.map q
  have hRfg : R.FG := by
    obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.1 hΓ
    exact Subgroup.isMulFG_iff.2 ⟨S.image q, by rw [Finset.coe_image, ← MonoidHom.map_closure, hS]⟩
  have hRQ : R ≤ M ⊔ R := le_sup_right
  have hQ : QRankFinite (M ⊔ R : Subgroup (G ⧸ K)) := by
    refine LP.qRankFinite_of_torsion_quot (R.subgroupOf (M ⊔ R)) (fg_subgroupOf R _ hRfg hRQ) ?_
    rintro ⟨x, hx⟩
    obtain ⟨m, hm, r, hr, rfl⟩ := Subgroup.mem_sup.1 hx
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.1 hm
    obtain ⟨j, hj, hjmem⟩ := hcon n hn
    obtain ⟨κ, hκ, γ, hγ, hκγ⟩ := Subgroup.mem_sup.1 hjmem
    refine ⟨j, hj, ?_⟩
    show (⟨q n * r, hx⟩ : (M ⊔ R : Subgroup (G ⧸ K))) ^ j ∈ R.subgroupOf (M ⊔ R)
    rw [Subgroup.mem_subgroupOf]
    show (q n * r) ^ j ∈ R
    rw [mul_pow, ← map_pow, ← hκγ, map_mul]
    have : q κ = 1 := (QuotientGroup.eq_one_iff κ).2 hκ
    rw [this, one_mul]
    exact mul_mem (Subgroup.mem_map_of_mem q hγ) (pow_mem hr j)
  let ψ : N →* (M ⊔ R : Subgroup (G ⧸ K)) :=
    { toFun := fun n => ⟨q n, (le_sup_left : M ≤ M ⊔ R) (Subgroup.mem_map_of_mem q n.2)⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp }
  refine QR.finite_of_injective_group ψ ?_ hQ
  intro a b hab
  have h1 : q a = q b := congrArg Subtype.val hab
  have h2 : (a : G)⁻¹ * b ∈ K := by
    have := (QuotientGroup.eq (a := (a : G)) (b := (b : G))).1 h1
    exact this
  have h3 : (a : G)⁻¹ * b ∈ N ⊓ K := ⟨N.mul_mem (N.inv_mem a.2) b.2, h2⟩
  rw [hNK, Subgroup.mem_bot] at h3
  exact Subtype.ext (inv_mul_eq_one.1 h3)

end KLOS.Link.SLE

end
