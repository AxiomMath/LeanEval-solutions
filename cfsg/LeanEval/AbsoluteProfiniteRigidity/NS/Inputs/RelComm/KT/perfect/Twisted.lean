module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QSS
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedAbs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedAux

/-! # Perfect case: the image of a dense set under the derivative has size `≥ l^{-4/5}|N|`
(NS12 Proposition `thm`(1), §4) -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

/-- **NS12 Proposition `thm`(1)** (with Theorem `T1` = `hT1`), in the group-theoretic form needed
for the Key Theorem.  `N` is a quotient of `S^I` (`QSS.components_data`), `G` acts on `N` by
conjugation (twisted permutation action on the `S`-factors).  If `⟨x⟩N = G` (so `⟨x⟩` is transitive
on the components) and at least `Dc q / p` of the `x_j` move a proportion `≥ p/q` of the components,
then for `W ⊆ N^L` of density `≥ 1 - δ₀`, the set `{∏ⱼ [aⱼ, xⱼ] : a ∈ W}` has at least
`μ^{-4/5}|N|` elements, `μ` a quasirandomness degree of `N`. -/
theorem twisted_dense (hT1 : KeyThm.TwistedQuasisimple.{u}) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Dc : ℕ, ∀ (G : Type u) [Group G] [Finite G] (N Z : Subgroup G),
      PerfSetup N Z → ∃ μ : ℕ, 2 ≤ μ ∧ IsQuasirandom ↥N μ ∧
      ∀ (L : ℕ) (x : Fin L → G), Subgroup.closure (Set.range x) ⊔ N = ⊤ →
      ∀ (J : Finset (Fin L)) (p q : ℕ), 0 < p → 0 < q →
        (∀ j ∈ J, p * ncomp N Z ≤ q * movedComps N Z (x j)) → Dc * q ≤ p * J.card →
        ∀ W : Set (Fin L → N), (1 - δ₀) * (Nat.card N : ℝ) ^ L ≤ Nat.card W →
          (μ : ℝ) ^ (-(4 / 5 : ℝ)) * Nat.card N ≤
            Nat.card ((fun a : Fin L → N => prodFin fun j => pcomm (a j : G) (x j)) '' W) := by
  classical
  obtain ⟨δ₀, hδ, Dc, H⟩ := twisted_dense_abs hT1
  refine ⟨δ₀, hδ, Dc, fun G _ _ N Z hset => ?_⟩
  haveI hNn : N.Normal := hset.qmn.1
  haveI hZn : Z.Normal := hset.zof.1
  have hZN : Z < N := hset.zof.2.1
  have hZc : Z ≤ Subgroup.center G := by
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro g
    have h1 := Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
    rw [hset.central, Subgroup.mem_bot, commutatorElement_def] at h1
    exact (mul_inv_eq_one.mp (by simpa [mul_assoc] using h1)).symm
  have hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N := by
    intro M hM hZM hMN
    rcases hMN.lt_or_eq with h | h
    · left; exact le_antisymm (hset.zof.2.2 M hM h) hZM
    · right; exact h
  obtain ⟨S, _, _, I, _, _, π, e, hSq, hπN, hπs, hg⟩ :=
    components_data_ident N Z hZN hZc hset.perf hmin
  obtain ⟨m, hm2, hmq, Hm⟩ := H S hSq
  let π' : (I → S) →* N := π.codRestrict N hπN
  have hπ's : Function.Surjective π' := fun n => by
    obtain ⟨x, hx⟩ := hπs n n.2
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨m, hm2, isQuasirandom_of_surj_pi hmq π' hπ's, ?_⟩
  intro L x hx J p q hp hq hmv hJ W hW
  choose σ a hσe hσa using fun j => hg (x j)
  -- counting facts
  have hcard : Fintype.card I = ncomp N Z := by
    rw [ncomp, ← Nat.card_congr e, Nat.card_eq_fintype_card]
  have hmoved : ∀ j, (Finset.univ.filter fun s => σ j s ≠ s).card = movedComps N Z (x j) := by
    intro j
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, movedComps]
    refine Nat.card_congr (Equiv.subtypeEquiv e fun s => ?_)
    rw [← hσe j s, ne_eq, ne_eq, Subtype.coe_inj, e.apply_eq_iff_eq]
  have htrans : ∀ s t : I, ∃ g ∈ Subgroup.closure (Set.range σ), g s = t := by
    have key : ∀ g ∈ Subgroup.closure (Set.range x), ∃ τ ∈ Subgroup.closure (Set.range σ),
        ∀ s, (e (τ s)).1 = QSS.Comp.cj g (e s).1 := by
      intro g hg'
      induction hg' using Subgroup.closure_induction with
      | mem g hgm =>
        obtain ⟨j, rfl⟩ := hgm
        exact ⟨σ j, Subgroup.subset_closure ⟨j, rfl⟩, hσe j⟩
      | one => exact ⟨1, one_mem _, fun s => by simp [QSS.Comp.cj_one]⟩
      | mul g h _ _ ih1 ih2 =>
        obtain ⟨τ1, h1, e1⟩ := ih1
        obtain ⟨τ2, h2, e2⟩ := ih2
        exact ⟨τ1 * τ2, mul_mem h1 h2, fun s => by
          rw [Equiv.Perm.mul_apply, e1, e2, QSS.Comp.cj_cj]⟩
      | inv g _ ih =>
        obtain ⟨τ, h, e1⟩ := ih
        refine ⟨τ⁻¹, inv_mem h, fun s => ?_⟩
        have := e1 (τ⁻¹ s)
        rw [show τ (τ⁻¹ s) = s by simp] at this
        rw [this, QSS.Comp.cj_inv_cj]
    intro s t
    obtain ⟨g, hgst⟩ := (e s).2.exists_cj hZN hZc hset.perf hmin (e t).2
    have hg1 : g ∈ Subgroup.closure (Set.range x) ⊔ N := hx ▸ Subgroup.mem_top g
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg1
    obtain ⟨τ, hτ, e1⟩ := key y hy
    refine ⟨τ, hτ, e.injective (Subtype.ext ?_)⟩
    rw [e1, ← hgst, ← QSS.Comp.cj_cj, (e s).2.cj_eq hz]
  have hπderiv : ∀ y : Fin L → I → S, π (twDeriv σ a y) =
      prodFin fun j => pcomm (π (y j)) (x j) := by
    intro y
    simp only [twDeriv, prodFin, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_inv]
    congr 1
    refine congrArg List.ofFn (funext fun j => ?_)
    have := hσa j (y j)
    simp only [pcomm, mul_assoc]
    rw [← mul_assoc (x j)⁻¹, this]
    rfl
  -- the pulled-back set
  let F : (Fin L → I → S) →* (Fin L → N) :=
    MonoidHom.pi fun j => π'.comp (Pi.evalMonoidHom (fun _ : Fin L => I → S) j)
  have hFs : Function.Surjective F := fun b => by
    choose y hy using fun j => hπ's (b j)
    exact ⟨y, funext fun j => hy j⟩
  have hFk := card_preimage_eq F hFs Set.univ
  have hFk' := card_preimage_eq F hFs W
  have hπk := card_preimage_eq π' hπ's Set.univ
  simp only [Set.preimage_univ, Nat.card_univ] at hFk hπk
  have hAc : (Nat.card (Fin L → I → S) : ℝ) = (Nat.card N : ℝ) ^ L * Nat.card F.ker := by
    have : Nat.card (Fin L → N) = Nat.card N ^ L := by rw [Nat.card_fun]; simp
    rw [hFk, this]; push_cast; ring
  have hW' : (1 - δ₀) * (Nat.card (Fin L → I → S) : ℝ) ≤ Nat.card (F ⁻¹' W) := by
    rw [hFk', hAc]; push_cast
    calc (1 - δ₀) * ((Nat.card N : ℝ) ^ L * Nat.card F.ker)
        = ((1 - δ₀) * (Nat.card N : ℝ) ^ L) * Nat.card F.ker := by ring
      _ ≤ Nat.card W * Nat.card F.ker :=
        mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _)
  have h3 : 3 ≤ Fintype.card I := by rw [hcard]; exact hset.three
  have hmv' : ∀ j ∈ J, p * Fintype.card I ≤
      q * (Finset.univ.filter fun s => σ j s ≠ s).card := by
    intro j hj; rw [hcard, hmoved]; exact hmv j hj
  have H1 := Hm I h3 L σ a htrans J p q hp hq hmv' hJ (F ⁻¹' W) hW'
  set Y := (fun a : Fin L → N => prodFin fun j => pcomm (a j : G) (x j)) '' W with hY
  let Y' : Set N := {n | (n : G) ∈ Y}
  have hsub : twDeriv σ a '' (F ⁻¹' W) ⊆ π' ⁻¹' Y' := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨F y, hy, ?_⟩
    exact (hπderiv y).symm
  have hYeq : Y = Subtype.val '' Y' := by
    ext g
    constructor
    · rintro hg
      obtain ⟨a, ha, rfl⟩ := hg
      obtain ⟨y, rfl⟩ := hFs a
      have hm : π (twDeriv σ a y) ∈ N := hπN _
      refine ⟨⟨_, hm⟩, ?_, hπderiv y⟩
      show _ ∈ Y
      exact ⟨F y, ha, (hπderiv y).symm⟩
    · rintro ⟨n, hn, rfl⟩
      exact hn
  have hYc : Nat.card Y = Nat.card Y' := by
    rw [hYeq]; exact Nat.card_image_of_injective Subtype.val_injective _
  have hle : Nat.card (twDeriv σ a '' (F ⁻¹' W)) ≤ Nat.card Y' * Nat.card π'.ker := by
    rw [← card_preimage_eq π' hπ's Y']
    exact Nat.card_mono (Set.toFinite _) hsub
  have hkpos : 0 < (Nat.card π'.ker : ℝ) := by exact_mod_cast Nat.card_pos
  have hmpos : (0 : ℝ) ≤ (m : ℝ) ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hI : (Nat.card (I → S) : ℝ) = Nat.card N * Nat.card π'.ker := by exact_mod_cast hπk
  rw [hI] at H1
  have H2 : (Nat.card (twDeriv σ a '' (F ⁻¹' W)) : ℝ) ≤ Nat.card Y' * Nat.card π'.ker := by
    exact_mod_cast hle
  rw [hYc]
  by_contra hcon
  push Not at hcon
  have := mul_lt_mul_of_pos_right hcon hkpos
  linarith

end NikolovSegal.RelComm
