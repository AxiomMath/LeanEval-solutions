module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Radical
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Levi.Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.PSL
public import CFSG.ClassicalGroups.Orthogonal.Eichler

/-!
# The Levi factor has bounded width (node `wOm-levi`)

Let `l = diag(a, h₀, (aᵀ)⁻¹) ∈ L ∩ Ω`.  Write `a = a₀ t`, `t = diag(det a, 1, …, 1)`, `a₀ ∈ SL_m`.
* `d(a₀) ∈ Ω` and is a product of 16 commutators (`sl_isCommProd_sixteen`, `dMat` is a homomorphism);
* `l' = l d(a₀)⁻¹ ∈ Ω ∩ O(W)`, `W` = span of the coordinates `e₁,e₂,e₃,f₁,f₂,f₃, V₀` (`l'` fixes `W^⊥` pointwise).
  **Levi lemma (LV)**: `l'|_W ∈ Ω(W)`: odd characteristic: `Ω = ker(det, spinor norm)` for spaces with three orthogonal hyperbolic
  pairs (`CFSG.ClassicalInvolution.orthogonalGroup_index_four`) and `Φ` is compatible with `⊕ id`
  (`orthogonalGroup_hom_ext`: agree on reflections); characteristic 2: `Ω = {Even (finrank (commSpace g))}`
  (`CFSG.RankThree.OrthogonalInvolutions.omegaGroup`, `omegaGroup_le_orthDerived`).
  Then `Ω(W)` is a finite perfect group (`commutator_elementaryGroup_eq_top`), so `l'|_W` is a product of
  `≤ |Ω(W)| ≤ |K|^{(6+|κ|)²}` commutators of `Ω(W)`, each extending (`exists_extend_of_mem_elementaryGroup_restrict`)
  to a commutator in `Ω`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open Matrix CFSG.Open

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem dMat_mem_OG (M₀ : Matrix κ κ K) (a : GL (Fin m) K) : dMat m κ a ∈ OG m M₀ :=
  (dMat_mem_Lg M₀ a).1.1

/-- The Levi embedding `GL_m → GL(OI m κ)` as a homomorphism. -/
noncomputable def om_dHom (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    GL (Fin m) K →* GL (OI m κ) K :=
  MonoidHom.mk' (dMat m κ) dMat_mul

/-- `d(SL_m) ⊆ Ω`, each element a product of 16 commutators of elements of `Ω`. -/
theorem dMat_isCommProd [Finite K] (M₀ : Matrix κ κ K) (hm : 3 ≤ m) {a : GL (Fin m) K}
    (ha : (a : Matrix (Fin m) (Fin m) K).det = 1) :
    ∃ h : dMat m κ a ∈ OmG m M₀, IsCommProd 16 (⟨dMat m κ a, h⟩ : OmG m M₀) := by
  let f : SpecialLinearGroup (Fin m) K →* GL (OI m κ) K :=
    (om_dHom m κ).comp Matrix.SpecialLinearGroup.toGL
  have hmem : ∀ x : SpecialLinearGroup (Fin m) K, f x ∈ OmG m M₀ := by
    intro x
    obtain ⟨p, q, hpq⟩ := sl_isCommProd_sixteen hm x
    have : f x = prodFin fun k => f (p k) * f (q k) * (f (p k))⁻¹ * (f (q k))⁻¹ := by
      rw [hpq]
      simp [prodFin, map_list_prod, List.map_ofFn, Function.comp_def]
    rw [this]
    unfold prodFin
    refine Subgroup.list_prod_mem _ ?_
    intro y hy
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
    have h1 : ∀ z : SpecialLinearGroup (Fin m) K, f z ∈ OG m M₀ := fun z => dMat_mem_OG M₀ _
    have := Subgroup.commutator_mem_commutator (h1 (p k)) (h1 (q k))
    rwa [commutatorElement_def] at this
  let g : SpecialLinearGroup (Fin m) K →* OmG m M₀ := f.codRestrict _ hmem
  let x : SpecialLinearGroup (Fin m) K := ⟨(a : Matrix (Fin m) (Fin m) K), ha⟩
  have hx : f x = dMat m κ a := by
    show dMat m κ (SpecialLinearGroup.toGL x) = _
    congr 1
    exact Units.ext rfl
  have h : dMat m κ a ∈ OmG m M₀ := hx ▸ hmem x
  refine ⟨h, ?_⟩
  have := (sl_isCommProd_sixteen hm x).map g
  have e : (⟨dMat m κ a, h⟩ : OmG m M₀) = g x := Subtype.ext hx.symm
  rw [e]
  exact this

theorem OG_eq_comap (M₀ : Matrix κ κ K) :
    OG m M₀ = (TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)).comap
      (CFSG.ClassicalGroups.Orthogonal.toLinEquiv (OI m κ) K).toMonoidHom := by
  ext A
  rw [Subgroup.mem_comap, TauCeti.QuadraticMap.mem_orthogonalGroup_iff, mem_OG]
  simp [Qform_apply]

theorem OmG_eq_comap (M₀ : Matrix κ κ K) [Finite K] (hnd : (M₀ + M₀ᵀ).det ≠ 0) (hm : 3 ≤ m) :
    OmG m M₀ = (CFSG.ClassicalGroups.Orthogonal.elementaryGroup (Qform m M₀)).comap
      (CFSG.ClassicalGroups.Orthogonal.toLinEquiv (OI m κ) K).toMonoidHom := by
  have hE := (CFSG.RankThree.Classical.orthDerived_eq_and_le_closure
    (Levi.polarBilin_Qform_nondegenerate M₀ hnd)
    ⟨Levi.Tsub hm, Levi.finrank_Tsub hm, Levi.Tsub_singular hm M₀⟩).1
  set f := CFSG.ClassicalGroups.Orthogonal.toLinEquiv (OI m κ) K
  have key : ∀ H : Subgroup ((OI m κ → K) ≃ₗ[K] (OI m κ → K)),
      H.comap f.toMonoidHom = H.map f.symm.toMonoidHom :=
    fun H => Subgroup.comap_equiv_eq_map_symm f H
  rw [← hE, OmG, OG_eq_comap, key, key, Subgroup.map_commutator]

/-- (node `wOm-levi`, the Levi lemma LV + finite perfect group) -/
theorem om_levi_width [Finite K] (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0) (hκ : Nonempty κ)
    (hm : 3 ≤ m) {l : GL (OI m κ) K} (hl : l ∈ Lg m M₀) (hlΩ : l ∈ OmG m M₀) :
    IsCommProd (16 + Nat.card K ^ ((6 + Fintype.card κ) ^ 2)) (⟨l, hlΩ⟩ : OmG m M₀) := by
  classical
  obtain ⟨a₀, hdet, hfix⟩ := Levi.lg_decomp M₀ hm hl
  obtain ⟨hd, hdc⟩ := dMat_isCommProd M₀ hm (a := a₀) hdet
  set l' : GL (OI m κ) K := (dMat m κ a₀)⁻¹ * l with hl'def
  have hl'Ω : l' ∈ OmG m M₀ := (OmG m M₀).mul_mem ((OmG m M₀).inv_mem hd) hlΩ
  set Q := Qform m M₀ with hQdef
  have hQ : (QuadraticMap.polarBilin Q).Nondegenerate := Levi.polarBilin_Qform_nondegenerate M₀ hnd
  set toL := CFSG.ClassicalGroups.Orthogonal.toLinEquiv (OI m κ) K with htoL
  have hmemE : toL l' ∈ CFSG.ClassicalGroups.Orthogonal.elementaryGroup Q := by
    have := hl'Ω
    rw [OmG_eq_comap M₀ hnd hm] at this
    exact this
  have hfixL : ∀ r ∈ CFSG.LieType.SeitzGeneration.OrthBlk.perp Q (Levi.Usub hm), toL l' r = r := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := Levi.vanish_of_mem_perp hm M₀ hnd hr
    rw [CFSG.ClassicalGroups.Orthogonal.toLinEquiv_apply]
    exact hfix r (h1 0) (h2 0) h3
  have hw := Levi.levi_width hQ (Levi.polarNondegOn_Usub hm M₀ hnd) (Levi.Tsub_le_Usub hm)
    (Levi.finrank_Tsub hm) (Levi.Tsub_singular hm M₀) hmemE hfixL
  let Θ : CFSG.ClassicalGroups.Orthogonal.elementaryGroup Q →* OmG m M₀ :=
    ((toL.symm).toMonoidHom.comp (CFSG.ClassicalGroups.Orthogonal.elementaryGroup Q).subtype).codRestrict
      _ (fun x => by
        rw [OmG_eq_comap M₀ hnd hm, Subgroup.mem_comap]
        change toL (toL.symm (x : _)) ∈ _
        rw [MulEquiv.apply_symm_apply]
        exact x.2)
  have hΘ : Θ ⟨toL l', hmemE⟩ = ⟨l', hl'Ω⟩ := Subtype.ext (by simp [Θ])
  have h1 := IsCommProd.map Θ hw
  rw [hΘ] at h1
  have hfin : Finite ((Levi.Usub (K := K) (κ := κ) hm) ≃ₗ[K] (Levi.Usub (K := K) (κ := κ) hm)) := by
    have : Finite (Levi.Usub (K := K) (κ := κ) hm) := Module.finite_of_finite K
    exact Finite.of_injective (fun g : (Levi.Usub (K := K) (κ := κ) hm) ≃ₗ[K] (Levi.Usub (K := K) (κ := κ) hm) => g.toEquiv)
      (fun g h hgh => LinearEquiv.ext fun x => by simpa using congrArg (fun e => e x) hgh)
  have hN : Nat.card (CFSG.ClassicalGroups.Orthogonal.elementaryGroup
      (Q.comp (Levi.Usub (K := K) (κ := κ) hm).subtype)) ≤
      Nat.card K ^ ((6 + Fintype.card κ) ^ 2) := by
    refine (Subgroup.card_le_card_group _).trans ?_
    refine (Levi.card_linearEquiv_le).trans ?_
    rw [Levi.finrank_Usub hm]
  have h2 := h1.mono hN
  have h3 := hdc.mul h2
  have e : (⟨dMat m κ a₀, hd⟩ * ⟨l', hl'Ω⟩ : OmG m M₀) = ⟨l, hlΩ⟩ :=
    Subtype.ext (by simp [l'])
  rwa [e] at h3

end NikolovSegal.Quasisimple.Width.Om
