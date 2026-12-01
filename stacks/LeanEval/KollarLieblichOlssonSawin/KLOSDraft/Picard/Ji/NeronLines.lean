module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.GenericLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Section
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Restrict

set_option maxSynthPendingDepth 3

/-!
# Néron specialisation over an open subset of `ℙᵐ` (Ji, arXiv 2107.12962, Lemma 3.8)

Assembly: `neron_core` (a good rational point exists, by induction on `m`, using the generic line
(leaves A, B) and the sections `Σ_a` (leaf C)), and `neron_specialization_Pn` (a good point in any
nonempty open `W`, by applying `neron_core` to `π⁻¹ W → W`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Ji

variable {k : Type u} [Field k] {U T : Scheme.{u}} {m : ℕ}

theorem isOfFinAddOrder_of_nsmul {G : Type*} [AddGroup G] {x : G} {N : ℕ} (hN : 0 < N)
    (h : IsOfFinAddOrder (N • x)) : IsOfFinAddOrder x := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at h ⊢
  obtain ⟨n, hn, hx⟩ := h
  exact ⟨n * N, Nat.mul_pos hn hN, by rw [mul_smul]; exact hx⟩

/-- The inductive step of `neron_core`. -/
theorem neron_core_step [CharZero k] (hk : Algebra.EssFiniteType ℚ k) {n : ℕ} (hn : 1 ≤ n)
    (IH : ∀ {V Ta : Scheme.{u}} {ja : V ⟶ Pn k n} {πa : Ta ⟶ V}, SettingPn k n V Ta ja πa →
      (∀ x : V.picardGroup, IsOfFinAddOrder x) → ∃ v : RatPt (ja ≫ Pn.toSpec k n),
        SpecKerTorsion πa v.1)
    {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) :
    ∃ u : RatPt (j ≫ Pn.toSpec k (n + 1)), SpecKerTorsion π u.1 := by
  set G := genericLine hk hn h with hG
  -- a good point of the generic line
  obtain ⟨a, ha⟩ : ∃ a : RatPt (G.j1 ≫ P1.toSpec G.K), SpecKerTorsion G.π1 a.1 := by
    have := neron_specialization (U := G.U1) (T := G.T1) (j := G.j1) (π := G.π1) G.essFiniteType
      G.setting
    exact this.nonempty
  obtain ⟨V, Ta, ja, πa, sa, σ, ιa, hS, hPicV, hpb, hcomm, hfib⟩ := exists_section hk hn h a
  obtain ⟨v, hv⟩ := IH hS hPicV
  obtain ⟨u, e, he⟩ := hfib v
  refine ⟨u, fun x hx => ?_⟩
  -- the kernel of `Pic T ⟶ Pic Ta` is torsion
  have hker : ∀ z : T.picardGroup, pullbackPicardHom σ z = 0 → IsOfFinAddOrder z := by
    intro z hz
    have h1 : pullbackPicardHom (fibreι G.π1 a.1) (pullbackPicardHom G.ρ z) = 0 := by
      rw [← pullbackPicardHom_comp_apply, ← hcomm, pullbackPicardHom_comp_apply, hz, map_zero]
    obtain ⟨N, hN, hNz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (ha _ h1)
    refine isOfFinAddOrder_of_nsmul hN (genericLine_ker_torsion hk hn h hPic _ ?_)
    rw [map_nsmul]; exact hNz
  have h2 : pullbackPicardHom (fibreι πa v.1) (pullbackPicardHom σ x) = 0 := by
    rw [← pullbackPicardHom_comp_apply, ← he, pullbackPicardHom_comp_apply, hx, map_zero]
  obtain ⟨N, hN, hNz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hv _ h2)
  refine isOfFinAddOrder_of_nsmul hN (hker _ ?_)
  rw [map_nsmul]; exact hNz

/-- **Core of Néron over `ℙᵐ`**: a good rational point exists. -/
theorem neron_core [CharZero k] (hk : Algebra.EssFiniteType ℚ k) (hm : 1 ≤ m) :
    ∀ {U T : Scheme.{u}} {j : U ⟶ Pn k m} {π : T ⟶ U}, SettingPn k m U T j π →
      (∀ x : U.picardGroup, IsOfFinAddOrder x) →
      ∃ u : RatPt (j ≫ Pn.toSpec k m), SpecKerTorsion π u.1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro U T j π h _
    have h' : Setting k U T j π :=
      ⟨h.isOpenImmersion, h.nonempty, h.notSurjective, h.smooth, h.projective, h.connected⟩
    exact (neron_specialization hk h').nonempty
  | succ n hn ih =>
    intro U T j π h hPic
    exact neron_core_step hk hn (fun h' hP' => ih h' hP') h hPic

/-- **Néron's specialisation theorem over an open of `ℙᵐ`** (torsion-kernel form; Ji Lemma 3.8). -/
theorem neron_specialization_Pn [CharZero k] (hk : Algebra.EssFiniteType ℚ k) (hm : 1 ≤ m)
    {j : U ⟶ Pn k m} {π : T ⟶ U} (h : SettingPn k m U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) (W : U.Opens) [Nonempty W] :
    ∃ u : RatPt (j ≫ Pn.toSpec k m),
      Set.range u.1.base ⊆ (W : Set U) ∧ SpecKerTorsion π u.1 := by
  obtain ⟨hS, hPicW⟩ := h.restrict hPic W
  obtain ⟨u', hu'⟩ := neron_core hk hm hS hPicW
  refine ⟨⟨u'.1 ≫ W.ι, ?_⟩, ?_, ?_⟩
  · have := u'.2
    simpa [Category.assoc] using this
  · rintro _ ⟨x, rfl⟩
    exact (u'.1.base x).2
  · obtain ⟨e, he⟩ := exists_fibre_restrict_iso π W u'.1
    intro x hx
    have hx' : pullbackPicardHom (fibreι π (u'.1 ≫ W.ι)) x = 0 := hx
    have h1 : pullbackPicardHom (fibreι (π ∣_ W) u'.1) (pullbackPicardHom (π ⁻¹ᵁ W).ι x) = 0 := by
      rw [← pullbackPicardHom_comp_apply, ← he, pullbackPicardHom_comp_apply]
      rw [hx', map_zero]
    obtain ⟨N, hN, hNz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hu' _ h1)
    refine isOfFinAddOrder_of_nsmul hN (pic_restrict_ker_torsion hm h hPic W _ ?_)
    rw [map_nsmul]; exact hNz

end KLOS.Ji

end
