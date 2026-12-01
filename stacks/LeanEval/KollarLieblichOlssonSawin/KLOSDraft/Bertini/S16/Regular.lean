module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Reg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.Induction
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Bertini for regularity

Section 16 of the Bertini chain: for `X` proper over `k` and `L` ample, a closed subscheme `W`, and
`n ≫ 0`, a general section `s` of `vanishingSections k f W L n` has the property that at every
point `w ∈ W` which is minimal in the support of `W`, if `X` and `W` are regular there then so is
the zero scheme of `s`.  Also records that regularity of the stalk of a closed subscheme is
equivalent to regularity of the corresponding quotient of the stalk of `X`.

## Main results
* `KLOS.Bertini.S16.stalk_equiv_quotient` : the stalk of a closed subscheme is the quotient of the
  stalk of `X` by the stalk of the ideal sheaf.
* `KLOS.Bertini.S16.isRegular_of_quotient`, `regular_quotient_of_isRegular` : regularity transfers
  across this equivalence.
* `KLOS.Bertini.S16.regular_general_at` : the local statement at a point `w ∈ W` and fixed degree.
* `KLOS.Bertini.S16.exists_regular_general` : the eventual-degree version.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.Chow Stacks.Ample KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme IsLocalRing
universe u
namespace KLOS.Bertini.S16

theorem stalk_equiv_quotient {X : Scheme.{u}} (I : X.IdealSheafData) (p : I.subscheme) :
    Nonempty (X.presheaf.stalk (I.subschemeι p) ⧸ IdealSheafData.stalk I (I.subschemeι p) ≃+*
      I.subscheme.presheaf.stalk p) := by
  have hsurj : Function.Surjective (I.subschemeι.stalkMap p).hom :=
    SurjectiveOnStalks.stalkMap_surjective I.subschemeι p
  rw [← Stacks.Chow.ker_stalkMap_subschemeι_eq_stalk]
  exact ⟨RingHom.quotientKerEquivOfSurjective hsurj⟩

theorem isRegular_of_quotient {X : Scheme.{u}} (I : X.IdealSheafData) (p : I.subscheme)
    (h : IsRegularLocalRing (X.presheaf.stalk (I.subschemeι p) ⧸
      IdealSheafData.stalk I (I.subschemeι p))) :
    IsRegularLocalRing (I.subscheme.presheaf.stalk p) :=
  by haveI := h; exact IsRegularLocalRing.of_ringEquiv (stalk_equiv_quotient I p).some

theorem regular_quotient_of_isRegular {X : Scheme.{u}} (I : X.IdealSheafData) (p : I.subscheme)
    (h : IsRegularLocalRing (I.subscheme.presheaf.stalk p)) :
    IsRegularLocalRing (X.presheaf.stalk (I.subschemeι p) ⧸
      IdealSheafData.stalk I (I.subschemeι p)) :=
  by haveI := h; exact IsRegularLocalRing.of_ringEquiv (stalk_equiv_quotient I p).some.symm

theorem isRegular_of_quotient' {X : Scheme.{u}} (I : X.IdealSheafData) (p : I.subscheme) (w : X)
    (hp : I.subschemeι p = w)
    (h : IsRegularLocalRing (X.presheaf.stalk w ⧸ IdealSheafData.stalk I w)) :
    IsRegularLocalRing (I.subscheme.presheaf.stalk p) := by
  subst hp
  exact isRegular_of_quotient I p h

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem regular_general_at (W : X.IdealSheafData) (n : ℤ)
    (hgen : Stacks.AmpleEventualGeneration.IsFinGen
      (Stacks.Algebraization.idealPowerMultiple W 1 (tensorPowModule X L n)).asModules)
    [FiniteDimensional k (vanishingSections k f W L n)] (w : X) (hw : w ∈ W.support) :
    IsGeneral (k := k) (V := vanishingSections k f W L n) (fun s =>
      IsRegularLocalRing (X.presheaf.stalk w) →
      (∀ q : W.subscheme, W.subschemeι q = w → IsRegularLocalRing (W.subscheme.presheaf.stalk q)) →
      ∀ p : (zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme,
        (zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι p = w →
        IsRegularLocalRing
          ((zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme.presheaf.stalk p)) := by
  by_cases hR : IsRegularLocalRing (X.presheaf.stalk w)
  swap
  · exact isGeneral_true _ fun s h => absurd h hR
  by_cases hWq : ∀ q : W.subscheme, W.subschemeι q = w →
      IsRegularLocalRing (W.subscheme.presheaf.stalk q)
  swap
  · exact isGeneral_true _ fun s _ h => absurd h hWq
  haveI := hR
  set M := tensorPowModule X L n with hM
  haveI hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    (inferInstance : IsInvertibleModule X (tensorPowModule X L n))
  obtain ⟨F⟩ := exists_frame M w
  set 𝔞 := IdealSheafData.stalk W w with h𝔞
  have h𝔞m : 𝔞 ≤ maximalIdeal (X.presheaf.stalk w) :=
    (IdealSheafData.stalk_le_maximalIdeal_iff_mem_support W w).2 hw
  have hQ : IsRegularLocalRing (X.presheaf.stalk w ⧸ 𝔞) :=
    regular_quotient_of_isRegular W ⟨w, hw⟩ (hWq ⟨w, hw⟩ rfl)
  have hZW : ∀ s : vanishingSections k f W L n,
      IdealSheafData.stalk (zeroSchemeOfSection X M (sec s)) w ≤ 𝔞 := fun s =>
    IdealSheafData.stalk_mono (zeroScheme_le_of_mem_vanishing f W n
      (s : Stacks.Bertini.globalSections k f (tensorPowModule X L n)) s.2) w
  by_cases h𝔞0 : 𝔞 = ⊥
  · refine isGeneral_true _ fun s _ _ p hp => ?_
    refine isRegular_of_quotient' _ p w hp ?_
    have h0 : IdealSheafData.stalk (zeroSchemeOfSection X M (sec s)) w = ⊥ :=
      le_bot_iff.1 (h𝔞0 ▸ hZW s)
    rw [h0]
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot (X.presheaf.stalk w)).symm
  have h𝔞top : 𝔞 ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top h𝔞m
  let m2 : Ideal (X.presheaf.stalk w) := maximalIdeal (X.presheaf.stalk w) ^ 2
  let K : Submodule k (vanishingSections k f W L n) :=
    { carrier := {s | F.coord (sec s) ∈ m2}
      add_mem' := fun {a b} ha hb => by
        show F.coord (sec (a + b)) ∈ m2
        have : sec (a + b) = sec a + sec b := rfl
        rw [this, F.coord_add]
        exact add_mem ha hb
      zero_mem' := by
        show F.coord (sec (0 : vanishingSections k f W L n)) ∈ m2
        have : sec (0 : vanishingSections k f W L n) = 0 := rfl
        rw [this, F.coord_zero]
        exact zero_mem _
      smul_mem' := fun c a ha => by
        show F.coord (sec (c • a)) ∈ m2
        have : sec (c • a) = (show Γ(X, ⊤) from Stacks.Bertini.baseRingHom k f c) • sec a := rfl
        rw [this, F.coord_smul]
        exact Ideal.mul_mem_left _ _ ha }
  have hK : K ≠ ⊤ := by
    intro hK
    apply not_le_sq_of_regular_quotient 𝔞 h𝔞0 h𝔞top hQ
    refine (stalk_le_span_coord_aux W w F (Set.range fun v : vanishingSections k f W L n => sec v)
      ?_ hgen).trans (Ideal.span_le.2 ?_)
    · intro t
      exact ⟨⟨_, (mem_vanishingSections_iff k f W L n _).2
        (restrictionMap_app_ιModules_eq_zero W (tensorPowModule X L n) t)⟩, rfl⟩
    · rintro - ⟨-, ⟨v, rfl⟩, rfl⟩
      have : v ∈ K := hK ▸ Submodule.mem_top
      exact this
  refine (isGeneral_notMem_of_ne_top K hK).mono fun s hs _ _ p hp => ?_
  refine isRegular_of_quotient' _ p w hp ?_
  rw [F.stalk_zeroScheme (sec s)]
  have hcm : F.coord (sec s) ∈ maximalIdeal (X.presheaf.stalk w) := by
    refine h𝔞m (hZW s ?_)
    rw [F.stalk_zeroScheme (sec s)]
    exact Ideal.subset_span rfl
  exact (quotient_isRegularLocalRing _ _ hcm hs).1

theorem exists_regular_general [IsProper f] (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      IsGeneral (k := k) (V := vanishingSections k f W L n)
        (fun s => ∀ w : X, w ∈ W.support →
          (∀ w' ∈ (W.support : Set X), w ∈ closure {w'} → w' = w) →
          IsRegularLocalRing (X.presheaf.stalk w) →
          (∀ q : W.subscheme, W.subschemeι q = w → IsRegularLocalRing (W.subscheme.presheaf.stalk q)) →
          ∀ p : (zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme,
            (zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι p = w →
            IsRegularLocalRing
              ((zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme.presheaf.stalk p)) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := {}
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  obtain ⟨n₀, hn₀⟩ := exists_isFinGen_idealPowerMultiple_tensorPowModule W L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL)
  refine ⟨n₀, fun n hn _ => ?_⟩
  have hfin := finite_maximal_points (X := X) (W.support : Set X) W.support.isClosed
  haveI : Finite {w : X | w ∈ (W.support : Set X) ∧ ∀ w' ∈ (W.support : Set X), w ∈ closure {w'} → w' = w} :=
    hfin.to_subtype
  exact (IsGeneral.forall_finite (fun w : {w : X | w ∈ (W.support : Set X) ∧
      ∀ w' ∈ (W.support : Set X), w ∈ closure {w'} → w' = w} =>
    regular_general_at f W n (hn₀ n hn) w.1 w.2.1)).mono
    fun s hs w hw hmax hR hWq p hp => hs ⟨w, hw, hmax⟩ hR hWq p hp

end KLOS.Bertini.S16
end
