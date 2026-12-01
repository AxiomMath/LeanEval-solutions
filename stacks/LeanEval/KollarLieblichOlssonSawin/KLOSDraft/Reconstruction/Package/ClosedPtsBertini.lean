module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Assembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsVanish
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsSep
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSystemFiniteness
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsBertiniStacks
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsZeroIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsOffPoint

set_option maxSynthPendingDepth 3

/-!
# Geometric inputs for the `closedPts` field (N4.2.4): Stacks 0FD5 and Bertini on `X ∖ {z}`

Both statements are for the sheaf models `hmodel m` of `𝒪(mD)` and `V_m = Mo.vanishAt z`, the
sections vanishing at the closed point `z`.

* `exists_sep`: Stacks 0FD5 (`Stacks.SectionsVanishingOnSubscheme.exists_bound_generatesOffSupport_
  and_isImmersion`) for the ample `𝒪(D)` and the reduced point `z`, transported along
  `𝒪(mD) ≅ 𝒪(D)^{⊗ m}`: for `m ≫ 0`, the sections in `V_m` have base locus exactly `{z}`.
* `exists_open_reduced_vanishing`: Bertini (`KLOS.bertini_geometricallyReduced`, EF-13) applied to
  `X ∖ {z}`, the immersion `X ∖ {z} → ℙ(V_m)` of 0FD5, and the basis of `V_m`; the hyperplane section
  of `X ∖ {z}` is geometrically reduced, and then `Z(f)` itself is geometrically reduced because it
  is a Cartier divisor in the normal (so `S₂`) scheme `X`, hence `S₁` (no embedded point at `z`), and
  generically geometrically reduced (EF-11; `dim X ≥ 2` so `z` is not a component of `Z(f)`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.SectionsVanishingOnSubscheme
  KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {D : Div X}

section Sub

variable [IsNormal X] [Stacks.Ample.IsInvertibleModule X (OD D)] (hD : D.IsLocPrincipal)
  (hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D)) (z : X) (hz : IsClosed ({z} : Set X))

/-- The codimension-one points all lie off a closed point, when `dim X ≥ 2`. -/
theorem coheight_ne_one_of_isClosed (S : KStr X κ) (hdim : 2 ≤ topologicalKrullDim X) (z : X)
    (hz : IsClosed ({z} : Set X)) : Order.coheight z ≠ 1 := fun h => by
  have h1 := dim_closure_codimOne S ⟨z, h⟩
  have hle : topologicalKrullDim (closure ({z} : Set X)) ≤ 0 := by
    rw [hz.closure_eq]; exact topologicalKrullDim_zero_of_discreteTopology _
  have h2 : topologicalKrullDim X ≤ 0 + 1 := h1 ▸ add_le_add_left hle 1
  have h3 := hdim.trans h2
  norm_num at h3

/-- The `S₁` step at `z` for the model `M_m` of `𝒪(mD)`: if the zero scheme of `v ∈ V_m` on `X ∖ {z}`
is geometrically reduced, then the zero scheme of the corresponding section of the model is
geometrically reduced on `X` (through the chart criterion `ClosedPtsOffPoint`). -/
theorem geometricallyReduced_of_offPoint [CharZero κ] (hc : IsConstantField X κ)
    (hA : IsBasisAmple X D) (hdim : 2 ≤ topologicalKrullDim X)
    (m : ℕ) (hm : 1 ≤ m)
    (v : Stacks.SectionsVanishingOnSubscheme.vanishingSections κ S.g (ptIdeal z hz) (OD D) (m : ℤ))
    (hv : v ≠ 0)
    (hred : GeometricallyReduced
      ((zeroScheme (openComplement (ptIdeal z hz)).toScheme
        (Stacks.SectionsVanishingOnSubscheme.restrictedPow (ptIdeal z hz) (L := OD D) (m := (m : ℤ)))
        (Stacks.SectionsVanishingOnSubscheme.restrictSection (ptIdeal z hz)
          (Stacks.SectionsVanishingOnSubscheme.vanishingFamily κ S.g (ptIdeal z hz) (OD D) m v))).subschemeι ≫
        (openComplement (ptIdeal z hz)).ι ≫ S.g)) :
    GeometricallyReduced ((hmodel m hm).toSheafModel.zeroToSpec (theta hD hmodel z hz m hm v)) := by
  haveI : PerfectField κ := PerfectField.ofCharZero
  have hf : theta hD hmodel z hz m hm v ≠ 0 := fun h =>
    hv (theta_injective hD hmodel m hm (h.trans (map_zero _).symm))
  have hredR := (geometricallyReduced_iff_isReduced _).1 hred
  have hpb := Stacks.Divisors.zeroScheme_pullback (openComplement (ptIdeal z hz)).ι
    (Stacks.Ample.tensorPowModule X (OD D) (m : ℤ))
    (Stacks.SectionsVanishingOnSubscheme.vanishingFamily κ S.g (ptIdeal z hz) (OD D) m v)
  have h := zeroScheme_iso (modelIso hD hmodel m hm)
    (Stacks.SectionsVanishingOnSubscheme.vanishingFamily κ S.g (ptIdeal z hz) (OD D) m v)
  have h2 : zeroScheme X (hmodel m hm).toSheafModel.M ((hmodel m hm).toSheafModel.e
      (theta hD hmodel z hz m hm v)) = zeroScheme X (Stacks.Ample.tensorPowModule X (OD D) (m : ℤ))
      (Stacks.SectionsVanishingOnSubscheme.vanishingFamily κ S.g (ptIdeal z hz) (OD D) m v) := by
    rw [e_theta]; exact h
  refine (hmodel m hm).toSheafModel.geometricallyReduced_zeroToSpec_of_comap hc (hA.smul hm) hf
    (openComplement (ptIdeal z hz)).ι ?_ ?_
  · intro x hx
    have hx' : x ∈ ((ptIdeal z hz).support : Set X) := by
      by_contra hxs
      exact hx (by simpa using hxs)
    rw [coe_support_ptIdeal] at hx'
    rw [show x = z from hx']
    exact coheight_ne_one_of_isClosed S hdim z hz
  · rw [h2, ← hpb]
    exact hredR

/-- Bertini (EF-13) for `X ∖ {z}` and the linear system `V_m` of Stacks 0FD5, plus the `S₁` argument
at `z`: for `m ≫ 0` the geometrically reduced members `theta v` contain a nonempty Zariski-open subset
of `V_m`. -/
theorem exists_open_reduced_theta [CharZero κ] (hc : IsConstantField X κ) (hA : IsBasisAmple X D)
    (hdim : 2 ≤ topologicalKrullDim X) :
    ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : 1 ≤ m), m₀ ≤ m →
      ∃ O : Set (Stacks.SectionsVanishingOnSubscheme.vanishingSections κ S.g (ptIdeal z hz)
          (OD D) (m : ℤ)),
        IsZariskiOpen (k := κ) O ∧ O.Nonempty ∧
          ∀ v ∈ O, (hmodel m hm).toSheafModel.IsReducedMember (theta hD hmodel z hz m hm v) := by
  haveI : Infinite κ := Infinite.of_injective (Nat.cast : ℕ → κ) Nat.cast_injective
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI : GeometricallyReduced S.g := S.geometricallyReduced
  obtain ⟨m₁, h₁⟩ := exists_theta_nonvanishing (hD := hD) (hmodel := hmodel) (z := z) (hz := hz)
  obtain ⟨n₀, hn₀⟩ := exists_open_geometricallyReduced_offSupport κ S.g (ptIdeal z hz) (OD D)
    (isAmple_OD hD hmodel)
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ z := by
    by_contra hcon
    push Not at hcon
    haveI : Subsingleton X := ⟨fun a b => (hcon a).trans (hcon b).symm⟩
    have h0 : topologicalKrullDim X ≤ 0 := topologicalKrullDim_zero_of_discreteTopology X
    exact absurd (hdim.trans h0) (by norm_num)
  refine ⟨max m₁ n₀.toNat, fun m hm hmn => ?_⟩
  obtain ⟨v₀, hv₀⟩ := h₁ m hm (le_trans (le_max_left _ _) hmn) x hx
  have hv₀0 : v₀ ≠ 0 := by
    rintro rfl
    exact hv₀ (by simpa using Submodule.zero_mem _)
  haveI : FiniteDimensional κ (Stacks.Bertini.globalSections κ S.g
      (Stacks.Ample.tensorPowModule X (OD D) (m : ℤ))) := inferInstance
  obtain ⟨N, hN⟩ : ∃ N, Module.finrank κ (Stacks.SectionsVanishingOnSubscheme.vanishingSections κ
      S.g (ptIdeal z hz) (OD D) (m : ℤ)) = N + 1 := by
    have : 0 < Module.finrank κ (Stacks.SectionsVanishingOnSubscheme.vanishingSections κ S.g
        (ptIdeal z hz) (OD D) (m : ℤ)) := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v₀, hv₀0⟩
    exact ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
  let b := Module.finBasisOfFinrankEq κ _ hN
  obtain ⟨U, hU, hUne, hUp⟩ := hn₀ (m : ℤ) (by omega) b
  refine ⟨U, hU, hUne, fun v hv => ?_⟩
  obtain ⟨hv0, hred⟩ := hUp v hv
  refine ⟨?_, geometricallyReduced_of_offPoint hD hmodel z hz hc hA hdim m hm v hv0 hred⟩
  intro h
  exact hv0 (theta_injective hD hmodel m hm (h.trans (map_zero _).symm))

end Sub

end KLOS

end
