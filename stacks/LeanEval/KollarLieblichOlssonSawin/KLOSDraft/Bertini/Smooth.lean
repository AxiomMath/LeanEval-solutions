module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.R1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2

set_option maxSynthPendingDepth 3

/-!
# Bertini for smoothness, normality, `(S₂)` of general complete intersections (book 10.1.2–10.1.5)

Characteristic `0`, base point free systems (book 10.1.2(1)), possibly incomplete and different
for each of the `r` members. `Z` is any closed subscheme of `X` (book 10.1.3: `W_j` locally closed
subvarieties are handled by passing to an open subscheme of `X`). For `r = 1`, `Fin 1`-indexed.

* `bertini_smooth_ci`, `bertini_normal_ci`, `bertini_S2_ci` (10.1.2, 10.1.3): the intersection
  `Z ∩ Z(s₁) ∩ ⋯ ∩ Z(s_r)` is smooth / normal / `(S₂)` for general `(s₁,…,s_r) ∈ ∏ V_i` if `Z` is.
* `bertini_*_ci_off` (10.1.5): ample `L`, `W` closed, sections vanishing on `W` of degree `n_i ≫ 0`
  (the linear systems `|n_i H, LC|` with the local conditions `LC` replaced by "contains `W`"; they are
  base point free off `W`, Stacks 0FD5), conclusions off `W`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f]

/-- **Book 10.1.2 (smooth), 10.1.3**: `X` locally of finite type over `k` of char `0`, `Z ⊆ X`
smooth closed subscheme, `V_i ⊆ Γ(L_i)` base point free. Then `Z ∩ Z(s₁) ∩ ⋯ ∩ Z(s_r)` is smooth
over `k` for general `(s_i)`. (Generic smoothness on the incidence variety, Hartshorne III.10.7.) -/
theorem bertini_smooth_ci {r : ℕ} (L : Fin r → X.Modules) [∀ i, IsInvertibleModule X (L i)]
    (V : ∀ i, LinSys f (L i)) [∀ i, FiniteDimensional k (V i)] (hV : ∀ i, IsBaseFree (V i))
    (Z : X.IdealSheafData) (hZ : Smooth (Z.subschemeι ≫ f)) :
    IsGeneral (k := k) (V := ∀ i, V i)
      (fun s => Smooth ((cut Z L (fun i => sec (s i))).subschemeι ≫ f)) := by
  obtain ⟨F, hF0, hF⟩ := SmoothCI.bertini_smooth_ci_aux f L V hV Z hZ
  exact isGeneral_of_basis (Pi.basis fun i => Module.finBasis k (V i)) _ F hF0
    fun s hs => hF s (by
      have : (fun p : (Σ i : Fin r, Fin (Module.finrank k (V i))) =>
          ((Pi.basis fun i => Module.finBasis k (V i)).repr s) p) =
          SmoothCI.coordsSigma f V s := by
        funext p; simp [SmoothCI.coordsSigma]
      rw [this] at hs
      exact hs)

/-- **Book 10.1.2 (S₂)**: `(S₂)` is inherited by general complete intersections. -/
theorem bertini_S2_ci {r : ℕ} (L : Fin r → X.Modules) [∀ i, IsInvertibleModule X (L i)]
    (V : ∀ i, LinSys f (L i)) [∀ i, FiniteDimensional k (V i)] (hV : ∀ i, IsBaseFree (V i))
    (Z : X.IdealSheafData) (hZ : IsS2 Z.subscheme) :
    IsGeneral (k := k) (V := ∀ i, V i)
      (fun s => IsS2 (cut Z L (fun i => sec (s i))).subscheme) :=
  bertini_prop_ci f SmoothCI.localSchemeProp_isS2 SmoothCI.smoothAscent_isS2
    SmoothCI.genericFibre_isS2 L V hV Z hZ

/-- **Book 10.1.2 (normal)**: normality is inherited by general complete intersections
(Seidenberg's theorem; the zero-dimensional case is reducedness of general sections). -/
theorem bertini_normal_ci {r : ℕ} (L : Fin r → X.Modules) [∀ i, IsInvertibleModule X (L i)]
    (V : ∀ i, LinSys f (L i)) [∀ i, FiniteDimensional k (V i)] (hV : ∀ i, IsBaseFree (V i))
    (Z : X.IdealSheafData) (hZ : IsNormal Z.subscheme) :
    IsGeneral (k := k) (V := ∀ i, V i)
      (fun s => IsNormal (cut Z L (fun i => sec (s i))).subscheme) := by
  haveI : IsLocallyNoetherian Z.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (Z.subschemeι ≫ f)
  have hZ' := (isNormal_iff_isR1_and_isS2 Z.subscheme).1 hZ
  have h1 := bertini_R1_ci f L V hV Z hZ'.1
  have h2 := bertini_S2_ci f L V hV Z hZ'.2
  refine (h1.and h2).mono fun s hs => ?_
  haveI : IsLocallyNoetherian (cut Z L (fun i => sec (s i))).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((cut Z L (fun i => sec (s i))).subschemeι ≫ f)
  exact (isNormal_iff_isR1_and_isS2 _).2 hs



theorem cut_fin_one (Z : X.IdealSheafData) (L : X.Modules) (t : Fin 1 → Γ(L, ⊤)) :
    cut Z (fun _ : Fin 1 => L) t = Z ⊔ zeroSchemeOfSection X L (t 0) := by
  simp [cut]

/-- Single member, smooth (the case `r = 1` of `bertini_smooth_ci`). -/
theorem bertini_smooth {L : X.Modules} [IsInvertibleModule X L] (V : LinSys f L)
    [FiniteDimensional k V] (hV : IsBaseFree V) (Z : X.IdealSheafData)
    (hZ : Smooth (Z.subschemeι ≫ f)) :
    IsGeneral (k := k) (V := V) (fun s => Smooth ((Z ⊔ zeroSchemeOfSection X L (sec s)).subschemeι ≫ f)) := by
  have h := bertini_smooth_ci f (fun _ : Fin 1 => L) (fun _ => V) (fun _ => hV) Z hZ
  have := IsGeneral.of_linearEquiv (k := k) (LinearEquiv.funUnique (Fin 1) k V).symm h
  refine this.mono fun v hv => ?_
  rw [cut_fin_one] at hv
  exact hv

/-- Single member, normal (the case `r = 1` of `bertini_normal_ci`). -/
theorem bertini_normal {L : X.Modules} [IsInvertibleModule X L] (V : LinSys f L)
    [FiniteDimensional k V] (hV : IsBaseFree V) (Z : X.IdealSheafData)
    (hZ : IsNormal Z.subscheme) :
    IsGeneral (k := k) (V := V) (fun s => IsNormal (Z ⊔ zeroSchemeOfSection X L (sec s)).subscheme) := by
  have h := bertini_normal_ci f (fun _ : Fin 1 => L) (fun _ => V) (fun _ => hV) Z hZ
  have := IsGeneral.of_linearEquiv (k := k) (LinearEquiv.funUnique (Fin 1) k V).symm h
  refine this.mono fun v hv => ?_
  rw [cut_fin_one] at hv
  exact hv

end KLOS.Bertini

end
