module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreSectionsAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionMultAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CartierRestrictionDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionFormula
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Bridge
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection

set_option maxSynthPendingDepth 3

/-!
# `cartier_restriction` (book 6.4.12) from three proved nodes

Let `σ` be a global section of an invertible `N`, with zero scheme `V(σ)` (an effective Cartier
divisor, `Stacks.Chow.zeroSchemeOfSection`).  For `Z = closure {z}` of height `s + 1` not contained
in `V(σ)`:

* `restriction_formula` (RA, proved intersection theory): `(N · L^s · Z) =
  Σ_{w ∈ components of Z ∩ V(σ)} length(𝒪_{Z,w}/σ) · deg_L w`
  (Fulton 2.5 / Stacks 02TB with `Stacks.Chow.gysinHomomorphismOfInvertible_cycleAssociatedToClosedSubscheme`,
  plus the compatibility `intersectionNumber ↔ Gysin`);
* `exists_fibre_sections` (RB, proved): the `ℚ`-Cartier fibre divisors give sections `σ_D` of
  invertible sheaves `N_D` with `V(σ_D) = m_D · D` (as a divisor, for almost all `D`: the fibre
  divisor is `D` with multiplicity one, `D` is the whole fibre);
* `fibre_restriction_mult` (RC, proved): for almost all `D` the multiplicity of `Z ∩ V(σ_D)` along
  each component is `m_D` (the pencil is Cartier off its base locus, `Z` meets the base locus in
  codimension `≥ 2`, and the generic fibre of the dominant map `Z ⇢ C'` is reduced in char 0).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.CR

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- (RA, proved) The restriction formula for the Cartier divisor of a section. -/
theorem restriction_formula (N : InvMod X) (σ : Γ(N.M, ⊤)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : ℕ) (z : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzσ : z ∉ ((Stacks.Chow.zeroSchemeOfSection X N.M σ).support : Set X)) :
    (mixedDeg k f N.M L z s : ℝ) =
      ∑ᶠ w ∈ interCompsI (Stacks.Chow.zeroSchemeOfSection X N.M σ) z,
        ((restrLen (Stacks.Chow.zeroSchemeOfSection X N.M σ)
          (Stacks.Chow.integralComponentAt z) w).toNat : ℝ) * (cycleDegree k f L w : ℝ) :=
  Rf.restriction_formula' (k := k) (f := f) N.M σ z L s hz hzσ

/-- The section `σ` of `N` cuts out `m · D` at the members of `D`: its zero scheme has support
`tSupp D` and vanishes to order `m` along each component of `D`. -/
def FibreSection (D : Set (CodimOne X)) (N : InvMod X) (σ : Γ(N.M, ⊤)) (m : ℕ) : Prop :=
  ((Stacks.Chow.zeroSchemeOfSection X N.M σ).support : Set X) = tSupp D ∧
    ∀ y ∈ D, Module.length (X.presheaf.stalk y.1) (X.presheaf.stalk y.1 ⧸
      IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X N.M σ) y.1) = (m : ℕ∞)

/-- (RB, proved) Sections of invertible sheaves cutting out `m_D · D`, for almost all `D`. -/
theorem exists_fibre_sections (hX : NPVar X k f) (𝒟 : Set (Set (CodimOne X)))
    (hQ : IsQCartierPencilCof f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B) :
    ∃ (N : 𝒟 → InvMod X) (σ : ∀ D : 𝒟, Γ((N D).M, ⊤)) (m : 𝒟 → ℕ), (∀ D, 0 < m D) ∧
      ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex → FibreSection D.1 (N D) (σ D) (m D) :=
  FS.exists_fibre_sections_aux hX 𝒟 hQ B hB

/-- (RC, proved) For almost all `D`, `Z ∩ V(σ_D)` has multiplicity `m_D` along each of its
components (`Z ∩ D` reduced and `D` Cartier off the base locus). -/
theorem fibre_restriction_mult (hX : NPVar X k f) (𝒟 : Set (Set (CodimOne X)))
    (hQ : IsQCartierPencilCof f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B)
    (N : 𝒟 → InvMod X) (σ : ∀ D : 𝒟, Γ((N D).M, ⊤)) (m : 𝒟 → ℕ)
    (Ex0 : Set 𝒟) (hEx0 : Ex0.Finite) (hFS : ∀ D : 𝒟, D ∉ Ex0 → FibreSection D.1 (N D) (σ D) (m D))
    (s : ℕ) (z : X) (hz : height z = ((s + 1 : ℕ) : ℕ∞)) (hGP : InGeneralPosition 𝒟 B z) :
    ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex → ∀ w ∈ interComps D.1 z,
      restrLen (Stacks.Chow.zeroSchemeOfSection X (N D).M (σ D))
        (Stacks.Chow.integralComponentAt z) w = (m D : ℕ∞) :=
  RM.fibre_restriction_mult_aux hX 𝒟 hQ B hB N σ m Ex0 hEx0 hFS s z hz hGP

theorem mul_finsum_mem_real' {ι : Type*} (S : Set ι) (a : ι → ℝ) (c : ℝ) :
    c * ∑ᶠ w ∈ S, a w = ∑ᶠ w ∈ S, c * a w := by
  show c * (∑ᶠ w, ∑ᶠ (_ : w ∈ S), a w) = ∑ᶠ w, ∑ᶠ (_ : w ∈ S), c * a w
  rw [mul_finsum]
  refine finsum_congr fun w => ?_
  by_cases h : w ∈ S <;> simp [h]

/-- `cartier_restriction` from the nodes. -/
theorem cartier_restriction_of_nodes (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) :
    ∃ (N : 𝒟 → InvMod X) (m : 𝒟 → ℕ), (∀ D, 0 < m D) ∧
      ∀ (s : ℕ) (z : X), height z = ((s + 1 : ℕ) : ℕ∞) → InGeneralPosition 𝒟 B z →
        ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex →
          (m D : ℝ) * Phi k f L D.1 z = (mixedDeg k f (N D).M L z s : ℝ) := by
  obtain ⟨N, σ, m, hm, Ex0, hEx0, hFS⟩ := exists_fibre_sections hX 𝒟 hQ B hB
  refine ⟨N, m, hm, fun s z hz hGP => ?_⟩
  obtain ⟨Ex, hEx, hmult⟩ := fibre_restriction_mult hX 𝒟 hQ B hB N σ m Ex0 hEx0 hFS s z hz hGP
  refine ⟨Ex0 ∪ Ex, hEx0.union hEx, fun D hD => ?_⟩
  simp only [Set.mem_union, not_or] at hD
  obtain ⟨hD0, hD1⟩ := hD
  obtain ⟨hsupp, -⟩ := hFS D hD0
  have hzσ : z ∉ ((Stacks.Chow.zeroSchemeOfSection X (N D).M (σ D)).support : Set X) := by
    rw [hsupp]
    exact hGP.1 (by rw [hz]; exact_mod_cast Nat.succ_pos s) D.1 D.2
  rw [restriction_formula (N D) (σ D) L s z hz hzσ,
    ← interComps_eq_interCompsI D.1 _ hsupp z]
  unfold Phi
  rw [mul_finsum_mem_real']
  refine finsum_mem_congr rfl fun w hw => ?_
  rw [hmult D hD1 w hw]
  simp

end KLOS.Lift6410.CR

end
