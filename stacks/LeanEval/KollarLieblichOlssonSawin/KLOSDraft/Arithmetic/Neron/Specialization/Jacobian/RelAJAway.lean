module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Chart

set_option maxSynthPendingDepth 3

/-!
# Ring-theoretic plumbing for `exists_spread_away`

For `s ≠ 0` in `A = k[X]_f` write `s = a / f^n`; then `A' = k[X]_{f a}` is the localization of `A`
at `s` (`IsLocalization.Away s A'` for the algebra structure `g`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k]

theorem exists_away_model {f : k[X]} (hf : f ≠ 0) (s : Localization.Away f) (hs : s ≠ 0) :
    ∃ (a : k[X]) (_ : a ≠ 0) (g : Localization.Away f →+* Localization.Away (f * a)),
      g.comp (algebraMap k[X] (Localization.Away f)) = algebraMap k[X] (Localization.Away (f * a)) ∧
      Function.Injective g ∧ letI := g.toAlgebra; IsLocalization.Away s (Localization.Away (f * a)) := by
  haveI := isDomain_away hf
  obtain ⟨n, a, hn⟩ := IsLocalization.Away.surj f s
  have hfne : algebraMap k[X] (Localization.Away f) f ≠ 0 := fun h =>
    hf ((IsLocalization.injective (Localization.Away f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf))
      (by simpa using h))
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hn
    rcases hn with h | h
    · exact hs h
    · exact hf h.1
  have hfa : f * a ≠ 0 := mul_ne_zero hf ha
  haveI := isDomain_away hfa
  have hfau : IsUnit (algebraMap k[X] (Localization.Away (f * a)) (f * a)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hfau
  have hfu : IsUnit (algebraMap k[X] (Localization.Away (f * a)) f) := isUnit_of_mul_isUnit_left hfau
  have hau : IsUnit (algebraMap k[X] (Localization.Away (f * a)) a) := isUnit_of_mul_isUnit_right hfau
  let g : Localization.Away f →+* Localization.Away (f * a) := IsLocalization.Away.lift f hfu
  have hg : g.comp (algebraMap k[X] (Localization.Away f)) =
      algebraMap k[X] (Localization.Away (f * a)) := IsLocalization.Away.lift_comp f hfu
  have hinj' : Function.Injective (algebraMap k[X] (Localization.Away (f * a))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hfa)
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨m, z, hz⟩ := IsLocalization.Away.surj f y
    have h1 := congrArg g hz
    rw [map_mul, hy, zero_mul] at h1
    have h2 : algebraMap k[X] (Localization.Away (f * a)) z = 0 := by
      rw [← RingHom.congr_fun hg z]; exact h1.symm
    have hz0 : z = 0 := hinj' (by rw [h2, map_zero])
    rw [hz0, map_zero] at hz
    have hu : IsUnit (algebraMap k[X] (Localization.Away f) f ^ m) :=
      (IsLocalization.Away.algebraMap_isUnit f).pow m
    exact (hu.mul_left_eq_zero).1 hz
  refine ⟨a, ha, g, hg, hginj, ?_⟩
  letI := g.toAlgebra
  have hgs : algebraMap (Localization.Away f) (Localization.Away (f * a)) s *
      algebraMap k[X] (Localization.Away (f * a)) f ^ n =
      algebraMap k[X] (Localization.Away (f * a)) a := by
    have := congrArg g hn
    rw [map_mul, map_pow] at this
    rw [← RingHom.congr_fun hg f, ← RingHom.congr_fun hg a]
    exact this
  have hsu : IsUnit (algebraMap (Localization.Away f) (Localization.Away (f * a)) s) := by
    have h1 : IsUnit (algebraMap (Localization.Away f) (Localization.Away (f * a)) s *
        algebraMap k[X] (Localization.Away (f * a)) f ^ n) := hgs ▸ hau
    exact isUnit_of_mul_isUnit_left h1
  have hgf : ∀ x : k[X], g (algebraMap k[X] (Localization.Away f) x) =
      algebraMap k[X] (Localization.Away (f * a)) x := fun x => RingHom.congr_fun hg x
  constructor
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, rfl⟩
    simpa using hsu.pow m
  · intro z
    obtain ⟨m, z0, hz⟩ := IsLocalization.Away.surj (f * a) z
    refine ⟨(IsLocalization.mk' (Localization.Away f) z0
      (⟨f ^ (m + n * m), m + n * m, rfl⟩ : Submonoid.powers f), ⟨s ^ m, m, rfl⟩), ?_⟩
    have hU : IsUnit (algebraMap k[X] (Localization.Away (f * a)) f ^ (m + n * m)) := hfu.pow _
    refine (hU.mul_left_inj).1 ?_
    have hR : algebraMap (Localization.Away f) (Localization.Away (f * a))
        (IsLocalization.mk' (Localization.Away f) z0
          (⟨f ^ (m + n * m), m + n * m, rfl⟩ : Submonoid.powers f)) *
        algebraMap k[X] (Localization.Away (f * a)) f ^ (m + n * m) =
        algebraMap k[X] (Localization.Away (f * a)) z0 := by
      have h1 := IsLocalization.mk'_spec (Localization.Away f) z0
        (⟨f ^ (m + n * m), m + n * m, rfl⟩ : Submonoid.powers f)
      have h2 := congrArg g h1
      rw [map_mul, hgf, hgf] at h2
      rw [map_pow] at h2
      exact h2
    show z * algebraMap (Localization.Away f) (Localization.Away (f * a)) (s ^ m) *
      algebraMap k[X] (Localization.Away (f * a)) f ^ (m + n * m) = _
    rw [hR, map_pow]
    have hz' : z * (algebraMap k[X] (Localization.Away (f * a)) f *
        algebraMap k[X] (Localization.Away (f * a)) a) ^ m =
        algebraMap k[X] (Localization.Away (f * a)) z0 := by
      rw [← map_mul]; exact hz
    rw [← hz', ← hgs]
    ring
  · intro x y hxy
    exact ⟨1, by rw [hginj hxy]⟩

/-- The restriction of a chart `c` along a localization map `g : k[X]_f → k[X]_{f a}`. -/
def Chart.restrict {U : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]} (c : Chart p f)
    (a : k[X]) (g : Localization.Away f →+* Localization.Away (f * a))
    (hg : g.comp (algebraMap k[X] (Localization.Away f)) =
      algebraMap k[X] (Localization.Away (f * a)))
    [Algebra (Localization.Away f) (Localization.Away (f * a))]
    (hal : algebraMap (Localization.Away f) (Localization.Away (f * a)) = g)
    (s : Localization.Away f) [IsLocalization.Away s (Localization.Away (f * a))] :
    Chart p (f * a) where
  ι := Spec.map (CommRingCat.ofHom g) ≫ c.ι
  isOpenImmersion := by
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom g)) := by
      rw [← hal]; exact IsOpenImmersion.of_isLocalization s
    haveI := c.isOpenImmersion
    infer_instance
  comp := by
    rw [Category.assoc, c.comp, ← Spec.map_comp]
    congr 2
    ext x
    have : algebraMap k (Localization.Away (f * a)) x =
        algebraMap k[X] (Localization.Away (f * a)) (algebraMap k k[X] x) :=
      IsScalarTower.algebraMap_apply k k[X] _ x
    have h2 : algebraMap k (Localization.Away f) x =
        algebraMap k[X] (Localization.Away f) (algebraMap k k[X] x) :=
      IsScalarTower.algebraMap_apply k k[X] _ x
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    rw [this, h2, ← hg]; rfl


end KLOS.Neron.Spec

end
