module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Transport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODFinite

set_option maxSynthPendingDepth 3

/-!
# Ample Weil divisors, topologically (KLOS N3.2)

`KLOS.IsBasisAmple D` (equivalent to the B half's `KLOS.IsAmpleDiv` for Cartier divisors): `|mD|` is base-point free for `m ≥ 1` and the complements of the supports of
the members of the `|mD|`, `m ≥ 1`, form a basis of the topology (Stacks 01PS/28.27.13 for the
invertible sheaf `𝒪(D)`, which is invertible by base-point freeness, KLOS 3.2.5(1)). This is a
condition on `|X|` and linear equivalence only, so it is transported by `Φ` (`isAmpleDiv_map`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y]

variable (X) in
/-- Ampleness of a Weil divisor, in terms of `|X|` and linear equivalence. -/
def IsBasisAmple (D : Div X) : Prop :=
  D.IsEffective ∧ (∀ m : ℕ, 1 ≤ m → ∀ x : X, ∃ E : LinSys X (m • D), x ∉ E.1.supp) ∧
    TopologicalSpace.IsTopologicalBasis
      {U : Set X | ∃ m : ℕ, 1 ≤ m ∧ ∃ E : LinSys X (m • D), U = (E.1.supp)ᶜ}

theorem LinEquiv.nsmul {D D' : Div X} (d : ℕ) (h : LinEquiv X D D') :
    LinEquiv X (d • D) (d • D') := by
  induction d with
  | zero => simpa using LinEquiv.refl (0 : Div X)
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

/-- KLOS N3.2: ampleness is transported. -/
theorem isAmpleDiv_map {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) {D : Div X}
    (hD : IsBasisAmple X D) : IsBasisAmple Y (D.map Φ) := by
  obtain ⟨heff, hbpf, hbasis⟩ := hD
  refine ⟨(Div.isEffective_map_iff Φ D).2 heff, ?_, ?_⟩
  · intro m hm y
    obtain ⟨E, hE⟩ := hbpf m hm (Φ.symm y)
    refine ⟨LinSys.mapEquiv hΦ (m • D) E, ?_⟩
    rw [LinSys.mapEquiv_apply, Div.supp_map]
    rintro ⟨z, hz, hzy⟩
    exact hE (by simpa [← hzy] using hz)
  · have himg : ∀ (m : ℕ) (E₀ : LinSys X (m • D)),
        ((LinSys.mapEquiv hΦ (m • D) E₀).1.supp)ᶜ = Φ '' (E₀.1.supp)ᶜ := by
      intro m E₀
      rw [LinSys.mapEquiv_apply, Div.supp_map, Φ.image_compl]
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨m, hm, E, rfl⟩
      obtain ⟨E₀, hE₀⟩ := (LinSys.mapEquiv hΦ (m • D)).surjective E
      rw [← hE₀, himg]
      exact Φ.isOpenMap _ (hbasis.isOpen ⟨m, hm, E₀, rfl⟩)
    · intro y O hy hO
      obtain ⟨U, ⟨m, hm, E₀, rfl⟩, hxU, hUO⟩ :=
        hbasis.exists_subset_of_mem_open (a := Φ.symm y) (u := Φ ⁻¹' O)
          (by simpa using hy) (hO.preimage Φ.continuous)
      refine ⟨_, ⟨m, hm, LinSys.mapEquiv hΦ (m • D) E₀, rfl⟩, ?_, ?_⟩
      · rw [himg]; exact ⟨_, hxU, by simp⟩
      · rw [himg]; rintro _ ⟨z, hz, rfl⟩; exact hUO hz

theorem IsBasisAmple.smul {D : Div X} (hD : IsBasisAmple X D) {d : ℕ} (hd : 1 ≤ d) :
    IsBasisAmple X (d • D) := by
  obtain ⟨heff, hbpf, hbasis⟩ := hD
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hcast : ∀ m : ℕ, m • (d • D) = (m * d) • D := fun m => by
    rw [mul_smul, smul_comm]
  have hsupp : ∀ E : Div X, (d • E).supp = E.supp := fun E => by
    have : Function.support (d • E) = Function.support E := by
      ext y
      simp only [Function.mem_support, Pi.smul_apply, nsmul_eq_mul, ne_eq]
      show ¬ ((d : ℤ) * E y = 0) ↔ _
      simp only [mul_eq_zero, hd0, false_or]
    unfold Div.supp
    rw [this]
  have hLE : ∀ (m : ℕ) (E : Div X), LinEquiv X E (m • D) → LinEquiv X (d • E) (m • (d • D)) := by
    intro m E h
    rw [smul_comm]
    exact LinEquiv.nsmul d h
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simpa using mul_nonneg (Int.natCast_nonneg d) (heff x)
  · intro m hm x
    obtain ⟨E, hE⟩ := hbpf (m * d) (Nat.mul_pos hm hd) x
    refine ⟨⟨E.1, E.2.1, ?_⟩, hE⟩
    rw [hcast]; exact E.2.2
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨m, hm, E, rfl⟩
      exact hbasis.isOpen ⟨m * d, Nat.mul_pos hm hd, ⟨E.1, E.2.1, by rw [← hcast]; exact E.2.2⟩, rfl⟩
    · intro x O hx hO
      obtain ⟨U, ⟨m, hm, E₀, rfl⟩, hxU, hUO⟩ := hbasis.exists_subset_of_mem_open hx hO
      refine ⟨_, ⟨m, hm, ⟨d • E₀.1, ?_, hLE m E₀.1 E₀.2.2⟩, rfl⟩, ?_, ?_⟩
      · intro y; simpa using mul_nonneg (Int.natCast_nonneg d) (E₀.2.1 y)
      · rw [hsupp]; exact hxU
      · rw [hsupp]; exact hUO

/-- A normal projective integral scheme has an ample effective divisor (a hyperplane section of a
projective embedding). -/
theorem exists_isAmpleDiv (hX : IsNormalScheme X) {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) (hf : IsProjectiveHom f) : ∃ D : Div X, IsBasisAmple X D := by
  have := compactSpace_of_isProjectiveHom hf
  have := isNoetherian_of_isProjectiveHom hf
  obtain ⟨n, ι, hι, -⟩ := hf
  haveI := hι
  obtain ⟨D, h1, h2, h3⟩ := exists_hyperplane_div ι
  exact ⟨D, h1, h2, h3⟩

/-- An ample divisor is locally principal (base-point freeness at `m = 1`). -/
theorem IsBasisAmple.isLocPrincipal [IsNormal X] {D : Div X} (hD : IsBasisAmple X D) :
    D.IsLocPrincipal := by
  intro x
  obtain ⟨E, hE⟩ := hD.2.1 1 le_rfl x
  obtain ⟨g, hg0, hg⟩ := E.2.2
  refine ⟨⟨(E.1.supp)ᶜ, hD.2.2.isOpen ⟨1, le_rfl, E, rfl⟩⟩, hE, g, hg0, fun Z hZ => ?_⟩
  have hEZ : E.1 Z = 0 := by
    by_contra h
    refine hZ ?_
    unfold Div.supp
    exact Set.mem_biUnion (x := Z) h (subset_closure rfl)
  have := hg Z
  simp only [Pi.sub_apply, one_smul] at this
  omega

/-- Sections of an ample divisor form a finite-dimensional space. -/
theorem finiteDimensional_L (hX : IsNormalScheme X) {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) (hf : IsProjectiveHom f) (κ : Type u) [Field κ]
    [Algebra κ X.functionField] (hκ : IsConstantField X κ) {D : Div X} (hD : IsBasisAmple X D) :
    FiniteDimensional κ (L κ D) := by
  haveI := isNormal_of_isNormalScheme hX
  haveI := isProper_of_isProjectiveHom hf
  exact finiteDimensional_L_of_locPrincipal f κ hκ hD.isLocPrincipal

end KLOS

end
