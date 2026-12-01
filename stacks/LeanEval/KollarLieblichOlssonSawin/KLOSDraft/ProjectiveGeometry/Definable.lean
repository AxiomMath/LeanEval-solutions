module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Fundamental
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.DefinableExt

set_option maxSynthPendingDepth 3

/-!
# The fundamental theorem of definable projective geometry (KLOS §2.1, §2.2)

Projective spaces `ℙ(V)` of finite-dimensional vector spaces over infinite fields, with the Zariski
topology on `V` (zero sets of polynomials in the coordinates of a basis) and on the set of lines
(`2`-dimensional subspaces) through the map `(u, w) ↦ span {u, w}`.

* `KLOS.definable_ftpg` (KLOS Theorem 2.1.5): an injective `φ : ℙ(V₁) → ℙ(V₂)` mapping every line
  of a nonempty Zariski-open set `L` of lines onto a line is `ℙ(ψ)` on the sweep of `L`, for a
  `σ`-semilinear injective `ψ`.
* `KLOS.variant_ftpg` (KLOS Theorem 2.2.1, proved in `ProjectiveGeometry/Variant.lean`): a bijection mapping the lines of a nonempty open set onto
  linear subspaces, and whose inverse does the same, maps those lines onto lines and is induced
  by a semilinear isomorphism on the sweep.

See `blueprint/book-notes/ch2-4.md`, §1 (Z1–Z5) and §2, for the (repaired) proofs.
-/

@[expose] public noncomputable section

universe u v

open Module

namespace KLOS

variable {k₁ k₂ : Type u} {V₁ V₂ : Type v} [Field k₁] [Field k₂] [Infinite k₁] [Infinite k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
  [FiniteDimensional k₁ V₁] [FiniteDimensional k₂ V₂]

/-- The core of the definable fundamental theorem, with the ring homomorphism not yet known to
be an isomorphism. -/
theorem definable_ftpg_core (h₁ : 3 ≤ finrank k₁ V₁)
    (L : Set (Submodule k₁ V₁)) (hL₂ : ∀ l ∈ L, finrank k₁ l = 2) (hLo : IsOpenLines L)
    (hLne : L.Nonempty) (φ : Projectivization k₁ V₁ → Projectivization k₂ V₂)
    (hφ : Function.Injective φ)
    (hline : ∀ l ∈ L, ∃ l' : Submodule k₂ V₂, finrank k₂ l' = 2 ∧ φ '' projPoints l = projPoints l') :
    ∃ (ρ : k₁ →+* k₂) (ψ : V₁ →ₛₗ[ρ] V₂), Function.Surjective ρ ∧ Function.Injective ψ ∧
      ∀ (v : V₁) (hv : v ≠ 0) (hψv : ψ v ≠ 0), Projectivization.mk k₁ v hv ∈ sweep L →
        φ (Projectivization.mk k₁ v hv) = Projectivization.mk k₂ (ψ v) hψv := by
  classical
  have D : LineData φ L := ⟨hφ, hline⟩
  obtain ⟨l0, hl0⟩ := hLne
  obtain ⟨u0, w0, hli0, hspan⟩ := exists_pair_of_finrank_two (hL₂ l0 hl0)
  have g0 : GoodPair L u0 w0 := ⟨hli0, hspan ▸ hl0⟩
  obtain ⟨ρ, hρ⟩ := exists_global_ringHom h₁ hLo D g0
  have hρsurj : Function.Surjective ρ := by
    obtain ⟨u', w', hs⟩ := hρ g0
    exact spec_surjective D g0 hs
  have hn : 0 < finrank k₁ V₁ := by omega
  haveI : Nonempty (Fin (finrank k₁ V₁)) := ⟨⟨0, hn⟩⟩
  obtain ⟨y, hyli, hyH⟩ := exists_generic_basis hn hLo ⟨u0, w0, g0⟩
  let x : Basis (Fin (finrank k₁ V₁)) k₁ V₁ :=
    basisOfLinearIndependentOfCardEqFinrank hyli (by simp)
  have hxy : ∀ i, x i = y i := fun i => by simp [x]
  have hH : ∀ S1 S2 : Finset (Fin (finrank k₁ V₁)), Disjoint S1 S2 → S1.Nonempty → S2.Nonempty →
      GoodPair L (∑ i ∈ S1, x i) (∑ i ∈ S2, x i) := by
    intro S1 S2 hd h1 h2
    simpa [hxy] using hyH S1 S2 hd h1 h2
  have N : NormLines L x := by
    refine ⟨fun i j hij => ?_, fun i j k hij hik hjk => ?_, fun i j k hij hik hjk => ?_⟩
    · simpa using hH {i} {j} (by simpa using hij) (by simp) (by simp)
    · have := hH {i, j} {k} (Finset.disjoint_singleton_right.2 (by simp [hik, hjk, hik.symm, hjk.symm])) (by simp) (by simp)
      rwa [Finset.sum_pair hij, Finset.sum_singleton] at this
    · have := hH {i} {j, k} (Finset.disjoint_singleton_left.2 (by simp [hij, hik, hij.symm, hik.symm])) (by simp) (by simp)
      rwa [Finset.sum_pair hjk, Finset.sum_singleton] at this
  let i0 : Fin (finrank k₁ V₁) := ⟨0, hn⟩
  obtain ⟨x', hx1, hx2⟩ := exists_normalized_loc D x.linearIndependent N i0
  have hρpair := pair_formula h₁ hLo D ρ hρ N.g2 hx1 hx2
  let ψ : V₁ →ₛₗ[ρ] V₂ := semilinearOfBasis x ρ x'
  have hOo := Oset_open hLo x
  have hv0 := Oset_nonempty x hH
  have hO : ∀ v ∈ Oset L x, Corr φ v (ψ v) := fun v hv =>
    corr_of_mem_Oset hn D x hx1 ρ hρpair hv
  have hψinj : Function.Injective ψ := psi_injective h₁ D ψ hOo hv0 hO
  refine ⟨ρ, ψ, hρsurj, hψinj, ?_⟩
  intro v hv hψv hsw
  obtain ⟨l, hl, hvl⟩ := hsw
  have hvl' : v ∈ l := by
    have := hvl
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at this
    exact this
  obtain ⟨u, w, hli, hs⟩ := exists_pair_of_finrank_two (hL₂ l hl)
  have g : GoodPair L u w := ⟨hli, hs ▸ hl⟩
  obtain ⟨y1, hy1⟩ := g.exists_partner (hs ▸ hvl') hv
  have := corr_of_good h₁ hLo D ψ hψinj hOo hv0 hO hy1
  obtain ⟨_, _, h⟩ := this
  exact h

/-- **The fundamental theorem of definable projective geometry** (KLOS Theorem 2.1.5). -/
theorem definable_ftpg (h₁ : 3 ≤ finrank k₁ V₁) (h₂ : 3 ≤ finrank k₂ V₂)
    (L : Set (Submodule k₁ V₁)) (hL₂ : ∀ l ∈ L, finrank k₁ l = 2) (hLo : IsOpenLines L)
    (hLne : L.Nonempty) (φ : Projectivization k₁ V₁ → Projectivization k₂ V₂)
    (hφ : Function.Injective φ)
    (hline : ∀ l ∈ L, ∃ l' : Submodule k₂ V₂, finrank k₂ l' = 2 ∧ φ '' projPoints l = projPoints l') :
    ∃ (σ : k₁ ≃+* k₂) (ψ : V₁ →ₛₗ[(σ : k₁ →+* k₂)] V₂), Function.Injective ψ ∧
      ∀ (v : V₁) (hv : v ≠ 0) (hψv : ψ v ≠ 0), Projectivization.mk k₁ v hv ∈ sweep L →
        φ (Projectivization.mk k₁ v hv) = Projectivization.mk k₂ (ψ v) hψv := by
  obtain ⟨ρ, ψ, hρs, hψ, h⟩ := definable_ftpg_core h₁ L hL₂ hLo hLne φ hφ hline
  let σ : k₁ ≃+* k₂ := RingEquiv.ofBijective ρ ⟨ρ.injective, hρs⟩
  have hσ : (σ : k₁ →+* k₂) = ρ := RingHom.ext fun _ => rfl
  refine ⟨σ, ?_⟩
  rw [hσ]
  exact ⟨ψ, hψ, h⟩

end KLOS

end
