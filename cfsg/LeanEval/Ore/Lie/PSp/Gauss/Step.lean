module

public import LeanEval.Ore.Lie.PSp.Gauss.Pair
public import LeanEval.Ore.Lie.PSp.Gauss.Assemble

/-!
# Gauss decomposition in an abstract symplectic space

`exists_gauss`: an isometry `h` of a `2n`-dimensional symplectic space (with `h ≠ -1` unless `n = 0`)
has a symplectic basis `b` (ordered `e₁<…<eₙ<fₙ<…<f₁`) in which `h = L ∘ U`, `L` lower and `U` upper
unitriangular.  Induction on `n`: split off a hyperbolic pair from `Pair.lean`, apply the induction
hypothesis to the Schur complement on `⟨v,w⟩^⊥`, glue (`Glue.lean`, `Assemble.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.PSpGauss

universe u

open Module PSpTorus CFSG.FeitThompson
open LinearMap (BilinForm)

variable {K : Type} [Field K]

theorem exists_gauss (n : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ω : BilinForm K V),
      ω.IsAlt → ω.SeparatingLeft → finrank K V = 2 * n →
      ∀ h : V →ₗ[K] V, (∀ x y, ω (h x) (h y) = ω x y) → (n = 0 ∨ ∃ x, h x ≠ -x) →
      ∃ (b : Basis (Fin n ⊕ Fin n) K V) (L U : V ≃ₗ[K] V), IsSymplecticBasis ω b ∧
        LoUniMap b (pos n) (L : V →ₗ[K] V) ∧ UpUniMap b (pos n) (U : V →ₗ[K] V) ∧
        ∀ z, h z = L (U z) := by
  induction n with
  | zero =>
    intro V _ _ _ ω hω hnd hdim h hh hne
    have hsub : Subsingleton V := by
      haveI : Module.Finite K V := inferInstance
      exact Module.finrank_zero_iff.mp (by simpa using hdim)
    refine ⟨Basis.empty V, LinearEquiv.refl K V, LinearEquiv.refl K V, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · intro c; exact c.elim (fun i => i.elim0) (fun i => i.elim0)
    · intro c; exact c.elim (fun i => i.elim0) (fun i => i.elim0)
    · intro z; exact Subsingleton.elim _ _
  | succ n ih =>
    intro V _ _ _ ω hω hnd hdim h hh hne
    have hne' : ∃ x, h x ≠ -x := by
      rcases hne with h0 | h0
      · omega
      · exact h0
    -- the hyperbolic pair
    have hpair : ∃ v w, ω v w = 1 ∧ ω (h v) w = 1 ∧
        (n = 0 ∨ ∃ x, ω v x = 0 ∧ ω w x = 0 ∧ h x + x ∉ Submodule.span K {h v, w}) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        obtain ⟨v, w, h1, h2⟩ := exists_pair_two hω hnd h hh (by simpa using hdim) hne'
        exact ⟨v, w, h1, h2, Or.inl rfl⟩
      · obtain ⟨v, w, x, h1, h2, h3, h4, h5⟩ :=
          exists_pair_good hω hnd h hh (by omega) hne'
        exact ⟨v, w, h1, h2, Or.inr ⟨x, h3, h4, h5⟩⟩
    obtain ⟨v, w, hvw, hhv, hx⟩ := hpair
    have hQdim : finrank K (hypQ ω v w) = 2 * n := by
      have := finrank_hypQ hω hvw
      omega
    have hω' : (ω.restrict (hypQ ω v w)).IsAlt := restrict_isAlt hω _
    have hnd' : (ω.restrict (hypQ ω v w)).SeparatingLeft := restrict_hypQ_sep hω hnd hvw
    have hh' : ∀ q q' : hypQ ω v w,
        (ω.restrict (hypQ ω v w)) (schur hω hvw (h := h) q) (schur hω hvw (h := h) q') =
          (ω.restrict (hypQ ω v w)) q q' := fun q q' => schur_isometry hω hvw hhv hh q q'
    have hne'' : n = 0 ∨ ∃ q : hypQ ω v w, schur hω hvw (h := h) q ≠ -q := by
      rcases hx with h0 | ⟨x, hx1, hx2, hx3⟩
      · exact Or.inl h0
      · exact Or.inr ⟨⟨x, mem_hypQ.2 ⟨hx1, hx2⟩⟩, schur_add_ne hω hvw hhv _ hx3⟩
    obtain ⟨bQ, L', U', hbQ, hL', hU', hLU⟩ :=
      ih (ω.restrict (hypQ ω v w)) hω' hnd' hQdim (schur hω hvw (h := h)) hh' hne''
    obtain ⟨b, hb, hb0, hb1, hbl, hbr⟩ := exists_glued_basis hω hvw hdim bQ hbQ
    obtain ⟨L, U, hL, hU, hLU'⟩ := assemble hω hnd hvw hhv hh b bQ hb0 hb1 hbl hbr L' U' hL' hU'
      hLU
    exact ⟨b, L, U, hb, hL, hU, hLU'⟩

end CFSG.LeanEval.Ore.PSpGauss
