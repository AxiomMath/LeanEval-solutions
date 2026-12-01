module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinK1C

set_option maxSynthPendingDepth 3

/-!
# Counting arguments for the cohomological step
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.P648.NM

/-- A non-increasing (along `n ↦ n + m`) sequence of naturals is eventually constant along
multiples of `m`. -/
theorem exists_stable (c : ℕ → ℕ) (m n₀ : ℕ) (hm : 1 ≤ m)
    (h : ∀ n, n₀ ≤ n → c (n + m) ≤ c n) :
    ∃ n₁, ∀ n, n₁ ≤ n → m ∣ n → c (n + m) = c n := by
  classical
  have hne : (Set.range fun p : {p : ℕ // n₀ ≤ p} => c (p.1 * m)).Nonempty :=
    ⟨_, ⟨⟨n₀, le_rfl⟩, rfl⟩⟩
  obtain ⟨⟨p₁, hp₁⟩, hv⟩ : ∃ p : {p : ℕ // n₀ ≤ p}, c (p.1 * m) =
      sInf (Set.range fun p : {p : ℕ // n₀ ≤ p} => c (p.1 * m)) := by
    have := Nat.sInf_mem hne
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  have hmin : ∀ p, n₀ ≤ p → c (p₁ * m) ≤ c (p * m) := by
    intro p hp
    rw [hv]
    exact Nat.sInf_le ⟨⟨p, hp⟩, rfl⟩
  have hanti : ∀ j, c ((p₁ + j) * m) ≤ c (p₁ * m) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hle : n₀ ≤ (p₁ + j) * m := by
        calc n₀ ≤ p₁ := hp₁
          _ ≤ p₁ + j := Nat.le_add_right _ _
          _ ≤ (p₁ + j) * m := Nat.le_mul_of_pos_right _ hm
      have := h _ hle
      have e : (p₁ + (j + 1)) * m = (p₁ + j) * m + m := by ring
      rw [e]
      exact this.trans ih
  refine ⟨p₁ * m, fun n hn hdvd => ?_⟩
  obtain ⟨p, hp'⟩ := hdvd
  obtain rfl : n = p * m := by rw [hp', mul_comm]
  have hp : p₁ ≤ p := Nat.le_of_mul_le_mul_right hn (by omega : 0 < m)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h1 := hanti j
  have h2 := hmin (p₁ + j) (hp₁.trans (Nat.le_add_right _ _))
  have h3 := hanti (j + 1)
  have h4 := hmin (p₁ + (j + 1)) (hp₁.trans (Nat.le_add_right _ _))
  have e : (p₁ + j) * m + m = (p₁ + (j + 1)) * m := by ring
  rw [e]
  omega

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Counting: if `H¹(f)` is onto and `h¹(X₂) ≥ h¹(X₁)` (finite dimensional), then the second map of
the sequence is onto on global sections. -/
theorem surjective_app_top_of_finrank_le {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [FiniteDimensional k (cohomologyOverField k f S.X₁ 1)]
    [FiniteDimensional k (cohomologyOverField k f S.X₂ 1)]
    (hsurj : Function.Surjective (cohomologyOverFieldMap k f S.f 1))
    (hrank : Module.finrank k (cohomologyOverField k f S.X₁ 1) ≤
      Module.finrank k (cohomologyOverField k f S.X₂ 1)) :
    Function.Surjective (S.g.app ⊤) := by
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (f := (cohomologyOverFieldMap k f S.f 1).hom) hsurj
  have heq : Module.finrank k (cohomologyOverField k f S.X₁ 1) =
      Module.finrank k (cohomologyOverField k f S.X₂ 1) := le_antisymm hrank hle
  have hinj : Function.Injective (cohomologyOverFieldMap k f S.f 1) :=
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (cohomologyOverFieldMap k f S.f 1).hom) heq).mpr hsurj)
  exact surjective_app_top_of_surjective_h0 k f S.g
    (surjective_h0_of_injective_h1 k f hS hinj)

end KLOS.P648.NM

end
