module

public import LeanEval.Ore.Lie.TwistedE6.G.Base5

/-!
# ²E₆ base case (I3-base), layer 6: exact levels
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6

variable {k : Type} [Field k] (θ : k →+* k)

theorem exists_exact_liftsBy (deg : Fin e6Data.d → ℚ) {f : Module.End k (Fin e6Data.d →₀ k)}
    (h1 : LiftsBy deg 1 f) (n : ℕ) (hn : ¬ LiftsBy deg (n : ℚ) f) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ LiftsBy deg (m : ℚ) f ∧ ¬ LiftsBy deg ((m : ℚ) + 1) f := by
  classical
  have hn2 : 2 ≤ n := by
    by_contra h
    apply hn
    refine h1.mono ?_
    have : n ≤ 1 := by omega
    exact_mod_cast this
  have hex : ∃ m : ℕ, ¬ LiftsBy deg ((m : ℚ) + 1) f := by
    refine ⟨n - 1, ?_⟩
    have : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; exact hn
  set m := Nat.find hex with hm
  have hspec : ¬ LiftsBy deg ((m : ℚ) + 1) f := Nat.find_spec hex
  have hm1 : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    rw [this] at hspec
    apply hspec
    simpa using h1
  refine ⟨m, hm1, ?_, ?_, hspec⟩
  · have := Nat.find_min' hex (m := n - 1) (by
      have : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; exact hn)
    omega
  · have hmin := Nat.find_min hex (m := m - 1) (by omega)
    push Not at hmin
    have : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
      rw [Nat.cast_sub hm1]; push_cast; ring
    rwa [this] at hmin

theorem exists_not_liftsBy (deg : Fin e6Data.d → ℚ) {f : Module.End k (Fin e6Data.d →₀ k)} (hf : f ≠ 0) :
    ∃ n : ℕ, ¬ LiftsBy deg (n : ℚ) f := by
  classical
  obtain ⟨a, b, hab⟩ : ∃ a b, f (Finsupp.single a 1) b ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    apply Finsupp.lhom_ext'
    intro a
    apply LinearMap.ext_ring
    ext b
    simpa using h a b
  obtain ⟨n, hn⟩ := exists_nat_gt (deg b - deg a)
  refine ⟨n, fun hl => ?_⟩
  have := hl a b hab
  linarith

theorem exists_exact_level27 {f : Module.End k (Fin e6Data.d →₀ k)} (h1 : RaisesHt27 1 f) (n : ℕ)
    (hn : ¬ RaisesHt27 n f) : ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ RaisesHt27 m f ∧ ¬ RaisesHt27 (m + 1) f := by
  obtain ⟨m, hm1, hmn, hA, hB⟩ := exists_exact_liftsBy (gdeg cHt) (by simpa [RaisesHt27] using h1) n hn
  exact ⟨m, hm1, hmn, hA, by simpa [RaisesHt27] using hB⟩

theorem exists_exact_level27_low {f : Module.End k (Fin e6Data.d →₀ k)} (h1 : LowersHt27 1 f) (n : ℕ)
    (hn : ¬ LowersHt27 n f) : ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ LowersHt27 m f ∧ ¬ LowersHt27 (m + 1) f := by
  obtain ⟨m, hm1, hmn, hA, hB⟩ := exists_exact_liftsBy (gdeg fun j => - cHt j) (by simpa [LowersHt27] using h1) n hn
  exact ⟨m, hm1, hmn, hA, by simpa [LowersHt27] using hB⟩

theorem coe27_ne_one {U : fixedGroup k θ} (hU : U ≠ 1) : tM27 θ U - 1 ≠ 0 := by
  intro h
  apply hU
  have h1 : tM27 θ U = 1 := sub_eq_zero.1 h
  exact Subtype.ext (Subtype.ext (Units.ext h1)) |>.trans (by rfl)

theorem tM27_one_ne {U : fixedGroup k θ} (hU : U ≠ 1) : ∃ n : ℕ, ¬ RaisesHt27 n (tM27 θ U - 1) :=
  exists_not_liftsBy (gdeg cHt) (coe27_ne_one θ hU)

theorem tM27_one_ne' {U : fixedGroup k θ} (hU : U ≠ 1) : ∃ n : ℕ, ¬ LowersHt27 n (tM27 θ U - 1) :=
  exists_not_liftsBy (gdeg fun j => - cHt j) (coe27_ne_one θ hU)

end CFSG.LeanEval.Ore.TwistedE6Core
