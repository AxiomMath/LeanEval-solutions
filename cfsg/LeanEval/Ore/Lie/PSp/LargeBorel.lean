module

public import LeanEval.Ore.Lie.PSp.Large
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Lie.EllersGordeev
public import LeanEval.Ore.Lie.G2.Regular
public import LeanEval.Ore.Lie.PSp.BorelReg

public section

namespace CFSG.LeanEval.Ore.PSpTorus

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- the quotient map -/
@[expose] def mkQ (n : ℕ) (K : Type) [Field K] : StatedSp n K →* StatedProj (StatedSp n K) :=
  QuotientGroup.mk' _

/-- regular torus eigenvalues (distinct, products ≠ 1) -/
lemma exists_regular_torus' [Finite K] (hK : 2 * n + 2 ≤ Nat.card K) :
    ∃ l : Fin n → K, (∀ i, l i ≠ 0) ∧ (∀ i j, i ≠ j → l i ≠ l j) ∧ ∀ i j, l i * l j ≠ 1 := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf γ = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hγ
  rw [Nat.card_units] at hord
  refine ⟨fun i => ((γ ^ ((i : ℕ) + 1) : Kˣ) : K), fun i => Units.ne_zero _, ?_, ?_⟩
  · intro i j hij h
    have h1 : γ ^ ((i : ℕ) + 1) = γ ^ ((j : ℕ) + 1) := Units.ext (by simpa using h)
    have h2 := pow_inj_mod.1 h1
    have := i.2
    have := j.2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    exact hij (Fin.ext (by omega))
  · intro i j h
    have h1 : γ ^ ((i : ℕ) + 1) * γ ^ ((j : ℕ) + 1) = 1 := Units.ext (by simpa using h)
    rw [← pow_add] at h1
    have h2 := orderOf_dvd_of_pow_eq_one h1
    have h3 := Nat.le_of_dvd (by omega) h2
    have := i.2
    have := j.2
    omega

/-- Ore's conjecture for `PSp_{2n}(K)` when `|K| ≥ 2n + 2`, via a regular torus element acting on opposite unipotent radicals of the Borel subgroup. -/
theorem ore_PSp_core' [Finite K] (hK : 2 * n + 2 ≤ Nat.card K) :
    commutatorSet (StatedProj (StatedSp n K)) = Set.univ := by
  obtain ⟨l, hl, hd, hll⟩ := exists_regular_torus' (n := n) (K := K) hK
  have hnU : ∀ u ∈ BorelV n K, Hel hl * u * (Hel hl)⁻¹ ∈ BorelV n K := fun u hu => Hel_norm_V hl hu
  have hnV : ∀ u ∈ BorelU n K, Hel hl * u * (Hel hl)⁻¹ ∈ BorelU n K := fun u hu => Hel_norm_U hl hu
  have hcU : ∀ u ∈ BorelV n K, Hel hl * u = u * Hel hl → u = 1 :=
    fun u hu hc => Hel_cent hd hll hu.2 hc
  have hcV : ∀ u ∈ BorelU n K, Hel hl * u = u * Hel hl → u = 1 :=
    fun u hu hc => Hel_cent hd hll hu.2 hc
  refine commutatorSet_eq_univ_of_gauss ((BorelV n K).map (mkQ n K)) ((BorelU n K).map (mkQ n K))
    (mkQ n K (Hel hl)) ?_ ?_ ?_
  · intro q
    obtain ⟨g, rfl⟩ : ∃ g, mkQ n K g = q := QuotientGroup.mk_surjective q
    by_cases hg : (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = -1
    · have h1 : mkQ n K g = 1 := by
        unfold mkQ
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        unfold StatedScalars
        rw [MonoidHom.mem_range]
        refine ⟨-1, Units.ext ?_⟩
        simp [Matrix.GeneralLinearGroup.scalar, hg]
      refine ⟨1, 1, ⟨1, (BorelV n K).one_mem, rfl⟩, 1, ⟨1, (BorelU n K).one_mem, rfl⟩, ?_⟩
      simp [h1]
    · obtain ⟨k, x, z, hx, hz, e⟩ := sp_gauss n K g hg
      refine ⟨mkQ n K k, mkQ n K x, ⟨x, hx, rfl⟩, mkQ n K z, ⟨z, hz, rfl⟩, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul, e, map_mul]
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, hx, e⟩ := exists_regU (BorelV n K) (Hel hl) hnU hcU u hu
    refine ⟨mkQ n K x, ⟨x, hx, rfl⟩, ?_⟩
    rw [e]
    simp only [map_mul, map_inv]
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, hx, e⟩ := exists_regV (BorelU n K) (Hel hl) hnV hcV u hu
    refine ⟨mkQ n K x, ⟨x, hx, rfl⟩, ?_⟩
    rw [e]
    simp only [map_mul, map_inv]

end CFSG.LeanEval.Ore.PSpTorus
