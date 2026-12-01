module

public import LeanEval.Ore.Lie.ExcResidue.Q4Datum
public import LeanEval.Ore.Lie.ExcResidue.RouteP4

/-!
# The coset datum and the commutator statement at `q = 4` for a general source `S`

`Q4Datum` takes `S` to be the chain regular unipotent.  Here `S ∈ SL_{m+1}(K)` is arbitrary
(for `E6(4)`: a cyclic semisimple element of order 15) and its properties — fixed-point-freeness of
`lev ζ₀ · π S`, `lev ζ₀⁻¹ · π S⁻¹`, `lev (ζ²) · π S` on the radicals, reality up to `ω`, and the two
covering statements — are hypotheses.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

/-- Properties of a source `S` and a level-torus family `lev`. -/
structure SourceSpec (J : Set (Fin τ.rank)) (π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K)
    (lev : Kˣ → ModGL τ K) (S : Matrix.SpecialLinearGroup (Fin (m + 1)) K) (ζ₀ : Kˣ) : Prop where
  ne_one : ζ₀ ≠ 1
  fpf1_opp : ∀ y ∈ oppRadical τ K J, (lev ζ₀ * π S) * y = y * (lev ζ₀ * π S) → y = 1
  fpf1_rad : ∀ y ∈ parabolicRadical τ K J,
    (lev ζ₀⁻¹ * (π S) ^ (-1 : ℤ)) * y = y * (lev ζ₀⁻¹ * (π S) ^ (-1 : ℤ)) → y = 1
  cov1 : ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
    ∃ P Q : Matrix.SpecialLinearGroup (Fin (m + 1)) K, A = P * S * P⁻¹ * (Q * S ^ (-1 : ℤ) * Q⁻¹)
  fpf2_opp : ∀ ζ : Kˣ, ζ ≠ 1 → ∀ y ∈ oppRadical τ K J,
    (lev (ζ ^ 2) * π S) * y = y * (lev (ζ ^ 2) * π S) → y = 1
  fpf2_rad : ∀ ζ : Kˣ, ζ ≠ 1 → ∀ y ∈ parabolicRadical τ K J,
    (lev (ζ ^ 2) * π S) * y = y * (lev (ζ ^ 2) * π S) → y = 1
  inv2 : ∀ ζ : Kˣ, ζ ≠ 1 → ∃ ω : adjointGroup τ K,
    (ω : ModGL τ K) * (lev (ζ ^ 2) * π S)⁻¹ * (ω : ModGL τ K)⁻¹ = lev (ζ ^ 2) * π S
  cov2 : ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
    ∃ P Q : Matrix.SpecialLinearGroup (Fin (m + 1)) K, A = P * S * P⁻¹ * (Q * S * Q⁻¹)

section Datum

variable [Finite K] {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
  {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}

theorem ss_datum (hp : IsPath τ m node) (hπ : PathHomSpec node ε₀ π) (hK : Nat.card K = 4)
    (lev : Kˣ → ModGL τ K)
    (hlev_mem : ∀ ζ, lev ζ ∈ torusGroup τ K)
    (hlev_mul : ∀ ζ ζ', lev ζ * lev ζ' = lev (ζ * ζ'))
    (hlev_one : lev 1 = 1)
    (hlev_act : ∀ (ζ : Kˣ) (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (pathSet node) d →
      (lev ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x)
    (S : Matrix.SpecialLinearGroup (Fin (m + 1)) K) (ζ₀ : Kˣ)
    (hS : SourceSpec (pathSet node) π lev S ζ₀)
    (t : ModGL τ K) (ζ : Kˣ) (D : Matrix.SpecialLinearGroup (Fin (m + 1)) K)
    (ht : t = lev ζ * π D) :
    ∃ (a b : ModGL τ K) (S D : Matrix.SpecialLinearGroup (Fin (m + 1)) K)
        (ε : ℤ) (ω : adjointGroup τ K),
      (ε = 1 ∨ ε = -1) ∧
      a ∈ parabolicLevi τ K (pathSet node) ∧ b ∈ parabolicLevi τ K (pathSet node) ∧
      (∀ w ∈ parabolicLevi τ K (pathSet node), a * w = w * a) ∧
      (∀ w ∈ parabolicLevi τ K (pathSet node), b * w = w * b) ∧
      t = a * b * π D ∧
      (∀ y ∈ oppRadical τ K (pathSet node), (a * π S) * y = y * (a * π S) → y = 1) ∧
      (∀ y ∈ parabolicRadical τ K (pathSet node),
        (b * (π S) ^ ε) * y = y * (b * (π S) ^ ε) → y = 1) ∧
      (ω : ModGL τ K) * (a * π S)⁻¹ * (ω : ModGL τ K)⁻¹ = b * (π S) ^ ε ∧
      ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
        ∃ P Q : Matrix.SpecialLinearGroup (Fin (m + 1)) K, A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹) := by
  classical
  set J := pathSet node with hJ
  have hlevL : ∀ ζ, lev ζ ∈ parabolicLevi τ K J := fun ζ => torusGroup_le_parabolicLevi J (hlev_mem ζ)
  have hlevC : ∀ ζ, ∀ w ∈ parabolicLevi τ K J, lev ζ * w = w * lev ζ := fun ζ w hw =>
    levelTorus_commute J ζ (hlev_act ζ) hw
  have hπL : ∀ A, π A ∈ parabolicLevi τ K J := path_hom_mem_levi hp hπ
  by_cases hζ : ζ = 1
  · have hζ₀ := hS.ne_one
    refine ⟨lev ζ₀, lev ζ₀⁻¹, S, D, -1, 1, Or.inr rfl, hlevL _, hlevL _, hlevC _, hlevC _, ?_,
      hS.fpf1_opp, hS.fpf1_rad, ?_, hS.cov1⟩
    · rw [ht, hlev_mul, hζ, mul_inv_cancel, hlev_one]
    · have hc : lev ζ₀ * π S = π S * lev ζ₀ := hlevC ζ₀ _ (hπL S)
      have hi : lev ζ₀⁻¹ = (lev ζ₀)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, hlev_mul, inv_mul_cancel, hlev_one]
      simp only [OneMemClass.coe_one, one_mul, inv_one, zpow_neg, zpow_one, mul_inv_rev, hi]
      exact (Commute.inv_inv (show Commute (lev ζ₀) (π S) from hc)).eq.symm
  · obtain ⟨ω, hω⟩ := hS.inv2 ζ hζ
    refine ⟨lev (ζ ^ 2), lev (ζ ^ 2), S, D, 1, ω, Or.inl rfl, hlevL _, hlevL _, hlevC _, hlevC _,
      ?_, hS.fpf2_opp ζ hζ, fun y hy hc => hS.fpf2_rad ζ hζ y hy (by simpa using hc), ?_, fun A => by simpa using hS.cov2 A⟩
    · rw [ht, hlev_mul]
      congr 2
      have h3 := units_pow_three hK ζ
      calc ζ = ζ * ζ ^ 3 := by rw [h3, mul_one]
        _ = ζ ^ 2 * ζ ^ 2 := by group
    · simpa using hω

theorem ss_commutator (hp : IsPath τ m node) (hR : PathRootsOK τ node)
    (hπ : PathHomSpec node ε₀ π) (hK : Nat.card K = 4)
    (lev : Kˣ → ModGL τ K)
    (hlev_mem : ∀ ζ, lev ζ ∈ torusGroup τ K)
    (hlev_mul : ∀ ζ ζ', lev ζ * lev ζ' = lev (ζ * ζ'))
    (hlev_one : lev 1 = 1)
    (hlev_act : ∀ (ζ : Kˣ) (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (pathSet node) d →
      (lev ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x)
    (hsplit : ∀ t ∈ torusGroup τ K, ∃ (ζ : Kˣ) (D : Matrix.SpecialLinearGroup (Fin (m + 1)) K),
      t = lev ζ * π D)
    (S : Matrix.SpecialLinearGroup (Fin (m + 1)) K) (ζ₀ : Kˣ)
    (hS : SourceSpec (pathSet node) π lev S ζ₀)
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    g ∈ commutatorSet (adjointGroup τ K) := by
  refine rg_coset_mem_commutatorSet hp hR hπ (fun t ht => ?_) g (gauss_step1_vtu g hg)
  obtain ⟨ζ, D, htD⟩ := hsplit t ht
  exact ss_datum hp hπ hK lev hlev_mem hlev_mul hlev_one hlev_act S ζ₀ hS t ζ D htD

theorem ss_adjointQuotient (hp : IsPath τ m node) (hR : PathRootsOK τ node)
    (hπ : PathHomSpec node ε₀ π) (hK : Nat.card K = 4)
    (lev : Kˣ → ModGL τ K)
    (hlev_mem : ∀ ζ, lev ζ ∈ torusGroup τ K)
    (hlev_mul : ∀ ζ ζ', lev ζ * lev ζ' = lev (ζ * ζ'))
    (hlev_one : lev 1 = 1)
    (hlev_act : ∀ (ζ : Kˣ) (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (pathSet node) d →
      (lev ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x)
    (hsplit : ∀ t ∈ torusGroup τ K, ∃ (ζ : Kˣ) (D : Matrix.SpecialLinearGroup (Fin (m + 1)) K),
      t = lev ζ * π D)
    (S : Matrix.SpecialLinearGroup (Fin (m + 1)) K) (ζ₀ : Kˣ)
    (hS : SourceSpec (pathSet node) π lev S ζ₀) :
    commutatorSet (AdjointQuotient τ K) = Set.univ := by
  classical
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup τ K)
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient τ K) = 1 := (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · have hcomm := ss_commutator hp hR hπ hK lev hlev_mem hlev_mul hlev_one hlev_act hsplit S ζ₀ hS
      g hgc
    obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 hcomm
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end Datum

end CFSG.LeanEval.Ore.ExcResidue
