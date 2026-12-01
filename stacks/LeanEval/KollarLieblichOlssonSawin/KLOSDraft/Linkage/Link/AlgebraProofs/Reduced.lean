module

public import Mathlib.NumberTheory.PrimeCounting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.QRank
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.UnitsLift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.FieldRank

set_option maxSynthPendingDepth 3

/-!
# Non-surjective maps of finite reduced `k`-algebras: infinite-rank cokernel
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace KLOS.Link.Red

/-- Finite `ℚ`-rank of the cokernel of `Aˣ → Bˣ`, spelled out. -/
abbrev CokFin {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) : Prop :=
  Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Bˣ ⧸ (Units.map (φ : A →* B)).range))

variable {k : Type*} [Field k] [CharZero k] {A B : Type*} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B]

/-- Case (a): some residue field of `B` is not hit by `A`. -/
theorem not_cokFin_of_quotient (φ : A →ₐ[k] B) (n : Ideal B) [n.IsMaximal]
    (hψ : ¬ Function.Surjective ((Ideal.Quotient.mkₐ k n).comp φ)) :
    ¬ CokFin (φ : A →+* B) := by
  classical
  intro hfin
  haveI : IsArtinianRing B := IsArtinianRing.of_finite k B
  letI : Field (B ⧸ n) := Ideal.Quotient.field n
  haveI : Module.Finite k (B ⧸ n) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ k n).toLinearMap Ideal.Quotient.mk_surjective
  set ψ := (Ideal.Quotient.mkₐ k n).comp φ with hψdef
  let S : Subalgebra k (B ⧸ n) := ψ.range
  have hinv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    by_cases h0 : x = 0
    · simp [h0]
    · exact Subalgebra.inv_mem_of_algebraic S (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic _)
  let F' : IntermediateField k (B ⧸ n) := S.toIntermediateField hinv
  haveI : Module.Finite F' (B ⧸ n) := Module.Finite.of_restrictScalars_finite k F' _
  haveI : CharZero F' := charZero_of_injective_algebraMap (algebraMap k F').injective
  have hns : ¬ Function.Surjective (algebraMap F' (B ⧸ n)) := by
    intro hs
    apply hψ
    intro y
    obtain ⟨z, hz⟩ := hs y
    have hz' : (z : B ⧸ n) ∈ S := z.2
    obtain ⟨a, ha⟩ := hz'
    exact ⟨a, by rw [← hz]; exact ha⟩
  apply FR.not_finite hns
  refine QR.finite_quotient_of_surjective
    (Units.map (Ideal.Quotient.mk n : B →* B ⧸ n)) ?_ _ _ ?_ hfin
  · exact UnitsLift.units_map_surjective (Ideal.Quotient.mk n) Ideal.Quotient.mk_surjective
  · rintro _ ⟨v, rfl⟩
    have hmem : ψ (v : A) ∈ S := ⟨v, rfl⟩
    have hne : (⟨ψ (v : A), hmem⟩ : F') ≠ 0 := by
      intro h0
      have : ψ (v : A) = 0 := congrArg Subtype.val h0
      have h1 : ψ (v : A) * ψ ((v⁻¹ : Aˣ) : A) = 1 := by
        rw [← map_mul]; simp
      rw [this, zero_mul] at h1
      exact zero_ne_one h1
    refine ⟨Units.mk0 _ hne, ?_⟩
    ext
    simp [ψ]

/-- The `i`-th prime. -/
def pr {m : ℕ} (i : Fin m) : ℕ := Nat.nth Nat.Prime i

theorem prod_pow_primes_factorization (m : ℕ) (a : Fin m → ℕ) (j : Fin m) :
    (∏ i, (pr i) ^ a i).factorization (pr j) = a j := by
  have hp : ∀ i : Fin m, (pr i).Prime := fun i => Nat.prime_nth_prime i
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hp i).ne_zero)]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · rw [(hp j).factorization_pow]; simp
  · intro i _ hij
    rw [(hp i).factorization_pow, Finsupp.single_apply]
    have : pr i ≠ pr j := by
      intro h
      exact hij (Fin.ext ((Nat.nth_injective Nat.infinite_setOf_prime) h))
    simp [this]
  · simp

/-- The unit group of a field of characteristic `0` has infinite `ℚ`-rank (it contains the
multiplicatively independent primes). -/
theorem units_not_finite (L : Type*) [Field L] [CharZero L] :
    ¬ Module.Finite ℚ (ℚ ⊗[ℤ] Additive Lˣ) := by
  apply QR.not_finite_of_injective_pi
  intro m
  have hne : ∀ i : Fin m, ((pr i : ℕ) : L) ≠ 0 := fun i => by
    exact_mod_cast (Nat.prime_nth_prime (i : ℕ)).ne_zero
  let u : Fin m → Lˣ := fun i => Units.mk0 _ (hne i)
  let Φ : (Fin m → ℤ) →+ Additive Lˣ :=
    { toFun := fun e => ∑ i, e i • Additive.ofMul (u i)
      map_zero' := by simp
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib] }
  refine ⟨Φ, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro e he
  have h1 : ∏ i, (u i) ^ e i = 1 := by
    have : Φ e = Additive.ofMul (∏ i, (u i) ^ e i) := by
      simp [Φ, ofMul_prod, ofMul_zpow]
    rw [this] at he
    exact he
  have h2 : ∏ i, ((pr i : ℕ) : L) ^ (e i).toNat =
      (∏ i, ((pr i : ℕ) : L) ^ (-e i).toNat) := by
    have key : ∀ i : Fin m, ((pr i : ℕ) : L) ^ (e i).toNat =
        ((pr i : ℕ) : L) ^ e i * ((pr i : ℕ) : L) ^ (-e i).toNat := by
      intro i
      have hz := hne i
      have h1 : (e i) + ((-e i).toNat : ℤ) = (e i).toNat := by omega
      rw [← zpow_natCast, ← zpow_natCast ((pr i : ℕ) : L) (-e i).toNat,
        ← zpow_add₀ hz, h1]
    rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib]
    have : (∏ i, ((pr i : ℕ) : L) ^ e i) = 1 := by
      have := congrArg (fun z : Lˣ => (z : L)) h1
      simpa [u, Units.coe_prod] using this
    rw [this, one_mul]
  have h3 : ∏ i, (pr i) ^ (e i).toNat = ∏ i, (pr i) ^ (-e i).toNat := by
    exact_mod_cast h2
  funext j
  have := congrArg (fun n : ℕ => n.factorization (pr j)) h3
  simp only [prod_pow_primes_factorization] at this
  simp only [Pi.zero_apply]
  omega

/-- Case (b): two distinct maximal ideals of `B` with the same preimage, both hit by `A`. -/
theorem not_cokFin_of_coincide (φ : A →ₐ[k] B) (n₁ n₂ : Ideal B) [n₁.IsMaximal] [n₂.IsMaximal]
    (hne : n₁ ≠ n₂)
    (h₁ : Function.Surjective ((Ideal.Quotient.mk n₁).comp (φ : A →+* B)))
    (h₂ : Function.Surjective ((Ideal.Quotient.mk n₂).comp (φ : A →+* B)))
    (hker : RingHom.ker ((Ideal.Quotient.mk n₁).comp (φ : A →+* B)) =
      RingHom.ker ((Ideal.Quotient.mk n₂).comp (φ : A →+* B))) :
    ¬ CokFin (φ : A →+* B) := by
  classical
  intro hfin
  haveI : IsArtinianRing B := IsArtinianRing.of_finite k B
  letI : Field (B ⧸ n₁) := Ideal.Quotient.field n₁
  letI : Field (B ⧸ n₂) := Ideal.Quotient.field n₂
  set ψ₁ := (Ideal.Quotient.mk n₁).comp (φ : A →+* B) with hψ₁
  set ψ₂ := (Ideal.Quotient.mk n₂).comp (φ : A →+* B) with hψ₂
  let σ : (B ⧸ n₁) ≃+* (B ⧸ n₂) :=
    (RingHom.quotientKerEquivOfSurjective h₁).symm.trans
      ((Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective h₂))
  have hσ : ∀ a : A, σ (ψ₁ a) = ψ₂ a := by
    intro a
    simp [σ]
  let Θ : Bˣ →* (B ⧸ n₂)ˣ :=
    Units.map (Ideal.Quotient.mk n₂ : B →* B ⧸ n₂) /
      (Units.map (σ.toRingHom : (B ⧸ n₁) →* (B ⧸ n₂))).comp
        (Units.map (Ideal.Quotient.mk n₁ : B →* B ⧸ n₁))
  have hΘ : ∀ b : Bˣ, ((Θ b : (B ⧸ n₂)ˣ) : B ⧸ n₂) =
      Ideal.Quotient.mk n₂ (b : B) * (σ (Ideal.Quotient.mk n₁ (b : B)))⁻¹ := by
    intro b
    simp [Θ, div_eq_mul_inv]
  have hker' : (Units.map (φ : A →* B)).range ≤ Θ.ker := by
    rintro _ ⟨v, rfl⟩
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [hΘ]
    have e1 : Ideal.Quotient.mk n₂ ((Units.map (φ : A →* B) v : Bˣ) : B) = ψ₂ (v : A) := rfl
    have e2 : Ideal.Quotient.mk n₁ ((Units.map (φ : A →* B) v : Bˣ) : B) = ψ₁ (v : A) := rfl
    rw [e1, e2, hσ]
    have : ψ₂ (v : A) ≠ 0 := by
      intro h0
      have h1 : ψ₂ (v : A) * ψ₂ ((v⁻¹ : Aˣ) : A) = 1 := by rw [← map_mul]; simp
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    simp [this]
  let Θ' : Bˣ ⧸ (Units.map (φ : A →* B)).range →* (B ⧸ n₂)ˣ := QuotientGroup.lift _ Θ
    (fun x hx => hker' hx)
  have hsurj : Function.Surjective Θ' := by
    intro y
    have hcop : n₁ ⊔ n₂ = ⊤ := Ideal.IsMaximal.coprime_of_ne inferInstance inferInstance hne
    obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ n₁, ∃ v ∈ n₂, u + v = 1 :=
      Submodule.mem_sup.1 (hcop ▸ Submodule.mem_top)
    let ρ : B →+* (B ⧸ n₁) × (B ⧸ n₂) := (Ideal.Quotient.mk n₁).prod (Ideal.Quotient.mk n₂)
    have hρ : Function.Surjective ρ := by
      rintro ⟨x₁, x₂⟩
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      refine ⟨b₁ * v + b₂ * u, ?_⟩
      have h1 : Ideal.Quotient.mk n₁ u = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hu
      have h2 : Ideal.Quotient.mk n₂ v = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hv
      have h1' : Ideal.Quotient.mk n₁ v = 1 := by
        have : Ideal.Quotient.mk n₁ (u + v) = 1 := by rw [huv, map_one]
        rwa [map_add, h1, zero_add] at this
      have h2' : Ideal.Quotient.mk n₂ u = 1 := by
        have : Ideal.Quotient.mk n₂ (u + v) = 1 := by rw [huv, map_one]
        rwa [map_add, h2, add_zero] at this
      simp [ρ, h1, h2, h1', h2']
    obtain ⟨b, hb⟩ := UnitsLift.units_map_surjective ρ hρ
      (Units.mk (1, (y : B ⧸ n₂)) (1, ((y⁻¹ : (B ⧸ n₂)ˣ) : B ⧸ n₂)) (by simp) (by simp))
    have hb1 : Ideal.Quotient.mk n₁ (b : B) = 1 := by
      have := congrArg (fun z : ((B ⧸ n₁) × (B ⧸ n₂))ˣ => (z : (B ⧸ n₁) × (B ⧸ n₂)).1) hb
      simpa [ρ] using this
    have hb2 : Ideal.Quotient.mk n₂ (b : B) = y := by
      have := congrArg (fun z : ((B ⧸ n₁) × (B ⧸ n₂))ˣ => (z : (B ⧸ n₁) × (B ⧸ n₂)).2) hb
      simpa [ρ] using this
    refine ⟨QuotientGroup.mk b, ?_⟩
    apply Units.ext
    show ((Θ b : (B ⧸ n₂)ˣ) : B ⧸ n₂) = y
    rw [hΘ, hb1, hb2]; simp
  have hfin' := QR.finite_of_surjective (MonoidHom.toAdditive Θ') hsurj hfin
  haveI : CharZero (B ⧸ n₂) := charZero_of_injective_algebraMap (algebraMap k (B ⧸ n₂)).injective
  exact units_not_finite (B ⧸ n₂) hfin'

theorem not_cokFin_of_reduced [IsReduced B] (φ : A →ₐ[k] B) (hφ : ¬ Function.Surjective φ) :
    ¬ CokFin (φ : A →+* B) := by
  classical
  intro hfin
  haveI : IsArtinianRing B := IsArtinianRing.of_finite k B
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  let ψ : ∀ I : MaximalSpectrum B, A →+* B ⧸ I.asIdeal :=
    fun I => (Ideal.Quotient.mk I.asIdeal).comp (φ : A →+* B)
  have hsurj : ∀ I : MaximalSpectrum B, Function.Surjective (ψ I) := by
    intro I
    by_contra hI
    haveI : I.asIdeal.IsMaximal := I.isMaximal
    exact not_cokFin_of_quotient φ I.asIdeal (fun h => hI (fun y => by
      obtain ⟨a, ha⟩ := h y; exact ⟨a, ha⟩)) hfin
  have hdist : ∀ I J : MaximalSpectrum B, I ≠ J → RingHom.ker (ψ I) ≠ RingHom.ker (ψ J) := by
    intro I J hIJ hk
    haveI := I.isMaximal
    haveI := J.isMaximal
    exact not_cokFin_of_coincide φ I.asIdeal J.asIdeal (fun h => hIJ (MaximalSpectrum.ext h))
      (hsurj I) (hsurj J) hk hfin
  apply hφ
  intro b
  haveI : Finite (MaximalSpectrum B) := inferInstance
  have hmax : ∀ I : MaximalSpectrum B, (RingHom.ker (ψ I)).IsMaximal := by
    intro I
    haveI : I.asIdeal.IsMaximal := I.isMaximal
    letI : Field (B ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    exact RingHom.ker_isMaximal_of_surjective (ψ I) (hsurj I)
  have hcop : Pairwise (Function.onFun IsCoprime (fun I : MaximalSpectrum B => RingHom.ker (ψ I))) := by
    intro I J hIJ
    haveI := hmax I
    haveI := hmax J
    exact Ideal.isCoprime_iff_sup_eq.2 (Ideal.IsMaximal.coprime_of_ne inferInstance inferInstance
      (hdist I J hIJ))
  choose a ha using fun I : MaximalSpectrum B => hsurj I (Ideal.Quotient.mk I.asIdeal b)
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hcop a
  refine ⟨r, ?_⟩
  apply (IsArtinianRing.equivPi B).injective
  funext I
  have h1 : ψ I r = ψ I (a I) := by
    have := hr I
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
    exact this
  rw [ha I] at h1
  exact h1

end KLOS.Link.Red

end
