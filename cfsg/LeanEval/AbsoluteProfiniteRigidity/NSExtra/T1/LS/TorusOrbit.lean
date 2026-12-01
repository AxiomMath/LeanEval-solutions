module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.QuasirandomSub
public import Mathlib

/-!
# T1-LS: the torus-orbit minimal degree lemma

If a finite field's additive group `A = φ(F)` sits in `S` and an element `t ∈ S` acts on it by
multiplication by `c ∈ Fˣ`, then every complex representation of `S` that is non-trivial on `A`
has dimension `≥ orderOf c`.

## Main results

* `le_dim_of_torus_orbit`: the dimension bound for representations non-trivial on `A`.
* `isQuasirandom_of_torus_orbit`, `isQuasirandom_of_torus_orbit_cover`: the resulting
  quasirandomness of `S`, resp. of a quasisimple cover.

## Blueprint

Node `LS-Sz` (torus-orbit lemma) of `BLUEPRINT.md`; used by `LS/Suzuki.lean` and `LS/ReeG2.lean`.

## References

* V. Landazuri, G. Seitz, J. Algebra 32 (1974) (the minimal degree method for rank one groups).
* N. Nikolov, D. Segal, Ann. Math. 165 (2007) (arXiv 1102.3037).
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1

open Module

namespace TorusOrbit

section Linear

variable {A V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A commuting family of operators on a finite-dimensional complex space has a common
eigenvector inside any non-zero invariant subspace. -/
theorem exists_common_eigenvector [FiniteDimensional ℂ V] (P : A → Module.End ℂ V)
    (hcomm : ∀ a b, Commute (P a) (P b)) (s : Finset A) (X : Submodule ℂ V)
    (hX : ∀ a, ∀ x ∈ X, P a x ∈ X) (hne : X ≠ ⊥) :
    ∃ v ∈ X, v ≠ 0 ∧ ∀ a ∈ s, ∃ μ : ℂ, P a v = μ • v := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv, hv0, by simp⟩
  | insert j s hj ih =>
    haveI : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hne
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((P j).restrict (fun x hx => hX j x hx))
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    set X' : Submodule ℂ V := X ⊓ LinearMap.ker (P j - μ • 1) with hX'
    have hw' : (w : V) ∈ X' := by
      refine ⟨w.2, ?_⟩
      have := hw.apply_eq_smul
      have h2 : P j (w : V) = μ • (w : V) := congrArg Subtype.val this
      simp [h2]
    have hne' : X' ≠ ⊥ := by
      intro h
      rw [h] at hw'
      have : (w : V) = 0 := hw'
      exact hw.2 (Subtype.ext this)
    have hinv : ∀ a, ∀ x ∈ X', P a x ∈ X' := by
      rintro a x ⟨hx, hx2⟩
      refine ⟨hX a x hx, ?_⟩
      have h0 : (P j - μ • 1) x = 0 := hx2
      show (P j - μ • 1) (P a x) = 0
      have : (P j - μ • 1) (P a x) = P a ((P j - μ • 1) x) := by
        simp [LinearMap.sub_apply, ← Module.End.mul_apply, (hcomm a j).eq]
      rw [this, h0, map_zero]
    obtain ⟨v, hvX', hv0, hv⟩ := ih X' hinv hne'
    refine ⟨v, hvX'.1, hv0, fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · refine ⟨μ, ?_⟩
      have : (P a - μ • 1) v = 0 := hvX'.2
      simpa [sub_eq_zero] using this
    · exact hv a ha

/-- Simultaneous eigenvectors with distinct eigencharacters are linearly independent. -/
theorem linearIndependent_of_eigen {ι : Type*} (P : A → Module.End ℂ V)
    (hcomm : ∀ a b, Commute (P a) (P b))
    (χ : ι → A → ℂ) (hχ : Function.Injective χ) (v : ι → V)
    (hv : ∀ i a, P a (v i) = χ i a • v i) (hv0 : ∀ i, v i ≠ 0) : LinearIndependent ℂ v := by
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo P
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  refine (hind.comp hχ).linearIndependent _ (fun i => ?_) hv0
  simp only [Function.comp_apply, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
  exact fun a => ⟨1, by simp [hv i a]⟩

end Linear

end TorusOrbit

open TorusOrbit in
/-- **Torus-orbit lemma.**  If `A = φ(F) ≤ S` (`φ : Multiplicative F →* S`) and `t ∈ S` acts by
`t φ(u) t⁻¹ = φ(c u)`, then every representation of `S` which is non-trivial on `A` has
dimension `≥ orderOf c`. -/
theorem le_dim_of_torus_orbit {S : Type*} [Group S] [Finite S] {F : Type*} [Field F] [Fintype F]
    (φ : Multiplicative F →* S) (t : S) (c : Fˣ)
    (ht : ∀ u, t * φ u * t⁻¹ = φ (.ofAdd ((c : F) * u.toAdd)))
    {n : ℕ} (ρ : S →* GL (Fin n) ℂ) (hρ : ρ.comp φ ≠ 1) : orderOf c ≤ n := by
  classical
  let R : S →* Module.End ℂ (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toMonoidHom.comp ((Units.coeHom _).comp ρ)
  have hRinv : ∀ g : S, ∀ v : Fin n → ℂ, v ≠ 0 → R g v ≠ 0 := by
    intro g v hv h0
    have : R g⁻¹ (R g v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [h0, map_zero] at this
    exact hv this.symm
  set P : Multiplicative F → Module.End ℂ (Fin n → ℂ) := fun a => R (φ a) with hP
  have hcomm : ∀ a b, Commute (P a) (P b) := fun a b => by
    have : Commute a b := Commute.all a b
    exact (this.map φ).map R
  have hPmul : ∀ a b, P (a * b) = P a * P b := fun a b => by simp [hP]
  obtain ⟨a₀, ha₀⟩ : ∃ a, P a ≠ 1 := by
    by_contra hcon
    push Not at hcon
    apply hρ
    ext a : 2
    have h1 := hcon (Multiplicative.ofAdd a)
    have h2 : R (φ (Multiplicative.ofAdd a)) = R 1 := by rw [map_one]; exact h1
    have h3 : ((ρ (φ (Multiplicative.ofAdd a)) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).injective
        (by simpa [R] using h2)
    have : ρ (φ (Multiplicative.ofAdd a)) = 1 := Units.ext h3
    simp [this]
  set T := P a₀ with hT
  set X : Submodule ℂ (Fin n → ℂ) := LinearMap.range (T - 1) with hX
  have hXne : X ≠ ⊥ := by
    intro h
    apply ha₀
    have : T - 1 = 0 := LinearMap.range_eq_bot.1 h
    exact sub_eq_zero.1 this
  have hXinv : ∀ a, ∀ x ∈ X, P a x ∈ X := by
    rintro a _ ⟨y, rfl⟩
    refine ⟨P a y, ?_⟩
    simp [LinearMap.sub_apply, ← Module.End.mul_apply]
    exact congrArg (fun f => f y) (hcomm a₀ a).eq
  obtain ⟨v, hvX, hv0, hv⟩ :=
    exists_common_eigenvector P hcomm Finset.univ X hXinv hXne
  choose! ψ hψ using fun a => hv a (Finset.mem_univ a)
  have hψmul : ∀ a b, ψ (a * b) = ψ a * ψ b := fun a b => by
    have h1 : P (a * b) v = (ψ a * ψ b) • v := by
      rw [hPmul, Module.End.mul_apply, hψ b, map_smul, hψ a, smul_smul, mul_comm]
    have h2 := hψ (a * b)
    rw [h1] at h2
    exact (smul_left_injective ℂ hv0 h2).symm
  have hψ1 : ψ 1 = 1 := by
    have h1 : P 1 v = (1 : ℂ) • v := by simp [hP]
    exact (smul_left_injective ℂ hv0 ((hψ 1).symm.trans h1))
  have hψne : ∀ a, ψ a ≠ 0 := fun a h0 => by
    have := hψmul a a⁻¹
    rw [mul_inv_cancel, hψ1, h0, zero_mul] at this
    exact one_ne_zero this
  -- the character `ψ` is non-trivial
  have hψa₀ : ψ a₀ ≠ 1 := by
    intro h1
    obtain ⟨y, hy⟩ := hvX
    have hTv : T v = v := by rw [hT, hψ a₀, h1, one_smul]
    set k := orderOf a₀ with hk
    have hkpos : 0 < k := orderOf_pos a₀
    have hTk : T ^ k = 1 := by
      rw [hT, hP]
      show (R (φ a₀)) ^ k = 1
      rw [← map_pow, ← map_pow, hk, pow_orderOf_eq_one, map_one, map_one]
    have hsum : (∑ i ∈ Finset.range k, T ^ i) * (T - 1) = 0 := by
      rw [geom_sum_mul, hTk, sub_self]
    have hTiv : ∀ i, (T ^ i) v = v := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, Module.End.mul_apply, hTv, ih]
    have h1' : (∑ i ∈ Finset.range k, T ^ i) v = (k : ℂ) • v := by
      rw [LinearMap.sum_apply]
      simp [hTiv]
      ext i; simp
    have h2 : (∑ i ∈ Finset.range k, T ^ i) v = 0 := by
      rw [← hy]
      have := congrArg (fun f => f y) hsum
      simpa [Module.End.mul_apply] using this
    rw [h1'] at h2
    rcases smul_eq_zero.1 h2 with h | h
    · exact hkpos.ne' (by exact_mod_cast h)
    · exact hv0 h
  have hψnt : ¬ ∀ z : F, ψ (.ofAdd z) = 1 := fun h => hψa₀ (by simpa using h a₀.toAdd)
  -- orbit of the eigenvector
  set k := orderOf c with hk
  let w : ℕ → Fin n → ℂ := fun i => R ((t⁻¹) ^ i) v
  have hconj : ∀ u, P u * R t⁻¹ = R t⁻¹ * P (.ofAdd ((c : F) * u.toAdd)) := by
    intro u
    have : φ u * t⁻¹ = t⁻¹ * φ (.ofAdd ((c : F) * u.toAdd)) := by
      rw [← ht u]; group
    simp only [hP, ← map_mul, this]
  have hw : ∀ i u, P u (w i) = ψ (.ofAdd (((c : F) ^ i) * u.toAdd)) • w i := by
    intro i
    induction i with
    | zero => intro u; simpa [w] using hψ u
    | succ i ih =>
      intro u
      have e1 : w (i + 1) = R t⁻¹ (w i) := by
        show R (t⁻¹ ^ (i + 1)) v = R t⁻¹ (R (t⁻¹ ^ i) v)
        rw [pow_succ', map_mul, Module.End.mul_apply]
      rw [e1, ← Module.End.mul_apply, hconj, Module.End.mul_apply, ih, map_smul]
      congr 3
      simp [pow_succ, mul_assoc]
  have hw0 : ∀ i, w i ≠ 0 := fun i => hRinv _ _ hv0
  let χ : Fin k → Multiplicative F → ℂ := fun i u => ψ (.ofAdd (((c : F) ^ (i : ℕ)) * u.toAdd))
  have hχ : Function.Injective χ := by
    intro i j hij
    by_contra hne
    have hne' : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
    have hcne : (c : F) ^ (i : ℕ) ≠ (c : F) ^ (j : ℕ) := by
      intro h
      have : c ^ (i : ℕ) = c ^ (j : ℕ) := Units.ext (by simpa using h)
      exact hne' (pow_injOn_Iio_orderOf i.2 j.2 this)
    set e : F := (c : F) ^ (i : ℕ) - (c : F) ^ (j : ℕ) with he
    have he0 : e ≠ 0 := sub_ne_zero.2 hcne
    apply hψnt
    intro z
    have h1 := congrFun hij (.ofAdd (e⁻¹ * z))
    simp only [χ, toAdd_ofAdd] at h1
    have h2 : (Multiplicative.ofAdd ((c : F) ^ (i : ℕ) * (e⁻¹ * z))) =
        Multiplicative.ofAdd ((c : F) ^ (j : ℕ) * (e⁻¹ * z)) * Multiplicative.ofAdd z := by
      rw [← ofAdd_add]
      congr 1
      field_simp
      rw [he]; ring
    rw [h2, hψmul] at h1
    have := hψne (Multiplicative.ofAdd ((c : F) ^ (j : ℕ) * (e⁻¹ * z)))
    have h3 : ψ (Multiplicative.ofAdd ((c : F) ^ (j : ℕ) * (e⁻¹ * z))) * ψ (Multiplicative.ofAdd z)
        = ψ (Multiplicative.ofAdd ((c : F) ^ (j : ℕ) * (e⁻¹ * z))) * 1 := by rw [mul_one]; exact h1
    exact mul_left_cancel₀ this h3
  have hli : LinearIndependent ℂ (fun i : Fin k => w i) :=
    linearIndependent_of_eigen P hcomm χ hχ (fun i => w i) (fun i a => hw i a)
      (fun i => hw0 i)
  have := hli.fintype_card_le_finrank
  simpa using this

/-- With `S` quasisimple and `φ` non-central: `S` is `orderOf c`-quasirandom. -/
theorem isQuasirandom_of_torus_orbit {S : Type*} [Group S] [Finite S] (hS : IsQuasisimple S)
    {F : Type*} [Field F] [Fintype F]
    (φ : Multiplicative F →* S) (t : S) (c : Fˣ)
    (ht : ∀ u, t * φ u * t⁻¹ = φ (.ofAdd ((c : F) * u.toAdd)))
    (hφ : ¬ φ.range ≤ Subgroup.center S) : IsQuasirandom S (orderOf c) := by
  intro n hn ρ
  have h1 : ρ.comp φ = 1 := by
    by_contra h
    exact absurd (le_dim_of_torus_orbit φ t c ht ρ h) (not_le.2 hn)
  have hN : Subgroup.normalClosure (Set.range φ) = ⊤ :=
    normalClosure_range_eq_top_of_quasisimple hS φ hφ
  have hle : Subgroup.normalClosure (Set.range φ) ≤ ρ.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    exact congrArg (fun ψ : Multiplicative F →* GL (Fin n) ℂ => ψ h) h1
  rw [hN] at hle
  exact MonoidHom.ext fun g => MonoidHom.mem_ker.1 (hle (Subgroup.mem_top g))

section Cover

variable {S : Type*} [Group S]

/-- In a group, if `c = x y x⁻¹ y⁻¹` is central then `x^k y = c^k y x^k`. -/
theorem pow_mul_eq_of_commutator_central (x y : S) (hc : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center S)
    (k : ℕ) : x ^ k * y = (x * y * x⁻¹ * y⁻¹) ^ k * y * x ^ k := by
  set c := x * y * x⁻¹ * y⁻¹ with hcdef
  have hcc : ∀ g : S, g * c = c * g := Subgroup.mem_center_iff.1 hc
  have hxy : x * y = c * (y * x) := by rw [hcdef]; group
  have hcomm : ∀ j : ℕ, Commute c (c ^ j) := fun j => (Commute.refl c).pow_right j
  induction k with
  | zero => simp
  | succ k ih =>
    calc x ^ (k + 1) * y = x ^ k * (x * y) := by rw [pow_succ, mul_assoc]
      _ = x ^ k * (c * (y * x)) := by rw [hxy]
      _ = c * (x ^ k * y) * x := by rw [← mul_assoc, hcc]; simp only [mul_assoc]
      _ = c * (c ^ k * y * x ^ k) * x := by rw [ih]
      _ = c ^ (k + 1) * y * x ^ (k + 1) := by
        rw [pow_succ' c, pow_succ x]; simp only [mul_assoc]

end Cover

open TorusOrbit in
/-- **Torus-orbit lemma for quasisimple covers.**  `S` quasisimple, with the data
`φ : Multiplicative F →* S/Z(S)`, `t ∈ S/Z(S)` living in `S/Z(S)`; if `|Z(S)|` is coprime to
`p = ringChar F` and `φ` is non-trivial then `S` is `orderOf c`-quasirandom. -/
theorem isQuasirandom_of_torus_orbit_cover {S : Type*} [Group S] [Finite S]
    (hS : IsQuasisimple S) {F : Type*} [Field F] [Fintype F]
    (φ : Multiplicative F →* S ⧸ Subgroup.center S) (t : S ⧸ Subgroup.center S) (c : Fˣ)
    (ht : ∀ u, t * φ u * t⁻¹ = φ (.ofAdd ((c : F) * u.toAdd))) (hφ : φ ≠ 1)
    (hcop : Nat.Coprime (Nat.card (Subgroup.center S)) (ringChar F)) :
    IsQuasirandom S (orderOf c) := by
  classical
  haveI := ringChar.charP F
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  set N := Nat.card (Subgroup.center S) with hN
  obtain ⟨s, -, hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  set m := N * s with hm
  have hmN : N ∣ m := Dvd.intro _ rfl
  have hzN : ∀ z ∈ Subgroup.center S, z ^ N = 1 := fun z hz => by
    have h : (⟨z, hz⟩ : Subgroup.center S) ^ Nat.card (Subgroup.center S) = 1 :=
      pow_card_eq_one'
    have h2 := congrArg Subtype.val h
    rw [hN]
    exact h2
  have hzm : ∀ z ∈ Subgroup.center S, z ^ m = 1 := fun z hz => by
    obtain ⟨j, hj⟩ := hmN
    rw [hj, pow_mul, hzN z hz, one_pow]
  have hkey : ∀ x y : S, (x : S ⧸ Subgroup.center S) = y → x ^ m = y ^ m := by
    intro x y hxy
    have hz : x⁻¹ * y ∈ Subgroup.center S := QuotientGroup.eq.1 hxy
    have hy : y = x * (x⁻¹ * y) := by group
    have hcz : Commute x (x⁻¹ * y) := by
      have := Subgroup.mem_center_iff.1 hz x
      exact this
    have h1 : y ^ m = (x * (x⁻¹ * y)) ^ m := congrArg (· ^ m) hy
    rw [hcz.mul_pow, hzm _ hz, mul_one] at h1
    exact h1.symm
  -- the torsion of `F`
  have hpow : ∀ u : Multiplicative F, u ^ p = 1 := fun u => by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul]
  have hφp : ∀ u, φ u ^ p = 1 := fun u => by rw [← map_pow, hpow, map_one]
  have hφm : ∀ u, φ u ^ m = φ u := fun u => by
    have : φ u ^ m = φ u ^ (p * (m / p) + m % p) := by rw [Nat.div_add_mod]
    rw [this, pow_add, pow_mul, hφp, one_pow, one_mul, hs, pow_one]
  choose l hl using fun u : Multiplicative F => QuotientGroup.mk_surjective (φ u)
  have hπm : ∀ u, (((l u) ^ m : S) : S ⧸ Subgroup.center S) = φ u := by
    intro u; rw [QuotientGroup.mk_pow, hl, hφm]
  have hcommlift : ∀ (x y : S) (u v : Multiplicative F), (x : S ⧸ Subgroup.center S) = φ u →
      (y : S ⧸ Subgroup.center S) = φ v → x * y = y * x := by
    intro x y u v hx hy
    set c0 := x * y * x⁻¹ * y⁻¹ with hc0def
    have hc0 : c0 ∈ Subgroup.center S := by
      rw [← QuotientGroup.eq_one_iff]
      simp only [c0, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hx, hy]
      have : φ u * φ v = φ v * φ u := by rw [← map_mul, ← map_mul, mul_comm]
      rw [this]; group
    have hxp : x ^ p ∈ Subgroup.center S := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hx, hφp]
    have h1 := pow_mul_eq_of_commutator_central x y hc0 p
    have h2 : c0 ^ p = 1 := by
      have h3 : c0 ^ p * (x ^ p * y) = x ^ p * y := by
        calc c0 ^ p * (x ^ p * y) = c0 ^ p * (y * x ^ p) := by
              rw [(Subgroup.mem_center_iff.1 hxp y)]
          _ = c0 ^ p * y * x ^ p := by rw [mul_assoc]
          _ = x ^ p * y := h1.symm
      exact mul_right_cancel (h3.trans (one_mul _).symm)
    have h4 : c0 ^ N = 1 := hzN _ hc0
    have h5 : orderOf c0 ∣ Nat.gcd N p := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h4)
      (orderOf_dvd_of_pow_eq_one h2)
    rw [hcop] at h5
    have h6 : c0 = 1 := orderOf_eq_one_iff.1 (Nat.dvd_one.1 h5)
    calc x * y = c0 * (y * x) := by rw [hc0def]; group
      _ = y * x := by rw [h6, one_mul]
  let φ' : Multiplicative F →* S := MonoidHom.mk' (fun u => l u ^ m) (by
    intro u v
    have h1 : l (u * v) ^ m = (l u * l v) ^ m := by
      apply hkey
      rw [QuotientGroup.mk_mul, hl, hl, hl, map_mul]
    show l (u * v) ^ m = l u ^ m * l v ^ m
    rw [h1]
    exact (show Commute (l u) (l v) from hcommlift (l u) (l v) u v (hl u) (hl v)).mul_pow m)
  have hφ'nc : ¬ φ'.range ≤ Subgroup.center S := by
    intro h
    apply hφ
    refine MonoidHom.ext fun u => ?_
    rw [← hπm u]
    exact (QuotientGroup.eq_one_iff _).2 (h (MonoidHom.mem_range.2 ⟨u, rfl⟩))
  obtain ⟨t', ht'⟩ := QuotientGroup.mk_surjective t
  refine isQuasirandom_of_torus_orbit hS φ' t' c (fun u => ?_) hφ'nc
  show t' * l u ^ m * t'⁻¹ = l (.ofAdd ((c : F) * u.toAdd)) ^ m
  rw [← conj_pow]
  apply hkey
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ht', hl]
  exact ht u

end NikolovSegal.KeyThm.T1
