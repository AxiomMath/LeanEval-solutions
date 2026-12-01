module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs

set_option maxSynthPendingDepth 3

/-!
# Pure algebra for `Split.split_of_isSplitAlg`

If `B / mB ≅ (A/m)^n` and `q` is a prime of `B` over `m`, then `A_m → B_q` is unramified with
trivial residue extension.
-/

@[expose] public noncomputable section

open Classical

universe u

namespace KLOS.Split.Glue

theorem exists_idem {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (m : Ideal A)
    [m.IsMaximal] (n : ℕ) (hs : KLOS.IsSplitAlg φ m n) (q : Ideal B) [q.IsPrime]
    (hq : q.comap φ = m) :
    ∃ e : B, e ∉ q ∧ (∀ x ∈ q, x * e ∈ m.map φ) ∧ ∀ b : B, ∃ a : A, b - φ a ∈ q := by
  letI := φ.toAlgebra
  obtain ⟨e'⟩ := hs
  let ρ : B →+* (Fin n → A ⧸ m) :=
    (e' : (B ⧸ m.map φ) ≃ₐ[A] (Fin n → A ⧸ m)).toAlgHom.toRingHom.comp
      (Ideal.Quotient.mk (m.map φ))
  have hρs : Function.Surjective ρ := e'.surjective.comp Ideal.Quotient.mk_surjective
  have hker : ∀ x, ρ x = 0 ↔ x ∈ m.map φ := fun x => by
    show e' (Ideal.Quotient.mk (m.map φ) x) = 0 ↔ _
    rw [map_eq_zero_iff _ e'.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hmq : m.map φ ≤ q := Ideal.map_le_iff_le_comap.2 (hq ▸ le_rfl)
  have hρa : ∀ a, ρ (φ a) = fun _ => Ideal.Quotient.mk m a := fun a => by
    show e' (Ideal.Quotient.mk (m.map φ) (algebraMap A B a)) = _
    have : Ideal.Quotient.mk (m.map φ) (algebraMap A B a) = algebraMap A (B ⧸ m.map φ) a := rfl
    rw [this, e'.commutes]; rfl
  choose b hb using fun j : Fin n => hρs (Pi.single j 1)
  have hbb : ∀ j, b j * (1 - b j) ∈ q := fun j => hmq ((hker _).1 (by
    simp [hb j, Pi.single_apply, funext_iff]))
  have hbbj : ∀ i j, i ≠ j → b i * b j ∈ q := fun i j hij => hmq ((hker _).1 (by
    simp [hb i, hb j]; ext k; by_cases h : k = i <;> simp [Pi.single_apply, h, hij.symm]))
  have hsum : ∑ j, b j - 1 ∈ q := hmq ((hker _).1 (by
    simp [map_sum, hb]; ext k; simp [Finset.sum_apply, Pi.single_apply]))
  obtain ⟨i, hi⟩ : ∃ i, b i ∉ q := by
    by_contra hcon
    push Not at hcon
    exact (Ideal.IsPrime.ne_top ‹q.IsPrime›) (Ideal.eq_top_of_isUnit_mem q
      (x := 1) (by
        have h1 : ∑ j, b j ∈ q := Ideal.sum_mem q fun j _ => hcon j
        have := q.sub_mem h1 hsum
        rwa [sub_sub_cancel] at this) isUnit_one)
  have hKe : ∀ x, ρ (x * b i) = Pi.single i (ρ x i) := fun x => by
    rw [map_mul, hb]; ext k
    by_cases h : k = i <;> simp [Pi.single_apply, h]
  refine ⟨b i, hi, fun x hx => ?_, fun c => ?_⟩
  · rw [← hker]
    rw [hKe]
    by_contra hne
    have hc : ρ x i ≠ 0 := fun h0 => hne (by rw [h0]; simp)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ρ x i)
    obtain ⟨d, hd⟩ := ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 ‹_›).mul_inv_cancel hc
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective d
    have h1 : b i - φ a' * (x * b i) ∈ m.map φ := by
      rw [← hker, map_sub, map_mul, hKe, hρa, hb]
      ext k
      by_cases h : k = i
      · simp [h, ha', mul_comm d, hd]
      · simp [Pi.single_apply, h]
    exact hi (by simpa using q.add_mem (hmq h1) (q.mul_mem_left (φ a') (q.mul_mem_right (b i) hx)))
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ρ c i)
    refine ⟨a, ?_⟩
    have : (c - φ a) * b i ∈ q := hmq ((hker _).1 (by
      rw [hKe, map_sub, hρa]; simp [ha]))
    exact (‹q.IsPrime›.mem_or_mem this).resolve_right hi

theorem local_data {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (m : Ideal A)
    [m.IsMaximal] (n : ℕ) (hs : KLOS.IsSplitAlg φ m n) (q : Ideal B) [q.IsPrime]
    (hq : q.comap φ = m) (A' B' : Type u) [CommRing A'] [CommRing B'] [Algebra A A']
    [IsLocalization.AtPrime A' m] [Algebra B B'] [IsLocalization.AtPrime B' q]
    [IsLocalRing A'] [IsLocalRing B'] (ψ : A' →+* B') [IsLocalHom ψ]
    (hψ : ψ.comp (algebraMap A A') = (algebraMap B B').comp φ) :
    Ideal.map ψ (IsLocalRing.maximalIdeal A') = IsLocalRing.maximalIdeal B' ∧
      Function.Bijective (IsLocalRing.ResidueField.map ψ) := by
  obtain ⟨e, he, hxe, hsurj⟩ := exists_idem φ m n hs q hq
  have hmq : m.map φ ≤ q := Ideal.map_le_iff_le_comap.2 (hq ▸ le_rfl)
  have hmaxB : Ideal.map (algebraMap B B') q = IsLocalRing.maximalIdeal B' :=
    IsLocalization.AtPrime.map_eq_maximalIdeal q B'
  have hmaxA : Ideal.map (algebraMap A A') m = IsLocalRing.maximalIdeal A' :=
    IsLocalization.AtPrime.map_eq_maximalIdeal m A'
  have hunit : IsUnit (algebraMap B B' e) :=
    IsLocalization.map_units B' (⟨e, he⟩ : q.primeCompl)
  have hqmem : ∀ x ∈ q, algebraMap B B' x ∈ Ideal.map ψ (IsLocalRing.maximalIdeal A') := by
    intro x hx
    rw [← hmaxA, Ideal.map_map, hψ, ← Ideal.map_map]
    refine (Ideal.mul_unit_mem_iff_mem _ hunit).1 ?_
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (hxe x hx)
  have h1 : Ideal.map ψ (IsLocalRing.maximalIdeal A') = IsLocalRing.maximalIdeal B' := by
    apply le_antisymm
    · rw [← hmaxA, Ideal.map_map, hψ, ← Ideal.map_map, ← hmaxB]
      exact Ideal.map_mono hmq
    · rw [← hmaxB]
      exact Ideal.map_le_iff_le_comap.2 fun x hx => hqmem x hx
  refine ⟨h1, (IsLocalRing.ResidueField.map ψ).injective, ?_⟩
  have hres : ∀ b : B, IsLocalRing.residue B' (algebraMap B B' b) ∈
      (IsLocalRing.ResidueField.map ψ).fieldRange := by
    intro b
    obtain ⟨a, ha⟩ := hsurj b
    have hmem : algebraMap B B' b - algebraMap B B' (φ a) ∈ IsLocalRing.maximalIdeal B' := by
      rw [← map_sub, ← hmaxB]; exact Ideal.mem_map_of_mem _ ha
    have : IsLocalRing.residue B' (algebraMap B B' b) =
        IsLocalRing.residue B' (algebraMap B B' (φ a)) := by
      have h0 := (IsLocalRing.residue_eq_zero_iff _).2 hmem
      rw [map_sub] at h0
      exact sub_eq_zero.1 h0
    rw [this]
    refine ⟨IsLocalRing.residue A' (algebraMap A A' a), ?_⟩
    show _ = _
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    exact (RingHom.congr_fun hψ a)
  intro z
  obtain ⟨b', rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨b, s, hbs⟩ := IsLocalization.exists_mk'_eq q.primeCompl b'
  have hs0 : IsLocalRing.residue B' (algebraMap B B' (s : B)) ≠ 0 := by
    have := (IsLocalization.map_units B' s).map (IsLocalRing.residue B')
    exact this.ne_zero
  have heq : IsLocalRing.residue B' b' = IsLocalRing.residue B' (algebraMap B B' b) *
      (IsLocalRing.residue B' (algebraMap B B' (s : B)))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hs0, ← map_mul]
    congr 1
    rw [← hbs]; exact IsLocalization.mk'_spec B' b s
  have hmem : IsLocalRing.residue B' b' ∈ (IsLocalRing.ResidueField.map ψ).fieldRange := by
    rw [heq]
    refine Subfield.mul_mem _ (hres b) (Subfield.inv_mem _ ?_)
    have := hres (s : B)
    exact this
  exact (RingHom.mem_fieldRange).1 hmem

theorem prime_eq_ker {B K : Type u} [CommRing B] [CommRing K] (hK : IsField K) (n : ℕ)
    (ρ : B →+* (Fin n → K)) (hρ : Function.Surjective ρ) (q : Ideal B) [hq : q.IsPrime]
    (hker : RingHom.ker ρ ≤ q) :
    ∃ i, q = RingHom.ker ((Pi.evalRingHom (fun _ : Fin n => K) i).comp ρ) := by
  choose b hb using fun j : Fin n => hρ (Pi.single j 1)
  have hmq : ∀ x, ρ x = 0 → x ∈ q := fun x hx => hker hx
  have hbb : ∀ j, b j * (1 - b j) ∈ q := fun j => hmq _ (by
    simp [hb j, Pi.single_apply, funext_iff])
  have hsum : ∑ j, b j - 1 ∈ q := hmq _ (by
    simp [map_sum, hb]; ext k; simp [Finset.sum_apply, Pi.single_apply])
  obtain ⟨i, hi⟩ : ∃ i, b i ∉ q := by
    by_contra hcon
    push Not at hcon
    exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q
      (x := 1) (by
        have h1 : ∑ j, b j ∈ q := Ideal.sum_mem q fun j _ => hcon j
        have := q.sub_mem h1 hsum
        rwa [sub_sub_cancel] at this) isUnit_one)
  have hKe : ∀ x, ρ (x * b i) = Pi.single i (ρ x i) := fun x => by
    rw [map_mul, hb]; ext k
    by_cases h : k = i <;> simp [Pi.single_apply, h]
  refine ⟨i, ?_⟩
  ext x
  rw [RingHom.mem_ker]
  show x ∈ q ↔ ρ x i = 0
  constructor
  · intro hx
    by_contra hc
    obtain ⟨d, hd⟩ := hK.mul_inv_cancel hc
    obtain ⟨y, hy⟩ := hρ (fun _ => d)
    have h1 : b i - y * (x * b i) ∈ q := hmq _ (by
      rw [map_sub, map_mul, hKe, hy, hb]
      ext k
      by_cases h : k = i
      · simp [h, mul_comm d, hd]
      · simp [Pi.single_apply, h])
    exact hi (by simpa using q.add_mem h1 (q.mul_mem_left y (q.mul_mem_right (b i) hx)))
  · intro h0
    have : x * b i ∈ q := hmq _ (by rw [hKe, h0]; simp)
    exact (hq.mem_or_mem this).resolve_right hi

theorem exists_coord {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (m : Ideal A)
    [m.IsMaximal] (n : ℕ) (hs : KLOS.IsSplitAlg φ m n) :
    ∃ ρ : B →+* (Fin n → A ⧸ m), Function.Surjective ρ ∧
      (∀ a, ρ (φ a) = fun _ => Ideal.Quotient.mk m a) ∧ RingHom.ker ρ = m.map φ := by
  letI := φ.toAlgebra
  obtain ⟨e'⟩ := hs
  refine ⟨(e' : (B ⧸ m.map φ) ≃ₐ[A] (Fin n → A ⧸ m)).toAlgHom.toRingHom.comp
      (Ideal.Quotient.mk (m.map φ)), e'.surjective.comp Ideal.Quotient.mk_surjective,
      fun a => ?_, ?_⟩
  · show e' (Ideal.Quotient.mk (m.map φ) (algebraMap A B a)) = _
    have : Ideal.Quotient.mk (m.map φ) (algebraMap A B a) = algebraMap A (B ⧸ m.map φ) a := rfl
    rw [this, e'.commutes]; rfl
  · ext x
    show e' (Ideal.Quotient.mk (m.map φ) x) = 0 ↔ _
    rw [map_eq_zero_iff _ e'.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem fibre_param {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (m : Ideal A)
    [m.IsMaximal] (n : ℕ) (hs : KLOS.IsSplitAlg φ m n) :
    ∃ f : Fin n → PrimeSpectrum B, Function.Injective f ∧
      Set.range f = {q : PrimeSpectrum B | q.asIdeal.comap φ = m} := by
  obtain ⟨ρ, hρs, hρa, hker⟩ := exists_coord φ m n hs
  have hK : IsField (A ⧸ m) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 ‹_›
  let ev : Fin n → B →+* (A ⧸ m) := fun i => (Pi.evalRingHom (fun _ : Fin n => A ⧸ m) i).comp ρ
  have hevs : ∀ i, Function.Surjective (ev i) := fun i =>
    (Function.surjective_eval i).comp hρs
  haveI : ∀ i, (RingHom.ker (ev i)).IsPrime := fun i =>
    RingHom.ker_isPrime (ev i)
  have hcomap : ∀ i, (RingHom.ker (ev i)).comap φ = m := fun i => by
    ext x
    rw [Ideal.mem_comap, RingHom.mem_ker]
    show ρ (φ x) i = 0 ↔ _
    rw [hρa]; exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨fun i => ⟨RingHom.ker (ev i), inferInstance⟩, fun i j hij => ?_, ?_⟩
  · by_contra hne
    obtain ⟨b, hb⟩ := hρs (Pi.single i 1)
    have h1 : b ∈ RingHom.ker (ev j) := by
      show ρ b j = 0
      rw [hb]; simp [Pi.single_apply, Ne.symm hne]
    have h2 : b ∉ RingHom.ker (ev i) := by
      show ¬ ρ b i = 0
      rw [hb]; simp
    have := congrArg PrimeSpectrum.asIdeal hij
    simp only at this
    exact h2 (this ▸ h1)
  · ext q
    constructor
    · rintro ⟨i, rfl⟩; exact hcomap i
    · intro hq
      have hle : RingHom.ker ρ ≤ q.asIdeal := by
        rw [hker, Ideal.map_le_iff_le_comap, hq]
      obtain ⟨i, hi⟩ := prime_eq_ker hK n ρ hρs q.asIdeal hle
      exact ⟨i, PrimeSpectrum.ext hi.symm⟩

end KLOS.Split.Glue

end
