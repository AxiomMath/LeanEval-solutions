module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs

set_option maxSynthPendingDepth 3

/-!
# S3: fibre algebras of finite étale algebras
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.S893.S3

open KLOS

section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
  (m : Ideal A) [m.IsMaximal]

/-- The fibre algebra `B/mB` of an étale algebra over a maximal ideal is reduced. -/
theorem isReduced_fibre : IsReduced (B ⧸ m.map (algebraMap A B)) := by
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have h1 : IsReduced ((A ⧸ m) ⊗[A] B) := by
    haveI : Algebra.Etale (A ⧸ m) ((A ⧸ m) ⊗[A] B) := inferInstance
    haveI := Algebra.FormallyUnramified.isReduced_of_field (A ⧸ m) ((A ⧸ m) ⊗[A] B)
    exact this
  let e : (B ⧸ m.map (algebraMap A B)) ≃+* (A ⧸ m) ⊗[A] B :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B m).toRingEquiv.trans
      (Algebra.TensorProduct.comm A B (A ⧸ m)).toRingEquiv
  exact isReduced_of_injective e.toRingHom e.injective


/-- Descent of splitting: if every prime `Q` of `B` over `m` has `A → B/Q` surjective, then the
fibre algebra of the finite étale `B` is split. -/
theorem split_of_residue_surj [Module.Finite A B]
    (hres : ∀ Q : Ideal B, Q.IsPrime → m.map (algebraMap A B) ≤ Q →
      Function.Surjective (algebraMap A (B ⧸ Q))) :
    ∃ d, IsSplitAlg (algebraMap A B) m d := by
  classical
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  set E := B ⧸ m.map (algebraMap A B) with hE
  haveI : IsReduced E := isReduced_fibre (B := B) m
  haveI : Module.Finite A E := inferInstance
  haveI : Module.Finite (A ⧸ m) E := Module.Finite.of_restrictScalars_finite A (A ⧸ m) E
  haveI : IsArtinianRing E := isArtinian_of_tower (A ⧸ m) inferInstance
  let e : E ≃ₐ[A] ∀ I : MaximalSpectrum E, E ⧸ I.asIdeal :=
    (IsArtinianRing.equivPi E).restrictScalars A
  have hker : ∀ I : MaximalSpectrum E, m ≤ RingHom.ker (algebraMap A (E ⧸ I.asIdeal)) := by
    intro I a ha
    rw [RingHom.mem_ker]
    have : algebraMap A (E ⧸ I.asIdeal) a = Ideal.Quotient.mk I.asIdeal (algebraMap A E a) := rfl
    rw [this]
    have : algebraMap A E a = 0 := by
      show Ideal.Quotient.mk _ (algebraMap A B a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
    rw [this, map_zero]
  let f : ∀ I : MaximalSpectrum E, (A ⧸ m) ≃ₐ[A] (E ⧸ I.asIdeal) := fun I =>
    AlgEquiv.ofBijective (Ideal.Quotient.liftₐ m (Algebra.ofId A (E ⧸ I.asIdeal)) (hker I)) (by
      constructor
      · exact RingHom.injective (Ideal.Quotient.liftₐ m (Algebra.ofId A (E ⧸ I.asIdeal))
          (hker I)).toRingHom
      · intro x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        set Q : Ideal B := I.asIdeal.comap (Ideal.Quotient.mk (m.map (algebraMap A B))) with hQ
        haveI : Q.IsPrime := Ideal.comap_isPrime _ _
        have hmQ : m.map (algebraMap A B) ≤ Q := by
          intro z hz
          rw [hQ, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hz]
          exact I.asIdeal.zero_mem
        obtain ⟨a, ha⟩ := hres Q ‹_› hmQ (Ideal.Quotient.mk Q b)
        refine ⟨Ideal.Quotient.mk m a, ?_⟩
        have hb : b - algebraMap A B a ∈ Q := by
          rw [← Ideal.Quotient.eq]; exact ha.symm
        rw [hQ, Ideal.mem_comap, map_sub] at hb
        have := Ideal.Quotient.eq.2 hb
        exact this.symm)
  haveI : Finite (MaximalSpectrum E) := inferInstance
  haveI : Fintype (MaximalSpectrum E) := Fintype.ofFinite _
  let g : (Fin (Fintype.card (MaximalSpectrum E)) → A ⧸ m) ≃ₐ[A] (MaximalSpectrum E → A ⧸ m) :=
    AlgEquiv.piCongrLeft A (fun _ => A ⧸ m) (Fintype.equivFin (MaximalSpectrum E)).symm
  refine ⟨Fintype.card (MaximalSpectrum E), ?_⟩
  have h : (algebraMap A B).toAlgebra = ‹Algebra A B› := Algebra.algebra_ext _ _ (fun r => rfl)
  unfold IsSplitAlg
  rw [h]
  exact ⟨e.trans ((AlgEquiv.piCongrRight fun I => (f I).symm).trans g.symm)⟩


/-- A surjective `A`-algebra map from `Fin n → R` onto a domain `F` has `A → F` surjective, if
`A → R` is surjective. -/
theorem surj_of_pi_surj {A R F : Type u} [CommRing A] [CommRing R] [CommRing F] [IsDomain F]
    [Algebra A R] [Algebra A F] (n : ℕ) (hR : Function.Surjective (algebraMap A R))
    (g : (Fin n → R) →ₐ[A] F) (hg : Function.Surjective g) :
    Function.Surjective (algebraMap A F) := by
  classical
  have hidem : ∀ l, g (Pi.single l 1) = 0 ∨ g (Pi.single l 1) = 1 := by
    intro l
    have h : g (Pi.single l 1) * (g (Pi.single l 1) - 1) = 0 := by
      rw [mul_sub, mul_one, ← map_mul, ← sq]
      have : (Pi.single l (1 : R) : Fin n → R) ^ 2 = Pi.single l 1 := by
        ext j; by_cases hj : j = l <;> simp [Pi.single_apply, hj]
      rw [this, sub_self]
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  have hsum : ∑ l, g (Pi.single l 1) = 1 := by
    rw [← map_sum]
    have : ∑ l, (Pi.single l (1 : R) : Fin n → R) = 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_one]
  have hex : ∃ l, g (Pi.single l 1) = 1 := by
    by_contra hcon
    push Not at hcon
    have : ∑ l, g (Pi.single l 1) = 0 :=
      Finset.sum_eq_zero fun l _ => (hidem l).resolve_right (hcon l)
    rw [this] at hsum
    exact zero_ne_one hsum
  obtain ⟨l, hl⟩ := hex
  have hoth : ∀ j, j ≠ l → g (Pi.single j 1) = 0 := by
    intro j hj
    have : (Pi.single j (1 : R) : Fin n → R) * Pi.single l 1 = 0 := by
      ext i
      by_cases h1 : i = j
      · subst h1; simp [Pi.single_apply, hj]
      · simp [Pi.single_apply, h1]
    have h2 := congrArg g this
    rwa [map_mul, hl, mul_one, map_zero] at h2
  intro y
  obtain ⟨x, rfl⟩ := hg y
  choose a ha using fun j => hR (x j)
  refine ⟨a l, ?_⟩
  have hx : x = ∑ j, algebraMap A (Fin n → R) (a j) * Pi.single j (1 : R) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, ha]
  rw [hx, map_sum, Finset.sum_eq_single l]
  · rw [map_mul, AlgHom.commutes, hl, mul_one]
  · intro j _ hj
    rw [map_mul, hoth j hj, mul_zero]
  · simp


/-- If `B ↪ B'` is an injective `A`-algebra map with `B'` integral over `A` and `B'` split over
`m`, then every prime `Q` of `B` over `m` has `A → B/Q` surjective. -/
theorem residue_surj_of_hom {B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B'] [Algebra.IsIntegral A B'] (φ : B →ₐ[A] B')
    (hφ : Function.Injective φ) (m : Ideal A) [m.IsMaximal] (n : ℕ)
    (hs : IsSplitAlg (algebraMap A B') m n) (Q : Ideal B) [Q.IsPrime]
    (hQ : m.map (algebraMap A B) ≤ Q) : Function.Surjective (algebraMap A (B ⧸ Q)) := by
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI : Algebra B B' := φ.toRingHom.toAlgebra
  haveI : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq (fun a => (φ.commutes a).symm)
  haveI : Algebra.IsIntegral B B' := Algebra.IsIntegral.tower_top A
  have hker : RingHom.ker (algebraMap B B') ≤ Q := by
    intro x hx
    have : φ x = 0 := hx
    rw [← map_zero φ] at this
    rw [hφ this]; exact Q.zero_mem
  obtain ⟨P, -, hP, hPQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := B)
    (S := B') Q (⊥ : Ideal B') (by
      intro x hx
      exact hker (by simpa [Ideal.mem_comap] using hx))
  have hPQ' : P.comap φ = Q := hPQ
  have hmP : m.map (algebraMap A B') ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    have h1 : m ≤ Q.comap (algebraMap A B) := Ideal.map_le_iff_le_comap.1 hQ
    intro a ha
    have := h1 ha
    rw [Ideal.mem_comap] at this ⊢
    rw [← hPQ', Ideal.mem_comap] at this
    simpa using this
  haveI := hP
  have h : (B' ⧸ m.map (algebraMap A B')) ≃ₐ[A] (Fin n → A ⧸ m) := by
    have h0 : (algebraMap A B').toAlgebra = ‹Algebra A B'› := Algebra.algebra_ext _ _ (fun r => rfl)
    have := hs
    unfold IsSplitAlg at this
    rw [h0] at this
    exact this.some
  let g : (Fin n → A ⧸ m) →ₐ[A] (B' ⧸ P) :=
    (Ideal.Quotient.factorₐ A hmP).comp h.symm.toAlgHom
  have hg : Function.Surjective g :=
    (Ideal.Quotient.factor_surjective hmP).comp h.symm.surjective
  have hF : Function.Surjective (algebraMap A (B' ⧸ P)) :=
    surj_of_pi_surj n (Ideal.Quotient.mk_surjective) g hg
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, hc⟩ := hF (Ideal.Quotient.mk P (φ b))
  refine ⟨c, ?_⟩
  have hinj : Function.Injective (Ideal.quotientMap P (φ : B →+* B') (le_of_eq hPQ'.symm)) :=
    Ideal.quotientMap_injective' (f := (φ : B →+* B')) (J := Q) (H := le_of_eq hPQ'.symm)
      (le_of_eq hPQ')
  have h1 : Ideal.quotientMap P (φ : B →+* B') (le_of_eq hPQ'.symm)
      (algebraMap A (B ⧸ Q) c) = algebraMap A (B' ⧸ P) c := by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.quotientMap_mk]
    show Ideal.Quotient.mk P (φ (algebraMap A B c)) = _
    rw [φ.commutes, Ideal.Quotient.mk_algebraMap]
  apply hinj
  rw [h1, Ideal.quotientMap_mk]
  exact hc

end

end KLOS.S893.S3

end
