module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.GenericSmooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Incidence

set_option maxSynthPendingDepth 3

/-!
# Smoothness of general linear sections of a smooth algebra (affine, char 0)

Let `B` be a smooth `k`-algebra (char `0`), `b : ι → B`, `π : ι → ρ` such that for each `i : ρ`
the `b_m` (`π m = i`) have no common zero.  Then for general `c : ι → k` the quotient of `B` by the
`ρ`-many elements `∑_{π m = i} c_m b_m` is smooth over `k`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Bertini.SmoothCI

open MvPolynomial

variable {k : Type u} [Field k] [CharZero k] (B : Type u) [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
  (π : ι → ρ) (b : ι → B)

/-- The ideal of the `ρ` linear combinations. -/
def cutIdeal (c : ι → k) : Ideal B :=
  Ideal.span (Set.range fun i : ρ => ∑ m ∈ Finset.univ.filter (fun m => π m = i),
    algebraMap k B (c m) * b m)

theorem exists_ne_zero_smooth_cut
    (hb : ∀ q : PrimeSpectrum B, ∀ i : ρ, ∃ m, π m = i ∧ b m ∉ q.asIdeal) :
    ∃ F : MvPolynomial ι k, F ≠ 0 ∧ ∀ c : ι → k, MvPolynomial.eval c F ≠ 0 →
      Algebra.Smooth k (B ⧸ cutIdeal B π b c) := by
  classical
  have ha := fun i => exists_unit_combination B π b hb i
  haveI : Algebra.Smooth k (IncAlg B π b) := smooth_inc B π b ha
  haveI : Algebra.FiniteType (MvPolynomial ι k) (IncAlg B π b) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (MvPolynomial ι k) (IncAlg B π b)
  obtain ⟨d, hd0, hd⟩ := exists_ne_zero_smooth_fibre (k := k) (ι := ι) (IncAlg B π b)
  refine ⟨d, hd0, fun c hc => ?_⟩
  set y : ι → B := fun m => algebraMap k B (c m) with hy
  have hmem : ∀ i, aeval y (incForm π b i) ∈ cutIdeal B π b c := by
    intro i
    apply Ideal.subset_span
    refine ⟨i, ?_⟩
    simp only [incForm, map_sum, map_mul, aeval_C, aeval_X, y]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  let ψ : MvPolynomial ι B →+* B ⧸ cutIdeal B π b c :=
    (Ideal.Quotient.mk (cutIdeal B π b c)).comp (aeval (R := B) y).toRingHom
  have hψ : ∀ p ∈ incIdeal π b, ψ p = 0 := by
    have key : ∀ p ∈ Submodule.span (MvPolynomial ι B) (Set.range (incForm π b)), ψ p = 0 := by
      intro p hp'
      induction hp' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i)
      | zero => exact map_zero _
      | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
      | smul c x _ hx => simp only [smul_eq_mul, map_mul, hx, mul_zero]
    intro p hp
    exact key p hp
  let φ : IncAlg B π b →+* B ⧸ cutIdeal B π b c := Ideal.Quotient.lift (incIdeal π b) ψ hψ
  have hφmk : ∀ g : MvPolynomial ι B, φ (Ideal.Quotient.mk (incIdeal π b) g) = ψ g := fun g =>
    Ideal.Quotient.lift_mk _ _ _
  refine hd c hc (B ⧸ cutIdeal B π b c) φ ?_ ?_ ?_
  · intro x
    have h1 : algebraMap (MvPolynomial ι k) (IncAlg B π b) x =
        Ideal.Quotient.mk (incIdeal π b) (MvPolynomial.map (algebraMap k B) x) := rfl
    rw [h1, hφmk]
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [aeval_map_algebraMap B y x]
    have h2 : (aeval y) x = algebraMap k B (MvPolynomial.eval c x) := by
      show (aeval (⇑(algebraMap k B) ∘ c)) x = _
      simpa [MvPolynomial.coe_aeval_eq_eval] using aeval_algebraMap_apply B c x
    rw [h2]
    rfl
  · intro r
    obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨Ideal.Quotient.mk (incIdeal π b) (C b0), ?_⟩
    rw [hφmk]
    simp [ψ]
  · intro t ht
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := incIdeal π b) t
    rw [hφmk] at ht
    let L : Ideal (MvPolynomial ι B) := Ideal.span (Set.range fun m => X m - C (y m))
    let N : Ideal (IncAlg B π b) :=
      Ideal.map (algebraMap (MvPolynomial ι k) (IncAlg B π b)) (RingHom.ker (MvPolynomial.eval c))
    -- elements of `L` map into `N`
    have hL : ∀ l ∈ L, Ideal.Quotient.mk (incIdeal π b) l ∈ N := by
      intro l hl
      induction hl using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, rfl⟩ := hx
        have h1 : Ideal.Quotient.mk (incIdeal π b) (X m - C (y m)) =
            algebraMap (MvPolynomial ι k) (IncAlg B π b) (X m - C (c m)) := by
          show _ = Ideal.Quotient.mk (incIdeal π b) (MvPolynomial.map (algebraMap k B) (X m - C (c m)))
          simp [y]
        rw [h1]
        refine Ideal.mem_map_of_mem _ ?_
        simp
      | zero => rw [map_zero]; exact N.zero_mem
      | add x z _ _ hx hz => rw [map_add]; exact N.add_mem hx hz
      | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact N.mul_mem_left _ hx
    -- `C u ∈ L ⊔ incIdeal` for `u ∈ cutIdeal`
    have hC : ∀ u ∈ cutIdeal B π b c, (C u : MvPolynomial ι B) ∈ L ⊔ incIdeal π b := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        have h1 : incForm π b i - C (∑ m ∈ Finset.univ.filter (fun m => π m = i),
            algebraMap k B (c m) * b m) ∈ L := by
          have : incForm π b i - C (∑ m ∈ Finset.univ.filter (fun m => π m = i),
              algebraMap k B (c m) * b m) =
              ∑ m ∈ Finset.univ.filter (fun m => π m = i), C (b m) * (X m - C (y m)) := by
            simp only [incForm, map_sum, map_mul, Finset.sum_sub_distrib, mul_sub, y]
            congr 1
            exact Finset.sum_congr rfl fun m _ => by rw [mul_comm]
          rw [this]
          exact Ideal.sum_mem _ fun m _ => L.mul_mem_left _ (Ideal.subset_span ⟨m, rfl⟩)
        have h2 : incForm π b i ∈ incIdeal π b := Ideal.subset_span ⟨i, rfl⟩
        have : C (∑ m ∈ Finset.univ.filter (fun m => π m = i), algebraMap k B (c m) * b m) =
            incForm π b i - (incForm π b i - C (∑ m ∈ Finset.univ.filter (fun m => π m = i),
              algebraMap k B (c m) * b m)) := by ring
        rw [this]
        exact Ideal.sub_mem _ (Ideal.mem_sup_right h2) (Ideal.mem_sup_left h1)
      | zero => simp
      | add x z _ _ hx hz => rw [map_add]; exact Ideal.add_mem _ hx hz
      | smul a x _ hx =>
        rw [smul_eq_mul, map_mul]
        exact Ideal.mul_mem_left _ _ hx
    have hg : g ∈ L ⊔ incIdeal π b := by
      have h1 : g - C (aeval y g) ∈ L := sub_C_aeval_mem B (y := y) g
      have h2 : aeval y g ∈ cutIdeal B π b c := Ideal.Quotient.eq_zero_iff_mem.mp ht
      have : g = (g - C (aeval y g)) + C (aeval y g) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left h1) (hC _ h2)
    obtain ⟨l, hl, i, hi, rfl⟩ := Submodule.mem_sup.mp hg
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hi, add_zero]
    exact hL l hl

end KLOS.Bertini.SmoothCI

end
