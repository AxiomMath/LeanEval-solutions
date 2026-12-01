module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import StacksCore.LinearAlgebra.Matrix.CommSemiring
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Basic

set_option maxSynthPendingDepth 3

/-!
# Riemann–Roch lower bound: counting lemmas over `k(t)`

* `count_le`: a `k`-subspace of a `k[t]`-subalgebra `M ⊆ F` meeting `t^N M` trivially has
  dimension `≤ N [F : k(t)]`.
* `exists_transcendental_of_lt`: a `k`-subspace of `F` of dimension `> [F:k(t)]` contains a
  transcendental element.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Rat.RR

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- `t^N • M` as a `k`-submodule of `F`. -/
def tPow (t : F) (N : ℕ) (M : Subalgebra k F) : Submodule k F :=
  Submodule.map (LinearMap.mulLeft k (t ^ N)) M.toSubmodule

open Polynomial in
/-- Clearing denominators: polynomial independence implies `k(t)`-independence. -/
theorem linearIndependent_of_poly {t : F} (ht : Transcendental k t) {ι : Type} [Fintype ι]
    (x : ι → F)
    (h : ∀ p : ι → k[X], ∑ i, aeval t (p i) * x i = 0 → ∀ i, p i = 0) :
    LinearIndependent (IntermediateField.adjoin k {t}) x := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hinj : Function.Injective (aeval t : k[X] →ₐ[k] F) := transcendental_iff_injective.mp ht
  have key : ∀ i, ∃ r s : k[X], aeval t s ≠ 0 ∧ (g i : F) = aeval t r / aeval t s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g i : F)).mp (g i).2
    by_cases h0 : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, h0]; simp
    · exact ⟨r, s, h0, hrs⟩
  choose r s hs hrs using key
  set D : F := ∏ j, aeval t (s j) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hs j)
  have hp : ∀ i, aeval t (r i * ∏ j ∈ Finset.univ.erase i, s j) = (g i : F) * D := by
    intro i
    have h1 := Finset.mul_prod_erase Finset.univ (fun j => aeval t (s j)) (Finset.mem_univ i)
    rw [hD, ← h1, hrs i, map_mul, map_prod]
    field_simp [hs i]
  have := h (fun i => r i * ∏ j ∈ Finset.univ.erase i, s j) (by
    have hg' : ∑ i, (g i : F) * x i = 0 := by
      have := congrArg (fun z : F => z) hg
      simpa [Algebra.smul_def] using this
    calc ∑ i, aeval t (r i * ∏ j ∈ Finset.univ.erase i, s j) * x i
        = D * ∑ i, (g i : F) * x i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hp]; ring
      _ = 0 := by rw [hg', mul_zero]) i
  have h2 := hp i
  rw [this, map_zero] at h2
  have : (g i : F) = 0 := by
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact h
    · exact absurd h hD0
  exact Subtype.ext this

/-- `t^N • M` membership. -/
theorem mem_tPow {t : F} {N : ℕ} {M : Subalgebra k F} {z : F} :
    z ∈ tPow t N M ↔ ∃ y ∈ M, t ^ N * y = z := by
  simp [tPow, Submodule.mem_map]

open Polynomial in
/-- If `x_i ∈ M` are independent mod `tM` then they are `k(t)`-independent. -/
theorem linearIndependent_of_mod {t : F} (ht : Transcendental k t) (M : Subalgebra k F)
    (htM : t ∈ M) {ι : Type} [Fintype ι] (x : ι → F) (hx : ∀ i, x i ∈ M)
    (hP : ∀ c : ι → k, ∑ i, c i • x i ∈ tPow t 1 M → c = 0) :
    LinearIndependent (IntermediateField.adjoin k {t}) x := by
  classical
  have hmem : ∀ q : k[X], aeval t q ∈ M := by
    intro q
    have := Polynomial.aeval_algHom_apply M.val (⟨t, htM⟩ : M) q
    exact (by rw [show t = M.val ⟨t, htM⟩ from rfl, this]; exact Subtype.property _)
  have ht0 : t ≠ 0 := ht.ne_zero
  -- step: constant coefficients vanish
  have S : ∀ p : ι → k[X], ∑ i, aeval t (p i) * x i = 0 → ∀ i, (p i).coeff 0 = 0 := by
    intro p hp
    have hdec : ∀ i, aeval t (p i) = algebraMap k F ((p i).coeff 0) + t * aeval t (divX (p i)) := by
      intro i
      conv_lhs => rw [← divX_mul_X_add (p i)]
      simp; ring
    have : ∑ i, (p i).coeff 0 • x i ∈ tPow t 1 M := by
      rw [mem_tPow]
      refine ⟨-∑ i, aeval t (divX (p i)) * x i, ?_, ?_⟩
      · exact neg_mem (sum_mem fun i _ => mul_mem (hmem _) (hx i))
      · have : ∑ i, (p i).coeff 0 • x i = ∑ i, (aeval t (p i) * x i - t * (aeval t (divX (p i)) * x i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdec i, Algebra.smul_def]; ring
        rw [this, Finset.sum_sub_distrib, hp, ← Finset.mul_sum]; simp
    exact fun i => congrFun (hP _ this) i
  have S2 : ∀ s : ℕ, ∀ p : ι → k[X], ∑ i, aeval t (p i) * x i = 0 →
      ∀ i, ∀ j ≤ s, (p i).coeff j = 0 := by
    intro s
    induction s with
    | zero =>
      intro p hp i j hj
      obtain rfl : j = 0 := by omega
      exact S p hp i
    | succ s ih =>
      intro p hp i j hj
      have h0 := S p hp
      have hdv : ∀ i, ∃ q, p i = Polynomial.X * q := fun i => (X_dvd_iff.mpr (h0 i))
      choose q hq using hdv
      have hq' : ∑ i, aeval t (q i) * x i = 0 := by
        have : t * ∑ i, aeval t (q i) * x i = 0 := by
          rw [Finset.mul_sum, ← hp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hq i]; simp; ring
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h ht0
        · exact h
      rcases j with _ | j
      · exact h0 i
      · rw [hq i, coeff_X_mul]; exact ih q hq' i j (by omega)
  apply linearIndependent_of_poly ht
  intro p hp i
  ext j
  simpa using S2 j p hp i j le_rfl

/-- The case `N = 1`. -/
theorem finrank_le_one {t : F} (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k {t}) F] (M : Subalgebra k F) (htM : t ∈ M)
    (X : Submodule k F) [Module.Finite k X] (hXM : X ≤ M.toSubmodule)
    (hX : X ⊓ tPow t 1 M = ⊥) :
    Module.finrank k X ≤ Module.finrank (IntermediateField.adjoin k {t}) F := by
  classical
  let b := Module.finBasis k X
  have hli := linearIndependent_of_mod ht M htM (fun i => (b i : F)) (fun i => hXM (b i).2) (by
    intro c hc
    have h1 : ∑ i, c i • (b i : F) = ((∑ i, c i • b i : X) : F) := by simp
    have h2 : ((∑ i, c i • b i : X) : F) ∈ X ⊓ tPow t 1 M := ⟨(∑ i, c i • b i : X).2, h1 ▸ hc⟩
    rw [hX, Submodule.mem_bot] at h2
    have h3 : (∑ i, c i • b i : X) = 0 := Subtype.ext h2
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent c h3))
  have := hli.fintype_card_le_finrank
  simpa only [Fintype.card_fin] using this

theorem rank_aux {t : F} (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k {t}) F] (M : Subalgebra k F) (htM : t ∈ M) (N : ℕ) :
    ∀ X : Submodule k F, Module.Finite k X → X ≤ M.toSubmodule → X ⊓ tPow t N M = ⊥ →
      Module.finrank k X ≤ Module.finrank (IntermediateField.adjoin k {t}) F * N := by
  classical
  have ht0 : t ≠ 0 := ht.ne_zero
  induction N with
  | zero =>
    intro X _ hXM hX
    have : X = ⊥ := by
      rw [← hX]; symm; apply inf_eq_left.mpr
      intro z hz
      exact mem_tPow.mpr ⟨z, hXM hz, by simp⟩
    subst this; simp
  | succ N ih =>
    intro X hXfin hXM hX
    set K : Submodule k F := X ⊓ tPow t 1 M with hK
    haveI : Module.Finite k K := inferInstance
    set X' : Submodule k F := K.map (LinearMap.mulLeft k t⁻¹) with hX'
    have hX'M : X' ≤ M.toSubmodule := by
      rintro _ ⟨z, ⟨hzX, hz⟩, rfl⟩
      obtain ⟨y, hy, rfl⟩ := mem_tPow.mp hz
      simpa [ht0] using hy
    have hX'bot : X' ⊓ tPow t N M = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨z, ⟨hzX, hz⟩, rfl⟩, hy⟩
      obtain ⟨m, hm, hmy⟩ := mem_tPow.mp hy
      have hz' : z ∈ X ⊓ tPow t (N + 1) M := by
        refine ⟨hzX, mem_tPow.mpr ⟨m, hm, ?_⟩⟩
        simp only [LinearMap.mulLeft_apply] at hmy
        rw [pow_succ', mul_assoc, hmy]; field_simp
      rw [hX] at hz'
      simp only [Submodule.mem_bot] at hz' ⊢
      simp [hz']
    have h1 := ih X' inferInstance hX'M hX'bot
    have hKle : K ≤ X'.map (LinearMap.mulLeft k t) := by
      intro z hz
      exact ⟨t⁻¹ * z, ⟨z, hz, rfl⟩, by simp [ht0]⟩
    have hKrank : Module.finrank k K ≤ Module.finrank k X' :=
      (Submodule.finrank_mono hKle).trans (Submodule.finrank_map_le _ _)
    obtain ⟨C', hC'⟩ := Submodule.exists_isCompl K
    set C : Submodule k F := X ⊓ C' with hC
    haveI : Module.Finite k C := inferInstance
    have hKX : K ≤ X := inf_le_left
    have hsup : K ⊔ C = X := by
      have := sup_inf_assoc_of_le C' hKX
      rw [hC'.sup_eq_top, top_inf_eq] at this
      rw [hC, inf_comm, ← this]
    have hinf : K ⊓ C = ⊥ := by
      rw [eq_bot_iff, ← hC'.inf_eq_bot]
      exact inf_le_inf_left _ inf_le_right
    have hCrank : Module.finrank k C ≤ Module.finrank (IntermediateField.adjoin k {t}) F := by
      refine finrank_le_one ht M htM C ((inf_le_left).trans hXM) ?_
      rw [eq_bot_iff, ← hinf]
      intro z ⟨hzC, hz⟩
      exact ⟨⟨(inf_le_left : C ≤ X) hzC, hz⟩, hzC⟩
    have := Submodule.finrank_sup_add_finrank_inf_eq K C
    rw [hsup, hinf, finrank_bot] at this
    rw [Nat.mul_succ]
    omega

/-- Family `x i ∈ M` independent modulo `t^N M` has at most `N·[F:k(t)]` members. -/
theorem count_le {t : F} (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k {t}) F] (M : Subalgebra k F) (htM : t ∈ M) (N : ℕ)
    {m : ℕ} (x : Fin m → F) (hx : ∀ i, x i ∈ M)
    (hind : LinearIndependent k (fun i => (tPow t N M).mkQ (x i))) :
    m ≤ Module.finrank (IntermediateField.adjoin k {t}) F * N := by
  classical
  have hli : LinearIndependent k x := hind.of_comp _
  haveI : Module.Finite k (Submodule.span k (Set.range x)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range x)
  have hle : Submodule.span k (Set.range x) ≤ M.toSubmodule := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hx i
  have hbot : Submodule.span k (Set.range x) ⊓ tPow t N M = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz, hz2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun k |>.mp hz
    have h0 : (tPow t N M).mkQ (∑ i, c i • x i) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hz2
    rw [map_sum] at h0
    simp only [map_smul] at h0
    have := Fintype.linearIndependent_iff.mp hind c h0
    simp [funext this]
  have := rank_aux ht M htM N _ inferInstance hle hbot
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at this

open Polynomial in
/-- A `k`-subspace of `F` of dimension `> [F : k(t)]` contains a transcendental element. -/
theorem exists_transcendental_of_lt {t : F} (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k {t}) F] (B : Submodule k F)
    (hB : Module.finrank (IntermediateField.adjoin k {t}) F < Module.finrank k B) :
    ∃ f ∈ B, Transcendental k f := by
  classical
  by_contra hcon
  push_neg at hcon
  haveI : Module.Finite k B := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis k B
  set x : Fin (Module.finrank k B) → F := fun i => (b i : F) with hx
  have hxalg : ∀ i, IsAlgebraic k (x i) := fun i => by
    have := hcon _ (b i).2
    simpa [Transcendental] using this
  let K := IntermediateField.adjoin k (Set.range x)
  haveI : Algebra.IsAlgebraic k K :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨i, rfl⟩; exact (hxalg i).isIntegral)
  have htK : Transcendental K t := ht.extendScalars K
  have hinjK : Function.Injective (aeval t : K[X] →ₐ[K] F) := transcendental_iff_injective.mp htK
  have hli : LinearIndependent (IntermediateField.adjoin k {t}) x := by
    apply linearIndependent_of_poly ht
    intro p hp i
    set P : K[X] := ∑ i, (p i).map (algebraMap k K) *
      Polynomial.C (⟨x i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : K) with hP
    have hP0 : aeval t P = 0 := by
      rw [hP]
      simp only [map_sum, map_mul, aeval_C, aeval_map_algebraMap]
      exact hp
    have hPz : P = 0 := hinjK (by simpa using hP0)
    have hc : ∀ j, ∑ i, (p i).coeff j • b i = 0 := by
      intro j
      have h1 := congrArg (fun q : K[X] => q.coeff j) hPz
      have h2 : ∑ i, algebraMap k K ((p i).coeff j) *
          (⟨x i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : K) = 0 := by
        simp only [hP, finset_sum_coeff, coeff_map, coeff_mul_C, coeff_zero] at h1
        exact h1
      have h3 := congrArg K.val h2
      rw [map_sum] at h3
      simp only [map_mul, map_zero, AlgHom.commutes] at h3
      apply Subtype.ext
      rw [show ((∑ i, (p i).coeff j • b i : B) : F) = ∑ i, algebraMap k F ((p i).coeff j) * x i by
        simp [Algebra.smul_def, hx]]
      exact h3
    ext j
    have := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (p i).coeff j) (hc j)
    simpa using this i
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

end KLOS.Rat.RR

end
