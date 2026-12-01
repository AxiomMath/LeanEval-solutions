module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Support

set_option maxSynthPendingDepth 3

/-!
# Assembling the semilinear map
-/

@[expose] public noncomputable section

universe u v u' v'

namespace KLOS

open Projectivization

variable {K : Type u} {L : Type u'} {V : Type v} {W : Type v'} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- The semilinear map sending the basis `b` to the family `e'`. -/
def semilinearOfBasis {ι : Type*} [Fintype ι] (b : Module.Basis ι K V) (φ : K →+* L)
    (e' : ι → W) : V →ₛₗ[φ] W where
  toFun v := ∑ i, φ (b.repr v i) • e' i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

lemma semilinearOfBasis_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι K V) (φ : K →+* L)
    (e' : ι → W) (v : V) : semilinearOfBasis b φ e' v = ∑ i, φ (b.repr v i) • e' i := rfl

lemma semilinearOfBasis_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
    (φ : K →+* L) (e' : ι → W) (i : ι) : semilinearOfBasis b φ e' (b i) = e' i := by
  simp [semilinearOfBasis_apply, Finsupp.single_apply]

variable {f : Projectivization K V ≃ Projectivization L W}

section
variable (hf : ∀ p q r, ProjCollinear p q r ↔ ProjCollinear (f p) (f q) (f r))
include hf

lemma corr_semilinearOfBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
    {e' : ι → W} (h1 : ∀ i, Corr f (b i) (e' i)) (φ : K →+* L)
    (hφ : ∀ i j, i ≠ j → ∀ a : K, Corr f (a • b i + b j) (φ a • e' i + e' j))
    {v : V} (hv : v ≠ 0) : Corr f v (semilinearOfBasis b φ e' v) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, S = Finset.univ.filter (fun i => b.repr v i ≠ 0) := ⟨_, rfl⟩
  have hne : S.Nonempty := by
    by_contra hS0
    apply hv
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    have : ∀ i, b.repr v i = 0 := by
      intro i
      by_contra hi
      have : i ∈ S := by simp [hS, hi]
      rw [hS0] at this
      simp at this
    exact b.repr.map_eq_zero_iff.1 (Finsupp.ext this)
  have hsum1 : ∑ i ∈ S, b.repr v i • b i = v := by
    have := Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => b.repr v i ≠ 0)
      (f := fun i => b.repr v i • b i) (fun i _ hi h0 => hi (by simp [h0]))
    rw [hS, this]
    exact b.sum_repr v
  have hsum2 : ∑ i ∈ S, φ (b.repr v i) • e' i = semilinearOfBasis b φ e' v := by
    have := Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => b.repr v i ≠ 0)
      (f := fun i => φ (b.repr v i) • e' i) (fun i _ hi h0 => hi (by simp [h0]))
    rw [semilinearOfBasis_apply, hS, this]
  have := corr_sum hf b.linearIndependent h1 φ hφ (fun i => b.repr v i) S.card S rfl hne
    (fun i hi => by rw [hS] at hi; exact (Finset.mem_filter.1 hi).2)
  rwa [hsum1, hsum2] at this

end

/-- Main assembly: a collineation of projective spaces over fields, with `dim V ≥ 3`, is induced
by a semilinear bijection. -/
theorem exists_semilinear_aux [FiniteDimensional K V] (hV : 3 ≤ Module.finrank K V)
    (f : Projectivization K V ≃ Projectivization L W)
    (hf : ∀ p q r, ProjCollinear p q r ↔ ProjCollinear (f p) (f q) (f r)) :
    ∃ (σ : K ≃+* L) (g : V →ₛₗ[(σ : K →+* L)] W), Function.Bijective g ∧
      ∀ (v : V) (hv : v ≠ 0) (hgv : g v ≠ 0), f (mk K v hv) = mk L (g v) hgv := by
  classical
  set n := Module.finrank K V with hn
  let b : Module.Basis (Fin n) K V := Module.finBasis K V
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  obtain ⟨e', h1, h2⟩ := exists_normalized hf b.linearIndependent i0
  obtain ⟨φ, hφ⟩ := exists_ringHom_coord hf b.linearIndependent h1 h2 h01 h02 h12
  have hcorr : ∀ v : V, v ≠ 0 → Corr f v (semilinearOfBasis b φ e' v) :=
    fun v hv => corr_semilinearOfBasis hf b h1 φ hφ hv
  have hli : LI2 K (b i0) (b i1) := li2_of_linearIndependent b.linearIndependent h01
  have hli' : LI2 L (e' i0) (e' i1) := (h1 i0).li2 (h1 i1) hli
  have hsurj : Function.Surjective φ := by
    intro y
    have hQ : y • e' i0 + e' i1 ≠ 0 := by
      intro h0
      have := hli' y 1 (by simpa using h0)
      simp at this
    obtain ⟨P, hP⟩ := f.surjective (mk L (y • e' i0 + e' i1) hQ)
    induction P using Projectivization.ind with
    | h v hv =>
    have hcol : ProjCollinear (mk L (e' i0) (h1 i0).ne_right) (mk L (e' i1) (h1 i1).ne_right)
        (mk L (y • e' i0 + e' i1) hQ) :=
      (projCollinear_iff_mk _ _ _ hli').2 ⟨y, 1, by simp⟩
    have hcol' : ProjCollinear (mk K (b i0) (h1 i0).ne_left) (mk K (b i1) (h1 i1).ne_left)
        (mk K v hv) := by
      rw [hf]
      rw [(h1 i0).2.2, (h1 i1).2.2, hP]
      exact hcol
    obtain ⟨a, c, hac⟩ := (projCollinear_iff_mk _ _ hv hli).1 hcol'
    have hgv : semilinearOfBasis b φ e' v = φ a • e' i0 + φ c • e' i1 := by
      rw [hac, map_add, map_smulₛₗ, map_smulₛₗ, semilinearOfBasis_basis, semilinearOfBasis_basis]
    have hc1 : Corr f v (y • e' i0 + e' i1) := ⟨hv, hQ, hP⟩
    obtain ⟨t, ht, hteq⟩ := (hcorr v hv).eq_smul hc1
    rw [hgv] at hteq
    have := hli' (φ a - t * y) (φ c - t) (by
      calc (φ a - t * y) • e' i0 + (φ c - t) • e' i1
          = (φ a • e' i0 + φ c • e' i1) - t • (y • e' i0 + e' i1) := by module
        _ = 0 := by rw [hteq]; exact sub_self _)
    have hct : φ c = t := by linear_combination this.2
    have hat : φ a = t * y := by linear_combination this.1
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact ht (by rw [← hct]; simp)
    refine ⟨a / c, ?_⟩
    rw [map_div₀, hct, hat]
    field_simp
  let σ : K ≃+* L := RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
  have hσ : (σ : K →+* L) = φ := RingHom.ext fun _ => rfl
  refine ⟨σ, ?_⟩
  rw [hσ]
  refine ⟨semilinearOfBasis b φ e', ⟨?_, ?_⟩, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv0
    by_contra hv
    exact (hcorr v hv).ne_right hv0
  · intro w
    by_cases hw : w = 0
    · exact ⟨0, by simp [hw]⟩
    obtain ⟨P, hP⟩ := f.surjective (mk L w hw)
    induction P using Projectivization.ind with
    | h v hv =>
    obtain ⟨_, hgv, hfv⟩ := hcorr v hv
    rw [hP, mk_eq_mk_iff' L] at hfv
    obtain ⟨c, hc⟩ := hfv
    obtain ⟨d, rfl⟩ := hsurj c
    exact ⟨d • v, by rw [map_smulₛₗ]; exact hc⟩
  · intro v hv hgv
    obtain ⟨_, _, h⟩ := hcorr v hv
    exact h

end KLOS

end
