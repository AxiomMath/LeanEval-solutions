module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.Defs

set_option maxSynthPendingDepth 3

/-!
# Conic proof: auxiliary Galois descent for vector spaces

Helper lemmas for `GalAct.linearIndependent_of_fixed` and `GalAct.exists_fixed_basis`
(trace/Dedekind argument).
-/

@[expose] public noncomputable section

namespace KLOS.Conic.Descent

open KLOS.Conic
open scoped Classical

variable {k k' : Type*} [Field k] [Field k'] [Algebra k k'] (A : GalAct k k')

lemma smul_eq_C_mul (c : k') (v : RatFunc k') : c • v = RatFunc.C c * v := by
  rw [Algebra.smul_def]; rfl

lemma tau_smul (g : k' ≃ₐ[k] k') (c : k') (v : RatFunc k') :
    A.τ g (c • v) = g c • A.τ g v := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, A.τ_C]

lemma mem_fixed_iff (x : RatFunc k') : x ∈ A.fixed ↔ ∀ g, A.τ g x = x := Iff.rfl

variable [FiniteDimensional k k'] [IsGalois k k']

/-- Galois-trace `Σ_g τ_g w`. -/
def gtr (w : RatFunc k') : RatFunc k' := ∑ g : k' ≃ₐ[k] k', A.τ g w

lemma gtr_mem_fixed (w : RatFunc k') : gtr A w ∈ A.fixed := by
  intro h
  unfold gtr
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  simp [map_mul]

lemma gtr_mem {S : Submodule k' (RatFunc k')} (hS : ∀ g : k' ≃ₐ[k] k', ∀ s ∈ S, A.τ g s ∈ S)
    {w : RatFunc k'} (hw : w ∈ S) : gtr A w ∈ S :=
  Submodule.sum_mem _ fun g _ => hS g w hw

/-- `Σ_g τ_g (c • f) = tr(c) • f` for `f` fixed. -/
lemma gtr_smul_fixed (c : k') {f : RatFunc k'} (hf : f ∈ A.fixed) :
    gtr A (c • f) = algebraMap k (RatFunc k') (Algebra.trace k k' c) * f := by
  unfold gtr
  have : ∀ g : k' ≃ₐ[k] k', A.τ g (c • f) = RatFunc.C (g c) * f := fun g => by
    rw [tau_smul, smul_eq_C_mul, hf g]
  simp_rw [this, ← Finset.sum_mul, ← map_sum]
  rw [GalAct.algebraMap_eq_C, trace_eq_sum_automorphisms]

open Module in
/-- the evaluation vectors `(g c)_g` span `G → k'`. -/
lemma span_eval_eq_top :
    Submodule.span k' (Set.range fun c : k' => fun g : k' ≃ₐ[k] k' => g c) = ⊤ := by
  by_contra h
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  apply hf0
  have key : ∀ c : k', ∑ g : k' ≃ₐ[k] k', f (Pi.single g 1) * g c = 0 := fun c => by
    have := hf (Submodule.subset_span ⟨c, rfl⟩)
    rw [LinearMap.mem_ker] at this
    beta_reduce at this
    have e : (fun g : k' ≃ₐ[k] k' => g c) = ∑ g, (g c) • (Pi.single g (1:k')) := by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum] at this
    simpa [mul_comm] using this
  have hli := linearIndependent_monoidHom k' k'
  let φ : (k' ≃ₐ[k] k') → (k' →* k') := fun g => (g : k' →+* k').toMonoidHom
  have hφ : Function.Injective φ := fun g h hgh => by
    ext x; exact DFunLike.congr_fun hgh x
  have hli' := hli.comp φ hφ
  rw [Fintype.linearIndependent_iff] at hli'
  have hz : ∀ g, f (Pi.single g 1) = 0 := fun g =>
    hli' (fun g => f (Pi.single g 1)) (by
      ext c; simpa [φ] using key c) g
  refine LinearMap.ext fun x => ?_
  have e : x = ∑ g, (x g) • (Pi.single g (1:k')) := by
    ext y; simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]
  simp [hz]

/-- **Descent**: a `G`-stable `k'`-subspace is spanned by its fixed vectors. -/
lemma le_span_fixed (S : Submodule k' (RatFunc k'))
    (hS : ∀ g : k' ≃ₐ[k] k', ∀ s ∈ S, A.τ g s ∈ S) :
    S ≤ Submodule.span k' {x | x ∈ S ∧ x ∈ A.fixed} := by
  intro v hv
  let Ψ : (( k' ≃ₐ[k] k') → k') →ₗ[k'] RatFunc k' :=
    ∑ g : k' ≃ₐ[k] k', (LinearMap.proj g).smulRight (A.τ g v)
  have hΨ : ∀ x, Ψ x = ∑ g, x g • A.τ g v := fun x => by simp [Ψ]
  have h1 : Ψ (Pi.single 1 1) = v := by
    simp [hΨ, Pi.single_apply, map_one]
  have h2 : ∀ c : k', Ψ (fun g => g c) = gtr A (c • v) := fun c => by
    simp [hΨ, gtr, tau_smul]
  have : Ψ (Pi.single 1 1) ∈ Submodule.map Ψ (Submodule.span k' (Set.range fun c : k' => fun g : k' ≃ₐ[k] k' => g c)) := by
    rw [span_eval_eq_top]; exact ⟨_, trivial, rfl⟩
  rw [h1, Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  rw [h2]
  exact ⟨gtr_mem A hS (S.smul_mem c hv), gtr_mem_fixed A _⟩

lemma gtr_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc k') :
    gtr A (∑ j ∈ s, f j) = ∑ j ∈ s, gtr A (f j) := by
  unfold gtr
  simp_rw [map_sum]
  exact Finset.sum_comm

/-- Linear disjointness of `F'` and `k'` over `k`. -/
lemma linearIndependent_fixed {ι : Type*} (w : ι → A.fixed) (hw : LinearIndependent k w) :
    LinearIndependent k' (fun i => ((w i : A.fixed) : RatFunc k')) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hci
  obtain ⟨b, hb⟩ := Algebra.trace_surjective k k' 1
  have hz : ∀ a : k', ∀ j ∈ s, Algebra.trace k k' (a * c j) = 0 := by
    intro a
    have h1 : gtr A (a • ∑ j ∈ s, c j • ((w j : A.fixed) : RatFunc k')) = 0 := by
      rw [hc, smul_zero]; unfold gtr; simp
    rw [Finset.smul_sum] at h1
    simp_rw [smul_smul] at h1
    rw [gtr_sum] at h1
    have h2 : ∑ j ∈ s, Algebra.trace k k' (a * c j) • w j = 0 := by
      refine Subtype.ext ?_
      simp only [AddSubmonoidClass.coe_finset_sum, ZeroMemClass.coe_zero]
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gtr_smul_fixed A _ (w j).2, IntermediateField.coe_smul, Algebra.smul_def]
    exact fun j hj => (linearIndependent_iff'.1 hw s _ h2) j hj
  have := hz (b * (c i)⁻¹) i hi
  rw [mul_assoc, inv_mul_cancel₀ hci, mul_one] at this
  rw [this] at hb
  exact zero_ne_one hb

/-- Galois descent for vector spaces, finite-dimensional case. -/
lemma exists_fixed_basis' (S : Submodule k' (RatFunc k')) [FiniteDimensional k' S]
    (hS : ∀ g : k' ≃ₐ[k] k', ∀ s ∈ S, A.τ g s ∈ S) :
    ∃ (n : ℕ) (w : Fin n → A.fixed),
      LinearIndependent k' (fun i => ((w i : A.fixed) : RatFunc k')) ∧
      Submodule.span k' (Set.range fun i => ((w i : A.fixed) : RatFunc k')) = S := by
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent k'
    {x : RatFunc k' | x ∈ S ∧ x ∈ A.fixed}
  have hbS : ∀ x ∈ b, x ∈ S := fun x hx => (hbs hx).1
  have hfin : Finite b := by
    have : LinearIndependent k' (fun x : b => (⟨x.1, hbS x.1 x.2⟩ : S)) :=
      LinearIndependent.of_comp S.subtype hbli
    exact this.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  refine ⟨n, fun i => ⟨(e.symm i).1, (hbs (e.symm i).2).2⟩, ?_, ?_⟩
  · exact hbli.comp e.symm e.symm.injective
  · have hr : (Set.range fun i : Fin n => (e.symm i).1) = b := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
    show Submodule.span k' (Set.range fun i : Fin n => (e.symm i).1) = S
    rw [hr, hbspan]
    exact le_antisymm (Submodule.span_le.2 fun x hx => hx.1)
      (le_span_fixed A S hS)

end KLOS.Conic.Descent

end
