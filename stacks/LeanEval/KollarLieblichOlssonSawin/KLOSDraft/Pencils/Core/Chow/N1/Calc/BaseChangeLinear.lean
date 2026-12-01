module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Forms

set_option maxSynthPendingDepth 3

/-!
# Linear algebra for the base change of the calculus' ideals

`Vt = Jt ⊕ Wt`; over a field `Ω ⊇ k`, the degree-`t` forms of `Ω[x]` are the direct sum of
`jSpan` (the `Ω`-span of `Jt`) and the forms `formOf c` (`c ∈ Ω^M`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc.BaseChange

open KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- Linear independence is preserved by the extension of scalars on polynomial rings. -/
theorem linearIndependent_map {σ : Type*} {ι' : Type*} {v : ι' → MvPolynomial σ k}
    (hv : LinearIndependent k v) (Ω : Type u) [Field Ω] [Algebra k Ω] :
    LinearIndependent Ω (fun i => MvPolynomial.map (algebraMap k Ω) (v i)) := by
  have h := Module.Flat.linearIndependent_one_tmul (S := Ω) hv
  have := h.map' (MvPolynomial.algebraTensorAlgEquiv k Ω).toLinearEquiv.toLinearMap
    (LinearEquiv.ker _)
  have e : (fun i => MvPolynomial.map (algebraMap k Ω) (v i)) =
      ⇑(MvPolynomial.algebraTensorAlgEquiv k Ω).toLinearEquiv.toLinearMap ∘
        (fun x => (1 : Ω) ⊗ₜ[k] v x) := by
    ext i : 1
    simp
  rw [e]
  exact this

variable (ι : X ⟶ PS m k) (t : ℕ)

/-- Index type of a `k`-basis of `J_t`. -/
abbrev JIdx := Module.Free.ChooseBasisIndex k (Jt ι t)

/-- A `k`-basis of `J_t`. -/
def jb : Module.Basis (JIdx ι t) k (Jt ι t) := Module.Free.chooseBasis k (Jt ι t)

/-- The basis elements of `J_t`, as polynomials. -/
def jfam (i : JIdx ι t) : Poly m k := (((jb ι t i : Jt ι t) : Vt m t k) : Poly m k)

/-- The `Ω`-span of `J_t` in `Ω[x]`. -/
def jSpan (Ω : Type u) [Field Ω] [Algebra k Ω] : Submodule Ω (Poly m Ω) :=
  Submodule.span Ω (Set.range fun i => MvPolynomial.map (algebraMap k Ω) (jfam ι t i))

/-- The basis `w_i` of `W_t`, as polynomials. -/
def wfam (i : Fin (Mt ι t)) : Poly m k := (((bW ι t i : Wt ι t) : Vt m t k) : Poly m k)

theorem span_range_jb : Submodule.span k (Set.range fun i => (((jb ι t i : Jt ι t) : Vt m t k))) =
    Jt ι t := by
  have : (Set.range fun i => (((jb ι t i : Jt ι t) : Vt m t k))) =
      (Jt ι t).subtype '' Set.range (jb ι t) := by
    rw [← Set.range_comp]; rfl
  rw [this, ← Submodule.map_span, (jb ι t).span_eq, Submodule.map_top, Submodule.range_subtype]

theorem span_range_bW : Submodule.span k (Set.range fun i => (((bW ι t i : Wt ι t) : Vt m t k))) =
    Wt ι t := by
  have : (Set.range fun i => (((bW ι t i : Wt ι t) : Vt m t k))) =
      (Wt ι t).subtype '' Set.range (bW ι t) := by
    rw [← Set.range_comp]; rfl
  rw [this, ← Submodule.map_span, (bW ι t).span_eq, Submodule.map_top, Submodule.range_subtype]

/-- The union of the bases of `J_t` and `W_t` is `k`-linearly independent. -/
theorem linearIndependent_ufam :
    LinearIndependent k (Sum.elim (jfam ι t) (wfam ι t)) := by
  have hJ : LinearIndependent k (fun i => (((jb ι t i : Jt ι t) : Vt m t k))) :=
    (jb ι t).linearIndependent.map' (Jt ι t).subtype (Submodule.ker_subtype _)
  have hW : LinearIndependent k (fun i => (((bW ι t i : Wt ι t) : Vt m t k))) :=
    (bW ι t).linearIndependent.map' (Wt ι t).subtype (Submodule.ker_subtype _)
  have hd : Disjoint (Submodule.span k (Set.range fun i => (((jb ι t i : Jt ι t) : Vt m t k))))
      (Submodule.span k (Set.range fun i => (((bW ι t i : Wt ι t) : Vt m t k)))) := by
    rw [span_range_jb, span_range_bW]; exact (isCompl_Wt ι t).disjoint
  have h := (hJ.sum_type hW hd).map' (Vt m t k).subtype (Submodule.ker_subtype _)
  have e : Sum.elim (jfam ι t) (wfam ι t) = ⇑(Vt m t k).subtype ∘
      Sum.elim (fun i => (((jb ι t i : Jt ι t) : Vt m t k)))
        (fun i => (((bW ι t i : Wt ι t) : Vt m t k))) := by
    ext (i | i) : 1 <;> rfl
  rw [e]
  exact h

variable (Ω : Type u) [Field Ω] [Algebra k Ω]

theorem formOf_eq_sum (c : Fin (Mt ι t) → Ω) :
    formOf ι t Ω c = ∑ i, c i • MvPolynomial.map (algebraMap k Ω) (wfam ι t i) := by
  simp only [formOf, wfam, MvPolynomial.C_mul']

theorem linearIndependent_wfam_map :
    LinearIndependent Ω (fun i => MvPolynomial.map (algebraMap k Ω) (wfam ι t i)) :=
  linearIndependent_map ((linearIndependent_ufam ι t).comp _ Sum.inr_injective) Ω

theorem formOf_eq_zero {c : Fin (Mt ι t) → Ω} (h : formOf ι t Ω c = 0) : c = 0 := by
  rw [formOf_eq_sum] at h
  exact funext fun i => Fintype.linearIndependent_iff.1 (linearIndependent_wfam_map ι t Ω) c h i

theorem eq_zero_of_formOf_mem_jSpan {c : Fin (Mt ι t) → Ω} (h : formOf ι t Ω c ∈ jSpan ι t Ω) :
    c = 0 := by
  have hv := linearIndependent_map (linearIndependent_ufam ι t) Ω
  have hdis := hv.disjoint_span_image (s := Set.range (Sum.inl : JIdx ι t → JIdx ι t ⊕ Fin (Mt ι t)))
    (t := Set.range (Sum.inr : Fin (Mt ι t) → JIdx ι t ⊕ Fin (Mt ι t)))
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact Sum.inr_ne_inl hb)
  have hJ : jSpan ι t Ω = Submodule.span Ω
      ((fun s => MvPolynomial.map (algebraMap k Ω) (Sum.elim (jfam ι t) (wfam ι t) s)) ''
        Set.range (Sum.inl : JIdx ι t → JIdx ι t ⊕ Fin (Mt ι t))) := by
    unfold jSpan
    congr 1
    ext p
    simp
  have hW : formOf ι t Ω c ∈ Submodule.span Ω
      ((fun s => MvPolynomial.map (algebraMap k Ω) (Sum.elim (jfam ι t) (wfam ι t) s)) ''
        Set.range (Sum.inr : Fin (Mt ι t) → JIdx ι t ⊕ Fin (Mt ι t))) := by
    rw [formOf_eq_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨Sum.inr i, ⟨i, rfl⟩, rfl⟩
  rw [hJ] at h
  exact formOf_eq_zero ι t Ω ((Submodule.disjoint_def.1 hdis) _ h hW)

theorem map_smul_k (a : k) (p : Poly m k) :
    MvPolynomial.map (algebraMap k Ω) (a • p) =
      a • MvPolynomial.map (algebraMap k Ω) p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, Algebra.smul_def,
    MvPolynomial.algebraMap_apply]

theorem map_mem_jSpan {y : Vt m t k} (hy : y ∈ Jt ι t) :
    MvPolynomial.map (algebraMap k Ω) (y : Poly m k) ∈ jSpan ι t Ω := by
  rw [← span_range_jb] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have := Submodule.smul_of_tower_mem (jSpan ι t Ω) a hy
    simpa [map_smul_k] using this

theorem map_mem_formOf {z : Vt m t k} (hz : z ∈ Wt ι t) :
    ∃ c : Fin (Mt ι t) → Ω, MvPolynomial.map (algebraMap k Ω) (z : Poly m k) = formOf ι t Ω c := by
  rw [← span_range_bW] at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine ⟨Pi.single i 1, ?_⟩
    rw [formOf_eq_sum, Finset.sum_eq_single i]
    · simp [wfam]
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  | zero => exact ⟨0, by simp [formOf_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, hc⟩ := hy
    obtain ⟨d, hd⟩ := hz
    exact ⟨c + d, by simp [hc, hd, formOf_add]⟩
  | smul a y _ hy =>
    obtain ⟨c, hc⟩ := hy
    refine ⟨algebraMap k Ω a • c, ?_⟩
    rw [formOf_smul]
    simp [map_smul_k, hc, MvPolynomial.smul_eq_C_mul, Algebra.smul_def]

theorem mem_span_map {F : Poly m Ω} (hF : F.IsHomogeneous t) :
    F ∈ Submodule.span Ω (Set.range fun v : Vt m t k => MvPolynomial.map (algebraMap k Ω)
      (v : Poly m k)) := by
  rw [MvPolynomial.as_sum F]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hs' : F.coeff s ≠ 0 := MvPolynomial.mem_support_iff.1 hs
  have hmon : MvPolynomial.monomial s (1 : k) ∈ Vt m t k := by
    rw [Vt, MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_weight_one]; exact hF hs')
  have : MvPolynomial.monomial s (F.coeff s) =
      F.coeff s • MvPolynomial.map (algebraMap k Ω)
        ((⟨_, hmon⟩ : Vt m t k) : Poly m k) := by
    simp [MvPolynomial.smul_monomial]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Every form of degree `t` over `Ω` is a form of `Ω ⊗ J_t` plus a `formOf c`. -/
theorem exists_decomp {F : Poly m Ω} (hF : F.IsHomogeneous t) :
    ∃ G ∈ jSpan ι t Ω, ∃ c : Fin (Mt ι t) → Ω, F = G + formOf ι t Ω c := by
  have h := mem_span_map (k := k) (m := m) t Ω hF
  clear hF
  induction h using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨v, rfl⟩ := hF
    have hv : v ∈ Jt ι t ⊔ Wt ι t := by rw [(isCompl_Wt ι t).sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨c, hc⟩ := map_mem_formOf ι t Ω hz
    exact ⟨_, map_mem_jSpan ι t Ω hy, c, by simp [hc]⟩
  | zero => exact ⟨0, Submodule.zero_mem _, 0, by simp [formOf_zero]⟩
  | add F F' _ _ h h' =>
    obtain ⟨G, hG, c, hc⟩ := h
    obtain ⟨G', hG', c', hc'⟩ := h'
    exact ⟨G + G', Submodule.add_mem _ hG hG', c + c', by rw [hc, hc', formOf_add]; abel⟩
  | smul a F _ h =>
    obtain ⟨G, hG, c, hc⟩ := h
    refine ⟨a • G, Submodule.smul_mem _ _ hG, a • c, ?_⟩
    rw [formOf_smul, hc, smul_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]

theorem map_wfam_isHomogeneous (i : Fin (Mt ι t)) :
    (MvPolynomial.map (algebraMap k Ω) (wfam ι t i)).IsHomogeneous t :=
  ((MvPolynomial.mem_homogeneousSubmodule _ _).1 (bW ι t i : Wt ι t).1.2).map _

theorem map_jfam_isHomogeneous (i : JIdx ι t) :
    (MvPolynomial.map (algebraMap k Ω) (jfam ι t i)).IsHomogeneous t :=
  ((MvPolynomial.mem_homogeneousSubmodule _ _).1 (jb ι t i : Jt ι t).1.2).map _

theorem formOf_isHomogeneous (c : Fin (Mt ι t) → Ω) : (formOf ι t Ω c).IsHomogeneous t := by
  rw [← MvPolynomial.mem_homogeneousSubmodule, formOf_eq_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (map_wfam_isHomogeneous ι t Ω i))

theorem jSpan_isHomogeneous {G : Poly m Ω} (hG : G ∈ jSpan ι t Ω) : G.IsHomogeneous t := by
  rw [← MvPolynomial.mem_homogeneousSubmodule]
  refine (Submodule.span_le.2 ?_) hG
  rintro _ ⟨i, rfl⟩
  exact (MvPolynomial.mem_homogeneousSubmodule _ _).2 (map_jfam_isHomogeneous ι t Ω i)

theorem jSpan_map {Ω' : Type u} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') {G : Poly m Ω}
    (hG : G ∈ jSpan ι t Ω) : MvPolynomial.map φ.toRingHom G ∈ jSpan ι t Ω' := by
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨i, rfl⟩ := hG
    have : MvPolynomial.map φ.toRingHom (MvPolynomial.map (algebraMap k Ω) (jfam ι t i)) =
        MvPolynomial.map (algebraMap k Ω') (jfam ι t i) := by
      rw [MvPolynomial.map_map]
      have h : φ.toRingHom.comp (algebraMap k Ω) = algebraMap k Ω' := RingHom.ext φ.commutes
      rw [h]
    rw [this]; exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add G G' _ _ h h' => simpa using Submodule.add_mem _ h h'
  | smul a G _ h =>
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ h

theorem jSpan_mem_ptA (hf : f = ι ≫ projModelToSpec k m) (w : XA f Ω)
    {G : Poly m Ω} (hG : G ∈ jSpan ι t Ω) : G ∈ ptA ι hf Ω w := by
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨i, rfl⟩ := hG
    have h := (jb ι t i : Jt ι t).2 (pullback.fst f (specOver k Ω) w)
    rw [← ptA_comap_algebraMap ι hf Ω w] at h
    exact h
  | zero => exact Ideal.zero_mem _
  | add G G' _ _ h h' => exact Ideal.add_mem _ h h'
  | smul a G _ h =>
    rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ h

end KLOS.Chow.N1.Calc.BaseChange

end
