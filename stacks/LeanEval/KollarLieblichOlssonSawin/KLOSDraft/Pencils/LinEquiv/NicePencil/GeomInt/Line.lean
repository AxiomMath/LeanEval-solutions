module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple
public import Mathlib.Algebra.MvPolynomial.Funext

set_option maxSynthPendingDepth 3

/-!
# A line through a point of a Zariski-open set meets it in a cofinite set

If `U ⊆ V` is Zariski open, `t ∈ U` and `s ∈ V`, then `t - c • s ∈ U` for all but finitely many
`c ∈ k`: the polynomial `c ↦ p(t - c s)` is nonzero at `c = 0`.  This reduces the "general pair"
version of Bertini for the members of a pencil to the single-section Bertini statement.
-/

@[expose] public noncomputable section

namespace KLOS.NicePencil

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem finite_line_compl {U : Set V} (hU : IsZariskiOpen (k := k) U) {s t : V} (ht : t ∈ U) :
    {c : k | t - c • s ∉ U}.Finite := by
  classical
  obtain ⟨n, b, T, hT⟩ := hU
  have ht' : t ∉ Uᶜ := fun h => h ht
  rw [hT] at ht'
  simp only [Set.mem_setOf_eq, not_forall] at ht'
  obtain ⟨p, hpT, hp⟩ := ht'
  let q : Polynomial k := MvPolynomial.aeval
    (fun i => Polynomial.C (b.repr t i) - Polynomial.X * Polynomial.C (b.repr s i)) p
  have hq : ∀ c : k, q.eval c = MvPolynomial.eval (fun i => b.repr (t - c • s) i) p := by
    intro c
    have h1 : q.eval c = Polynomial.aeval c q := by simp
    rw [h1]
    have h2 := MvPolynomial.comp_aeval_apply (R := k) (S₁ := Polynomial k) (B := k)
      (fun i => Polynomial.C (b.repr t i) - Polynomial.X * Polynomial.C (b.repr s i))
      (Polynomial.aeval c) p
    simp only [q]
    rw [h2]
    have hrepr : ∀ i, b.repr (t - c • s) i = b.repr t i - c * b.repr s i := by
      intro i; simp
    rw [show (fun i => b.repr (t - c • s) i) = fun i => b.repr t i - c * b.repr s i from
      funext hrepr]
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply]
    rfl
  have hq0 : q ≠ 0 := by
    intro h
    apply hp
    have := hq 0
    rw [h] at this
    simpa using this.symm
  refine (q.roots.toFinset.finite_toSet).subset fun c hc => ?_
  simp only [Set.mem_setOf_eq] at hc
  have hc2 : t - c • s ∈ Uᶜ := hc
  rw [hT] at hc2
  have := hc2 p hpT
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0,
    Polynomial.IsRoot.def]
  rw [hq]; exact this

end KLOS.NicePencil

end
