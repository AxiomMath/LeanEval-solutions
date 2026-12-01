module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# Generic points on a line through a good point (helper for R1)

Over an infinite field, a "good" property `Q` of vectors which fails at most once along every line
through a good point `b₀`, together with a nonzero polynomial condition and finitely many proper
subspaces to avoid, has a solution.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Bertini.Red

open MvPolynomial

variable {k : Type u} [Field k] [Infinite k]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Along a line `p + λ d`, a polynomial nonvanishing at one point vanishes at finitely many. -/
theorem finite_poly_zeros_on_line (G : MvPolynomial (Fin (Module.finrank k V)) k) (p d : V)
    (l0 : k) (h : eval (coords (p + l0 • d)) G ≠ 0) :
    {l : k | eval (coords (p + l • d)) G = 0}.Finite := by
  classical
  let P : Polynomial k := MvPolynomial.aeval
    (fun i => Polynomial.C (coords p i) + Polynomial.C (coords d i) * Polynomial.X) G
  have hcoords : ∀ l : k, ∀ i, coords (p + l • d) i = coords p i + l * coords d i := by
    intro l i
    simp [coords, map_add, map_smul]
  have hP : ∀ l : k, P.eval l = eval (coords (p + l • d)) G := by
    intro l
    have key : ∀ H : MvPolynomial (Fin (Module.finrank k V)) k,
        Polynomial.eval l (MvPolynomial.aeval
          (fun i => Polynomial.C (coords p i) + Polynomial.C (coords d i) * Polynomial.X) H) =
        eval (fun i => coords p i + l * coords d i) H := by
      intro H
      induction H using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => simp [map_mul, hp, mul_comm l]
    rw [show P = _ from rfl, key]
    rw [show (fun i => coords p i + l * coords d i) = coords (p + l • d) from
      funext fun i => (hcoords l i).symm]
  have hP0 : P ≠ 0 := by
    intro h0
    apply h
    rw [← hP, h0]
    simp
  refine (P.roots.toFinset.finite_toSet).subset ?_
  intro l hl
  simp only [Set.mem_setOf_eq] at hl
  simp [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, hP, hl]

/-- A line meets a proper subspace in at most one point if one point of it is outside. -/
theorem subsingleton_line_mem_proper (W : Submodule k V) (p d : V) (l0 : k)
    (h : p + l0 • d ∉ W) : {l : k | p + l • d ∈ W}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  simp only [Set.mem_setOf_eq] at ha hb
  apply h
  have hd : (a - b) • d ∈ W := by
    have := W.sub_mem ha hb
    simpa [sub_smul] using this
  have hd' : d ∈ W := by
    have := W.smul_mem (a - b)⁻¹ hd
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hab), one_smul] at this
  have hp : p ∈ W := by
    have := W.sub_mem ha (W.smul_mem a hd')
    simpa using this
  exact W.add_mem hp (W.smul_mem _ hd')

/-- On a line through two vectors `p, q`, all but finitely many points satisfy a nonvanishing
polynomial condition and avoid finitely many proper subspaces, provided `p` satisfies the
polynomial condition and `q` avoids the subspaces. -/
theorem exists_on_line {ι : Type*} (G : MvPolynomial (Fin (Module.finrank k V)) k) (S : Finset ι)
    (W : ι → Submodule k V) (p q : V) (hp : eval (coords p) G ≠ 0) (hq : ∀ i ∈ S, q ∉ W i)
    (E : Set k) (hE : E.Finite) :
    ∃ l : k, l ∉ E ∧ eval (coords (p + l • (q - p))) G ≠ 0 ∧ ∀ i ∈ S, p + l • (q - p) ∉ W i := by
  have h1 : {l : k | eval (coords (p + l • (q - p))) G = 0}.Finite :=
    finite_poly_zeros_on_line G p (q - p) 0 (by simpa using hp)
  have h2 : ∀ i ∈ S, {l : k | p + l • (q - p) ∈ W i}.Subsingleton := fun i hi =>
    subsingleton_line_mem_proper (W i) p (q - p) 1 (by simpa using hq i hi)
  have hfin : (E ∪ {l : k | eval (coords (p + l • (q - p))) G = 0} ∪
      ⋃ i ∈ S, {l : k | p + l • (q - p) ∈ W i}).Finite :=
    ((hE.union h1).union (S.finite_toSet.biUnion fun i hi => (h2 i hi).finite))
  obtain ⟨l, -, hl⟩ := (Set.infinite_univ (α := k)).exists_notMem_finite hfin
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
    Finset.mem_coe] at hl
  obtain ⟨⟨hlE, hlG⟩, hlW⟩ := hl
  exact ⟨l, hlE, hlG, fun i hi hmem => hlW i hi hmem⟩

/-- **Density of good points.**  Let `Q` be a property of vectors of `V` that holds at `b₀` and
fails at most once along every line through `b₀`.  Then for every nonzero polynomial `G` and
finitely many proper subspaces `W i`, some `b` satisfies `Q`, `G(b) ≠ 0` and avoids the `W i`. -/
theorem exists_good_generic {ι : Type*} (G : MvPolynomial (Fin (Module.finrank k V)) k) (hG : G ≠ 0)
    (S : Finset ι) (W : ι → Submodule k V) (hW : ∀ i, W i ≠ ⊤) (Q : V → Prop) (b₀ : V)
    (hQ : ∀ v : V, ∀ a b : k, a ≠ b → ¬ (¬ Q (b₀ + a • v) ∧ ¬ Q (b₀ + b • v))) :
    ∃ b, Q b ∧ eval (coords b) G ≠ 0 ∧ ∀ i ∈ S, b ∉ W i := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : V, eval (coords p) G ≠ 0 := by
    have : ∃ c : Fin (Module.finrank k V) → k, MvPolynomial.eval c G ≠ 0 := by
      by_contra hcon
      exact hG (MvPolynomial.funext fun c => by simpa using not_not.mp (not_exists.mp hcon c))
    obtain ⟨c, hc⟩ := this
    refine ⟨(Module.finBasis k V).equivFun.symm c, ?_⟩
    have : coords ((Module.finBasis k V).equivFun.symm c) = c := by
      funext i
      simp [coords, Finsupp.single_apply]
    rwa [this]
  obtain ⟨q, hq⟩ : ∃ q : V, ∀ i ∈ S, q ∉ W i := by
    have h := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt S W hW (by
      rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _)
    obtain ⟨q, -, hq⟩ := Set.exists_of_ssubset h
    refine ⟨q, fun i hi hqi => hq ?_⟩
    simp only [Set.mem_iUnion]
    exact ⟨i, hi, hqi⟩
  obtain ⟨μ, -, hμG, hμW⟩ := exists_on_line G S W p q hp hq ∅ Set.finite_empty
  set u := p + μ • (q - p) with hu
  have h3 : {l : k | eval (coords (b₀ + l • (u - b₀))) G = 0}.Finite :=
    finite_poly_zeros_on_line G b₀ (u - b₀) 1 (by simpa using hμG)
  have h4 : {l : k | ¬ Q (b₀ + l • (u - b₀))}.Subsingleton := by
    intro a ha b hb
    by_contra hab
    exact hQ (u - b₀) a b hab ⟨ha, hb⟩
  have h5 : ∀ i ∈ S, {l : k | b₀ + l • (u - b₀) ∈ W i}.Subsingleton := fun i hi =>
    subsingleton_line_mem_proper (W i) b₀ (u - b₀) 1 (by simpa using hμW i hi)
  have hfin : ({l : k | ¬ Q (b₀ + l • (u - b₀))} ∪
      {l : k | eval (coords (b₀ + l • (u - b₀))) G = 0} ∪
      ⋃ i ∈ S, {l : k | b₀ + l • (u - b₀) ∈ W i}).Finite :=
    ((h4.finite.union h3).union (S.finite_toSet.biUnion fun i hi => (h5 i hi).finite))
  obtain ⟨l, -, hl⟩ := (Set.infinite_univ (α := k)).exists_notMem_finite hfin
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
    Finset.mem_coe, not_not] at hl
  obtain ⟨⟨hlQ, hlG⟩, hlW⟩ := hl
  exact ⟨b₀ + l • (u - b₀), hlQ, hlG, fun i hi hmem => hlW i hi hmem⟩

end KLOS.Bertini.Red

end
