module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.PencilProofs.FamilyProof

set_option maxSynthPendingDepth 3

/-!
# From pencils to all lines (nodes N6)

Let `e₀, e₁, e₂` be a basis of the net `V` and `Bad ⊆ k²` the set of `(α,β)` with
`Z(α e₀ + β e₁ + e₂)` *not* irreducible.

* `IsConstructibleSet`: Zariski-constructible subsets of `kⁿ` (finite unions of `V(P₁..P_m) ∖ V(Q)`).
* `exists_poly_of_constructible_pencils` (**N6a**, pure algebra): a constructible `B ⊆ k²` with
  finite intersection with every pencil `{(ca-b, -c)}` through a point `(a,b)` of a nonempty open is
  contained in a proper hypersurface.
* `badSet_isConstructibleSet` (**N6b**): `Bad` is constructible.  Proof: the zero scheme of the
  universal coordinate section `α e₀ + β e₁ + e₂` (`Stacks.LinearSystemScheme.coordSection`) on
  `X ×_k 𝔸²` is a finitely presented family; the set of `y` where
  `geometricIrreducibleComponentCount = 1` is locally constructible
  (`AlgebraicGeometry.isLocallyConstructible_geometricIrreducibleComponentCount_fiber`, Stacks 055B,
  with 0554 and 0559 discharged by `ShrinkingConsequences`); its `k`-points are `Bad`'s
  complement (`k = k̄`: irreducible = geometrically irreducible).
* `exists_poly_of_chart` (**N6d**) and `isGeneral_of_basis` (**N6c**): from a polynomial on the
  chart `γ = 1` to one in the standard coordinates of `V`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits Topology

universe u

namespace KLOS.Bertini.Jouanolou

variable {k : Type u} [Field k]

theorem eval_bind₁' {σ τ : Type*} (z : τ → k) (g : σ → MvPolynomial τ k) (H : MvPolynomial σ k) :
    MvPolynomial.eval z (MvPolynomial.bind₁ g H) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (g i)) H :=
  MvPolynomial.aeval_bind₁ (R := k) (S := k) z g H

theorem exists_eval_ne_zero [Infinite k] {σ : Type*} {P : MvPolynomial σ k} (hP : P ≠ 0) :
    ∃ p : σ → k, MvPolynomial.eval p P ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hP (MvPolynomial.funext fun p => by simpa using h p)

/-- A nonempty Zariski-open piece `D(Q) ⊆ B` contradicts finiteness of all pencil intersections. -/
theorem false_of_open_piece [Infinite k] {B : Set (Fin 2 → k)} (Q : MvPolynomial (Fin 2) k)
    (hQ : Q ≠ 0) (hQB : ∀ v, MvPolynomial.eval v Q ≠ 0 → v ∈ B)
    (d : MvPolynomial (Fin 2) k) (hd : d ≠ 0)
    (hpencil : ∀ a b : k, MvPolynomial.eval ![a, b] d ≠ 0 →
      {c : k | (![c * a - b, -c] : Fin 2 → k) ∈ B}.Finite) : False := by
  classical
  obtain ⟨p1, hp1⟩ := exists_eval_ne_zero hd
  obtain ⟨q1, hq1⟩ := exists_eval_ne_zero hQ
  -- polynomials in `(α₀, β₀, a)`
  let Q' : MvPolynomial (Fin 3) k := MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.X 1] Q
  let d' : MvPolynomial (Fin 3) k := MvPolynomial.bind₁
    ![MvPolynomial.X 2, -MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2] d
  have hQ'ev : ∀ z : Fin 3 → k, MvPolynomial.eval z Q' = MvPolynomial.eval ![z 0, z 1] Q := by
    intro z
    rw [eval_bind₁']
    have e : (fun i => MvPolynomial.eval z (![MvPolynomial.X 0, MvPolynomial.X 1] i)) =
        ![z 0, z 1] := by funext i; fin_cases i <;> simp
    rw [e]
  have hd'ev : ∀ z : Fin 3 → k, MvPolynomial.eval z d' =
      MvPolynomial.eval ![z 2, -z 0 - z 1 * z 2] d := by
    intro z
    rw [eval_bind₁']
    have e : (fun i => MvPolynomial.eval z (![MvPolynomial.X 2,
        -MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2] i)) =
        ![z 2, -z 0 - z 1 * z 2] := by funext i; fin_cases i <;> simp
    rw [e]
  have hQ'ne : Q' ≠ 0 := by
    intro h
    have := hQ'ev ![q1 0, q1 1, 0]
    rw [h, map_zero] at this
    apply hq1
    have e : (![q1 0, q1 1] : Fin 2 → k) = q1 := by funext i; fin_cases i <;> rfl
    simpa [e] using this.symm
  have hd'ne : d' ≠ 0 := by
    intro h
    have := hd'ev ![-(p1 1), 0, p1 0]
    rw [h, map_zero] at this
    apply hp1
    have e : (![p1 0, p1 1] : Fin 2 → k) = p1 := by funext i; fin_cases i <;> rfl
    simpa [e] using this.symm
  obtain ⟨z, hz⟩ := exists_eval_ne_zero (mul_ne_zero hQ'ne hd'ne)
  rw [map_mul] at hz
  have hzQ := left_ne_zero_of_mul hz
  have hzd := right_ne_zero_of_mul hz
  rw [hQ'ev] at hzQ
  rw [hd'ev] at hzd
  set a := z 2 with ha
  set b := -z 0 - z 1 * z 2 with hb
  -- the univariate polynomial `q(c) = Q(c a - b, -c)`
  let q : Polynomial k := MvPolynomial.aeval
    (fun i => (![Polynomial.C a * Polynomial.X - Polynomial.C b, -Polynomial.X] :
      Fin 2 → Polynomial k) i) Q
  have hqev : ∀ c : k, q.eval c = MvPolynomial.eval ![c * a - b, -c] Q := by
    intro c
    have h := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) (S₁ := Polynomial k) (B := k)
      (fun i => (![Polynomial.C a * Polynomial.X - Polynomial.C b, -Polynomial.X] :
        Fin 2 → Polynomial k) i) (Polynomial.aeval c)) Q
    rw [AlgHom.comp_apply] at h
    rw [← Polynomial.coe_aeval_eq_eval]
    refine h.trans ?_
    have e : (fun i => (Polynomial.aeval c) ((![Polynomial.C a * Polynomial.X - Polynomial.C b,
        -Polynomial.X] : Fin 2 → Polynomial k) i)) = ![c * a - b, -c] := by
      funext i; fin_cases i <;> simp <;> ring
    rw [e]
    rfl
  have hq0 : q ≠ 0 := by
    intro h
    have := hqev (-(z 1))
    rw [h, Polynomial.eval_zero] at this
    apply hzQ
    have e : (![-(z 1) * a - b, -(-(z 1))] : Fin 2 → k) = ![z 0, z 1] := by
      funext i; fin_cases i <;> simp [hb, ha] <;> ring
    rw [e] at this
    exact this.symm
  have hfin : {c : k | q.eval c ≠ 0}ᶜ.Finite := by
    refine (q.roots.toFinset.finite_toSet).subset ?_
    intro c hc
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hc
    simp [hq0, hc]
  have hinf : {c : k | q.eval c ≠ 0}.Infinite := by
    intro hfin'
    exact Set.infinite_univ (α := k) (by
      have : (Set.univ : Set k) = {c : k | q.eval c ≠ 0} ∪ {c : k | q.eval c ≠ 0}ᶜ := by simp
      rw [this]; exact hfin'.union hfin)
  refine hinf ((hpencil a b hzd).subset ?_)
  intro c hc
  exact hQB _ (by rwa [← hqev c])

/-- **Node N6a.** -/
theorem exists_poly_of_constructible_pencils [Infinite k] {B : Set (Fin 2 → k)}
    (hB : IsConstructibleSet B) (d : MvPolynomial (Fin 2) k) (hd : d ≠ 0)
    (hpencil : ∀ a b : k, MvPolynomial.eval ![a, b] d ≠ 0 →
      {c : k | (![c * a - b, -c] : Fin 2 → k) ∈ B}.Finite) :
    ∃ H : MvPolynomial (Fin 2) k, H ≠ 0 ∧ ∀ v, MvPolynomial.eval v H ≠ 0 → v ∉ B := by
  classical
  obtain ⟨ι, hι, P, Q, rfl⟩ := hB
  -- each piece lies in a hypersurface
  have hpiece : ∀ i, ∃ H : MvPolynomial (Fin 2) k, H ≠ 0 ∧ ∀ v, MvPolynomial.eval v H ≠ 0 →
      ¬ ((∀ p ∈ P i, MvPolynomial.eval v p = 0) ∧ MvPolynomial.eval v (Q i) ≠ 0) := by
    intro i
    by_cases hP : ∃ p ∈ P i, p ≠ 0
    · obtain ⟨p, hp, hp0⟩ := hP
      exact ⟨p, hp0, fun v hv h => hv (h.1 p hp)⟩
    · push Not at hP
      by_cases hQ : Q i = 0
      · exact ⟨1, one_ne_zero, fun v _ h => h.2 (by simp [hQ])⟩
      · exfalso
        refine false_of_open_piece (B := ⋃ i, {v | (∀ p ∈ P i, MvPolynomial.eval v p = 0) ∧
          MvPolynomial.eval v (Q i) ≠ 0}) (Q i) hQ (fun v hv => ?_) d hd hpencil
        refine Set.mem_iUnion.mpr ⟨i, fun p hp => ?_, hv⟩
        simp [hP p hp]
  choose H hH0 hH using hpiece
  refine ⟨∏ i, H i, Finset.prod_ne_zero_iff.mpr fun i _ => hH0 i, fun v hv hvB => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hvB
  rw [map_prod] at hv
  exact hH i v ((Finset.prod_ne_zero_iff.mp hv) i (Finset.mem_univ i)) hi

/-- **Node N6d** (homogenisation: `H = γ · γ^d H₀(α/γ, β/γ)`). -/
theorem exists_poly_of_chart [Infinite k] (H₀ : MvPolynomial (Fin 2) k) (h₀ : H₀ ≠ 0) :
    ∃ H : MvPolynomial (Fin 3) k, H ≠ 0 ∧ ∀ w : Fin 3 → k, MvPolynomial.eval w H ≠ 0 →
      w 2 ≠ 0 ∧ MvPolynomial.eval ![w 0 / w 2, w 1 / w 2] H₀ ≠ 0 := by
  classical
  set d := H₀.totalDegree with hd
  -- exponent map `m ↦ (m₀, m₁, d - m₀ - m₁)`
  let ex : (Fin 2 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun m =>
    Finsupp.equivFunOnFinite.symm ![m 0, m 1, d - (m 0 + m 1)]
  have hex_apply : ∀ m i, ex m i = ![m 0, m 1, d - (m 0 + m 1)] i := fun m i => rfl
  have hinj : Function.Injective ex := by
    intro m m' h
    ext i
    fin_cases i
    · simpa [hex_apply] using congrArg (· 0) h
    · simpa [hex_apply] using congrArg (· 1) h
  let H1 : MvPolynomial (Fin 3) k :=
    ∑ m ∈ H₀.support, MvPolynomial.monomial (ex m) (H₀.coeff m)
  have hH1coeff : ∀ m, H1.coeff (ex m) = H₀.coeff m := by
    intro m
    simp only [H1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ H₀.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne
        simp [hinj.eq_iff, hne]
      · intro h; exact absurd hm h
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun m' hm' => ?_
      have : m' ≠ m := fun h => hm (h ▸ hm')
      simp [hinj.eq_iff, this]
  have hH1 : H1 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h₀
    intro h
    apply hm
    rw [← hH1coeff, h]; simp
  have hH1eval : ∀ w : Fin 3 → k, w 2 ≠ 0 →
      MvPolynomial.eval w H1 = w 2 ^ d * MvPolynomial.eval ![w 0 / w 2, w 1 / w 2] H₀ := by
    intro w hw
    simp only [H1, map_sum, MvPolynomial.eval_monomial]
    rw [MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : m 0 + m 1 ≤ d := by
      have := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] at this
    have hp : (ex m).prod (fun i e => w i ^ e) =
        w 0 ^ m 0 * w 1 ^ m 1 * w 2 ^ (d - (m 0 + m 1)) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp [hex_apply]
    have hq : ∏ i ∈ m.support, (![w 0 / w 2, w 1 / w 2] : Fin 2 → k) i ^ m i =
        (w 0 / w 2) ^ m 0 * (w 1 / w 2) ^ m 1 := by
      show (m.prod fun i e => (![w 0 / w 2, w 1 / w 2] : Fin 2 → k) i ^ e) = _
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    rw [hp, hq]
    have e : w 2 ^ d = w 2 ^ (d - (m 0 + m 1)) * w 2 ^ (m 0 + m 1) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [e, div_pow, div_pow, pow_add]
    field_simp
  refine ⟨MvPolynomial.X 2 * H1, mul_ne_zero (MvPolynomial.X_ne_zero 2) hH1, fun w hw => ?_⟩
  rw [map_mul, MvPolynomial.eval_X] at hw
  have hw2 : w 2 ≠ 0 := left_ne_zero_of_mul hw
  refine ⟨hw2, ?_⟩
  have := right_ne_zero_of_mul hw
  rw [hH1eval w hw2] at this
  exact right_ne_zero_of_mul this

/-- **Node N6c** (`IsGeneral` does not depend on the basis used to write the polynomial). -/
theorem isGeneral_of_basis [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V)
    (H : MvPolynomial ι k) (hH : H ≠ 0) (P : V → Prop)
    (hP : ∀ s, MvPolynomial.eval (fun i => b.repr s i) H ≠ 0 → P s) :
    IsGeneral (k := k) P := by
  classical
  let g : ι → MvPolynomial (Fin (Module.finrank k V)) k := fun i =>
    ∑ j, MvPolynomial.C (b.repr (Module.finBasis k V j) i) * MvPolynomial.X j
  have hg : ∀ s : V, ∀ i, MvPolynomial.eval (coords s) (g i) = b.repr s i := by
    intro s i
    have h1 : b.repr s i = ∑ j, (Module.finBasis k V).repr s j *
        b.repr (Module.finBasis k V j) i := by
      have := congrArg (fun v => b.repr v i) ((Module.finBasis k V).sum_repr s)
      simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
        smul_eq_mul] at this
      exact this.symm
    rw [h1]
    simp only [g, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, coords]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hev : ∀ s : V, MvPolynomial.eval (coords s) (MvPolynomial.bind₁ g H) =
      MvPolynomial.eval (fun i => b.repr s i) H := by
    intro s
    have h := MvPolynomial.aeval_bind₁ (R := k) (S := k) (coords s) g H
    have h2 : (fun i => (MvPolynomial.aeval (coords s)) (g i)) = fun i => b.repr s i := by
      funext i; exact hg s i
    rw [h2] at h
    exact h
  refine ⟨MvPolynomial.bind₁ g H, ?_, fun s hs => hP s (by rwa [← hev s])⟩
  intro h0
  apply hH
  refine MvPolynomial.funext fun w => ?_
  have := hev (∑ i, w i • b i)
  rw [h0, map_zero] at this
  have e : (fun i => b.repr (∑ j, w j • b j) i) = w :=
    funext fun i => by
      rw [← Module.Basis.equivFun_symm_apply, ← Module.Basis.equivFun_apply,
        LinearEquiv.apply_symm_apply]
  rw [e] at this
  exact this.symm

section Family

variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {L : X.Modules} [IsInvertibleModule X L]

/-- **Node N6b.** -/
theorem badSet_isConstructibleSet [IsAlgClosed k] [IsProper f] (V : LinSys f L)
    (e : Module.Basis (Fin 3) k V) :
    IsConstructibleSet {v : Fin 2 → k | ¬ IsIrreducible (locus (v 0 • e 0 + v 1 • e 1 + e 2))} := by
  obtain ⟨Z, p, hp, hcount⟩ := PencilProofs.exists_family V e
  have hS := (isLocallyConstructible_geometricallyIrreducible_fiber p hp).compl
  have := PencilProofs.IsConstructibleSet.subst3 (PencilProofs.isConstructibleSet_of_isLocallyConstructible _ hS)
  convert this using 2 with v
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, hcount]
  funext v
  have hs : (∑ i, ![v 0, v 1, 1] i • e i) = v 0 • e 0 + v 1 • e 1 + e 2 := by
    simp [Fin.sum_univ_three]
  rw [hs]

end Family

end KLOS.Bertini.Jouanolou

end
