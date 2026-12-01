module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.Basic

set_option maxSynthPendingDepth 3

/-!
# Local description of `Supp(div g + dE)` at a point (for `gen_position_nonmember`)

At a point `x` where `E` is Cartier with local equation `u` (`ord_y u = E(y)` for `y ⤳ x`
of codimension one), a nonzero `g` with `g u` in the local ring `𝒪_{X,x}` satisfies
`x ∈ Supp(div g + E)` only if the germ `g u` lies in the maximal ideal.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647.Leaf

section Homog

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

theorem aeval_smul_homog {P : MvPolynomial (Fin 2) k} {d : ℕ} (hP : P.IsHomogeneous d)
    (a b c : K) :
    MvPolynomial.aeval ![c * a, c * b] P = c ^ d * MvPolynomial.aeval ![a, b] P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 = d := by
    have := hP (MvPolynomial.mem_support_iff.1 hm)
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Fin.sum_univ_two] using this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [← hdeg, pow_add]
  ring

end Homog

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

section Local

variable {D : Div X} {z : X} {u : X.functionField} (hu0 : u ≠ 0)
  (hu : ∀ y : CodimOne X, z ∈ closure {y.1} → X.ord u y.1 = D y)

include hu0 hu in
theorem mem_maximalIdeal_of_mem_supp {g : X.functionField} (hg0 : g ≠ 0)
    (c : X.presheaf.stalk z) (hc : algebraMap (X.presheaf.stalk z) X.functionField c = g * u)
    (hz : z ∈ (divisorOf g + D).supp) : c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  have hw0 : g * u ≠ 0 := mul_ne_zero hg0 hu0
  have hord : ∀ y : CodimOne X, z ∈ closure {y.1} → X.ord (g * u) y.1 = (divisorOf g + D) y := by
    intro y hy
    rw [Scheme.ord_mul hg0 hu0, hu y hy]
    rfl
  rw [mem_supp_iff] at hz
  obtain ⟨y, hy, hzy⟩ := hz
  by_contra hcm
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hcm
  have h : y.1 ⤳ z := specializes_iff_mem_closure.2 hzy
  have hcy : IsUnit (X.presheaf.stalkSpecializes h c) := hcm.map (X.presheaf.stalkSpecializes h).hom
  obtain ⟨v, hv⟩ := hcy.exists_right_inv
  have e1 : algebraMap (X.presheaf.stalk y.1) X.functionField (X.presheaf.stalkSpecializes h c) =
      g * u := by rw [Scheme.algebraMap_stalkSpecializes, hc]
  have e2 : algebraMap (X.presheaf.stalk y.1) X.functionField v = (g * u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← e1, ← map_mul, hv, map_one]
  have a1 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hw0).1 ⟨_, e1⟩
  have a2 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 (inv_ne_zero hw0)).1 ⟨_, e2⟩
  rw [ord_inv hw0] at a2
  have := hord y hzy
  apply hy
  omega

include hu0 hu in
theorem exists_stalk_of_mem_L {k : Type u} [Field k] [Algebra k X.functionField]
    (hκ : IsConstantField X k) {g : X.functionField} (hg : g ∈ L k D) :
    ∃ c : X.presheaf.stalk z, algebraMap (X.presheaf.stalk z) X.functionField c = g * u := by
  rcases (mem_L k hκ).1 hg with h0 | h
  · exact ⟨0, by simp [h0]⟩
  · by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    · exact mul_mem_range_stalk hu0 hu hg0 h

end Local

section Rho

open Stacks.ImmersionEvaluationSurjective

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem ord_pow_eq' {a : X.functionField} (ha : a ≠ 0) (m : ℕ) (y : X) :
    X.ord (a ^ m) y = m * X.ord a y := by
  induction m with
  | zero => simp [ord_one]
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero n ha) ha, ih]; push_cast; ring

/-- The structure map `k → 𝒪_{X,x}` is compatible with `k → K(X)`. -/
theorem algebraMap_baseGerm [IrreducibleSpace X] (x : X) (a : k) :
    letI := functionFieldAlgebra f
    algebraMap (X.presheaf.stalk x) X.functionField (baseGerm f x a) = algebraMap k _ a := by
  letI := functionFieldAlgebra f
  have h := Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial
    (f.appTop ((Scheme.ΓSpecIso (.of k)).inv a))
  exact h

/-- The `k`-linear map `L(E) → K'`, `g ↦ τ(g·u)` through a local ring map `τ` at `x`. -/
theorem exists_localRho [IsIntegral X] [IsLocallyNoetherian X] (hκ : letI := functionFieldAlgebra f
      IsConstantField X k) (E : Div X) (x : X) (u : X.functionField) (hu0 : u ≠ 0)
    (hu : ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord u y.1 = E y)
    {K' : Type u} [Field K'] [Algebra k K'] (τ : X.presheaf.stalk x →+* K')
    (hτ : ∀ a : k, τ (baseGerm f x a) = algebraMap k K' a) :
    letI := functionFieldAlgebra f
    ∃ ρ : L k E →ₗ[k] K', ∀ (g : L k E) (c : X.presheaf.stalk x),
      algebraMap (X.presheaf.stalk x) X.functionField c = (g : X.functionField) * u → ρ g = τ c := by
  letI := functionFieldAlgebra f
  have hex : ∀ g : L k E, ∃ c : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField c = (g : X.functionField) * u :=
    fun g => exists_stalk_of_mem_L hu0 hu hκ g.2
  choose c hc using hex
  have inj := algebraMap_stalk_injective (X := X) x
  have hcadd : ∀ g h : L k E, c (g + h) = c g + c h := by
    intro g h
    apply inj
    rw [map_add, hc, hc, hc, Submodule.coe_add, add_mul]
  have hcsmul : ∀ (a : k) (g : L k E), c (a • g) = baseGerm f x a * c g := by
    intro a g
    apply inj
    rw [map_mul, hc, algebraMap_baseGerm (f := f), hc, Submodule.coe_smul, Algebra.smul_def, mul_assoc]
  refine ⟨{ toFun := fun g => τ (c g)
            map_add' := fun g h => by simp [hcadd]
            map_smul' := fun a g => by
              simp only [hcsmul, map_mul, hτ, RingHom.id_apply]
              rw [Algebra.smul_def] }, fun g c' hc' => ?_⟩
  show τ (c g) = τ c'
  congr 1
  apply inj
  rw [hc, hc']

/-- Vanishing in the local ring: if `x ∈ Supp(div P(t,s) + dE)` then `P(ρ t, ρ s) = 0`. -/
theorem rho_vanish [IsIntegral X] [IsLocallyNoetherian X] (hκ : letI := functionFieldAlgebra f
      IsConstantField X k) (E : Div X) (x : X) (u : X.functionField) (hu0 : u ≠ 0)
    (hu : ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord u y.1 = E y)
    {K' : Type u} [Field K'] [Algebra k K'] (τ : X.presheaf.stalk x →+* K')
    (hτ : ∀ a : k, τ (baseGerm f x a) = algebraMap k K' a)
    (hτm : ∀ c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), τ c = 0)
    (ρ : letI := functionFieldAlgebra f; L k E →ₗ[k] K')
    (hρ : letI := functionFieldAlgebra f
      ∀ (g : L k E) (c : X.presheaf.stalk x),
        algebraMap (X.presheaf.stalk x) X.functionField c = (g : X.functionField) * u → ρ g = τ c)
    (s t : letI := functionFieldAlgebra f; L k E) (d : ℕ) (P : MvPolynomial (Fin 2) k)
    (hP : P.IsHomogeneous d)
    (hbin : letI := functionFieldAlgebra f; binEval P (s : X.functionField) t ≠ 0)
    (hz : letI := functionFieldAlgebra f; x ∈ formSupp E (s : X.functionField) t d P) :
    MvPolynomial.aeval ![ρ t, ρ s] P = 0 := by
  letI := functionFieldAlgebra f
  have hex : ∀ g : L k E, ∃ c : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField c = (g : X.functionField) * u :=
    fun g => exists_stalk_of_mem_L hu0 hu hκ g.2
  obtain ⟨cs, hcs⟩ := hex s
  obtain ⟨ct, hct⟩ := hex t
  set cP : X.presheaf.stalk x := MvPolynomial.eval₂Hom (baseGerm f x) ![ct, cs] P with hcP
  have hbase : (algebraMap (X.presheaf.stalk x) X.functionField).comp (baseGerm f x) =
      algebraMap k X.functionField := RingHom.ext fun a => algebraMap_baseGerm (f := f) x a
  have h1 : algebraMap (X.presheaf.stalk x) X.functionField cP =
      MvPolynomial.aeval ![(t : X.functionField) * u, (s : X.functionField) * u] P := by
    have := MvPolynomial.comp_eval₂Hom (baseGerm f x) ![ct, cs]
      (algebraMap (X.presheaf.stalk x) X.functionField) 
    rw [hcP]
    have h2 := RingHom.congr_fun this P
    simp only [RingHom.comp_apply] at h2
    rw [h2, hbase, MvPolynomial.aeval_def]
    have hv : (fun i => (algebraMap (X.presheaf.stalk x) X.functionField) (![ct, cs] i)) =
        ![(t : X.functionField) * u, (s : X.functionField) * u] := by
      funext i; fin_cases i <;> simp [hct, hcs]
    rw [hv]; rfl
  have h3 : algebraMap (X.presheaf.stalk x) X.functionField cP = binEval P (s : X.functionField) t * u ^ d := by
    rw [h1]
    have := aeval_smul_homog (K := X.functionField) hP (t : X.functionField) s u
    simp only [mul_comm (t : X.functionField) u, mul_comm (s : X.functionField) u] at this ⊢
    rw [this, mul_comm]
    rfl
  have hu' : ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord (u ^ d) y.1 = (d • E) y := by
    intro y hy
    rw [ord_pow_eq' hu0, hu y hy]
    simp
  have hmax := mem_maximalIdeal_of_mem_supp (pow_ne_zero d hu0) hu' hbin cP h3 hz
  have h4 := hτm cP hmax
  have h5 : τ cP = MvPolynomial.aeval ![ρ t, ρ s] P := by
    have := MvPolynomial.comp_eval₂Hom (baseGerm f x) ![ct, cs] τ
    have h2 := RingHom.congr_fun this P
    simp only [RingHom.comp_apply] at h2
    rw [hcP, h2, show τ.comp (baseGerm f x) = algebraMap k K' from RingHom.ext hτ,
      MvPolynomial.aeval_def]
    have hv : (fun i => τ (![ct, cs] i)) = ![ρ t, ρ s] := by
      funext i; fin_cases i
      · simp [hρ t ct hct]
      · simp [hρ s cs hcs]
    rw [hv]; rfl
  rw [← h5, h4]

end Rho

end KLOS.HP647.Leaf

end
