module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeStatement
public import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
public import StacksFrontier.AlgebraicGeometry.Blowup.ProjChartSquare
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Away
public import StacksFrontier.AlgebraicGeometry.Blowup.ProjRegrading

set_option maxSynthPendingDepth 3

/-!
# The translation action of `𝔸ᵐ` on `ℙᵐ`

`ℙᵐ_K = Proj K[x₀, …, xₘ]`, `S = K[aⱼ : j ≠ 0]`, and the graded `S`-algebra automorphism `θ` of
`S ⊗ K[x]` given by `xⱼ ↦ xⱼ + aⱼ x₀` (`j ≠ 0`), `x₀ ↦ x₀`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct HomogeneousIdeal

universe u

namespace KLOS.AV.Transl

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K] (m : ℕ)

/-- The polynomial ring `K[x₀, …, xₘ]`. -/
abbrev P := MvPolynomial (Fin (m + 1)) K

/-- The standard grading. -/
abbrev G : ℕ → Submodule K (P K m) := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K

/-- The parameter ring `K[aⱼ : j ≠ 0]`. -/
abbrev S := MvPolynomial {j : Fin (m + 1) // j ≠ 0} K

/-- The tensor product `S ⊗ K[x]`. -/
abbrev B := S K m ⊗[K] P K m

/-- The grading of `S ⊗ K[x]` base changed from the standard grading. -/
abbrev Gr : ℕ → Submodule (S K m) (B K m) := Stacks.ProjBaseChange.grading (G K m) (S K m)

/-- The class `1 ⊗ xₖ`. -/
def xx (k : Fin (m + 1)) : B K m := 1 ⊗ₜ[K] MvPolynomial.X k

/-- The image of the variable `xₖ` under the translation by `ε a`: `xₖ + ε aₖ x₀` for `k ≠ 0`. -/
def img (ε : K) (k : Fin (m + 1)) : B K m :=
  if h : k = 0 then xx K m 0 else
    xx K m k + (ε • (MvPolynomial.X ⟨k, h⟩ : S K m)) ⊗ₜ[K] MvPolynomial.X 0

theorem xx_mem (k : Fin (m + 1)) : xx K m k ∈ Gr K m 1 :=
  Stacks.ProjBaseChange.tmul_one_mem (G K m) (S K m)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _))

theorem img_mem (ε : K) (k : Fin (m + 1)) : img K m ε k ∈ Gr K m 1 := by
  unfold img
  split_ifs with h
  · exact xx_mem K m 0
  · refine add_mem (xx_mem K m k) ?_
    have : (ε • (MvPolynomial.X ⟨k, h⟩ : S K m)) ⊗ₜ[K] (MvPolynomial.X 0 : P K m) =
        (ε • (MvPolynomial.X ⟨k, h⟩ : S K m)) • xx K m 0 := by
      simp [xx, TensorProduct.smul_tmul']
    rw [this]
    exact Submodule.smul_mem _ _ (xx_mem K m 0)

/-- The `K`-algebra homomorphism `K[x] → S ⊗ K[x]`, `xₖ ↦ xₖ + aₖ x₀`. -/
def ψ0 (ε : K) : P K m →ₐ[K] B K m := MvPolynomial.aeval (img K m ε)

theorem ψ0_mem (ε : K) {d : ℕ} {y : P K m} (hy : y ∈ G K m d) : ψ0 K m ε y ∈ Gr K m d := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hy
  rw [MvPolynomial.as_sum y, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hd : ∑ k ∈ μ.support, μ k • (1 : ℕ) = d := by
    have := hy (MvPolynomial.mem_support_iff.mp hμ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [ψ0, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have := SetLike.prod_pow_mem_graded (Gr K m) (fun _ : Fin (m + 1) => 1) (img K m ε) (F := μ.support)
    (fun k => μ k) (fun k _ => img_mem K m ε k)
  rw [hd] at this
  exact this

/-- The `S`-algebra endomorphism of `S ⊗ K[x]` extending `ψ0 ε`. -/
def θ (ε : K) : B K m →ₐ[S K m] B K m :=
  Algebra.TensorProduct.lift (Algebra.ofId (S K m) (B K m)) (ψ0 K m ε) fun _ _ => Commute.all _ _

@[simp] theorem θ_tmul (ε : K) (s : S K m) (y : P K m) :
    θ K m ε (s ⊗ₜ[K] y) = algebraMap (S K m) (B K m) s * ψ0 K m ε y := by
  simp [θ]

theorem θ_mem (ε : K) {d : ℕ} {z : B K m} (hz : z ∈ Gr K m d) : θ K m ε z ∈ Gr K m d := by
  replace hz : z ∈ ((G K m d).baseChange (S K m) : Submodule (S K m) (B K m)) := hz
  rw [Submodule.baseChange_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem x h =>
      obtain ⟨y, hy, rfl⟩ := h
      show θ K m ε (1 ⊗ₜ[K] y) ∈ _
      rw [θ_tmul, map_one, one_mul]
      exact ψ0_mem K m ε hy
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | smul s x _ ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ ih

/-- `θ ε` as a graded ring homomorphism. -/
def θg (ε : K) : Gr K m →+*ᵍ Gr K m where
  toRingHom := (θ K m ε).toRingHom
  map_mem := fun {_ _} hx => θ_mem K m ε hx

theorem θ_xx (ε : K) (k : Fin (m + 1)) : θ K m ε (xx K m k) = img K m ε k := by
  rw [xx, θ_tmul, map_one, one_mul]
  simp [ψ0, img]

theorem θ_comp_θ_neg (ε : K) (z : B K m) : θ K m (-ε) (θ K m ε z) = z := by
  have : (θ K m (-ε)).comp (θ K m ε) = AlgHom.id (S K m) (B K m) := by
    refine Algebra.TensorProduct.ext (by ext) ?_
    refine MvPolynomial.algHom_ext fun k => ?_
    show θ K m (-ε) (θ K m ε (xx K m k)) = xx K m k
    rw [θ_xx]
    unfold img
    split_ifs with h
    · rw [θ_xx]; simp [img, h]
    · rw [map_add, θ_xx, img, dif_neg h]
      rw [θ_tmul]
      have h0 : ψ0 K m (-ε) (MvPolynomial.X 0) = xx K m 0 := by simp [ψ0, img]
      have : algebraMap (S K m) (B K m) (ε • (MvPolynomial.X ⟨k, h⟩ : S K m)) * xx K m 0 =
          (ε • (MvPolynomial.X ⟨k, h⟩ : S K m)) ⊗ₜ[K] (MvPolynomial.X 0 : P K m) := by
        simp [xx, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rw [h0, this, add_assoc, ← TensorProduct.add_tmul]
      simp
  exact DFunLike.congr_fun this z

theorem θg_comp_θg_neg (ε : K) : (θg K m (-ε)).comp (θg K m ε) = GradedRingHom.id (Gr K m) :=
  GradedRingHom.ext fun z => θ_comp_θ_neg K m ε z

theorem irrelevant_le_map_θg (ε : K) :
    HomogeneousIdeal.irrelevant (Gr K m) ≤
      (HomogeneousIdeal.irrelevant (Gr K m)).map (θg K m ε) :=
  Stacks.GradedRegrading.irrelevant_le_map_of_comp_eq_id (g := θg K m (-ε))
    (by simpa using θg_comp_θg_neg K m (-ε))

/-- The translation `xₖ ↦ xₖ + aₖ x₀` as a graded ring homomorphism `K[x] → S ⊗ K[x]`. -/
def ψg : G K m →+*ᵍ Gr K m :=
  (θg K m 1).comp (Stacks.ProjBaseChange.includeRight (G K m) (S K m))

theorem ψg_apply (y : P K m) : ψg K m y = ψ0 K m 1 y := by
  show θ K m 1 (1 ⊗ₜ[K] y) = _
  rw [θ_tmul, map_one, one_mul]

theorem irrelevant_le_map_ψg :
    HomogeneousIdeal.irrelevant (Gr K m) ≤ (HomogeneousIdeal.irrelevant (G K m)).map (ψg K m) :=
  irrelevant_le_map_comp (Stacks.ProjBaseChange.irrelevant_le_map (G K m) (S K m))
    (irrelevant_le_map_θg K m 1)

/-- The projective space `ℙᵐ_K = Proj K[x]`. -/
abbrev X0 : Scheme.{u} := Proj (G K m)

/-- The base-changed projective space `ℙᵐ_S = Proj (S ⊗ K[x])`. -/
abbrev P0 : Scheme.{u} := Proj (Gr K m)

/-- The translation action `A^m × ℙᵐ ⟶ ℙᵐ`. -/
def act : P0 K m ⟶ X0 K m := Proj.map (ψg K m) (irrelevant_le_map_ψg K m)

/-- The projection `A^m × ℙᵐ ⟶ ℙᵐ`. -/
def pr : P0 K m ⟶ X0 K m := Stacks.ProjBaseChange.map (G K m) (S K m)

theorem act_asHomogeneousIdeal (z : P0 K m) :
    (act K m z).asHomogeneousIdeal = z.asHomogeneousIdeal.comap (ψg K m) := rfl

theorem pr_asHomogeneousIdeal (z : P0 K m) :
    (pr K m z).asHomogeneousIdeal =
      z.asHomogeneousIdeal.comap (Stacks.ProjBaseChange.includeRight (G K m) (S K m)) := rfl

theorem ψ0_sub_mem (y : P K m) :
    ψ0 K m 1 y - 1 ⊗ₜ[K] y ∈ Ideal.span {xx K m 0} := by
  set I : Ideal (B K m) := Ideal.span {xx K m 0}
  have key : (Ideal.Quotient.mkₐ K I).comp (ψ0 K m 1) =
      (Ideal.Quotient.mkₐ K I).comp (Algebra.TensorProduct.includeRight : P K m →ₐ[K] B K m) := by
    refine MvPolynomial.algHom_ext fun k => ?_
    simp only [AlgHom.comp_apply, ψ0, MvPolynomial.aeval_X, Algebra.TensorProduct.includeRight_apply]
    unfold img
    split_ifs with h
    · subst h; rfl
    · rw [map_add]
      have : (((1 : K) • (MvPolynomial.X ⟨k, h⟩ : S K m)) ⊗ₜ[K] (MvPolynomial.X 0 : P K m)) ∈ I := by
        have : (((1 : K) • (MvPolynomial.X ⟨k, h⟩ : S K m)) ⊗ₜ[K] (MvPolynomial.X 0 : P K m)) =
            algebraMap (S K m) (B K m) ((1 : K) • (MvPolynomial.X ⟨k, h⟩ : S K m)) * xx K m 0 := by
          simp [xx, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      have h0 := Ideal.Quotient.eq_zero_iff_mem.2 this
      rw [Ideal.Quotient.mkₐ_eq_mk, h0, add_zero]
      rfl
  have := congr($key y)
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq.1 this

theorem act_apply_eq_pr (z : P0 K m) (hz : xx K m 0 ∈ z.asHomogeneousIdeal) :
    act K m z = pr K m z := by
  refine ProjectiveSpectrum.ext ?_
  rw [act_asHomogeneousIdeal, pr_asHomogeneousIdeal]
  refine HomogeneousIdeal.ext (Ideal.ext fun y => ?_)
  have hI : Ideal.span {xx K m 0} ≤ z.asHomogeneousIdeal.toIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 hz
  have h := hI (ψ0_sub_mem K m y)
  show ψg K m y ∈ z.asHomogeneousIdeal ↔ _ ∈ z.asHomogeneousIdeal
  rw [ψg_apply]
  constructor
  · intro hy
    simpa using (Ideal.sub_mem _ hy h)
  · intro hy
    simpa using (Ideal.add_mem _ h hy)

/-- Evaluation at `a = 0`: the `K`-algebra map `S → K`. -/
def ε0 : S K m →ₐ[K] K := MvPolynomial.aeval fun _ => (0 : K)

/-- Evaluation at `a = 0`, `S ⊗ K[x] → K[x]`. -/
def ev0 : B K m →ₐ[K] P K m :=
  Algebra.TensorProduct.lift ((Algebra.ofId K (P K m)).comp (ε0 K m)) (AlgHom.id K (P K m))
    fun _ _ => Commute.all _ _

@[simp] theorem ev0_tmul (s : S K m) (y : P K m) :
    ev0 K m (s ⊗ₜ[K] y) = algebraMap K (P K m) (ε0 K m s) * y := by
  simp [ev0]

theorem ev0_mem {d : ℕ} {z : B K m} (hz : z ∈ Gr K m d) : ev0 K m z ∈ G K m d := by
  replace hz : z ∈ ((G K m d).baseChange (S K m) : Submodule (S K m) (B K m)) := hz
  rw [Submodule.baseChange_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem x h =>
      obtain ⟨y, hy, rfl⟩ := h
      show ev0 K m (1 ⊗ₜ[K] y) ∈ _
      simpa using hy
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | smul s x _ ih =>
      rw [Algebra.smul_def, map_mul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, ev0_tmul, mul_one, ← Algebra.smul_def]
      exact Submodule.smul_of_tower_mem _ _ ih

/-- `ev0` as a graded ring homomorphism. -/
def ev0g : Gr K m →+*ᵍ G K m where
  toRingHom := (ev0 K m).toRingHom
  map_mem := fun {_ _} hx => ev0_mem K m hx

theorem ev0g_comp_includeRight :
    (ev0g K m).comp (Stacks.ProjBaseChange.includeRight (G K m) (S K m)) =
      GradedRingHom.id (G K m) :=
  GradedRingHom.ext fun y => by
    show ev0 K m (1 ⊗ₜ[K] y) = y
    simp

theorem ev0g_comp_ψg : (ev0g K m).comp (ψg K m) = GradedRingHom.id (G K m) := by
  refine GradedRingHom.ext fun y => ?_
  show ev0 K m (ψg K m y) = y
  rw [ψg_apply]
  have : (ev0 K m).comp (ψ0 K m 1) = AlgHom.id K (P K m) := by
    refine MvPolynomial.algHom_ext fun k => ?_
    simp only [AlgHom.comp_apply, ψ0, MvPolynomial.aeval_X, AlgHom.id_apply]
    unfold img
    split_ifs with h
    · subst h; simp [xx]
    · simp [xx, ε0]
  exact DFunLike.congr_fun this y

theorem irrelevant_le_map_ev0g :
    HomogeneousIdeal.irrelevant (G K m) ≤ (HomogeneousIdeal.irrelevant (Gr K m)).map (ev0g K m) :=
  Stacks.GradedRegrading.irrelevant_le_map_of_comp_eq_id (ev0g_comp_includeRight K m)

/-- The section `a = 0` of `A^m × ℙᵐ → ℙᵐ`. -/
def s0 : X0 K m ⟶ P0 K m := Proj.map (ev0g K m) (irrelevant_le_map_ev0g K m)

theorem s0_pr : s0 K m ≫ pr K m = 𝟙 _ := by
  rw [s0, pr, Stacks.ProjBaseChange.map, ← Proj.map_comp]
  exact (Proj.map_congr (ev0g_comp_includeRight K m) _ (by simp)).trans Proj.map_id

theorem s0_act : s0 K m ≫ act K m = 𝟙 _ := by
  rw [s0, act, ← Proj.map_comp]
  exact (Proj.map_congr (ev0g_comp_ψg K m) _ (by simp)).trans Proj.map_id

/-- The structure morphism `ℙᵐ_K ⟶ Spec K`. -/
def hX : X0 K m ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (G K m) ≫ Spec.map (CommRingCat.ofHom (algebraMap K ↥(G K m 0)))

/-- The structure morphism `Spec S ⟶ Spec K`. -/
def hY : Spec (CommRingCat.of (S K m)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (S K m)))

/-- The structure morphism `ℙᵐ_S ⟶ Spec S`. -/
def p1 : P0 K m ⟶ Spec (CommRingCat.of (S K m)) :=
  Proj.toSpecZero (Gr K m) ≫ Spec.map (CommRingCat.ofHom (algebraMap (S K m) ↥(Gr K m 0)))

theorem isPullback_pr : IsPullback (pr K m) (p1 K m) (hX K m) (hY K m) :=
  Stacks.ProjBaseChange.isPullback_map_Spec (G K m) (S K m)

/-- The origin `Spec K ⟶ Spec S`. -/
def y0 : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (S K m)) :=
  Spec.map (CommRingCat.ofHom (ε0 K m).toRingHom)

theorem y0_hY : y0 K m ≫ hY K m = 𝟙 _ := by
  rw [y0, hY, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  simp

theorem act_hX : act K m ≫ hX K m = p1 K m ≫ hY K m := by
  rw [hX, hY, p1, act, ← Category.assoc, Proj.map_toSpecZero, Category.assoc, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
  refine Subtype.ext ?_
  simp [ψg_apply, Algebra.algebraMap_eq_smul_one]
  rw [MvPolynomial.C_eq_smul_one, smul_assoc, one_smul]

theorem s0_p1 : s0 K m ≫ p1 K m = hX K m ≫ y0 K m := by
  rw [hX, y0, p1, s0, ← Category.assoc, Proj.map_toSpecZero, Category.assoc, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
  refine Subtype.ext ?_
  simp [ev0g]

end KLOS.AV.Transl

end
