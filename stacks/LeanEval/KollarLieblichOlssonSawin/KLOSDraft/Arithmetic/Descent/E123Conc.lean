module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Group
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Geometry

set_option maxSynthPendingDepth 3

/-!
# E3 (concrete): the trace map on points and its Galois naturality
(see `blueprint/B-LNT-E123.md`)

`B/F` abelian variety, `K/F`, `τ : B_K ⟶ A` a homomorphism to `A/K`.  For a field `E` over `K`
(with `F → K → E` a tower) `trHom τ E : B(E) →+ A(E)` is `b ↦ τ(b)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {B : Over (Spec (CommRingCat.of F))} [GrpObj B]
  {A : Over (Spec (CommRingCat.of K))} [GrpObj A]

/-- the trace map on points, `B(E) → A(E)`, for a hom `τ : B_K → A` (multiplicative form). -/
def trHomMul (τ : (baseChangeFun F K).obj B ⟶ A) [IsMonHom τ] (E : Type u) [Field E] [Algebra F E]
    [Algebra K E] [IsScalarTower F K E] : constPts B E →* PtsAt A (algebraMap K E) :=
  MonoidHom.mk' (fun a => evalAt (A := K) τ a) fun a b => evalAt_mul_pt τ a b

/-- the trace map on points, additive form `B(E) →+ A(E)` on `Weak.Pts`. -/
def trHom (τ : (baseChangeFun F K).obj B ⟶ A) [IsMonHom τ] (E : Type u) [Field E] [Algebra F E]
    [Algebra K E] [IsScalarTower F K E] : Pts B E →+ Pts A E :=
  MonoidHom.toAdditive (trHomMul τ E)

/-- naturality of the trace map in the field of definition. -/
theorem trHom_natural (τ : (baseChangeFun F K).obj B ⟶ A) [IsMonHom τ] {E E' : Type u} [Field E]
    [Field E'] [Algebra F E] [Algebra K E] [IsScalarTower F K E] [Algebra F E'] [Algebra K E']
    [IsScalarTower F K E'] (ρ : E →ₐ[K] E') (x : Pts B E) :
    trHom τ E' (Pts.map (ρ.restrictScalars F) x) = Pts.map ρ (trHom τ E x) := by
  have hρ : (ρ.restrictScalars F).toRingHom.comp (algebraMap K E) = algebraMap K E' := by
    ext a; exact ρ.commutes a
  exact (evalAt_natural (A := K) (ρ.restrictScalars F) hρ τ (Additive.toMul x)).symm

/-- `A(K) → A(K')` is injective for every field extension. -/
theorem pts_map_injective' (A : Over (Spec (CommRingCat.of K))) [GrpObj A] (K' : Type u) [Field K']
    [Algebra K K'] : Function.Injective (Pts.map (A := A) (Algebra.ofId K K')) := by
  intro P₁ P₂ h
  have h' := congrArg (fun y : Pts A K' => (Additive.toMul y).left) h
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact left_eq_of_comp_eq A K' P₁.toMul P₂.toMul h'

section E3

variable (F K) in
/-- the pairs `(σ, σ')` of an automorphism of `F̄/F` and a compatible automorphism of `K'/K`. -/
def compatSub (Fb K' : Type u) [Field Fb] [Field K'] [Algebra F Fb] [Algebra K K'] [Algebra Fb K'] :
    Subgroup ((Fb ≃ₐ[F] Fb) × (K' ≃ₐ[K] K')) where
  carrier := {p | ∀ x, p.2 (algebraMap Fb K' x) = algebraMap Fb K' (p.1 x)}
  mul_mem' := by
    intro p q hp hq x
    show p.2 (q.2 _) = _
    rw [hq x, hp (q.1 x)]; rfl
  one_mem' := fun x => rfl
  inv_mem' := by
    intro p hp x
    have h := hp (p.1.symm x)
    rw [AlgEquiv.apply_symm_apply] at h
    show p.2.symm _ = _
    rw [← h, AlgEquiv.symm_apply_apply]; rfl

/-- The trace map on `F`-points, `B(F) → A(K)`. -/
def trF (τ : (baseChangeFun F K).obj B ⟶ A) [IsMonHom τ] : Pts B F →+ Pts A K :=
  (trHom τ K).comp (Pts.map (Algebra.ofId F K))

/-- The trace map on `F̄`-points, `B(F̄) → A(K')`. -/
def trBar (τ : (baseChangeFun F K).obj B ⟶ A) [IsMonHom τ] (Fb K' : Type u) [Field Fb] [Field K']
    [Algebra F Fb] [Algebra K K'] [Algebra F K'] [Algebra Fb K'] [IsScalarTower F K K']
    [IsScalarTower F Fb K'] : Pts B Fb →+ Pts A K' :=
  (trHom τ K').comp (Pts.map (IsScalarTower.toAlgHom F Fb K'))

/-- **E3.** Descent of the properties "injective on `F̄`-points" and "cokernel finitely generated"
from `F̄`, `K' = Frac(K ⊗ F̄)` to `F`, `K`. -/
theorem trace_descent [CharZero F] [IsCommMonObj B] [IsAbelianVariety F B] [IsCommMonObj A]
    (τ : (baseChangeFun F K).obj B ⟶ A) [IsMonHom τ] (Fb K' : Type u) [Field Fb] [Field K']
    [Algebra F Fb] [IsAlgClosure F Fb] [Algebra K K'] [Algebra F K'] [Algebra Fb K']
    [IsScalarTower F K K'] [IsScalarTower F Fb K']
    (hext : ∀ σ : Fb ≃ₐ[F] Fb, ∃ σ' : K' ≃ₐ[K] K',
      ∀ x, σ' (algebraMap Fb K' x) = algebraMap Fb K' (σ x))
    (hinj : Function.Injective (trBar τ Fb K'))
    (hfg : AddGroup.FG (Pts A K' ⧸ (trBar τ Fb K').range)) :
    Function.Injective (trF τ) ∧ AddGroup.FG (Pts A K ⧸ (trF τ).range) := by
  let Γ := compatSub F K Fb K'
  letI actX : DistribMulAction Γ (Pts B Fb) :=
    DistribMulAction.compHom _ ((MonoidHom.fst _ _).comp Γ.subtype)
  letI actY : DistribMulAction Γ (Pts A K') :=
    DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp Γ.subtype)
  have hX : ∀ (g : Γ) (x : Pts B Fb), g • x = Pts.map (g.1.1 : Fb ≃ₐ[F] Fb).toAlgHom x := fun g x => rfl
  have hY : ∀ (g : Γ) (y : Pts A K'), g • y = Pts.map (g.1.2 : K' ≃ₐ[K] K').toAlgHom y := fun g y => rfl
  refine E123.fg_quotient_of_equivariant (Γ := Γ) (trBar τ Fb K') hinj ?_
    (Pts.map (Algebra.ofId F Fb)) ?_ ?_ (Pts.map (Algebra.ofId K K')) (pts_map_injective' A K') ?_
    (trF τ) ?_ hfg
  · intro g x
    rw [hX, hY]
    unfold trBar
    simp only [AddMonoidHom.comp_apply]
    rw [Pts.map_map]
    have e : (IsScalarTower.toAlgHom F Fb K').comp (g.1.1 : Fb ≃ₐ[F] Fb).toAlgHom =
        ((g.1.2 : K' ≃ₐ[K] K').toAlgHom.restrictScalars F).comp (IsScalarTower.toAlgHom F Fb K') := by
      ext y
      exact (g.2 y).symm
    rw [e, ← Pts.map_map]
    exact trHom_natural τ (g.1.2 : K' ≃ₐ[K] K').toAlgHom _
  · exact pts_map_injective B Fb
  · intro x hx
    obtain ⟨P, hP⟩ := exists_pts_of_fixed B Fb x (fun σ => by
      obtain ⟨σ', h⟩ := hext σ
      exact hx ⟨(σ, σ'), h⟩)
    exact ⟨P, hP⟩
  · intro y g
    rw [hY]
    change Pts.map _ (Pts.map _ y) = _
    rw [Pts.map_map]
    have : ((g.1.2 : K' ≃ₐ[K] K').toAlgHom).comp (Algebra.ofId K K') = Algebra.ofId K K' :=
      Subsingleton.elim _ _
    rw [this]
  · intro x₀
    unfold trBar trF
    simp only [AddMonoidHom.comp_apply]
    rw [Pts.map_map]
    have e : (IsScalarTower.toAlgHom F Fb K').comp (Algebra.ofId F Fb) =
        ((Algebra.ofId K K').restrictScalars F).comp (Algebra.ofId F K) := Subsingleton.elim _ _
    rw [e, ← Pts.map_map, trHom_natural τ (Algebra.ofId K K')]

/-- **E3 (fallback form).**  `A(K)` is finitely generated if there are a model `B₂/F₂` of the
`F̄`-points of the trace, i.e. an injective `Aut(F̄/F₂)`-equivariant `θ : B₂(F̄) → A(K')` with
`A(K')/θB₂(F̄)` finitely generated, and `B₂(F₂)` is finitely generated. -/
theorem fg_of_spread {F₂ K : Type u} [Field F₂] [Field K] [CharZero F₂]
    {B₂ : Over (Spec (CommRingCat.of F₂))} [GrpObj B₂] [IsCommMonObj B₂] [IsAbelianVariety F₂ B₂]
    {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A]
    (Fb K' : Type u) [Field Fb] [Field K'] [Algebra F₂ Fb] [IsAlgClosure F₂ Fb] [Algebra K K']
    [Algebra Fb K']
    (hext : ∀ σ : Fb ≃ₐ[F₂] Fb, ∃ σ' : K' ≃ₐ[K] K',
      ∀ x, σ' (algebraMap Fb K' x) = algebraMap Fb K' (σ x))
    (θ : Pts B₂ Fb →+ Pts A K') (hinj : Function.Injective θ)
    (hequiv : ∀ (σ : Fb ≃ₐ[F₂] Fb) (σ' : K' ≃ₐ[K] K'),
      (∀ x, σ' (algebraMap Fb K' x) = algebraMap Fb K' (σ x)) →
        ∀ b, θ (Pts.map σ.toAlgHom b) = Pts.map σ'.toAlgHom (θ b))
    (hfg : AddGroup.FG (Pts A K' ⧸ θ.range)) (hB₂ : AddGroup.FG (Pts B₂ F₂)) :
    AddGroup.FG (Pts A K) := by
  let Γ := compatSub F₂ K Fb K'
  letI actX : DistribMulAction Γ (Pts B₂ Fb) :=
    DistribMulAction.compHom _ ((MonoidHom.fst _ _).comp Γ.subtype)
  letI actY : DistribMulAction Γ (Pts A K') :=
    DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp Γ.subtype)
  have hX : ∀ (g : Γ) (x : Pts B₂ Fb), g • x = Pts.map (g.1.1 : Fb ≃ₐ[F₂] Fb).toAlgHom x :=
    fun g x => rfl
  have hY : ∀ (g : Γ) (y : Pts A K'), g • y = Pts.map (g.1.2 : K' ≃ₐ[K] K').toAlgHom y :=
    fun g y => rfl
  refine E123.fg_of_equivariant (Γ := Γ) θ hinj ?_ (Pts.map (Algebra.ofId F₂ Fb)) ?_
    (Pts.map (Algebra.ofId K K')) (pts_map_injective' A K') ?_ hB₂ hfg
  · intro g x
    rw [hX, hY]
    exact hequiv g.1.1 g.1.2 g.2 x
  · intro x hx
    obtain ⟨P, hP⟩ := exists_pts_of_fixed B₂ Fb x (fun σ => by
      obtain ⟨σ', h⟩ := hext σ
      exact hx ⟨(σ, σ'), h⟩)
    exact ⟨P, hP⟩
  · intro y g
    rw [hY]
    change Pts.map _ (Pts.map _ y) = _
    rw [Pts.map_map]
    have : ((g.1.2 : K' ≃ₐ[K] K').toAlgHom).comp (Algebra.ofId K K') = Algebra.ofId K K' :=
      Subsingleton.elim _ _
    rw [this]

end E3

end KLOS.Descent.E123

end
