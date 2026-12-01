module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Conc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123GroupFinker
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.LangNeronPts

set_option maxSynthPendingDepth 3

/-!
# E3 (concrete, finite-kernel form): `fg_of_spread_finker`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

/-- **E3 (fallback form, finite kernel).**  As `fg_of_spread`, with `θ` of finite kernel instead of
injective (`A(K)` has finite torsion since `K` has characteristic `0`). -/
theorem fg_of_spread_finker {F₂ K : Type u} [Field F₂] [Field K] [CharZero F₂] [CharZero K]
    {B₂ : Over (Spec (CommRingCat.of F₂))} [GrpObj B₂] [IsCommMonObj B₂] [IsAbelianVariety F₂ B₂]
    {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] [IsAbelianVariety K A]
    (Fb K' : Type u) [Field Fb] [Field K'] [Algebra F₂ Fb] [IsAlgClosure F₂ Fb] [Algebra K K']
    [Algebra Fb K']
    (hext : ∀ σ : Fb ≃ₐ[F₂] Fb, ∃ σ' : K' ≃ₐ[K] K',
      ∀ x, σ' (algebraMap Fb K' x) = algebraMap Fb K' (σ x))
    (θ : Pts B₂ Fb →+ Pts A K') (hker : Finite θ.ker)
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
  refine E123.fg_of_equivariant_finker (Γ := Γ) θ hker ?_ (Pts.map (Algebra.ofId F₂ Fb)) ?_
    (Pts.map (Algebra.ofId K K')) (pts_map_injective' A K') ?_
    (fun n hn => KLOS.MordellWeil.LN.finite_pts_torsion A n hn) hB₂ hfg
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

end KLOS.Descent.E123

end
