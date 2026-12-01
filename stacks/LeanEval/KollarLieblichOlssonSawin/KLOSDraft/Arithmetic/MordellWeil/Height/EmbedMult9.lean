module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult8
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFamilyDivisors

set_option maxSynthPendingDepth 3

/-!
# Piece (b): the `k`-form, in terms of `Stacks.Bertini.globalSections` (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite

namespace KLOS.MordellWeil.Height.EmbedMult

universe u v w

attribute [local instance] Stacks.SheafOfModules.monoidalCategory
  Stacks.SheafOfModules.monoidalPreadditive Stacks.SheafOfModules.braidedCategory

variable {X : Scheme.{u}} {k : Type u} [Field k] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

theorem EE_scal (F : MC X) (a : Gam X) (t : 𝟙_ (MC X) ⟶ F) :
    EE F (scal a ≫ t) = a • EE F t := by
  rw [EE_comp]
  have : EE (𝟙_ (MC X)) (scal a) = a := (EE (𝟙_ (MC X))).apply_symm_apply a
  rw [this]
  let u1 : (𝟙_ (MC X)).val.obj (op ⊤) := (1 : Gam X)
  have h := (t.val.app (op ⊤)).hom.map_smul a u1
  have step1 : ConcreteCategory.hom (t.val.app (op ⊤)) a =
      ConcreteCategory.hom (t.val.app (op ⊤)) (a • u1) :=
    congrArg (fun z => ConcreteCategory.hom (t.val.app (op ⊤)) z) (mul_one a).symm
  exact step1.trans h

/-- The identification `Γ(L^{⊗ m}) ≃ Hom(𝟙, L^{⊗ m})` between the two spellings of global sections
of the tensor powers (`Stacks.Ample.tensorPowModule` and the graded-ring spelling). -/
def Phi (m : ℕ) : Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤) → Sec L m := fun t =>
  (EE (TP L m)).symm
    (ConcreteCategory.hom
      ((Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (m : ℤ)).inv.val.app (op ⊤)) t)

/-- The linear map used in `Phi`. -/
abbrev PhiMap (m : ℕ) :=
  ConcreteCategory.hom
    ((Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (m : ℤ)).inv.val.app (op ⊤))

theorem EE_Phi (m : ℕ) (t : Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤)) :
    EE (TP L m) (Phi L m t) = PhiMap L m t := (EE (TP L m)).apply_symm_apply _

theorem Phi_add (m : ℕ) (t t' : Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤)) :
    Phi L m (t + t') = Phi L m t + Phi L m t' := by
  apply (EE (TP L m)).injective
  rw [map_add, EE_Phi, EE_Phi, EE_Phi]
  exact (PhiMap L m).map_add t t'

/-- `Phi` as an additive map. -/
def PhiAdd (m : ℕ) : Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤) →+ Sec L m :=
  AddMonoidHom.mk' (Phi L m) (Phi_add L m)

theorem Phi_surjective (m : ℕ) : Function.Surjective (Phi L m) := by
  intro u
  refine ⟨ConcreteCategory.hom
    ((Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (m : ℤ)).hom.val.app (op ⊤))
      (EE (TP L m) u), ?_⟩
  apply (EE (TP L m)).injective
  refine (EE_Phi L m _).trans ?_
  have h : ((Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (m : ℤ)).hom ≫
      (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (m : ℤ)).inv) = 𝟙 _ :=
    Iso.hom_inv_id _
  have := congrArg (fun g : (L.tensorPowerModules (m : ℤ)) ⟶ (L.tensorPowerModules (m : ℤ)) =>
    ConcreteCategory.hom (g.val.app (op ⊤)) (EE (TP L m) u)) h
  exact this

/-- `Phi` is `k`-semilinear for the scalar action of `Stacks.Bertini.globalSections`. -/
theorem Phi_smul (f : X ⟶ Spec (.of k)) (m : ℕ) (c : k)
    (t : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (m : ℤ))) :
    Phi L m ((c • t : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (m : ℤ))) :
        Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤)) =
      scal (Stacks.Bertini.baseRingHom k f c) ≫
        Phi L m (t : Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤)) := by
  apply (EE (TP L m)).injective
  have h1 := EE_Phi L m (show Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤) from c • t)
  have h2 := EE_scal (TP L m) (Stacks.Bertini.baseRingHom k f c) (Phi L m t)
  have h3 := EE_Phi L m (show Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤) from t)
  have h4 := (PhiMap L m).map_smul (Stacks.Bertini.baseRingHom k f c)
    (show Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤) from t)
  rw [h3] at h2
  exact h1.trans (h4.trans h2.symm)

/-- **Piece (b), polynomial form over `k`** (the concrete statement requested for node `HT-3`).
There is `N` such that for every `a ≥ N` and every family `s : σ → Γ(X, L^{⊗ a})` spanning the
`k`-vector space `Γ(X, L^{⊗ a})` (e.g. a `k`-basis `s₀,…,s_r`), every `n ≥ 1` and every section
`t ∈ Γ(X, L^{⊗ (n a)})` there is a homogeneous polynomial `P ∈ k[T_σ]` of degree `n` with
`t = P(s)`, the evaluation taking place in the graded ring `⨁ₙ Γ(X, L^{⊗ n})` of sections
(`Phi` identifies the two spellings of the sections of `L^{⊗ m}`; `alphaHom` embeds `k`). -/
theorem exists_polynomial_form_k (f : X ⟶ Spec (.of k)) [IsProper f] (hL : Stacks.Ample.IsAmple X L) :
    ∃ N : ℕ, ∀ a, N ≤ a → ∀ {σ : Type v}
      (s : σ → Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (a : ℤ))),
      Submodule.span k (Set.range s) = ⊤ → ∀ n, 1 ≤ n →
      ∀ t : Γ(Stacks.Ample.tensorPowModule X L ((n * a : ℕ) : ℤ), ⊤),
        ∃ P : MvPolynomial σ k, P.IsHomogeneous n ∧
          DirectSum.of (fun n : ℕ => Sec L n) (n * a) (Phi L (n * a) t) =
            MvPolynomial.eval₂ (alphaHom L (Stacks.Bertini.baseRingHom k f))
              (fun i => DirectSum.of (fun n : ℕ => Sec L n) a
                (Phi L a (s i : Γ(Stacks.Ample.tensorPowModule X L (a : ℤ), ⊤)))) P := by
  obtain ⟨N, hN⟩ := exists_polynomial_form_alg.{u, v, u} L (Stacks.Bertini.baseRingHom k f) f hL
  refine ⟨N, fun a ha σ s hs n hn t => ?_⟩
  refine hN a ha (fun i => Phi L a (s i : Γ(Stacks.Ample.tensorPowModule X L (a : ℤ), ⊤))) ?_ n hn
    (Phi L (n * a) t)
  intro u
  obtain ⟨t0, rfl⟩ := Phi_surjective L a u
  have ht0 : (show Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (a : ℤ)) from t0) ∈
      Submodule.span k (Set.range s) := by rw [hs]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 ht0
  refine ⟨c, ?_⟩
  have h1 : t0 = ∑ i ∈ c.support, (c i • s i :
      Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (a : ℤ))) := hc.symm
  have hsum := map_sum (PhiAdd L a) (fun i => (show Γ(Stacks.Ample.tensorPowModule X L (a : ℤ), ⊤) from
    (c i • s i : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (a : ℤ))))) c.support
  have h2 : Phi L a t0 = ∑ i ∈ c.support, Phi L a (show Γ(Stacks.Ample.tensorPowModule X L (a : ℤ), ⊤) from
    (c i • s i : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (a : ℤ)))) := by
    have e : (PhiAdd L a) t0 = Phi L a t0 := rfl
    rw [← e]
    exact (congrArg (PhiAdd L a) h1).trans hsum
  refine h2.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact Phi_smul L f a (c i) (s i)

end KLOS.MordellWeil.Height.EmbedMult

end
