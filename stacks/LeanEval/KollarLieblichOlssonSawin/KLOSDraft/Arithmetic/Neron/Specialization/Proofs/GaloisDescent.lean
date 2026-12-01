module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.GaloisDescentEquivalence

set_option maxSynthPendingDepth 3

/-!
# Galois descent for points (node KR-S1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace KLOS.Neron.Spec.Proofs

section Ring

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

theorem exists_idempotent_ker_diag [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B] :
    ∃ e : B ⊗[A] B, IsIdempotentElem e ∧ KaehlerDifferential.ideal A B = Ideal.span {e} :=
  (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg A B)).mp <|
    (Ideal.cotangent_subsingleton_iff _).mp <| inferInstanceAs <| Subsingleton Ω[B⁄A]

/-- Unique lifting for unramified algebras: two `A`-algebra maps `B → B` (`B` a domain) which agree
modulo a ring map to a field are equal. -/
theorem algHom_eq_of_comp_eq_aux [IsDomain B] [Algebra.EssFiniteType A B]
    [Algebra.FormallyUnramified A B] (f g : B →ₐ[A] B) {k : Type*} [Field k] (q : B →+* k)
    (h : ∀ x, q (f x) = q (g x)) : f = g := by
  obtain ⟨e, he, hspan⟩ := exists_idempotent_ker_diag A B
  let θ : B ⊗[A] B →ₐ[A] B := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hθ : ∀ b, θ (1 ⊗ₜ b - b ⊗ₜ 1) = g b - f b := by intro b; simp [θ]
  have hle : (KaehlerDifferential.ideal A B).restrictScalars B ≤
      (RingHom.ker (q.comp θ.toRingHom)).restrictScalars B := by
    rw [← KaehlerDifferential.submodule_span_range_eq_ideal]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    simp [RingHom.mem_ker, hθ, h]
  have hker : ∀ x ∈ KaehlerDifferential.ideal A B, q (θ x) = 0 := by
    intro x hx
    exact hle hx
  have he0 : θ e = 0 := by
    have h1 : IsIdempotentElem (θ e) := he.map θ
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp h1 with h2 | h2
    · exact h2
    · exfalso
      have := hker e (hspan ▸ Ideal.mem_span_singleton_self e)
      rw [h2] at this
      simp at this
  ext b
  have hb : (1 : B) ⊗ₜ[A] b - b ⊗ₜ[A] 1 ∈ KaehlerDifferential.ideal A B :=
    KaehlerDifferential.one_smul_sub_smul_one_mem_ideal A b
  rw [hspan, Ideal.mem_span_singleton'] at hb
  obtain ⟨r, hr⟩ := hb
  have := congrArg θ hr
  rw [hθ, map_mul, he0, mul_zero] at this
  exact (sub_eq_zero.mp this.symm).symm

section GaloisTensor

variable (G : Type u) [Group G] [MulSemiringAction G B] [IsGaloisGroup G A B]

/-- The `A`-algebra map `B ⊗[A] B → B`, `x ⊗ y ↦ x * σ y`. -/
def galE (σ : G) : B ⊗[A] B →ₐ[A] B :=
  Algebra.TensorProduct.lift (AlgHom.id A B) (MulSemiringAction.toAlgHom A B σ)
    (fun _ _ => Commute.all _ _)

@[simp] theorem galE_tmul (σ : G) (x y : B) : galE A B G σ (x ⊗ₜ y) = x * σ • y := by
  simp [galE]

/-- The Galois comparison `B ⊗[A] B → (G → B)`. -/
def galEPi : B ⊗[A] B →ₐ[A] (G → B) := Pi.algHom A _ (galE A B G)

@[simp] theorem galEPi_apply (t : B ⊗[A] B) (σ : G) : galEPi A B G t σ = galE A B G σ t := rfl

theorem galE_surjective (σ : G) : Function.Surjective (galE A B G σ) := fun b =>
  ⟨b ⊗ₜ 1, by simp⟩

theorem galEPi_surjective [Finite G] [IsDomain B] [Algebra.Etale A B] :
    Function.Surjective (galEPi A B G) := by
  have hfaith : FaithfulSMul G B := IsGaloisGroup.faithful A
  have hcop : Pairwise (Function.onFun IsCoprime fun σ : G => RingHom.ker (galE A B G σ)) := by
    intro σ τ hστ
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hσ : RingHom.ker (galE A B G σ) ≤ m := le_trans le_sup_left hle
    have hτ : RingHom.ker (galE A B G τ) ≤ m := le_trans le_sup_right hle
    letI : m.IsMaximal := hm
    letI : Field (B ⊗[A] B ⧸ m) := Ideal.Quotient.field m
    let ψ := Ideal.Quotient.mk m
    have key : ∀ (ρ : G), RingHom.ker (galE A B G ρ) ≤ m → ∀ x : B,
        ψ (1 ⊗ₜ x) = ψ ((ρ • x) ⊗ₜ 1) := by
      intro ρ hρ x
      have : (1 : B) ⊗ₜ[A] x - (ρ • x) ⊗ₜ[A] 1 ∈ RingHom.ker (galE A B G ρ) := by
        simp [RingHom.mem_ker]
      exact Ideal.Quotient.eq.mpr (hρ this)
    have := algHom_eq_of_comp_eq_aux A B (MulSemiringAction.toAlgHom A B σ)
      (MulSemiringAction.toAlgHom A B τ)
      (ψ.comp (Algebra.TensorProduct.includeLeftRingHom)) (fun x => by
        simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
          MulSemiringAction.toAlgHom_apply]
        rw [← key σ hσ x, key τ hτ x])
    exact hστ (eq_of_smul_eq_smul fun x => by
      simpa using congrArg (fun φ : B →ₐ[A] B => φ x) this)
  intro c
  have hsurj : ∀ σ : G, ∃ t : B ⊗[A] B, galE A B G σ t = c σ := fun σ => galE_surjective A B G σ (c σ)
  choose t ht using hsurj
  let e := Ideal.quotientInfRingEquivPiQuotient (fun σ : G => RingHom.ker (galE A B G σ)) hcop
  obtain ⟨x, hx⟩ := e.surjective (fun σ => Ideal.Quotient.mk _ (t σ))
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨r, funext fun σ => ?_⟩
  have := congrFun hx σ
  have h2 : Ideal.Quotient.mk (RingHom.ker (galE A B G σ)) r = Ideal.Quotient.mk _ (t σ) := this
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero] at h2
  rw [galEPi_apply, h2, ht]

theorem galEPi_injective [Finite G] [IsDomain B] [Algebra.Etale A B] :
    Function.Injective (galEPi A B G) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  obtain ⟨t0, ht0⟩ := galEPi_surjective A B G (fun σ => if σ = 1 then 1 else 0)
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t0
  have hdelta : ∀ σ : G, ∑ p ∈ s, p.1 * σ • p.2 = if σ = 1 then 1 else 0 := by
    intro σ
    have := congrFun ht0 σ
    rw [galEPi_apply, hs, map_sum] at this
    simpa using this
  -- the left inverse
  let Ψ : (G → B) → B ⊗[A] B := fun c => ∑ p ∈ s, (∑ σ : G, (σ • p.2) * c σ) ⊗ₜ[A] p.1
  have hΨ : ∀ x y : B, Ψ (galEPi A B G (x ⊗ₜ y)) = x ⊗ₜ y := by
    intro x y
    have hfix : ∀ p ∈ s, ∃ a : A, algebraMap A B a = ∑ σ : G, σ • (p.2 * y) := by
      intro p _
      refine IsGaloisGroup.isInvariant.isInvariant (G := G) (A := A) _ (fun g => ?_)
      rw [Finset.smul_sum]
      simp only [smul_smul]
      exact Fintype.sum_equiv (Equiv.mulLeft g) (fun σ => (g * σ) • (p.2 * y))
        (fun σ => σ • (p.2 * y)) (fun _ => rfl)
    choose! a ha using hfix
    have h1 : ∀ p ∈ s, (∑ σ : G, (σ • p.2) * (galEPi A B G (x ⊗ₜ y)) σ) ⊗ₜ[A] p.1 =
        x ⊗ₜ[A] (algebraMap A B (a p) * p.1) := by
      intro p hp
      have : ∑ σ : G, (σ • p.2) * (galEPi A B G (x ⊗ₜ y)) σ = x * algebraMap A B (a p) := by
        rw [ha p hp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [galEPi_apply, galE_tmul, smul_mul']
        ring
      rw [this, show x * algebraMap A B (a p) = a p • x by rw [Algebra.smul_def, mul_comm],
        TensorProduct.smul_tmul, Algebra.smul_def]
    have h2 : ∑ p ∈ s, algebraMap A B (a p) * p.1 = y := by
      calc ∑ p ∈ s, algebraMap A B (a p) * p.1
          = ∑ p ∈ s, ∑ σ : G, (σ • y) * (p.1 * σ • p.2) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [ha p hp, Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ => ?_
            simp [smul_mul', mul_comm, mul_left_comm]
        _ = ∑ σ : G, (σ • y) * ∑ p ∈ s, p.1 * σ • p.2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
        _ = y := by
            simp [hdelta]
    unfold Ψ
    rw [Finset.sum_congr rfl h1, ← TensorProduct.tmul_sum, h2]
  have hΨadd : ∀ c d, Ψ (c + d) = Ψ c + Ψ d := by
    intro c d
    simp only [Ψ, Pi.add_apply, mul_add, Finset.sum_add_distrib, TensorProduct.add_tmul]
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hleft : ∀ t, Ψ (galEPi A B G t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simpa using hΨ0
    | tmul x y => exact hΨ x y
    | add t t' ht ht' => rw [map_add, hΨadd, ht, ht']
  intro t t' h
  rw [← hleft t, ← hleft t', h]

end GaloisTensor

end Ring

section Scheme

open Stacks.Descent

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (G : Type u) [Group G] [MulSemiringAction G B]

/-- The structure morphism `Spec B ⟶ Spec A`. -/
abbrev specStruct (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

/-- The automorphism `Spec g` of `Spec B`. -/
def specAct (g : G) : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G B g))

theorem specAct_one : specAct (B := B) G 1 = 𝟙 _ := by
  unfold specAct
  rw [show MulSemiringAction.toRingHom G B 1 = RingHom.id B by ext; simp]
  simp

theorem specAct_mul (g h : G) : specAct (B := B) G (g * h) = specAct G g ≫ specAct G h := by
  unfold specAct
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp [mul_smul]

theorem specAct_comp_struct (hsm : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (g : G) : specAct (B := B) G g ≫ specStruct A B = specStruct A B := by
  unfold specAct
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact hsm g a

/-- The action of `Gᵐᵒᵖ` on `Spec B` by `Spec g`. -/
def specAction : Action Scheme.{u} Gᵐᵒᵖ where
  V := Spec (CommRingCat.of B)
  ρ :=
    { toFun := fun σ ↦ End.of (specAct G σ.unop)
      map_one' := End.ext (specAct_one G)
      map_mul' := fun σ τ ↦ by
        apply End.ext
        change specAct G (τ.unop * σ.unop) = specAct G τ.unop ≫ specAct G σ.unop
        exact specAct_mul G τ.unop σ.unop }

/-- (Copied from `Stacks.Descent.actionOverAut`.)  An action of a group on an object `V` all of
whose automorphisms commute with a morphism `f : V ⟶ Y`, read as an action on `V` as an object
over `Y`. -/
def actionOverAut' {C : Type*} [Category C] {G : Type*} [Group G] (act : Action C G)
    {Y : C} (f : act.V ⟶ Y) (hf : ∀ g, (act.ρ g).asHom ≫ f = f) : G →* Aut (Over.mk f) where
  toFun g := .of <| Over.isoMk
    { hom := (act.ρ g).asHom
      inv := (act.ρ g⁻¹).asHom
      hom_inv_id := by simp [← End.mul_asHom, ← map_mul]
      inv_hom_id := by simp [← End.mul_asHom, ← map_mul] }
    (hf g)
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    simp
  map_mul' g h := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    simp

/-- The action as automorphisms over `Spec A`. -/
def specOverAction (hsm : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a) :
    Gᵐᵒᵖ →* Aut (Over.mk (specStruct A B)) :=
  actionOverAut' (specAction (B := B) G) (specStruct A B)
    (fun σ ↦ specAct_comp_struct G hsm σ.unop)

@[simp] theorem specOverAction_hom_left (hsm : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (g : G) : (specOverAction G hsm (.op g)).asIso.hom.left = specAct G g := rfl

variable [IsGaloisGroup G A B]

theorem galoisCoverComparison_comp_pullbackSpecIso [Finite G]
    (hsm : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a) :
    galoisCoverComparison (specStruct A B) (specOverAction G hsm) ≫
        (pullbackSpecIso A B B).hom =
      sigmaSpec (fun _ : G ↦ CommRingCat.of B) ≫
        Spec.map (CommRingCat.ofHom (galEPi A B G).toRingHom) := by
  classical
  ext σ
  let e := pullbackSpecIso A B B
  let ev := galE A B G σ
  let c : Spec (CommRingCat.of B) ⟶ pullback (specStruct A B) (specStruct A B) :=
    pullback.lift (𝟙 (Spec (.of B))) (specAct G σ) (by
      simpa using (specAct_comp_struct G hsm σ).symm)
  have hl : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) ≫
      CommRingCat.ofHom ev.toRingHom = 𝟙 (CommRingCat.of B) := by
    ext x
    simp [ev]
  have hr : CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+* B ⊗[A] B) ≫
      CommRingCat.ofHom ev.toRingHom =
        CommRingCat.ofHom (MulSemiringAction.toRingHom G B σ) := by
    ext x
    simp [ev]
  have hc : c = Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ e.inv := by
    apply pullback.hom_ext
    · dsimp only [c]
      rw [pullback.lift_fst, Category.assoc]
      dsimp only [e]
      rw [pullbackSpecIso_inv_fst]
      simpa using (congrArg Spec.map hl).symm
    · dsimp only [c]
      rw [pullback.lift_snd, Category.assoc]
      dsimp only [e]
      rw [pullbackSpecIso_inv_snd]
      simpa [specAct] using (congrArg Spec.map hr).symm
  calc
    _ = c ≫ e.hom := by
        have hcmp : Sigma.ι _ σ ≫
            galoisCoverComparison (specStruct A B) (specOverAction G hsm) = c := by
          rw [galoisCoverComparison_ι]
          dsimp only [c]
          congr 1
        rw [← Category.assoc, hcmp]
    _ = (Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ e.inv) ≫ e.hom := by rw [hc]
    _ = Spec.map (CommRingCat.ofHom ev.toRingHom) := by simp [e]
    _ = Sigma.ι _ σ ≫ (sigmaSpec (fun _ : G ↦ CommRingCat.of B) ≫
          Spec.map (CommRingCat.ofHom (galEPi A B G).toRingHom)) := by
      rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp, Spec.map_inj]
      ext x
      all_goals simp [ev]

theorem isIso_galoisCoverComparison [Finite G] [IsDomain B] [Algebra.Etale A B]
    (hsm : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a) :
    IsIso (galoisCoverComparison (specStruct A B) (specOverAction G hsm)) := by
  classical
  have hbij : Function.Bijective (galEPi A B G).toRingHom :=
    ⟨galEPi_injective A B G, galEPi_surjective A B G⟩
  have : IsIso (Spec.map (CommRingCat.ofHom (galEPi A B G).toRingHom)) := by
    have := (RingEquiv.ofBijective (galEPi A B G).toRingHom hbij).toCommRingCatIso
    exact inferInstanceAs (IsIso (Spec.map
      (RingEquiv.toCommRingCatIso (RingEquiv.ofBijective (galEPi A B G).toRingHom hbij)).hom))
  have : IsIso (galoisCoverComparison (specStruct A B) (specOverAction G hsm) ≫
      (pullbackSpecIso A B B).hom) := by
    rw [galoisCoverComparison_comp_pullbackSpecIso G hsm]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (pullbackSpecIso A B B).hom

/-- Two morphisms into `Spec B` which agree over `Spec A` and a `G`-invariant morphism out of
`Spec B`: the two composites agree. -/
theorem comp_eq_of_invariant [Finite G] [IsDomain B] [Algebra.Etale A B]
    (hsm : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    {Z : Scheme.{u}} (w : Spec (CommRingCat.of B) ⟶ Z) (hw : ∀ g : G, specAct G g ≫ w = w)
    {W : Scheme.{u}} (p q : W ⟶ Spec (CommRingCat.of B))
    (h : p ≫ specStruct A B = q ≫ specStruct A B) : p ≫ w = q ≫ w := by
  classical
  have := isIso_galoisCoverComparison (A := A) (B := B) G hsm
  set a := specOverAction (A := A) (B := B) G hsm
  set k : W ⟶ (∐ fun _ : G ↦ Spec (CommRingCat.of B)) :=
    pullback.lift p q h ≫ inv (galoisCoverComparison (specStruct A B) a) with hk
  let 𝒰 := (sigmaOpenCover (fun _ : G ↦ Spec (CommRingCat.of B))).pullback₁ k
  refine 𝒰.hom_ext (fun σ' => ?_)
  obtain ⟨σ, rfl⟩ : ∃ σ : G, σ = σ' := ⟨σ', rfl⟩
  have hE : pullback.fst k (Sigma.ι (fun _ : G ↦ Spec (CommRingCat.of B)) σ) ≫
        pullback.lift p q h =
      pullback.snd k (Sigma.ι (fun _ : G ↦ Spec (CommRingCat.of B)) σ) ≫
        pullback.lift (𝟙 _) (specAct G σ) (by
          simpa using (specAct_comp_struct G hsm σ).symm) := by
    rw [show pullback.lift p q h = k ≫ galoisCoverComparison (specStruct A B) a by
      rw [hk, Category.assoc, IsIso.inv_hom_id, Category.comp_id], ← Category.assoc,
      pullback.condition, Category.assoc]
    simp [galoisCoverComparison]
    rfl
  have h1 := congrArg (· ≫ pullback.fst _ _) hE
  have h2 := congrArg (· ≫ pullback.snd _ _) hE
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id] at h1 h2
  change (pullback.fst k (Sigma.ι (fun _ : G ↦ Spec (CommRingCat.of B)) σ) ≫ p) ≫ w =
    (pullback.fst k (Sigma.ι (fun _ : G ↦ Spec (CommRingCat.of B)) σ) ≫ q) ≫ w
  rw [h1, h2, Category.assoc, hw σ]

end Scheme

section Main

open CategoryTheory.MonoidalCategory KLOS.Neron.Spec

theorem effectiveEpi_specStruct {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] [Module.Finite A B] [Algebra.Etale A B] : EffectiveEpi (specStruct A B) := by
  haveI : Module.Flat A B := inferInstance
  haveI : FaithfulSMul A B := by
    rw [faithfulSMul_iff_algebraMap_injective]
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B)
      (mem_nonZeroDivisors_of_ne_zero hne)
    have : a • (1 : B) = a • (0 : B) := by
      rw [Algebra.smul_def, ha, smul_zero, mul_one]
    exact one_ne_zero (hreg this)
  haveI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_isIntegral_of_isDomain
  have hff : (CommRingCat.ofHom (algebraMap A B)).hom.FaithfullyFlat := by
    show (algebraMap A B).FaithfullyFlat
    rw [RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  obtain ⟨h1, h2⟩ := (flat_and_surjective_SpecMap_iff _).mpr hff
  have : IsFinite (specStruct A B) := by
    rw [IsFinite.SpecMap_iff]
    simpa only [CommRingCat.hom_ofHom, RingHom.finite_algebraMap] using
      (inferInstance : Module.Finite A B)
  infer_instance

/-- (KR-S1) **Galois descent for points** of a scheme over `Spec A`: `J(A) → J(B)` is injective with
image the `G`-invariants, for `B/A` finite étale Galois domain (`Spec B → Spec A` is a `G`-torsor,
in particular an effective epimorphism with kernel pair `G × Spec B`). -/
theorem galois_descent_points {A : Type u} [CommRing A] [IsDomain A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]
    (G : Type u) [Group G] [MulSemiringAction G B] (hG : IsGaloisGroup G A B)
    (hsm : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a) :
    Function.Injective (PtsAt.ofSection J (algebraMap A B)) ∧
      ∀ w : PtsAt J (algebraMap A B),
        (∀ g : G, PtsAt.map J (MulSemiringAction.toRingHom G B g) (RingHom.ext (hsm g)) w = w) →
          ∃ s : Sections J, PtsAt.ofSection J _ s = w := by
  haveI := hG
  haveI : Finite G := IsGaloisGroup.finite G A B
  haveI := effectiveEpi_specStruct (A := A) (B := B)
  have hepi : Epi (specStruct A B) := inferInstance
  have hleft : ∀ s : Sections J, (PtsAt.ofSection J (algebraMap A B) s).left =
      specStruct A B ≫ s.left := by
    intro s
    simp [PtsAt.ofSection]
  refine ⟨fun s t hst => ?_, fun w hw => ?_⟩
  · have h1 : specStruct A B ≫ s.left = specStruct A B ≫ t.left := by
      rw [← hleft, ← hleft, hst]
    exact Over.OverMorphism.ext ((cancel_epi _).mp h1)
  · have hinv : ∀ g : G, specAct G g ≫ w.left = w.left := fun g => by
      have := congrArg Over.Hom.left (hw g)
      simpa [PtsAt.map, ptsHom, specAct] using this
    let t : Spec (CommRingCat.of A) ⟶ J.left := EffectiveEpi.desc (specStruct A B) w.left
      (fun {Z} g₁ g₂ h => comp_eq_of_invariant G hsm w.left hinv g₁ g₂ h)
    have ht : specStruct A B ≫ t = w.left := EffectiveEpi.fac (specStruct A B) w.left _
    have hw' : w.left ≫ J.hom = specStruct A B := by simpa using w.w
    refine ⟨Over.homMk t ?_, ?_⟩
    · have : specStruct A B ≫ t ≫ J.hom = specStruct A B ≫ 𝟙 _ := by
        rw [← Category.assoc, ht, hw', Category.comp_id]
      simpa using (cancel_epi (specStruct A B)).mp this
    · apply Over.OverMorphism.ext
      rw [hleft]
      simpa using ht

end Main

end KLOS.Neron.Spec.Proofs

end
