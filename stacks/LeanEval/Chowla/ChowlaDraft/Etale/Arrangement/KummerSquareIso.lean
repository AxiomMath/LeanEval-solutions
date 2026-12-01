module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ChartIso
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerLocalVanishing
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Comparison of the covers `y² = α^* g` and `s² = β^* t`

Geometric part: for `α : P ⟶ U`, `β : P ⟶ 𝔾_m`, `c` a unit with `α^* g = β^* t · c²`, the base
changes `P ×_U {y² = g}` and `P ×_{𝔾_m} {s² = t}` are isomorphic over `P` (`y = c s`).
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity

universe u

namespace ChowlaDraft.KummerSquare

variable {K : Type u} [Field K]

lemma isUnit_of_basicOpen_eq_top {S : Scheme.{u}} {f : Γ(S, ⊤)} (h : S.basicOpen f = ⊤) :
    IsUnit f := by
  refine RingedSpace.isUnit_of_isUnit_germ S.toRingedSpace ⊤ f fun x hx => ?_
  have : x ∈ S.basicOpen f := by rw [h]; trivial
  exact (Scheme.mem_basicOpen_top S f x).1 this

/-- The coordinate `t` pulled back to `P` along `β : P ⟶ 𝔾_m`. -/
noncomputable def tSec {P : Scheme.{u}} (β : P ⟶ (punctured K).toScheme) : Γ(P, ⊤) :=
  (β ≫ (punctured K).ι).appTop (coordinate K)

lemma isUnit_tSec {P : Scheme.{u}} (β : P ⟶ (punctured K).toScheme) : IsUnit (tSec β) := by
  apply isUnit_of_basicOpen_eq_top
  have : (β ≫ (punctured K).ι) ⁻¹ᵁ (punctured K) = ⊤ := by
    rw [Scheme.Hom.comp_preimage]; simp
  rw [tSec, ← Scheme.preimage_basicOpen_top]
  exact this

lemma squareMap_appTop_coordinate :
    (squareMap K).appTop (coordinate K) = coordinate K ^ 2 :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- A map `S ⟶ 𝐀¹_K` with unit coordinate `s` lands in `D(t²)`. -/
noncomputable def toSquarePre {S : Scheme.{u}} (f : S ⟶ Spec (.of K)) (s : Γ(S, ⊤))
    (hs : IsUnit s) : S ⟶ (squarePreimage K).toScheme :=
  IsOpenImmersion.lift (squarePreimage K).ι
    (AffineSpace.homOfVector f (fun _ : ULift.{u} (Fin 1) => s)) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      have h1 : (AffineSpace.homOfVector f (fun _ : ULift.{u} (Fin 1) => s)) ⁻¹ᵁ
          (squarePreimage K) = ⊤ := by
        rw [← Scheme.Hom.comp_preimage]
        show (_ ≫ squareMap K) ⁻¹ᵁ (Scheme.basicOpen _ (coordinate K)) = ⊤
        rw [Scheme.preimage_basicOpen_top, Scheme.Hom.comp_appTop]
        show S.basicOpen ((AffineSpace.homOfVector f (fun _ : ULift.{u} (Fin 1) => s)).appTop
          ((squareMap K).appTop (coordinate K))) = ⊤
        rw [squareMap_appTop_coordinate, map_pow]
        have : (AffineSpace.homOfVector f (fun _ : ULift.{u} (Fin 1) => s)).appTop (coordinate K)
            = s := AffineSpace.homOfVector_appTop_coord _ _ _
        rw [this]
        exact Scheme.basicOpen_of_isUnit _ (hs.pow 2)
      have : x ∈ (AffineSpace.homOfVector f (fun _ : ULift.{u} (Fin 1) => s)) ⁻¹ᵁ
          (squarePreimage K) := by rw [h1]; trivial
      exact this)

lemma toSquarePre_appTop {S : Scheme.{u}} (f : S ⟶ Spec (.of K)) (s : Γ(S, ⊤)) (hs : IsUnit s) :
    (toSquarePre f s hs ≫ (squarePreimage K).ι).appTop (coordinate K) = s := by
  rw [toSquarePre, IsOpenImmersion.lift_fac]
  exact AffineSpace.homOfVector_appTop_coord _ _ _

lemma toSquarePre_over {S : Scheme.{u}} (f : S ⟶ Spec (.of K)) (s : Γ(S, ⊤)) (hs : IsUnit s) :
    (toSquarePre f s hs ≫ (squarePreimage K).ι) ≫ affineLine K ↘ Spec (.of K) = f := by
  rw [toSquarePre, IsOpenImmersion.lift_fac]
  exact AffineSpace.homOfVector_over _ _

lemma sqIota_over :
    (squarePreimage K).ι ≫ affineLine K ↘ Spec (.of K) =
      kummerDoubleCover K ≫ (punctured K).ι ≫ affineLine K ↘ Spec (.of K) := by
  rw [← Category.assoc, kummerDoubleCover_comp_ι, Category.assoc]
  congr 1
  exact (AffineSpace.homOfVector_over _ _).symm

section Cover

open Arrangement
attribute [local instance] MvPolynomial.gradedAlgebra

variable {t r : ℕ} (A : GenPosArrangement K t r) (g : Γ(A.U, ⊤)ˣ)

open ChowlaDraft.Pencil ChowlaDraft.QuadraticCover

/-- `u : T ⟶ U` seen as a map to `Spec Γ(U)`. -/
noncomputable abbrev toSp {T : Scheme.{u}} (u : T ⟶ A.U) : T ⟶ Spec (.of Γ(A.U, ⊤)) :=
  u ≫ A.U.isoSpec.hom

lemma specHom_isoSpec {T : Scheme.{u}} (u : T ⟶ A.U) (x : Γ(A.U, ⊤)) :
    specHom (toSp A u) x = u.appTop x := by
  have h0 : A.U.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(A.U, ⊤)).hom := Scheme.toSpecΓ_appTop _
  show (u ≫ A.U.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(A.U, ⊤)).inv x) = _
  rw [appTop_comp_apply]
  rw [h0]
  congr 1
  exact (Scheme.ΓSpecIso Γ(A.U, ⊤)).inv_hom_id_apply x

/-- Given `u : T ⟶ U` and a square root `s` of `u^* g` in `Γ(T, ⊤)`, the induced morphism
`T ⟶ Spec Γ(U)[y]/(y² - g)` to the quadratic cover, sending `y` to `s`. -/
noncomputable def liftY {T : Scheme.{u}} (u : T ⟶ A.U) (s : Γ(T, ⊤))
    (hs : s ^ 2 = u.appTop (g : Γ(A.U, ⊤))) : T ⟶ Spec (.of (Ring (g : Γ(A.U, ⊤)))) :=
  sqrtHom (g : Γ(A.U, ⊤)) (toSp A u) s (by rw [hs, specHom_isoSpec])

lemma liftY_comp {T : Scheme.{u}} (u : T ⟶ A.U) (s : Γ(T, ⊤))
    (hs : s ^ 2 = u.appTop (g : Γ(A.U, ⊤))) : liftY A g u s hs ≫ A.kummerCoverHom g = u := by
  rw [GenPosArrangement.kummerCoverHom, ← Category.assoc, liftY, sqrtHom_coverHom]; simp

lemma liftY_root {T : Scheme.{u}} (u : T ⟶ A.U) (s : Γ(T, ⊤))
    (hs : s ^ 2 = u.appTop (g : Γ(A.U, ⊤))) :
    rootSec (g : Γ(A.U, ⊤)) (liftY A g u s hs) = s :=
  appTop_sqrtHom_root _ _ _ _

lemma rootSec_sq' {T : Scheme.{u}} (f : T ⟶ Spec (.of (Ring (g : Γ(A.U, ⊤))))) :
    rootSec (g : Γ(A.U, ⊤)) f ^ 2 = (f ≫ A.kummerCoverHom g).appTop (g : Γ(A.U, ⊤)) := by
  rw [rootSec_sq (g : Γ(A.U, ⊤)) f (g := toSp A (f ≫ A.kummerCoverHom g))
    (by simp [GenPosArrangement.kummerCoverHom]), specHom_isoSpec]

lemma hom_ext_Y {T : Scheme.{u}} {f f' : T ⟶ Spec (.of (Ring (g : Γ(A.U, ⊤))))}
    (h1 : f ≫ A.kummerCoverHom g = f' ≫ A.kummerCoverHom g)
    (h2 : rootSec (g : Γ(A.U, ⊤)) f = rootSec (g : Γ(A.U, ⊤)) f') : f = f' := by
  refine hom_ext_sqrt (g : Γ(A.U, ⊤)) ?_ h2
  have := congrArg (· ≫ A.U.isoSpec.hom) h1
  simpa [GenPosArrangement.kummerCoverHom] using this

lemma comp_squareMap_appTop {T : Scheme.{u}} (m : T ⟶ affineLine K) :
    (m ≫ squareMap K).appTop (coordinate K) = (m.appTop (coordinate K)) ^ 2 := by
  rw [appTop_comp_apply, squareMap_appTop_coordinate, map_pow]

lemma squareMap_over : squareMap K ≫ affineLine K ↘ Spec (.of K) = affineLine K ↘ Spec (.of K) :=
  AffineSpace.homOfVector_over _ _

variable {P : Scheme.{u}} (α : P ⟶ A.U) (β : P ⟶ (punctured K).toScheme)

/-- The fibre product `P ×_{𝔾_m} D(t²)`. -/
noncomputable abbrev ZZ := pullback (kummerDoubleCover K) β
/-- The fibre product `P ×_U {y² = g}`. -/
noncomputable abbrev YY := pullback (A.kummerCoverHom g) α

/-- The coordinate `s` on `P ×_{𝔾_m} D(t²)`. -/
noncomputable def sZ : Γ(ZZ (K := K) β, ⊤) :=
  (pullback.fst (kummerDoubleCover K) β ≫ (squarePreimage K).ι).appTop (coordinate K)

lemma sZ_sq : sZ (K := K) β ^ 2 = (pullback.snd (kummerDoubleCover K) β).appTop (tSec β) := by
  have e : pullback.fst (kummerDoubleCover K) β ≫ (squarePreimage K).ι ≫ squareMap K =
      pullback.snd (kummerDoubleCover K) β ≫ β ≫ (punctured K).ι := by
    rw [← kummerDoubleCover_comp_ι, ← Category.assoc, pullback.condition, Category.assoc]
  have := congrArg (fun m => m.appTop (coordinate K)) e
  simp only [appTop_comp_apply, squareMap_appTop_coordinate, map_pow] at this
  exact this

lemma hom_ext_Z {T : Scheme.{u}} {f f' : T ⟶ ZZ (K := K) β}
    (h1 : f ≫ pullback.snd _ _ = f' ≫ pullback.snd _ _)
    (h2 : (f ≫ pullback.fst (kummerDoubleCover K) β ≫ (squarePreimage K).ι).appTop (coordinate K) =
      (f' ≫ pullback.fst (kummerDoubleCover K) β ≫ (squarePreimage K).ι).appTop (coordinate K)) :
    f = f' := by
  refine pullback.hom_ext ?_ h1
  rw [← cancel_mono (squarePreimage K).ι]
  have key : ∀ m : T ⟶ ZZ (K := K) β, (m ≫ pullback.fst (kummerDoubleCover K) β) ≫
      (squarePreimage K).ι ≫ affineLine K ↘ Spec (.of K) =
      (m ≫ pullback.snd _ _) ≫ β ≫ (punctured K).ι ≫ affineLine K ↘ Spec (.of K) := by
    intro m
    rw [sqIota_over]
    simp [pullback.condition_assoc]
  apply AffineSpace.hom_ext
  · simp only [Category.assoc] at key ⊢
    rw [key f, key f']
    simp only [← Category.assoc]
    rw [h1]
  · intro i
    obtain ⟨i⟩ := i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact h2

section Iso

variable (c : Γ(P, ⊤)ˣ) (h : α.appTop (g : Γ(A.U, ⊤)) = tSec β * (c : Γ(P, ⊤)) ^ 2)

include h in
lemma psi_aux : ((pullback.snd (kummerDoubleCover K) β).appTop (c : Γ(P, ⊤)) * sZ (K := K) β) ^ 2 =
    (pullback.snd (kummerDoubleCover K) β ≫ α).appTop (g : Γ(A.U, ⊤)) := by
  rw [mul_pow, sZ_sq, appTop_comp_apply, h, ← map_pow, ← map_mul, mul_comm]

/-- `P ×_{𝔾_m} D(t²) ⟶ P ×_U {y² = g}`, `y = c s`. -/
noncomputable def psi : ZZ (K := K) β ⟶ YY A g α :=
  pullback.lift (liftY A g (pullback.snd (kummerDoubleCover K) β ≫ α) _ (psi_aux A g α β c h))
    (pullback.snd _ _) (liftY_comp _ _ _ _ _)

/-- The coordinate `y` on `P ×_U {y² = g}`. -/
noncomputable def yY : Γ(YY A g α, ⊤) := rootSec (g : Γ(A.U, ⊤)) (pullback.fst (A.kummerCoverHom g) α)

lemma yY_sq : yY A g α ^ 2 = (pullback.snd (A.kummerCoverHom g) α ≫ α).appTop (g : Γ(A.U, ⊤)) := by
  rw [yY, rootSec_sq', ← pullback.condition]

/-- The section `y / c` on `P ×_U {y² = g}`. -/
noncomputable def sY : Γ(YY A g α, ⊤) :=
  (pullback.snd (A.kummerCoverHom g) α).appTop ((c⁻¹ : Γ(P, ⊤)ˣ) : Γ(P, ⊤)) * yY A g α

include h in
lemma sY_sq : sY A g α c ^ 2 =
    (pullback.snd (A.kummerCoverHom g) α).appTop (tSec β) := by
  rw [sY, mul_pow, yY_sq, appTop_comp_apply, h, ← map_pow, ← map_mul]
  congr 1
  have e : ((c⁻¹ : Γ(P, ⊤)ˣ) : Γ(P, ⊤)) * c = 1 := c.inv_mul
  calc _ = tSec β * (((c⁻¹ : Γ(P, ⊤)ˣ) : Γ(P, ⊤)) * c) ^ 2 := by ring
    _ = _ := by rw [e]; ring

include h in
lemma isUnit_sY : IsUnit (sY A g α c) := by
  refine (isUnit_pow_iff two_ne_zero).1 ?_
  rw [sY_sq A g α β c h]
  exact (isUnit_tSec β).map _

/-- `P ×_U {y² = g} ⟶ P ×_{𝔾_m} D(t²)`, `s = y / c`. -/
noncomputable def phi : YY A g α ⟶ ZZ (K := K) β :=
  pullback.lift (toSquarePre (pullback.snd (A.kummerCoverHom g) α ≫ β ≫ (punctured K).ι ≫
      affineLine K ↘ Spec (.of K)) (sY A g α c) (isUnit_sY A g α β c h)) (pullback.snd _ _) (by
    rw [← cancel_mono (punctured K).ι, Category.assoc, Category.assoc, kummerDoubleCover_comp_ι,
      ← Category.assoc (toSquarePre _ _ _)]
    apply AffineSpace.hom_ext
    · rw [Category.assoc, squareMap_over, toSquarePre_over]
      simp
    · intro i
      obtain ⟨i⟩ := i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      show (_ ≫ squareMap K).appTop (coordinate K) = _
      rw [comp_squareMap_appTop, toSquarePre_appTop, sY_sq A g α β c h]
      rfl)

@[reassoc (attr := simp)] lemma psi_snd :
    psi A g α β c h ≫ pullback.snd (A.kummerCoverHom g) α = pullback.snd (kummerDoubleCover K) β :=
  pullback.lift_snd _ _ _

lemma psi_fst : psi A g α β c h ≫ pullback.fst (A.kummerCoverHom g) α =
    liftY A g (pullback.snd (kummerDoubleCover K) β ≫ α) _ (psi_aux A g α β c h) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma phi_snd :
    phi A g α β c h ≫ pullback.snd (kummerDoubleCover K) β = pullback.snd (A.kummerCoverHom g) α :=
  pullback.lift_snd _ _ _

lemma phi_fst : phi A g α β c h ≫ pullback.fst (kummerDoubleCover K) β =
    toSquarePre (pullback.snd (A.kummerCoverHom g) α ≫ β ≫ (punctured K).ι ≫
      affineLine K ↘ Spec (.of K)) (sY A g α c) (isUnit_sY A g α β c h) :=
  pullback.lift_fst _ _ _

/-- Appplying `appTop` of a map over `P` to the pullback of a section of `P`. -/
lemma appTop_snd_eq {T T' : Scheme.{u}} (m : T ⟶ T') (p : T ⟶ P) (p' : T' ⟶ P) (hm : m ≫ p' = p)
    (x : Γ(P, ⊤)) : m.appTop (p'.appTop x) = p.appTop x := by
  rw [← hm]; rfl

include h in
lemma psi_phi : psi A g α β c h ≫ phi A g α β c h = 𝟙 _ := by
  apply hom_ext_Z
  · simp
  · have e4 : (psi A g α β c h ≫ pullback.fst (A.kummerCoverHom g) α).appTop
        ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root (poly (g : Γ(A.U, ⊤))))) =
        (pullback.snd (kummerDoubleCover K) β).appTop (c : Γ(P, ⊤)) * sZ (K := K) β := by
      rw [psi_fst]
      exact liftY_root _ _ _ _ _
    have e5 : (psi A g α β c h ≫ phi A g α β c h ≫ pullback.fst (kummerDoubleCover K) β ≫
        (squarePreimage K).ι).appTop (coordinate K) =
        (psi A g α β c h).appTop (sY A g α c) := by
      have : phi A g α β c h ≫ pullback.fst (kummerDoubleCover K) β ≫ (squarePreimage K).ι =
          toSquarePre (pullback.snd (A.kummerCoverHom g) α ≫ β ≫ (punctured K).ι ≫
            affineLine K ↘ Spec (.of K)) (sY A g α c) (isUnit_sY A g α β c h) ≫
            (squarePreimage K).ι := by rw [← Category.assoc, phi_fst]
      rw [this, appTop_comp_apply, toSquarePre_appTop]
    rw [Category.assoc, e5, Category.id_comp, sY, map_mul, appTop_snd_eq _ _ _ (psi_snd A g α β c h)]
    have e6 : (psi A g α β c h).appTop (yY A g α) =
        (pullback.snd (kummerDoubleCover K) β).appTop (c : Γ(P, ⊤)) * sZ (K := K) β := e4
    rw [e6, ← mul_assoc, ← map_mul, c.inv_mul, map_one, one_mul]
    rfl

include h in
lemma phi_psi : phi A g α β c h ≫ psi A g α β c h = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, Category.id_comp]
    apply hom_ext_Y
    · rw [psi_fst, Category.assoc, liftY_comp, phi_snd_assoc, pullback.condition]
    · have e1 : rootSec (g : Γ(A.U, ⊤)) (psi A g α β c h ≫ pullback.fst (A.kummerCoverHom g) α) =
          (pullback.snd (kummerDoubleCover K) β).appTop (c : Γ(P, ⊤)) * sZ (K := K) β := by
        rw [psi_fst]
        exact liftY_root _ _ _ _ _
      have e2 : (phi A g α β c h ≫ pullback.fst (kummerDoubleCover K) β ≫
          (squarePreimage K).ι).appTop (coordinate K) = sY A g α c := by
        rw [← Category.assoc, phi_fst, toSquarePre_appTop]
      show (phi A g α β c h).appTop (rootSec (g : Γ(A.U, ⊤))
        (psi A g α β c h ≫ pullback.fst (A.kummerCoverHom g) α)) = yY A g α
      rw [e1, map_mul, appTop_snd_eq _ _ _ (phi_snd A g α β c h)]
      have e3 : (phi A g α β c h).appTop (sZ (K := K) β) = sY A g α c := e2
      rw [e3, sY, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  · simp

/-- The isomorphism of the two base-changed double covers of `P`. -/
noncomputable def covIso : ZZ (K := K) β ≅ YY A g α where
  hom := psi A g α β c h
  inv := phi A g α β c h
  hom_inv_id := psi_phi A g α β c h
  inv_hom_id := phi_psi A g α β c h

include h in
/-- **Cokernels of the unit for the covers `y² = α^* g` and `s² = β^* t` agree on `P`.**
If `α^* g = β^* t · c²` with `c` a unit, then
`α⁻¹ coker (Λ → π_{g*}π_g⁻¹Λ) ≅ β⁻¹ coker (Λ → π_{0*}π_0⁻¹Λ)`. -/
theorem nonempty_inverseImage_cokernel_unit_iso_quadratic (ℓ : ℕ) :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) α).obj
        (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).unit.app
          (ExtensionTorsor.unitSheaf (X := A.U) ℓ))) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj
        (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (kummerDoubleCover K)).unit.app
          (ExtensionTorsor.unitSheaf
            (X := (punctured K).toScheme) ℓ)))) := by
  haveI : IsFinite (A.kummerCoverHom g) := by
    unfold GenPosArrangement.kummerCoverHom
    have := ChowlaDraft.QuadraticCover.isFinite_coverHom (G := (g : Γ(A.U, ⊤)))
    infer_instance
  haveI : IsFinite (kummerDoubleCover K) := by
    unfold kummerDoubleCover
    infer_instance
  obtain ⟨e1⟩ := ChowlaDraft.KummerBridge.nonempty_inverseImage_cokernel_unit_iso (ZMod ℓ)
    (A.kummerCoverHom g) α (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
    (ExtensionTorsor.unitSheaf (X := A.U) ℓ)
  obtain ⟨e2⟩ := ChowlaDraft.KummerBridge.nonempty_inverseImage_cokernel_unit_iso (ZMod ℓ)
    (kummerDoubleCover K) β (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
    (ExtensionTorsor.unitSheaf (X := (punctured K).toScheme) ℓ)
  let c1 : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) α).obj (ExtensionTorsor.unitSheaf (X := A.U) ℓ) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj
        (ExtensionTorsor.unitSheaf (X := (punctured K).toScheme) ℓ) :=
    (etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) α).app
        (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ))) ≪≫
      ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) β).app
        (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))).symm
  let e3 := Limits.cokernel.mapIso _ _ c1
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.snd (A.kummerCoverHom g) α) ⋙
      etaleModuleDirectImage.{u, 0} (ZMod ℓ) (pullback.snd (A.kummerCoverHom g) α)).mapIso c1)
    ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ)
      (pullback.snd (A.kummerCoverHom g) α)).unit.naturality c1.hom).symm
  have : IsIso (covIso A g α β c h).hom := inferInstance
  let e4 := ChowlaDraft.KummerBridge.cokernelUnitIsoOfIsIso ℓ (pullback.snd (A.kummerCoverHom g) α)
    (covIso A g α β c h).hom (pullback.snd (kummerDoubleCover K) β)
    (psi_snd A g α β c h).symm
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj
        (ExtensionTorsor.unitSheaf (X := (punctured K).toScheme) ℓ))
  exact ⟨e1 ≪≫ e3 ≪≫ e4 ≪≫ e2.symm⟩

end Iso
