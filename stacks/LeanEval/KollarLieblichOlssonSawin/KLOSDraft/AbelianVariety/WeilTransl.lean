module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilAV
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem: the translation criterion (D2)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace KLOS.AV

open scoped MonObj

/-- A nonempty open subset of a scheme locally of finite type over an algebraically closed field
contains a rational point. -/
theorem exists_rationalPoint_mem {L : Type u} [Field L] [IsAlgClosed L] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of L)) [LocallyOfFiniteType f] (W : Z.Opens) (hW : (W : Set Z).Nonempty) :
    ∃ s : Spec (.of L) ⟶ Z, s ≫ f = 𝟙 _ ∧ ∀ a, s a ∈ W := by
  have : JacobsonSpace (Spec (.of L)) := inferInstance
  have := LocallyOfFiniteType.jacobsonSpace f
  have hd : closure (closedPoints Z) = Set.univ := closure_closedPoints
  obtain ⟨x, hxW, hx⟩ := (dense_iff_inter_open.mp (dense_iff_closure_eq.mpr hd)) W W.2 hW
  have hxc : IsClosed {x} := by simpa [closedPoints] using hx
  refine ⟨pointOfClosedPoint f x hxc, pointOfClosedPoint_comp f x hxc, fun a => ?_⟩
  rw [pointOfClosedPoint_apply]; exact hxW

/-- Two morphisms on opens that agree on the intersection agree on any test scheme mapping into
the intersection. -/
theorem agree_on_inf {T Y : Scheme.{u}} (N T₀ : T.Opens) (Ψ : (N : Scheme.{u}) ⟶ Y)
    (Φ₀ : (T₀ : Scheme.{u}) ⟶ Y)
    (hag : T.homOfLE (inf_le_left : N ⊓ T₀ ≤ N) ≫ Ψ = T.homOfLE (inf_le_right : N ⊓ T₀ ≤ T₀) ≫ Φ₀)
    {Z : Scheme.{u}} (mN : Z ⟶ (N : Scheme.{u})) (m0 : Z ⟶ (T₀ : Scheme.{u}))
    (h : mN ≫ N.ι = m0 ≫ T₀.ι) : mN ≫ Ψ = m0 ≫ Φ₀ := by
  have hr : Set.range (mN ≫ N.ι) ⊆ Set.range (N ⊓ T₀).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    refine ⟨(mN z).2, ?_⟩
    have : (mN ≫ N.ι) z = (m0 ≫ T₀.ι) z := by rw [h]
    rw [this]
    exact (m0 z).2
  let mi : Z ⟶ ((N ⊓ T₀ : T.Opens) : Scheme.{u}) := IsOpenImmersion.lift (N ⊓ T₀).ι (mN ≫ N.ι) hr
  have hmi : mi ≫ (N ⊓ T₀).ι = mN ≫ N.ι := IsOpenImmersion.lift_fac _ _ _
  have h1 : mN = mi ≫ T.homOfLE (inf_le_left : N ⊓ T₀ ≤ N) := by
    rw [← cancel_mono N.ι]; simp [hmi]
  have h2 : m0 = mi ≫ T.homOfLE (inf_le_right : N ⊓ T₀ ≤ T₀) := by
    rw [← cancel_mono T₀.ι]; simp [hmi, h]
  rw [h1, h2, Category.assoc, Category.assoc, hag]

section Slices

variable {L : Type u} [Field L] {X A : Over (Spec (.of L))}

/-- The slice `x ↦ (x, s)` of `X ×_L X` for an `L`-point `s`. -/
def dslR (s : Spec (.of L) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) : X.left ⟶ dP X :=
  pullback.lift (𝟙 _) (X.hom ≫ s) (by simp [hs])

/-- The slice `x ↦ (s, x)` of `X ×_L X` for an `L`-point `s`. -/
def dslL (s : Spec (.of L) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) : X.left ⟶ dP X :=
  pullback.lift (X.hom ≫ s) (𝟙 _) (by simp [hs])

@[reassoc (attr := simp)]
theorem dslR_fst (s : Spec (.of L) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    dslR s hs ≫ pullback.fst X.hom X.hom = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem dslR_snd (s : Spec (.of L) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    dslR s hs ≫ pullback.snd X.hom X.hom = X.hom ≫ s := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem dslL_fst (s : Spec (.of L) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    dslL s hs ≫ pullback.fst X.hom X.hom = X.hom ≫ s := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem dslL_snd (s : Spec (.of L) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    dslL s hs ≫ pullback.snd X.hom X.hom = 𝟙 _ := pullback.lift_snd _ _ _

theorem sz_dslR (s t : Spec (.of L) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) (ht : t ≫ X.hom = 𝟙 _) :
    t ≫ dslR s hs = s ≫ dslL t ht := by
  apply pullback.hom_ext <;> simp [reassoc_of% hs, reassoc_of% ht]

theorem sz_dδ (s : Spec (.of L) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    s ≫ dδ X = s ≫ dslL s hs := by
  apply pullback.hom_ext <;> simp [reassoc_of% hs]

end Slices

section Translate

variable {L : Type u} [Field L] {X A : Over (Spec (.of L))} [GrpObj A]
  {U : X.left.Opens} {f₀ : (U : Scheme.{u}) ⟶ A.left} (hf₀ : f₀ ≫ A.hom = U.ι ≫ X.hom)

/-- The translated extension: `f̃ = (x ↦ Ψ(x, u)) * f₀(u)` on `V = {x | (x,u) ∈ N}`. -/
theorem dtranslate_aux (u : Spec (.of L) ⟶ X.left) (hu : u ≫ X.hom = 𝟙 _) (huU : ∀ a, u a ∈ U)
    (N : (dP X).Opens) (Ψ : (N : Scheme.{u}) ⟶ A.left)
    (hΨ : Ψ ≫ A.hom = N.ι ≫ pullback.fst X.hom X.hom ≫ X.hom)
    (hag : (dP X).homOfLE (inf_le_left : N ⊓ dN₀ X U ≤ N) ≫ Ψ =
      (dP X).homOfLE (inf_le_right : N ⊓ dN₀ X U ≤ dN₀ X U) ≫ dΦ₀ hf₀) :
    ∃ g : (((dslR u hu) ⁻¹ᵁ N : X.left.Opens) : Scheme.{u}) ⟶ A.left,
      g ≫ A.hom = ((dslR u hu) ⁻¹ᵁ N).ι ≫ X.hom ∧
      X.left.homOfLE (inf_le_left : (dslR u hu) ⁻¹ᵁ N ⊓ U ≤ (dslR u hu) ⁻¹ᵁ N) ≫ g =
        X.left.homOfLE (inf_le_right : (dslR u hu) ⁻¹ᵁ N ⊓ U ≤ U) ≫ f₀ := by
  set tR := dslR u hu with htR
  set V : X.left.Opens := tR ⁻¹ᵁ N with hV
  let tV : (V : Scheme.{u}) ⟶ N := tR.resLE N V le_rfl
  have htV : tV ≫ N.ι = V.ι ≫ tR := Scheme.Hom.resLE_comp_ι _ _
  have hUu : ∀ a, u a ∈ U := huU
  let u' : Spec (.of L) ⟶ (U : Scheme.{u}) := IsOpenImmersion.lift U.ι u (by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι]; exact huU a)
  have hu' : u' ≫ U.ι = u := IsOpenImmersion.lift_fac _ _ _
  let au : Spec (.of L) ⟶ A.left := u' ≫ f₀
  have hau : au ≫ A.hom = 𝟙 _ := by
    simp only [au, Category.assoc, hf₀]; rw [← Category.assoc, hu', hu]
  let V_o : Over (Spec (.of L)) := Over.mk (V.ι ≫ X.hom)
  let N_o : Over (Spec (.of L)) := Over.mk (N.ι ≫ pullback.fst X.hom X.hom ≫ X.hom)
  let tV_o : V_o ⟶ N_o := Over.homMk tV (by
    simp only [N_o, V_o, Over.mk_hom, Over.mk_left]
    rw [← Category.assoc, htV]; simp [htR])
  let Ψ_o : N_o ⟶ A := Over.homMk Ψ hΨ
  let c : V_o ⟶ A := Over.homMk (V.ι ≫ X.hom ≫ au) (by simp [V_o, hau])
  let G : V_o ⟶ A := (tV_o ≫ Ψ_o) * c
  refine ⟨G.left, Over.w G, ?_⟩
  have hjle : V ⊓ U ≤ tR ⁻¹ᵁ (dN₀ X U) := by
    rintro x ⟨hxV, hxU⟩
    refine ⟨?_, ?_⟩
    · show (tR ≫ pullback.fst X.hom X.hom) x ∈ U
      simpa [htR] using hxU
    · show (tR ≫ pullback.snd X.hom X.hom) x ∈ U
      simp only [htR, dslR_snd, Scheme.Hom.comp_apply]
      exact huU _
  let jj : ((V ⊓ U : X.left.Opens) : Scheme.{u}) ⟶ (dN₀ X U : Scheme.{u}) :=
    tR.resLE (dN₀ X U) (V ⊓ U) hjle
  have hjj : jj ≫ (dN₀ X U).ι = (V ⊓ U).ι ≫ tR := Scheme.Hom.resLE_comp_ι _ _
  let W_o : Over (Spec (.of L)) := Over.mk ((V ⊓ U).ι ≫ X.hom)
  let U_o : Over (Spec (.of L)) := Over.mk (U.ι ≫ X.hom)
  let r : W_o ⟶ V_o := Over.homMk (X.left.homOfLE (inf_le_left : V ⊓ U ≤ V)) (by simp [W_o, V_o])
  let ρU : W_o ⟶ U_o := Over.homMk (X.left.homOfLE (inf_le_right : V ⊓ U ≤ U)) (by simp [W_o, U_o])
  let fU : U_o ⟶ A := Over.homMk f₀ hf₀
  let j : W_o ⟶ dT₀ X U := Over.homMk jj (by
    simp only [W_o, dT₀, Over.mk_hom, Over.mk_left]
    rw [← Category.assoc, hjj]; simp [htR])
  have hj1 : jj ≫ (pullback.fst X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_fst X U) =
      X.left.homOfLE (inf_le_right : V ⊓ U ≤ U) := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hjj,
      Scheme.homOfLE_ι]
    simp [htR]
  have hj2 : jj ≫ (pullback.snd X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_snd X U) =
      (V ⊓ U).ι ≫ X.hom ≫ u' := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hjj]
    simp [htR, hu']
  have c1 : r ≫ tV_o ≫ Ψ_o = j ≫ (da₁ hf₀ * (da₂ hf₀)⁻¹) := by
    ext
    refine agree_on_inf N (dN₀ X U) Ψ (dΦ₀ hf₀) hag (X.left.homOfLE (inf_le_left : V ⊓ U ≤ V) ≫ tV) jj ?_
    rw [Category.assoc, htV, ← Category.assoc, Scheme.homOfLE_ι, hjj]
  have c2 : j ≫ da₁ hf₀ = ρU ≫ fU := by
    ext
    change jj ≫ ((pullback.fst X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_fst X U) ≫ f₀) = _ ≫ f₀
    rw [← Category.assoc, hj1]
    rfl
  have c3 : j ≫ da₂ hf₀ = r ≫ c := by
    ext
    change jj ≫ ((pullback.snd X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_snd X U) ≫ f₀) =
      X.left.homOfLE (inf_le_left : V ⊓ U ≤ V) ≫ V.ι ≫ X.hom ≫ u' ≫ f₀
    rw [← Category.assoc, hj2, ← Category.assoc (X.left.homOfLE _), Scheme.homOfLE_ι]
    simp
  have key : r ≫ G = ρU ≫ fU := by
    simp only [G]
    rw [MonObj.comp_mul, c1, MonObj.comp_mul, GrpObj.comp_inv, c2, c3]
    exact inv_mul_cancel_right _ _
  simpa [r, ρU, fU] using congrArg CommaMorphism.left key

/-- (D2) **Translation criterion.**  If `Φ₀ = f₀ ∘ pr₁ − f₀ ∘ pr₂` extends over an open `N` of
`X ×_L X` containing `(z, z)` for an `L`-rational point `z = sz a`, then `f₀` extends over a
neighbourhood `V` of `z`. -/
theorem dtranslate [IsAlgClosed L] [IsSmoothVariety L X.hom] (hUd : Dense (U : Set X.left))
    (sz : Spec (.of L) ⟶ X.left) (hsz : sz ≫ X.hom = 𝟙 _) (a : Spec (.of L))
    (N : (dP X).Opens) (hzN : dδ X (sz a) ∈ N) (Ψ : (N : Scheme.{u}) ⟶ A.left)
    (hΨ : Ψ ≫ A.hom = N.ι ≫ pullback.fst X.hom X.hom ≫ X.hom)
    (hag : (dP X).homOfLE (inf_le_left : N ⊓ dN₀ X U ≤ N) ≫ Ψ =
      (dP X).homOfLE (inf_le_right : N ⊓ dN₀ X U ≤ dN₀ X U) ≫ dΦ₀ hf₀) :
    ∃ (V : X.left.Opens) (_ : sz a ∈ V) (g : (V : Scheme.{u}) ⟶ A.left),
      g ≫ A.hom = V.ι ≫ X.hom ∧
      X.left.homOfLE (inf_le_left : V ⊓ U ≤ V) ≫ g =
        X.left.homOfLE (inf_le_right : V ⊓ U ≤ U) ≫ f₀ := by
  have hz : sz a ∈ (dslL sz hsz) ⁻¹ᵁ N := by
    show dslL sz hsz (sz a) ∈ N
    have := congrArg (fun g => g a) (sz_dδ sz hsz)
    simp only [Scheme.Hom.comp_apply] at this
    rw [← this]; exact hzN
  obtain ⟨x, hxN, hxU⟩ := (dense_iff_inter_open.mp hUd) _ ((dslL sz hsz) ⁻¹ᵁ N).2 ⟨sz a, hz⟩
  obtain ⟨u, hu, hu'⟩ := exists_rationalPoint_mem X.hom (((dslL sz hsz) ⁻¹ᵁ N) ⊓ U) ⟨x, hxN, hxU⟩
  obtain ⟨g, hg1, hg2⟩ := dtranslate_aux hf₀ u hu (fun b => (hu' b).2) N Ψ hΨ hag
  refine ⟨(dslR u hu) ⁻¹ᵁ N, ?_, g, hg1, hg2⟩
  show dslR u hu (sz a) ∈ N
  have := congrArg (fun g => g a) (sz_dslR u sz hu hsz)
  simp only [Scheme.Hom.comp_apply] at this
  rw [this]
  exact (hu' a).1

end Translate

end KLOS.AV

end
