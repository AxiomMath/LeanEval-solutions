module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilClosed

set_option maxSynthPendingDepth 3

/-!
# Relative Weil extension: diagonal trick over a base `Spec R`

Adaptation of `WeilDiag/WeilTransl/WeilAV/WeilClosed` (field `L` replaced by an affine base).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry KLOS.AV

universe u

namespace KLOS.Descent.WE

open scoped MonObj

section Setup

open scoped MonObj

variable {R : CommRingCat.{u}} (X A : Over (Spec R)) [GrpObj A]

/-- `P = X ×_R X`. -/
abbrev dP : Scheme.{u} := pullback X.hom X.hom

/-- The diagonal `δ : X ⟶ X ×_R X`. -/
def dδ : X.left ⟶ dP X := pullback.lift (𝟙 _) (𝟙 _) (by simp)

/-- The open `U ×_R U` of `X ×_R X`. -/
abbrev dN₀ (U : X.left.Opens) : (dP X).Opens :=
  (pullback.fst X.hom X.hom) ⁻¹ᵁ U ⊓ (pullback.snd X.hom X.hom) ⁻¹ᵁ U

theorem dN₀_le_fst (U : X.left.Opens) : dN₀ X U ≤ (pullback.fst X.hom X.hom) ⁻¹ᵁ U := inf_le_left

theorem dN₀_le_snd (U : X.left.Opens) : dN₀ X U ≤ (pullback.snd X.hom X.hom) ⁻¹ᵁ U := inf_le_right

/-- `N₀` as an object over `Spec R`. -/
abbrev dT₀ (U : X.left.Opens) : Over (Spec R) :=
  Over.mk ((dN₀ X U).ι ≫ pullback.fst X.hom X.hom ≫ X.hom)

variable {X A} {U : X.left.Opens} {f₀ : (U : Scheme.{u}) ⟶ A.left}
  (hf₀ : f₀ ≫ A.hom = U.ι ≫ X.hom)

/-- `f₀ ∘ pr₁` on `U ×_R U`, as a morphism over `Spec R`. -/
def da₁ : dT₀ X U ⟶ A :=
  Over.homMk (((pullback.fst X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_fst X U)) ≫ f₀) (by
    simp only [Category.assoc, hf₀]
    rw [← Category.assoc ((pullback.fst X.hom X.hom).resLE _ _ _), Scheme.Hom.resLE_comp_ι]
    simp [dT₀])

/-- `f₀ ∘ pr₂` on `U ×_R U`, as a morphism over `Spec R`. -/
def da₂ : dT₀ X U ⟶ A :=
  Over.homMk (((pullback.snd X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_snd X U)) ≫ f₀) (by
    simp only [Category.assoc, hf₀]
    rw [← Category.assoc ((pullback.snd X.hom X.hom).resLE _ _ _), Scheme.Hom.resLE_comp_ι]
    simp [dT₀, pullback.condition])

/-- `Φ₀ = f₀ ∘ pr₁ − f₀ ∘ pr₂` on `U ×_R U`, defined using the group structure on
`Hom_{Spec L}(T₀, A)`. -/
def dΦ₀ : (dN₀ X U : Scheme.{u}) ⟶ A.left := (da₁ hf₀ * (da₂ hf₀)⁻¹).left

@[reassoc (attr := simp)]
theorem dδ_fst : dδ X ≫ pullback.fst X.hom X.hom = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem dδ_snd : dδ X ≫ pullback.snd X.hom X.hom = 𝟙 _ := pullback.lift_snd _ _ _

/-- `δ y ∈ N₀` for `y ∈ U`. -/
theorem dδ_mem {U : X.left.Opens} {y : X.left} (hy : y ∈ U) : dδ X y ∈ dN₀ X U := by
  refine ⟨?_, ?_⟩
  · show (dδ X ≫ pullback.fst X.hom X.hom) y ∈ U
    rw [dδ_fst]; exact hy
  · show (dδ X ≫ pullback.snd X.hom X.hom) y ∈ U
    rw [dδ_snd]; exact hy

theorem dU_le_dδ_preimage (U : X.left.Opens) : U ≤ (dδ X) ⁻¹ᵁ (dN₀ X U) := fun _ hy => dδ_mem hy

/-- The diagonal restricted to `U`, landing in `U ×_R U`. -/
def dδU (U : X.left.Opens) : (U : Scheme.{u}) ⟶ (dN₀ X U : Scheme.{u}) :=
  (dδ X).resLE (dN₀ X U) U (dU_le_dδ_preimage U)

@[reassoc (attr := simp)]
theorem dδU_ι (U : X.left.Opens) : dδU U ≫ (dN₀ X U).ι = U.ι ≫ dδ X :=
  Scheme.Hom.resLE_comp_ι _ _

@[reassoc (attr := simp)]
theorem dδU_resLE_fst (U : X.left.Opens) :
    dδU U ≫ (pullback.fst X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_fst X U) = 𝟙 _ := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, dδU_ι,
    Category.assoc, dδ_fst]
  simp

@[reassoc (attr := simp)]
theorem dδU_resLE_snd (U : X.left.Opens) :
    dδU U ≫ (pullback.snd X.hom X.hom).resLE U (dN₀ X U) (dN₀_le_snd X U) = 𝟙 _ := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, dδU_ι,
    Category.assoc, dδ_snd]
  simp

/-- (D1) `Φ₀ ∘ δ` is the constant map to the unit section on `U`. -/
theorem dδU_comp_dΦ₀ : dδU U ≫ dΦ₀ hf₀ = U.ι ≫ X.hom ≫ η[A].left := by
  let d : Over.mk (U.ι ≫ X.hom) ⟶ dT₀ X U :=
    Over.homMk (dδU U) (by
      simp [dT₀])
  let g : Over.mk (U.ι ≫ X.hom) ⟶ A := Over.homMk f₀ (by simpa using hf₀)
  have h1 : d ≫ da₁ hf₀ = g := by
    ext; simp [d, g, da₁, dδU_resLE_fst]
  have h2 : d ≫ da₂ hf₀ = g := by
    ext; simp [d, g, da₂, dδU_resLE_snd]
  have := congrArg CommaMorphism.left
    (show d ≫ (da₁ hf₀ * (da₂ hf₀)⁻¹) = 1 by
      rw [MonObj.comp_mul, GrpObj.comp_inv, h1, h2]; exact mul_inv_cancel _)
  rw [Hom.one_def] at this
  simpa [dΦ₀, d] using this

end Setup

section Slices

variable {R : CommRingCat.{u}} {X A : Over (Spec R)}

/-- The slice `x ↦ (x, s)` of `X ×_R X` for an `L`-point `s`. -/
def dslR (s : Spec R ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) : X.left ⟶ dP X :=
  pullback.lift (𝟙 _) (X.hom ≫ s) (by simp [hs])

/-- The slice `x ↦ (s, x)` of `X ×_R X` for an `L`-point `s`. -/
def dslL (s : Spec R ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) : X.left ⟶ dP X :=
  pullback.lift (X.hom ≫ s) (𝟙 _) (by simp [hs])

@[reassoc (attr := simp)]
theorem dslR_fst (s : Spec R ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    dslR s hs ≫ pullback.fst X.hom X.hom = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem dslR_snd (s : Spec R ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    dslR s hs ≫ pullback.snd X.hom X.hom = X.hom ≫ s := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem dslL_fst (s : Spec R ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    dslL s hs ≫ pullback.fst X.hom X.hom = X.hom ≫ s := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem dslL_snd (s : Spec R ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    dslL s hs ≫ pullback.snd X.hom X.hom = 𝟙 _ := pullback.lift_snd _ _ _

theorem sz_dslR (s t : Spec R ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) (ht : t ≫ X.hom = 𝟙 _) :
    t ≫ dslR s hs = s ≫ dslL t ht := by
  apply pullback.hom_ext <;> simp [reassoc_of% hs, reassoc_of% ht]

theorem sz_dδ (s : Spec R ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    s ≫ dδ X = s ≫ dslL s hs := by
  apply pullback.hom_ext <;> simp [reassoc_of% hs]

end Slices

section Translate

variable {R : CommRingCat.{u}} {X A : Over (Spec R)} [GrpObj A]
  {U : X.left.Opens} {f₀ : (U : Scheme.{u}) ⟶ A.left} (hf₀ : f₀ ≫ A.hom = U.ι ≫ X.hom)

/-- The translated extension: `f̃ = (x ↦ Ψ(x, u)) * f₀(u)` on `V = {x | (x,u) ∈ N}`. -/
theorem dtranslate_aux (u : Spec R ⟶ X.left) (hu : u ≫ X.hom = 𝟙 _) (huU : ∀ a, u a ∈ U)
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
  let u' : Spec R ⟶ (U : Scheme.{u}) := IsOpenImmersion.lift U.ι u (by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι]; exact huU a)
  have hu' : u' ≫ U.ι = u := IsOpenImmersion.lift_fac _ _ _
  let au : Spec R ⟶ A.left := u' ≫ f₀
  have hau : au ≫ A.hom = 𝟙 _ := by
    simp only [au, Category.assoc, hf₀]; rw [← Category.assoc, hu', hu]
  let V_o : Over (Spec R) := Over.mk (V.ι ≫ X.hom)
  let N_o : Over (Spec R) := Over.mk (N.ι ≫ pullback.fst X.hom X.hom ≫ X.hom)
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
  let W_o : Over (Spec R) := Over.mk ((V ⊓ U).ι ≫ X.hom)
  let U_o : Over (Spec R) := Over.mk (U.ι ≫ X.hom)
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

/-- (D2) **Translation criterion** (relative).  If `Φ₀ = f₀ ∘ pr₁ − f₀ ∘ pr₂` extends over an open
`N` of `X ×_R X` containing `(z, z)`, `z = sz t₀`, and there are `R`-sections `u` landing in `U`
with `u t₀` in any given neighbourhood of `z`, then `f₀` extends over a neighbourhood of `z`. -/
theorem dtranslate
    (sz : Spec R ⟶ X.left) (hsz : sz ≫ X.hom = 𝟙 _) (a : Spec R)
    (hsec : ∀ W : X.left.Opens, sz a ∈ W →
      ∃ u : Spec R ⟶ X.left, u ≫ X.hom = 𝟙 _ ∧ (∀ t, u t ∈ U) ∧ u a ∈ W)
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
  obtain ⟨u, hu, huU, hua⟩ := hsec _ hz
  obtain ⟨g, hg1, hg2⟩ := dtranslate_aux hf₀ u hu huU N Ψ hΨ hag
  refine ⟨(dslR u hu) ⁻¹ᵁ N, ?_, g, hg1, hg2⟩
  show dslR u hu (sz a) ∈ N
  have := congrArg (fun g => g a) (sz_dslR u sz hu hsz)
  simp only [Scheme.Hom.comp_apply] at this
  rw [this]
  exact hua

end Translate


section Bridge

variable {R : CommRingCat.{u}} {X A : Over (Spec R)} [GrpObj A] [IsIntegral (dP X)] [LocallyOfFinitePresentation A.hom] [IsSeparated A.hom] {U : X.left.Opens}
  {f₀ : (U : Scheme.{u}) ⟶ A.left} (hf₀ : f₀ ≫ A.hom = U.ι ≫ X.hom)

theorem dΦ₀_comp (hf₀ : f₀ ≫ A.hom = U.ι ≫ X.hom) :
    dΦ₀ hf₀ ≫ A.hom = (dN₀ X U).ι ≫ pullback.fst X.hom X.hom ≫ X.hom :=
  Over.w (da₁ hf₀ * (da₂ hf₀)⁻¹)

theorem dN₀_nonempty (hU : (U : Set X.left).Nonempty) : ((dN₀ X U : (dP X).Opens) : Set (dP X)).Nonempty :=
  hU.elim fun y hy => ⟨dδ X y, dδ_mem hy⟩

theorem dΦ₀_delta_mem {V : A.left.Opens}
    {y : X.left} (hy : y ∈ U) (hVe : η[A].left (X.hom y) ∈ V) : dΦ₀ hf₀ ⟨dδ X y, dδ_mem hy⟩ ∈ V := by
  have h : dΦ₀ hf₀ (dδU U ⟨y, hy⟩) = η[A].left (X.hom y) :=
    congrArg (fun g => g ⟨y, hy⟩) (dδU_comp_dΦ₀ hf₀)
  have e : dδU U ⟨y, hy⟩ = ⟨dδ X y, dδ_mem hy⟩ := by
    apply Subtype.ext
    exact congrArg (fun g => g ⟨y, hy⟩) (dδU_ι U)
  rw [e] at h
  rw [h]
  exact hVe

/-- (D3a) for `Φ₀ = f₀ ∘ pr₁ − f₀ ∘ pr₂`. -/
theorem dbridge_mem_localSubring {V : A.left.Opens} (hV : IsAffineOpen V)
    (hU : (U : Set X.left).Nonempty)
    {ρ : Γ(A.left, V) ⟶ (dP X).presheaf.stalk (genericPoint (dP X))}
    (hρ : genMap (dN₀ X U) (dN₀_nonempty hU) (dΦ₀ hf₀) = Spec.map ρ ≫ hV.fromSpec)
    {y : X.left} (hy : y ∈ U) (hVe : η[A].left (X.hom y) ∈ V) (r : Γ(A.left, V)) : ρ r ∈ localSubring (dP X) (dδ X y) :=
  bridge_mem_localSubring (dN₀ X U) (dN₀_nonempty hU) (dΦ₀ hf₀) hV hρ (dδ X y) (dδ_mem hy)
    (dΦ₀_delta_mem hf₀ hy hVe) r

/-- Existence of the generic ring map `ρ0 : Γ(A, V) ⟶ K(P)`. -/
theorem dexists_genRingMap {V : A.left.Opens} (hV : IsAffineOpen V)
    {y : X.left} (hy : y ∈ U) (hVe : η[A].left (X.hom y) ∈ V) :
    ∃ ρ : Γ(A.left, V) ⟶ (dP X).presheaf.stalk (genericPoint (dP X)),
      genMap (dN₀ X U) (dN₀_nonempty ⟨y, hy⟩) (dΦ₀ hf₀) = Spec.map ρ ≫ hV.fromSpec := by
  exact exists_genRingMap (dN₀ X U) (dN₀_nonempty ⟨y, hy⟩) (dΦ₀ hf₀) hV
    ⟨dδ X y, dδ_mem hy, dΦ₀_delta_mem hf₀ hy hVe⟩

/-- (D3b) for `Φ₀ = f₀ ∘ pr₁ − f₀ ∘ pr₂`. -/
theorem dexists_extension_of_mem_localSubring {V : A.left.Opens} (hV : IsAffineOpen V)
    (hU : (U : Set X.left).Nonempty)
    {ρ : Γ(A.left, V) ⟶ (dP X).presheaf.stalk (genericPoint (dP X))}
    (hρ : genMap (dN₀ X U) (dN₀_nonempty hU) (dΦ₀ hf₀) = Spec.map ρ ≫ hV.fromSpec)
    (w : dP X) (hw : ∀ r, ρ r ∈ localSubring (dP X) w) :
    ∃ (N : (dP X).Opens) (_ : w ∈ N) (Ψ : (N : Scheme.{u}) ⟶ A.left),
      Ψ ≫ A.hom = N.ι ≫ (pullback.fst X.hom X.hom ≫ X.hom) ∧
      (dP X).homOfLE (inf_le_left : N ⊓ dN₀ X U ≤ N) ≫ Ψ =
        (dP X).homOfLE (inf_le_right : N ⊓ dN₀ X U ≤ dN₀ X U) ≫ dΦ₀ hf₀ :=
  exists_extension_of_mem_localSubring (dN₀ X U) (dN₀_nonempty hU) (dΦ₀ hf₀) hV
    (pullback.fst X.hom X.hom ≫ X.hom) A.hom (dΦ₀_comp hf₀) hρ w hw

end Bridge

end KLOS.Descent.WE

end
