module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareFactor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Image
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.GenCurve
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange

set_option maxSynthPendingDepth 3

/-!
# Quotient of an abelian variety by an abelian subvariety (algebraically closed field)

From the Poincaré complement `B''` of `B' ⊂ B` and a quasi-section `g : B → B' × B''` we get a
homomorphism `q = g ≫ pr₂ : B → B''` killing `B'` (the key point `hom_eq_one_of_comp_finite_ker`:
a homomorphism from a connected reduced group object into the kernel of an isogeny is trivial).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- A homomorphism `θ : X ⟶ P` from a reduced connected group object into an abelian variety
`P`, with `θ ≫ τ = 1` for a homomorphism `τ` with finite kernel, is trivial. -/
theorem hom_eq_one_of_comp_finite_ker [CharZero K] {X P J : Ob K} [GrpObj X] [GrpObj P] [GrpObj J]
    [IsCommMonObj P] [IsAbelianVariety K P] [IsSeparated J.hom]
    [IsReduced X.left] [PreconnectedSpace X.left] (τ : P ⟶ J)
    (hτ : IsFinite (KLOS.Descent.kerHom τ)) (θ : X ⟶ P) (hη : η[X] ≫ θ = η[P]) (h : θ ≫ τ = 1) :
    θ = 1 := by
  have hw : θ.left ≫ τ.left = X.hom ≫ η[J].left := by
    have := congrArg Over.Hom.left h
    rw [Over.comp_left] at this
    rw [this, CategoryTheory.Hom.one_def]; rfl
  let θ' : X.left ⟶ KLOS.Descent.kerScheme τ := pullback.lift θ.left X.hom hw
  haveI : IsFinite (pullback.snd τ.left η[J].left) := by
    rw [← kerHom_eq_snd]; exact hτ
  haveI : DiscreteTopology (KLOS.Descent.kerScheme τ) :=
    discreteTopology_of_isFinite_over_field K (pullback.snd τ.left η[J].left)
  have hconst : ∀ x y : X.left, θ' x = θ' y := fun x y =>
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace X.left) θ'.continuous
  have hθ0 : η[X].left ≫ θ.left = η[P].left := by
    have := congrArg Over.Hom.left hη
    rwa [Over.comp_left] at this
  have e : ∀ y : X.left, θ.left y = pullback.fst τ.left η[J].left (θ' y) := fun y => by
    exact (congrArg (fun m : X.left ⟶ P.left => m y) (pullback.lift_fst θ.left X.hom hw)).symm
  have hpt : ∀ x : X.left, θ.left x = (η[P].left : Spec (.of K) ⟶ P.left)
      (genericPoint (Spec (.of K))) := by
    intro x
    rw [e x, hconst x ((η[X].left : Spec (.of K) ⟶ X.left) (genericPoint (Spec (.of K)))),
      ← e, ← Scheme.Hom.comp_apply, hθ0]
  haveI : IsSeparated P.hom := inferInstance
  refine Poincare.comp_eq_one_of_range_subset_of_isReduced (f := 𝟙 P) θ ?_ |>.trans (by simp)
  rintro _ ⟨x, rfl⟩
  exact ⟨genericPoint (Spec (.of K)), by rw [hpt x]; rfl⟩


example {Y : Ob K} [GrpObj Y] [IsCommMonObj Y] (X : Ob K) (a b : X ⟶ Y) : a * b = b * a := mul_comm a b
example {Y : Ob K} [GrpObj Y] [IsCommMonObj Y] (X : Ob K) : CommGroup (X ⟶ Y) := inferInstance

/-- The projection of a quasi-section: `i ≫ g ≫ snd = 1`. -/
theorem quasi_section_snd_comp_eq_one [CharZero K] {B B' B'' : Ob K} [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety K B] [GrpObj B'] [IsCommMonObj B'] [IsAbelianVariety K B'] [GrpObj B'']
    [IsCommMonObj B''] [IsAbelianVariety K B''] (i : B' ⟶ B) [IsMonHom i] (j : B'' ⟶ B)
    [IsMonHom j] [IsIsogeny (sumHom_poincare i j)] (g : B ⟶ B' ⊗ B'') [IsMonHom g] (n : ℕ)
    (hg : g ≫ sumHom_poincare i j = mulN B n) : (i ≫ g) ≫ snd B' B'' = 1 := by
  set a' := (i ≫ g) ≫ fst B' B'' with ha'
  set b' := (i ≫ g) ≫ snd B' B'' with hb'
  have E : a' ≫ i * b' ≫ j = i ≫ mulN B n := by
    have : (i ≫ g) ≫ sumHom_poincare i j = i ≫ mulN B n := by rw [Category.assoc, hg]
    rw [← this]; simp only [sumHom_poincare, MonObj.comp_mul, Category.assoc, ha', hb']
  haveI : IsMonHom a' := by rw [ha']; infer_instance
  haveI : IsMonHom b' := by rw [hb']; infer_instance
  haveI : IsMonHom (mulN B' (n : ℤ)) := inferInstance
  have hN : mulN B' (n : ℤ) ≫ i = i ≫ mulN B (n : ℤ) := by
    rw [mulN, mulN, GrpObj.zpow_comp, GrpObj.comp_zpow, Category.comp_id, Category.id_comp]
  set c := mulN B' (n : ℤ) * a'⁻¹ with hc
  haveI : IsMonHom c := Stacks.Groupoids.isMonHom_mul _ _
  haveI : IsMonHom b'⁻¹ := inferInstance
  have hθσ : lift c b'⁻¹ ≫ sumHom_poincare i j = 1 := by
    simp only [sumHom_poincare, MonObj.comp_mul, Category.assoc, lift_fst_assoc, lift_snd_assoc]
    rw [hc, MonObj.mul_comp, GrpObj.inv_comp, GrpObj.inv_comp, hN, ← E]
    rw [mul_comm (a' ≫ i) (b' ≫ j)]
    group
  haveI : IsIntegral B'.left := GeometricallyIntegral.isIntegral_of_subsingleton B'.hom
  haveI : IsMonHom (lift c b'⁻¹ : B' ⟶ B' ⊗ B'') := inferInstance
  have h1 : lift c b'⁻¹ = 1 :=
    hom_eq_one_of_comp_finite_ker (sumHom_poincare i j) IsIsogeny.finite_ker _ (IsMonHom.one_hom _) hθσ
  have h2 : b'⁻¹ = 1 := by
    have := congrArg (fun m => m ≫ snd B' B'') h1
    simpa using this
  simpa using h2

/-- **Quotient by an abelian subvariety over an algebraically closed field of characteristic `0`.**
-/
theorem exists_quotient_hom_algClosed [CharZero K] (B : Ob K) [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety K B] (B' : Ob K) [GrpObj B'] [IsCommMonObj B'] [IsAbelianVariety K B']
    (i : B' ⟶ B) [IsMonHom i] (hi : IsClosedImmersion i.left) (hns : ¬ Function.Surjective i.left) :
    ∃ (Q : Ob K) (_ : GrpObj Q) (_ : IsCommMonObj Q) (_ : IsAbelianVariety K Q)
      (q : B ⟶ Q), Function.Surjective q.left ∧ (1 : WithBot ℕ∞) ≤ topologicalKrullDim Q.left ∧
        i.left ≫ q.left = B'.hom ≫ (η[Q].left : Spec (.of K) ⟶ Q.left) := by
  obtain ⟨B'', _, hB'', j, hjm, hjci, hσ⟩ := exists_complement B B' i hi
  haveI := hB''
  haveI : IsCommMonObj B'' := isCommMonObj_of_isProper_of_geometricallyIntegral B''
  obtain ⟨g, hgm, n, hn, hg⟩ := exists_quasi_section (sumHom_poincare i j) hσ.surjective
  have hb := quasi_section_snd_comp_eq_one i j g n hg
  haveI : IsMonHom (g ≫ snd B' B'') := inferInstance
  obtain ⟨C, hCg, hC, p, emb, hpm, hembm, hps, hembci, hpemb⟩ :=
    exists_image B B'' (g ≫ snd B' B'')
  letI := hCg
  haveI := hC
  haveI := hembm
  haveI := hpm
  haveI : IsCommMonObj C := isCommMonObj_of_isProper_of_geometricallyIntegral C
  haveI : Mono emb := Over.mono_of_mono_left emb
  have hip : i ≫ p = 1 := by
    rw [← cancel_mono emb]
    have h1 : i ≫ p ≫ emb = 1 := by
      rw [hpemb]; simpa [Category.assoc] using hb
    rw [MonObj.one_comp, Category.assoc]
    exact h1
  have hkill : i.left ≫ p.left = B'.hom ≫ (η[C].left : Spec (.of K) ⟶ C.left) := by
    have := congrArg Over.Hom.left hip
    rw [Over.comp_left] at this
    rw [this, CategoryTheory.Hom.one_def]; rfl
  refine ⟨C, inferInstance, inferInstance, inferInstance, p, hps, ?_, hkill⟩
  by_contra hdim
  haveI : IsProper C.hom := (inferInstance : IsAbelianVariety K C).toIsProperVariety.toIsProper
  obtain ⟨d, hd⟩ := exists_topologicalKrullDim_eq_natCast_of_isVariety K C.hom
  have hd0 : d = 0 := by
    by_contra hne
    exact hdim (by rw [hd]; exact_mod_cast Nat.one_le_iff_ne_zero.2 hne)
  haveI hiso : IsIso C.hom := MordellWeil.JacSurj.abelianVariety_dim_zero K C (by rw [hd, hd0]; rfl)
  have hηC : (η[C].left : Spec (.of K) ⟶ C.left) = inv C.hom := by
    have : (η[C].left : Spec (.of K) ⟶ C.left) ≫ C.hom = 𝟙 _ := by simpa using Over.w η[C]
    rw [← Category.id_comp (inv C.hom)]
    exact (IsIso.eq_comp_inv _).2 (by simpa using this)
  have hp1 : p = 1 := by
    refine Over.OverMorphism.ext ?_
    rw [CategoryTheory.Hom.one_def]
    show p.left = B.hom ≫ (η[C].left : Spec (.of K) ⟶ C.left)
    rw [hηC, IsIso.eq_comp_inv]
    exact Over.w p
  have hq1 : g ≫ snd B' B'' = 1 := by
    rw [← hpemb, hp1, MonObj.one_comp]
  have hn' : NeZero (n : ℤ) := ⟨by exact_mod_cast hn.ne'⟩
  have hsurj := (isIsogeny_mulN (A := B) (n : ℤ)).surjective
  apply hns
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  refine ⟨(g ≫ fst B' B'').left x, ?_⟩
  have h2 : g ≫ sumHom_poincare i j = (g ≫ fst B' B'') ≫ i := by
    simp only [sumHom_poincare, MonObj.comp_mul, Category.assoc]
    rw [← Category.assoc g (snd B' B'') j, hq1, MonObj.one_comp, mul_one]
  rw [h2] at hg
  have := congrArg (fun m : B ⟶ B => m.left x) hg
  exact this

end KLOS.AV

end
