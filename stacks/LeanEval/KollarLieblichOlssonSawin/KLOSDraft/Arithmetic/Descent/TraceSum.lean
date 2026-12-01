module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.InverseIsogeny
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.FiniteHom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.ConstantFactor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Product
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced

set_option maxSynthPendingDepth 3

/-!
# D5a (sum): `CPair.Le.symm_of_dim_le` and `CPair.exists_sum`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

open MorphismProperty in
/-- Local quasi-finiteness descends along a base change by a surjective flat quasi-compact map. -/
theorem locallyQuasiFinite_of_pullback_map {S T : Scheme.{u}} (g : T ⟶ S) [Surjective g] [Flat g]
    [QuasiCompact g] {A B : Over S} (f : A ⟶ B)
    (h : LocallyQuasiFinite ((Over.pullback g).map f).left) : LocallyQuasiFinite f.left := by
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (pullback.fst B.hom g) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @LocallyQuasiFinite) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (KLOS.AV.isPullback_pullback_map g f).flip hQ h

variable {k : Type u} [Field k] {U : Over (Spec (.of k))} [IsIntegral U.left]
  {𝒥 : Over U.left} [GrpObj 𝒥] [IsAbelianScheme 𝒥]

/-- If `p ⪯ q` via `(n, h)`, the generic fibre of `h × U` is finite. -/
theorem isFinite_genFib_map_hom (p q : CPair U 𝒥) (n : ℕ) (hh : p.B ⟶ q.B) (hn : 0 < n)
    (e : p.τ ^ n = (Over.pullback U.hom).map hh ≫ q.τ) :
    IsFinite ((Over.pullback (genG U)).map ((Over.pullback U.hom).map hh)).left := by
  haveI := p.isConst.abelianVariety
  haveI := q.isConst.abelianVariety
  obtain ⟨hAp, hdp⟩ := genFib_const U p.B
  obtain ⟨hAq, hdq⟩ := genFib_const U q.B
  haveI := hAp
  haveI := hAq
  haveI := isAbelianVariety_genFib 𝒥
  haveI hfp := isFinite_genFib_map p.τ p.isConst.finiteGenericKernel
  set F := Over.pullback (genG U)
  have e' : (F.map p.τ) ^ n = F.map ((Over.pullback U.hom).map hh) ≫ F.map q.τ := by
    rw [← F.map_comp, ← e]
    exact (map_pow (Functor.homMonoidHom F (X := constOver U p.B) (M := 𝒥)) p.τ n).symm
  have hn' : ((n : ℤ)) ≠ 0 := by exact_mod_cast hn.ne'
  have hfl := Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id (genK U) (genFib U 𝒥) n hn'
  haveI : IsFinite ((𝟙 (genFib U 𝒥) : genFib U 𝒥 ⟶ genFib U 𝒥) ^ (n : ℤ)).left :=
    @Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank _ _ _ _ hfl
  haveI : IsFinite ((F.map p.τ) ^ n).left := by
    have : (F.map p.τ) ^ n = F.map p.τ ≫ (𝟙 (genFib U 𝒥) : genFib U 𝒥 ⟶ genFib U 𝒥) ^ (n : ℤ) := by
      rw [GrpObj.comp_zpow, Category.comp_id, zpow_natCast]
    rw [this, Over.comp_left]
    infer_instance
  have hsep : IsSeparated (F.map q.τ).left := by
    have : IsSeparated ((F.map q.τ).left ≫ (genFib U 𝒥).hom) := by
      rw [Over.w]; infer_instance
    exact IsSeparated.of_comp _ (genFib U 𝒥).hom
  haveI : IsFinite ((F.map ((Over.pullback U.hom).map hh)).left ≫ (F.map q.τ).left) := by
    rw [← Over.comp_left, ← e']
    infer_instance
  exact isFinite_of_comp _ (F.map q.τ).left

theorem isFinite_hom_of_le (p q : CPair U 𝒥) (n : ℕ) (hh : p.B ⟶ q.B) (hn : 0 < n)
    (e : p.τ ^ n = (Over.pullback U.hom).map hh ≫ q.τ) : IsFinite hh.left := by
  haveI := p.isConst.abelianVariety
  haveI := q.isConst.abelianVariety
  have hfin := isFinite_genFib_map_hom p q n hh hn e
  have hg : Surjective (genG U ≫ U.hom) ∧ Flat (genG U ≫ U.hom) ∧
      QuasiCompact (genG U ≫ U.hom) := by
    rw [genG_comp]; exact ⟨inferInstance, inferInstance, inferInstance⟩
  haveI := hg.1
  haveI := hg.2.1
  haveI := hg.2.2
  set α := Over.pullbackComp (genG U) U.hom
  have nat := α.inv.naturality hh
  have nat' := congr_arg (·.left) nat
  simp only [Over.comp_left] at nat'
  have h1 : LocallyQuasiFinite ((Over.pullback (genG U ≫ U.hom)).map hh).left := by
    haveI : IsIso (α.inv.app p.B).left := inferInstance
    haveI : IsIso (α.inv.app q.B).left := inferInstance
    haveI hT : LocallyQuasiFinite
        ((Over.pullback (genG U)).map ((Over.pullback U.hom).map hh)).left := by
      haveI := hfin
      infer_instance
    have hm : ((Over.pullback (genG U ≫ U.hom)).map hh).left =
        inv (α.inv.app p.B).left ≫
          (((Over.pullback (genG U)).map ((Over.pullback U.hom).map hh)).left ≫
            (α.inv.app q.B).left) := by
      rw [IsIso.eq_inv_comp]
      exact nat'.symm
    rw [hm]
    infer_instance
  haveI : LocallyQuasiFinite hh.left := locallyQuasiFinite_of_pullback_map (genG U ≫ U.hom) hh h1
  haveI : IsProper hh.left := by
    have : IsProper (hh.left ≫ q.B.hom) := by rw [Over.w hh]; exact inferInstance
    exact IsProper.of_comp hh.left q.B.hom
  exact IsFinite.of_isProper_of_locallyQuasiFinite hh.left

theorem CPair.Le.symm_of_dim_le' [CharZero k] [LocallyOfFiniteType U.hom] {p q : CPair U 𝒥}
    (h : p.Le q)
    (hd : Stacks.Groupoids.abelianVarietyDimension q.B ≤
      Stacks.Groupoids.abelianVarietyDimension p.B) : q.Le p := by
  obtain ⟨n, hh, hn, hmon, e⟩ := h
  haveI := p.isConst.abelianVariety
  haveI := q.isConst.abelianVariety
  haveI : IsProper p.B.hom := inferInstance
  haveI : GeometricallyIntegral p.B.hom := inferInstance
  haveI : IsCommMonObj p.B := isCommMonObj_of_isProper_of_geometricallyIntegral p.B
  haveI hfin := isFinite_hom_of_le p q n hh hn e
  haveI hsurj := KLOS.AV.surjective_of_finite_of_dim_le hh hd
  haveI : KLOS.AV.IsIsogeny hh :=
    { hmon with
      surjective := hsurj.surj
      finite_ker := by
        rw [KLOS.AV.kerHom_eq_snd]
        infer_instance }
  obtain ⟨d, hd0, ψ, hψ, hψe⟩ := KLOS.AV.exists_inverse_isogeny hh
  set F := Over.pullback U.hom
  have key1 : hh ≫ ψ ≫ KLOS.AV.mulN p.B n = KLOS.AV.mulN p.B ((n * d : ℕ) : ℤ) := by
    rw [← Category.assoc, hψe]
    unfold KLOS.AV.mulN
    rw [GrpObj.zpow_comp, Category.id_comp, ← zpow_mul]
    push_cast
    rw [mul_comm]
  haveI hτ := p.isConst.isMonHom
  have key2 : F.map hh ≫ F.map (ψ ≫ KLOS.AV.mulN p.B n) ≫ p.τ = p.τ ^ (n * d) := by
    rw [← Category.assoc, ← F.map_comp, key1]
    have hz : F.map (KLOS.AV.mulN p.B ((n * d : ℕ) : ℤ)) =
        (𝟙 (constOver U p.B) : constOver U p.B ⟶ constOver U p.B) ^ ((n * d : ℕ) : ℤ) :=
      KLOS.AV.pullback_map_zpow U.hom _
    rw [hz, GrpObj.zpow_comp, Category.id_comp, zpow_natCast]
  have key3 : F.map hh ≫ q.τ ^ d = p.τ ^ (n * d) := by
    rw [MonObj.comp_pow, ← e, ← pow_mul]
  haveI hιs : Surjective (F.map hh).left :=
    MorphismProperty.of_isPullback (P := @Surjective) (KLOS.AV.isPullback_pullback_map U.hom hh)
      hsurj
  haveI : IsDominant (F.map hh).left := inferInstance
  haveI : GeometricallyReduced q.B.hom := inferInstance
  haveI : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  haveI : IsReduced (constOver U q.B).left :=
    inferInstanceAs (IsReduced (pullback q.B.hom U.hom))
  haveI : IsSeparated 𝒥.hom := inferInstance
  refine ⟨d, ψ ≫ KLOS.AV.mulN p.B n, Nat.pos_of_ne_zero hd0, inferInstance, ?_⟩
  apply Over.OverMorphism.ext
  refine ext_of_isDominant_of_isSeparated 𝒥.hom ?_ (F.map hh).left ?_
  · rw [Over.w, Over.w]
  · exact congr_arg (·.left) (key3.trans (key2.symm.trans (Category.assoc _ _ _).symm))

open CartesianMonoidalCategory in
/-- **The sum of two constant pairs** (Conrad, *Chow's K/k-image and K/k-trace*, §6): any two
constant pairs factor, up to isogeny, through a common one. -/
theorem CPair.exists_sum' [IsAlgClosed k] [CharZero k] [LocallyOfFiniteType U.hom]
    [IsSeparated U.hom] (p q : CPair U 𝒥) : ∃ s : CPair U 𝒥, p.Le s ∧ q.Le s := by
  obtain ⟨B₁, τ₁, c₁⟩ := p
  obtain ⟨B₂, τ₂, c₂⟩ := q
  haveI := c₁.abelianVariety
  haveI := c₂.abelianVariety
  haveI : GeometricallyIntegral U.hom := by
    haveI := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k U.left U.hom
    haveI := geometricallyReduced_of_isReduced U.hom
    exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  obtain ⟨u₀, hu⟩ := KLOS.AV.exists_rational_point U
  let ι₁ : B₁ ⟶ B₁ ⊗ B₂ := lift (𝟙 B₁) 1
  let ι₂ : B₂ ⟶ B₁ ⊗ B₂ := lift 1 (𝟙 B₂)
  haveI hp1 : IsMonHom (1 : B₁ ⟶ B₂) := by rw [Hom.one_def]; infer_instance
  haveI hq1 : IsMonHom (1 : B₂ ⟶ B₁) := by rw [Hom.one_def]; infer_instance
  haveI := c₁.isMonHom
  haveI := c₂.isMonHom
  haveI hm₁ : IsMonHom ((Over.pullback U.hom).map (fst B₁ B₂) ≫ τ₁) := by
    haveI : IsMonHom ((Over.pullback U.hom).map (fst B₁ B₂)) :=
      KLOS.AV.isMonHom_pullback_map U.hom _
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc]
      exact (IsMonHom.one_hom ((Over.pullback U.hom).map (fst B₁ B₂))) ▸ IsMonHom.one_hom τ₁
    · rw [← Category.assoc, IsMonHom.mul_hom ((Over.pullback U.hom).map (fst B₁ B₂)),
        Category.assoc, ← tensorHom_comp_tensorHom, Category.assoc]
      congr 1
      exact IsMonHom.mul_hom τ₁
  haveI hm₂ : IsMonHom ((Over.pullback U.hom).map (snd B₁ B₂) ≫ τ₂) := by
    haveI : IsMonHom ((Over.pullback U.hom).map (snd B₁ B₂)) :=
      KLOS.AV.isMonHom_pullback_map U.hom _
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc]
      exact (IsMonHom.one_hom ((Over.pullback U.hom).map (snd B₁ B₂))) ▸ IsMonHom.one_hom τ₂
    · rw [← Category.assoc, IsMonHom.mul_hom ((Over.pullback U.hom).map (snd B₁ B₂)),
        Category.assoc, ← tensorHom_comp_tensorHom, Category.assoc]
      congr 1
      exact IsMonHom.mul_hom τ₂
  let sg : (Over.pullback U.hom).obj (B₁ ⊗ B₂) ⟶ 𝒥 :=
    ((Over.pullback U.hom).map (fst B₁ B₂) ≫ τ₁) * ((Over.pullback U.hom).map (snd B₁ B₂) ≫ τ₂)
  have hsg : IsMonHom sg := KLOS.AV.isMonHom_mul' _ _ _ _
  obtain ⟨C, gC, hC, i, pr, hi, hpr, d, hd, hcomp, W, hW, hWfin⟩ :=
    KLOS.AV.exists_constant_factor u₀ hu sg hsg
  haveI := hC
  haveI : IsMonHom ((Over.pullback U.hom).map i) := KLOS.AV.isMonHom_pullback_map U.hom _
  have hσ : IsMonHom ((Over.pullback U.hom).map i ≫ sg) := by
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc]
      exact (IsMonHom.one_hom ((Over.pullback U.hom).map i)) ▸ IsMonHom.one_hom sg
    · rw [← Category.assoc, IsMonHom.mul_hom ((Over.pullback U.hom).map i),
        Category.assoc, ← tensorHom_comp_tensorHom, Category.assoc]
      congr 1
      exact IsMonHom.mul_hom sg
  let s : CPair U 𝒥 := ⟨C, (Over.pullback U.hom).map i ≫ sg, ⟨hC, hσ, W, hW, hWfin⟩⟩
  refine ⟨s, ⟨d, ι₁ ≫ pr, hd, inferInstance, ?_⟩, ⟨d, ι₂ ≫ pr, hd, inferInstance, ?_⟩⟩
  · have e₁ : (Over.pullback U.hom).map ι₁ ≫ sg = τ₁ := by
      change (Over.pullback U.hom).map ι₁ ≫ (((Over.pullback U.hom).map (fst B₁ B₂) ≫ τ₁) *
        ((Over.pullback U.hom).map (snd B₁ B₂) ≫ τ₂)) = τ₁
      rw [MonObj.comp_mul, ← Category.assoc, ← Functor.map_comp, ← Category.assoc,
        ← Functor.map_comp]
      show (Over.pullback U.hom).map (lift (𝟙 B₁) 1 ≫ fst B₁ B₂) ≫ τ₁ *
        (Over.pullback U.hom).map (lift (𝟙 B₁) 1 ≫ snd B₁ B₂) ≫ τ₂ = τ₁
      have h1 : (1 : (Over.pullback U.hom).obj B₁ ⟶ (Over.pullback U.hom).obj B₂) ≫ τ₂ = 1 := by
        rw [Hom.one_def, Category.assoc, c₂.isMonHom.one_hom, ← Hom.one_def]
      rw [lift_fst, lift_snd, CategoryTheory.Functor.map_id, Category.id_comp,
        CategoryTheory.Functor.map_one]
      exact (congrArg (fun t => τ₁ * t) h1).trans (_root_.mul_one τ₁)
    change τ₁ ^ d = (Over.pullback U.hom).map (ι₁ ≫ pr) ≫ (Over.pullback U.hom).map i ≫ sg
    rw [Functor.map_comp, Category.assoc, hcomp, MonObj.comp_pow, e₁]
  · have e₂ : (Over.pullback U.hom).map ι₂ ≫ sg = τ₂ := by
      change (Over.pullback U.hom).map ι₂ ≫ (((Over.pullback U.hom).map (fst B₁ B₂) ≫ τ₁) *
        ((Over.pullback U.hom).map (snd B₁ B₂) ≫ τ₂)) = τ₂
      rw [MonObj.comp_mul, ← Category.assoc, ← Functor.map_comp, ← Category.assoc,
        ← Functor.map_comp]
      show (Over.pullback U.hom).map (lift 1 (𝟙 B₂) ≫ fst B₁ B₂) ≫ τ₁ *
        (Over.pullback U.hom).map (lift 1 (𝟙 B₂) ≫ snd B₁ B₂) ≫ τ₂ = τ₂
      have h1 : (1 : (Over.pullback U.hom).obj B₂ ⟶ (Over.pullback U.hom).obj B₁) ≫ τ₁ = 1 := by
        rw [Hom.one_def, Category.assoc, c₁.isMonHom.one_hom, ← Hom.one_def]
      rw [lift_fst, lift_snd, CategoryTheory.Functor.map_id, Category.id_comp,
        CategoryTheory.Functor.map_one]
      exact (congrArg (fun t => t * τ₂) h1).trans (_root_.one_mul τ₂)
    change τ₂ ^ d = (Over.pullback U.hom).map (ι₂ ≫ pr) ≫ (Over.pullback U.hom).map i ≫ sg
    rw [Functor.map_comp, Category.assoc, hcomp, MonObj.comp_pow, e₂]

end KLOS.Descent

end
