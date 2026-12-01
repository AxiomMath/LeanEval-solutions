module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Transport

set_option maxSynthPendingDepth 3

/-!
# Assembly of book 6.5.8 (transport form)

* `DegreeCompatible.symm`;
* `isAlgTPencil_map`/`isAlgTPencil_map_iff`: a homeomorphism that multiplies `deg_{L}` by a positive
  constant preserves algebraic t-pencils (via the repaired criterion N-6.3.4' = `isAlgTPencil_iff_bounded`:
  "infinitely many irreducible members of bounded degree" is topological + degree and scale invariant);
* `isPrincipal_map_of_degreeCompatible`: principal divisors go to principal divisors (6.5.9* + 6.5.7 + transport);
* `Div.map` is an additive homomorphism, inverse `Div.map φ.symm`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

section DivMap

variable {X Y : Scheme.{u}}

/-- `Div.map` as an additive homomorphism. -/
def Div.mapHom (φ : X ≃ₜ Y) : Div X →+ Div Y :=
  AddMonoidHom.mk' (Div.map φ) fun _ _ => rfl

theorem Div.map_ofSet (φ : X ≃ₜ Y) (S : Set (CodimOne X)) :
    (Div.ofSet S).map φ = Div.ofSet (codimOneEquiv φ '' S) := by
  funext y
  simp only [Div.map, Function.comp, Div.ofSet]
  have : (y ∈ codimOneEquiv φ '' S) ↔ (codimOneEquiv φ).symm y ∈ S := by
    rw [Equiv.image_eq_preimage_symm]; rfl
  simp only [this]

theorem Div.map_sub_aux (φ : X ≃ₜ Y) (D D' : Div X) : (D - D').map φ = D.map φ - D'.map φ := rfl

theorem Div.map_symm_map (φ : X ≃ₜ Y) (D : Div X) : (D.map φ).map φ.symm = D := by
  funext x
  simp [Div.map, Function.comp, codimOneEquiv_symm]

end DivMap

section Transport

variable {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)}
  {g : Y ⟶ Spec (.of l)} [IsProper f] [IsProper g] {d : ℕ}
  {LX : X.Modules} [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 LX]
  {LY : Y.Modules} [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 LY]

theorem DegreeCompatible.symm {φ : X ≃ₜ Y} (hφ : DegreeCompatible f g d φ LX LY) :
    DegreeCompatible g f d φ.symm LY LX := by
  obtain ⟨c, hc, h⟩ := hφ
  refine ⟨c⁻¹, inv_pos.2 hc, fun y => ?_⟩
  have := h (codimOneEquiv φ.symm y)
  rw [codimOneEquiv_symm, Equiv.apply_symm_apply] at this
  rw [codimOneEquiv_symm, this]
  field_simp

variable [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- A positive-constant degree compatibility preserves algebraic t-pencils (one direction). -/
theorem isAlgTPencil_map (hX : NPVar X k f) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) (hLX : Scheme.Modules.IsAmple X LX)
    (hLY : Scheme.Modules.IsAmple Y LY) (hY : NPVar Y l g)
    (hφ : DegreeCompatible f g d φ LX LY) {𝒟 : Set (Set (CodimOne X))} (h : IsAlgTPencil f 𝒟) :
    IsAlgTPencil g (TPencil.map φ 𝒟) := by
  have hdY : topologicalKrullDim Y = (d + 1 : ℕ) := (topologicalKrullDim_homeomorph φ).symm.trans hdX
  have h𝒟 : IsTPencil 𝒟 := isTPencil_of_isAlgTPencil hX h
  have h𝒟' : IsTPencil (TPencil.map φ 𝒟) := isTPencil_map φ h𝒟
  rw [isAlgTPencil_iff_bounded hX d hdX LX hLX 𝒟 h𝒟] at h
  rw [isAlgTPencil_iff_bounded hY d hdY LY hLY _ h𝒟']
  obtain ⟨N, hN⟩ := h
  obtain ⟨c, hc, hcd⟩ := hφ
  refine ⟨⌈c * N⌉, ?_⟩
  refine Set.Infinite.mono ?_ (hN.image (codimOneEquiv φ).injective.injOn)
  rintro _ ⟨y, ⟨hy𝒟, hyN⟩, rfl⟩
  refine ⟨⟨{y}, hy𝒟, by simp⟩, ?_⟩
  have h1 : (degree l g d LY (codimOneEquiv φ y) : ℚ) ≤ c * N := by
    rw [hcd]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hyN) hc.le
  have h2 : (degree l g d LY (codimOneEquiv φ y) : ℚ) ≤ ⌈c * N⌉ :=
    h1.trans (Int.le_ceil _)
  exact_mod_cast h2

theorem isAlgTPencil_map_iff (hX : NPVar X k f) (hY : NPVar Y l g) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) (hLX : Scheme.Modules.IsAmple X LX)
    (hLY : Scheme.Modules.IsAmple Y LY) (hφ : DegreeCompatible f g d φ LX LY)
    (𝒟 : Set (Set (CodimOne X))) : IsAlgTPencil f 𝒟 ↔ IsAlgTPencil g (TPencil.map φ 𝒟) := by
  refine ⟨isAlgTPencil_map hX hd1 hdX φ hLX hLY hY hφ, fun h => ?_⟩
  have hdY : topologicalKrullDim Y = (d + 1 : ℕ) := (topologicalKrullDim_homeomorph φ).symm.trans hdX
  have := isAlgTPencil_map hY hd1 hdY φ.symm hLY hLX hX hφ.symm h
  rwa [TPencil.map_symm_map] at this

/-- **Book 6.5.8 (⇒), transport form.** -/
theorem isPrincipal_map_of_degreeCompatible (hX : NPVar X k f) (hY : NPVar Y l g) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) (hLX : Scheme.Modules.IsAmple X LX)
    (hLY : Scheme.Modules.IsAmple Y LY) (hφ : DegreeCompatible f g d φ LX LY) {D : Div X}
    (hD : IsPrincipal X D) : IsPrincipal Y (D.map φ) := by
  have hdY : topologicalKrullDim Y = (d + 1 : ℕ) := (topologicalKrullDim_homeomorph φ).symm.trans hdX
  let PY : AddSubgroup (Div Y) :=
    { carrier := {E | IsPrincipal Y E}
      zero_mem' := IsPrincipal.zero
      add_mem' := fun h h' => IsPrincipal.add h h'
      neg_mem' := fun h => IsPrincipal.neg h }
  have key : AddSubgroup.closure
      {E : Div X | ∃ S₁ S₂ : Set (CodimOne X), IsGenPair f S₁ S₂ ∧
        E = Div.ofSet S₁ - Div.ofSet S₂} ≤ PY.comap (Div.mapHom φ) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨S₁, S₂, hS, rfl⟩
    obtain ⟨c, hc, hcd⟩ := hφ
    have hP := linTop_of_isGenPair hX d hd1 hdX LX hLX S₁ S₂ hS
    have hP' := (linTop_map_iff φ (IsAlgTPencil f) (IsAlgTPencil g) (degree k f d LX)
      (degree l g d LY) (c : ℝ) (by exact_mod_cast hc)
      (isAlgTPencil_map_iff hX hY hd1 hdX φ hLX hLY ⟨c, hc, hcd⟩)
      (fun y => by exact_mod_cast hcd y) S₁ S₂).1 hP
    have := linEquiv_of_linTop hY d hd1 hdY LY hLY (codimOneEquiv φ '' S₁)
      (codimOneEquiv φ '' S₂) (hS.1.image _) (hS.2.1.image _)
      (Set.disjoint_image_iff (codimOneEquiv φ).injective |>.2 hS.2.2.1) hP'
    change IsPrincipal Y ((Div.ofSet S₁ - Div.ofSet S₂).map φ)
    rw [Div.map_sub_aux, Div.map_ofSet, Div.map_ofSet]
    exact this
  exact key (mem_closure_genPairs hX d hd1 hdX D hD)

end Transport

end KLOS

end
