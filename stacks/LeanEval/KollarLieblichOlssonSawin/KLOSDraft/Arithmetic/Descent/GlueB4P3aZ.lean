module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3aSec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3aGlue

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3a: local units give a trivialisation of a pullback
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

variable {Y Z : Scheme.{u}} (f : Z ⟶ Y) (L : Y.Modules)

theorem preimage_inf_le {A B : Y.Opens} : f ⁻¹ᵁ A ⊓ f ⁻¹ᵁ B ≤ f ⁻¹ᵁ (A ⊓ B) :=
  fun _ hx => ⟨hx.1, hx.2⟩

/-- On the overlap, the pulled-back sections differ by the pulled-back transition function. -/
theorem pbSec_inf {ι : Type*} (V : ι → Y.Opens) (a : ∀ i, Γ(L, V i)) (cc : ∀ i j, Γ(Y, V i ⊓ V j))
    (hcc : ∀ i j, L.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (a i) =
      cc i j • L.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (a j)) (i j : ι) :
    pbSec f L (f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j) (inf_le_left : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V i) (a i) =
        (f.appLE (V i ⊓ V j) (f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j) (preimage_inf_le f)).hom (cc i j) •
          pbSec f L (f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j) (inf_le_right : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V j)
            (a j) := by
  have hle := preimage_inf_le f (A := V i) (B := V j)
  have h1 := pbSec_res_source f L (inf_le_left : V i ⊓ V j ≤ V i) hle (a i)
  have h2 := pbSec_res_source f L (inf_le_right : V i ⊓ V j ≤ V j) hle (a j)
  refine h1.symm.trans ?_
  rw [hcc i j, pbSec_smul f L hle (cc i j)]
  exact congrArg _ h2

/-- **Local units give a trivialisation of the pullback.** -/
theorem nonempty_iso_unit_pullback_of_local_units
    [IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L]
    {ι : Type*} (V : ι → Y.Opens) (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : (⨆ i, V i) = ⊤)
    (a : ∀ i, Γ(L, V i)) (ha : ∀ i, Function.Bijective fun c : Γ(Y, V i) => c • a i)
    (cc : ∀ i j, Γ(Y, V i ⊓ V j))
    (hcc : ∀ i j, L.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (a i) =
      cc i j • L.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (a j))
    (u v : ∀ i, Γ(Z, f ⁻¹ᵁ V i)) (huv : ∀ i, u i * v i = 1)
    (hu : ∀ i j, Z.presheaf.map (homOfLE (inf_le_left : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V i)).op
        (u i) * (f.appLE (V i ⊓ V j) (f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j) (preimage_inf_le f)).hom (cc i j) =
      Z.presheaf.map (homOfLE (inf_le_right : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V j)).op (u j)) :
    Nonempty ((Scheme.Modules.pullback f).obj L ≅
      SheafOfModules.unit (structureSheafRing Z.toRingedSpace)) := by
  refine nonempty_iso_unit_of_local_sections (Z := Z)
    ((Scheme.Modules.pullback f).obj L) (fun i => f ⁻¹ᵁ V i) ?_
    (fun i => u i • pbSec f L (f ⁻¹ᵁ V i) le_rfl (a i)) ?_ ?_
  · refine top_le_iff.1 fun z _ => ?_
    have hz : f z ∈ ⨆ i, V i := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hz
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  · intro i j
    have hle := preimage_inf_le f (A := V i) (B := V j)
    have hl : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V i := inf_le_left
    have hr : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V j := inf_le_right
    have e1 : ∀ k (h : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V k),
        ((Scheme.Modules.pullback f).obj L).val.map (homOfLE h).op
          (u k • pbSec f L (f ⁻¹ᵁ V k) le_rfl (a k)) =
        (Z.presheaf.map (homOfLE h).op (u k)) • pbSec f L _ h (a k) := by
      intro k h
      refine (modules_map_smul ((Scheme.Modules.pullback f).obj L) h _ _).trans ?_
      congr 1
      exact pbSec_res f L le_rfl h (a k)
    have e2 := pbSec_inf f L V a cc hcc i j
    refine (e1 i hl).trans ((congrArg _ e2).trans ?_)
    refine Eq.trans ?_ (e1 j hr).symm
    rw [← mul_smul, hu i j]
  · intro i A hA hAle
    have hres : ((Scheme.Modules.pullback f).obj L).val.map (homOfLE hAle).op
        (u i • pbSec f L (f ⁻¹ᵁ V i) le_rfl (a i)) =
        (Z.presheaf.map (homOfLE hAle).op (u i)) • pbSec f L A hAle (a i) := by
      refine (modules_map_smul ((Scheme.Modules.pullback f).obj L) hAle _ _).trans ?_
      congr 1
      exact pbSec_res f L le_rfl hAle (a i)
    have hunit : Function.Bijective fun c : Γ(Z, A) => c * Z.presheaf.map (homOfLE hAle).op (u i) :=
      bijective_mul_right_of_mul_eq_one _ (Z.presheaf.map (homOfLE hAle).op (v i))
        (by rw [← map_mul, huv i, map_one])
    have hT := bijective_smul_pullbackSection f L (hVaff i) hA hAle (a i) (ha i)
    refine Eq.mpr (congrArg Function.Bijective ?_) (hT.comp hunit)
    funext c
    simp only [Function.comp_apply, mul_smul]
    exact congrArg (fun x => c • x) hres

/-- **Extraction of local units from a trivialisation.** -/
theorem exists_local_units_of_iso_unit_pullback
    [IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L]
    (e : Nonempty ((Scheme.Modules.pullback f).obj L ≅
      SheafOfModules.unit (structureSheafRing Z.toRingedSpace)))
    {ι : Type*} (V : ι → Y.Opens) (hVaff : ∀ i, IsAffineOpen (V i))
    (hWaff : ∀ i, IsAffineOpen (f ⁻¹ᵁ V i))
    (a : ∀ i, Γ(L, V i)) (ha : ∀ i, Function.Bijective fun c : Γ(Y, V i) => c • a i)
    (cc : ∀ i j, Γ(Y, V i ⊓ V j))
    (hcc : ∀ i j, L.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (a i) =
      cc i j • L.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (a j)) :
    ∃ u v : ∀ i, Γ(Z, f ⁻¹ᵁ V i), (∀ i, u i * v i = 1) ∧
    ∀ i j, Z.presheaf.map (homOfLE (inf_le_left : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V i)).op
        (u i) * (f.appLE (V i ⊓ V j) (f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j) (preimage_inf_le f)).hom (cc i j) =
      Z.presheaf.map (homOfLE (inf_le_right : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V j)).op (u j) := by
  obtain ⟨e⟩ := e
  obtain ⟨s, hs⟩ := exists_bijective_smul_of_iso_unit
    (L := (Scheme.Modules.pullback f).obj L) e
  have hT : ∀ i, Function.Bijective fun c : Γ(Z, f ⁻¹ᵁ V i) =>
      c • pbSec f L (f ⁻¹ᵁ V i) le_rfl (a i) := fun i =>
    bijective_smul_pullbackSection f L (hVaff i) (hWaff i) le_rfl (a i) (ha i)
  have hunits : ∀ i, ∃ w : (Γ(Z, f ⁻¹ᵁ V i))ˣ, (w : Γ(Z, f ⁻¹ᵁ V i)) •
      pbSec f L (f ⁻¹ᵁ V i) le_rfl (a i) = s.eval (op (f ⁻¹ᵁ V i)) := fun i =>
    exists_units_smul_eq (X := Z.toRingedSpace) ((Scheme.Modules.pullback f).obj L)
      (f ⁻¹ᵁ V i) _ _ (hT i) (hs _)
  choose w hw using hunits
  refine ⟨fun i => (w i : Γ(Z, f ⁻¹ᵁ V i)), fun i => ((w i)⁻¹ : (Γ(Z, f ⁻¹ᵁ V i))ˣ),
    fun i => (w i).mul_inv, fun i j => ?_⟩
  have hl : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V i := inf_le_left
  have hr : f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j ≤ f ⁻¹ᵁ V j := inf_le_right
  set A := f ⁻¹ᵁ V i ⊓ f ⁻¹ᵁ V j with hA
  set ri := Z.presheaf.map (homOfLE hl).op (w i : Γ(Z, f ⁻¹ᵁ V i)) with hri
  set rj := Z.presheaf.map (homOfLE hr).op (w j : Γ(Z, f ⁻¹ᵁ V j)) with hrj
  set rvj := Z.presheaf.map (homOfLE hr).op (((w j)⁻¹ : (Γ(Z, f ⁻¹ᵁ V j))ˣ) :
    Γ(Z, f ⁻¹ᵁ V j)) with hrvj
  set ac := (f.appLE (V i ⊓ V j) A (preimage_inf_le f)).hom (cc i j) with hac
  set G : Γ((Scheme.Modules.pullback f).obj L, A) := s.eval (op A) with hG
  set q := pbSec f L A hr (a j) with hq
  have hgen : ∀ (k : ι) (h : A ≤ f ⁻¹ᵁ V k),
      s.eval (op A) = Z.presheaf.map (homOfLE h).op (w k : Γ(Z, f ⁻¹ᵁ V k)) •
        pbSec f L A h (a k) := by
    intro k h
    have h1 : ((Scheme.Modules.pullback f).obj L).val.map (homOfLE h).op
        (s.eval (op (f ⁻¹ᵁ V k))) = s.eval (op A) :=
      PresheafOfModules.sections_property s (homOfLE h).op
    rw [← h1, ← hw k]
    refine (modules_map_smul ((Scheme.Modules.pullback f).obj L) h _ _).trans ?_
    congr 1
    exact pbSec_res f L le_rfl h (a k)
  have hGi : G = ri • (ac • q) := by
    rw [hG, hgen i hl, ← pbSec_inf f L V a cc hcc i j]
  have hGj : G = rj • q := hgen j hr
  have hmul : rj * rvj = 1 := by
    rw [hrj, hrvj, ← map_mul]
    simp
  have hq : q = rvj • G := by
    rw [hGj, ← mul_smul, mul_comm, hmul, one_smul]
  have h1 : (ri * ac * rvj) • G = (1 : Γ(Z, A)) • G := by
    rw [one_smul, mul_smul, ← hq, mul_smul, ← hGi]
  have h2 := (hs (op A)).1 h1
  calc ri * ac = ri * ac * (rvj * rj) := by rw [mul_comm rvj rj, hmul, mul_one]
    _ = (ri * ac * rvj) * rj := by ring
    _ = rj := by rw [h2, one_mul]

end KLOS.Descent.Glue

end
