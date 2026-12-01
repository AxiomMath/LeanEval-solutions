module

public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula
public import StacksFrontier.AlgebraicGeometry.AmpleThickeningAscent.LocalGenerator

set_option maxSynthPendingDepth 3

/-!
# Degree-zero Čech lemmas for the Künneth formula (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TensorProduct TopologicalSpace
open Stacks.CechKunneth

namespace KLOS.MordellWeil.Height.Asm.Kun

universe u

section Z0

variable {k : Type u} [Field k] {L₁ L₂ : Type u} [CompleteLattice L₁] [CompleteLattice L₂]
  {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  (U : ι₁ → L₁) (V : ι₂ → L₂)
  (P : L₁ᵒᵖ ⥤ ModuleCat.{u} k) (Q : L₂ᵒᵖ ⥤ ModuleCat.{u} k)

/-- Every Čech class of degree `0` of the external product is the product of a tensor of classes
of degree `0`. -/
theorem exists_HcupT_zero (z : Cochain (extTensor P Q) (prodCover U V) 0)
    (hz : d (extTensor P Q) (prodCover U V) 0 z = 0) :
    ∃ w : H P U 0 ⊗[k] H Q V 0,
      Hmk (extTensor P Q) (prodCover U V) z hz = HcupT (zero_add 0) w := by
  obtain ⟨x, hx⟩ := (bijective_kunnethMap U V P Q 0).2 (Hmk _ _ z hz)
  refine ⟨x ⟨(0, 0), rfl⟩, ?_⟩
  rw [← hx, kunnethMap_apply]
  refine (Finset.sum_eq_single (⟨(0, 0), rfl⟩ : Idx 0) (fun pq _ hne => ?_) (fun h => ?_)).trans rfl
  · exact absurd (Subtype.ext (Prod.ext (by have := pq.2; simp at this ⊢; omega)
      (by have := pq.2; simp at this ⊢; omega))) hne
  · exact absurd (Finset.mem_univ _) h

end Z0


section Glue0

variable {X : Scheme.{u}} (F : X.Modules)

/-- Two successive restrictions compose. -/
theorem pm_pm {A B C : X.Opens} (h1 : B ≤ A) (h2 : C ≤ B) (h3 : C ≤ A) (s : Γ(F, A)) :
    F.presheaf.map (homOfLE h2).op (F.presheaf.map (homOfLE h1).op s) =
      F.presheaf.map (homOfLE h3).op s := by
  rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
  rfl

variable {k : Type u} [CommRing k] (φ : k →+* Γ(X, ⊤)) {I : Type u} (U : I → X.Opens)

/-- The Čech `0`-cochain of restrictions of a global section. -/
def glue0 (σ : (sectionsK X φ F).obj (op ⊤)) : Cochain (sectionsK X φ F) U 0 :=
  fun s => res (sectionsK X φ F) (le_top : inter U s ≤ ⊤) σ

theorem d_glue0 (σ : (sectionsK X φ F).obj (op ⊤)) : d (sectionsK X φ F) U 0 (glue0 F φ U σ) = 0 := by
  funext s
  rw [d_apply, Fin.sum_univ_two]
  simp only [glue0]
  rw [res_res, res_res]
  simp

theorem glue0_add (σ τ : (sectionsK X φ F).obj (op ⊤)) :
    glue0 F φ U (σ + τ) = glue0 F φ U σ + glue0 F φ U τ := by
  funext s
  exact map_add (res (sectionsK X φ F) (le_top : inter U s ≤ ⊤)) _ _

theorem glue0_zero : glue0 F φ U (0 : (sectionsK X φ F).obj (op ⊤)) = 0 := by
  funext s
  exact map_zero (res (sectionsK X φ F) (le_top : inter U s ≤ ⊤))


theorem res_sectionsK {V W : X.Opens} (h : W ≤ V) (x : (sectionsK X φ F).obj (op V)) :
    res (sectionsK X φ F) h x = F.presheaf.map (homOfLE h).op x := rfl

/-- Every `t : Fin 1 → I` is constant. -/
theorem fin_one_const (t : Fin 1 → I) : ∃ i, t = fun _ => i :=
  ⟨t 0, funext fun j => by rw [Subsingleton.elim j 0]⟩

theorem le_inter_const (i : I) : U i ≤ inter U (fun _ : Fin 1 => i) :=
  le_iInf fun _ => le_rfl

theorem inter_const_le (i : I) : inter U (fun _ : Fin 1 => i) ≤ U i :=
  iInf_le (fun _ : Fin 1 => U i) 0

/-- A `0`-cochain restricted to the member of the cover. -/
def cochain0 (c : Cochain (sectionsK X φ F) U 0) (i : I) : Γ(F, U i) :=
  res (sectionsK X φ F) (le_inter_const U i) (c fun _ => i)

theorem res_const (c : Cochain (sectionsK X φ F) U 0) (t : Fin 1 → I) {W : X.Opens}
    (hW : W ≤ inter U t) (hW' : W ≤ U (t 0)) :
    res (sectionsK X φ F) hW (c t) = res (sectionsK X φ F) hW' (cochain0 F φ U c (t 0)) := by
  obtain ⟨i, rfl⟩ := fin_one_const t
  exact (res_res (sectionsK X φ F) (le_inter_const U i) hW' _).symm

theorem alt_sum_two {M : Type*} [AddCommGroup M] (a b : M)
    (h : (-1 : ℤ) ^ ((0 : Fin 2) : ℕ) • a + (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) • b = 0) : a = b := by
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h
  exact sub_eq_zero.1 (by simpa [sub_eq_add_neg] using h)

theorem cochain0_compat (c : Cochain (sectionsK X φ F) U 0)
    (hc : d (sectionsK X φ F) U 0 c = 0) (i j : I) :
    F.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (cochain0 F φ U c i) =
      F.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (cochain0 F φ U c j) := by
  have h := congrFun hc ![i, j]
  rw [d_apply, Fin.sum_univ_two] at h
  rw [res_const F φ U c _ _ (iInf_le (fun m => U (![i, j] m)) 1),
    res_const F φ U c _ _ (iInf_le (fun m => U (![i, j] m)) 0)] at h
  have hW : U i ⊓ U j ≤ inter U ![i, j] :=
    le_iInf fun m => by fin_cases m <;> simp
  change (-1 : ℤ) ^ ((0 : Fin 2) : ℕ) • res (sectionsK X φ F)
      (iInf_le (fun m => U (![i, j] m)) 1) (cochain0 F φ U c j) +
    (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) • res (sectionsK X φ F)
      (iInf_le (fun m => U (![i, j] m)) 0) (cochain0 F φ U c i) = _ at h
  have h2 := alt_sum_two _ _ h
  have h3 := congrArg (res (sectionsK X φ F) hW) h2
  have e1 := res_res (sectionsK X φ F) (iInf_le (fun m => U (![i, j] m)) 1) hW
    (cochain0 F φ U c j)
  have e2 := res_res (sectionsK X φ F) (iInf_le (fun m => U (![i, j] m)) 0) hW
    (cochain0 F φ U c i)
  exact e2.symm.trans (h3.symm.trans e1)



/-- A Čech `0`-cocycle of a covering is the family of restrictions of a global section. -/
theorem exists_glue0 (hU : ⊤ = ⨆ i, U i) (c : Cochain (sectionsK X φ F) U 0)
    (hc : d (sectionsK X φ F) U 0 c = 0) :
    ∃ σ : (sectionsK X φ F).obj (op ⊤), glue0 F φ U σ = c := by
  obtain ⟨σ, hσ⟩ := Stacks.AmpleThickeningAscent.modules_exists_gluing F U ⊤
    (fun i => homOfLE le_top) hU.le (cochain0 F φ U c) (cochain0_compat F φ U c hc)
  refine ⟨σ, funext fun s => ?_⟩
  obtain ⟨i, rfl⟩ := fin_one_const s
  refine Stacks.AmpleThickeningAscent.modules_eq_of_locally_eq F (fun _ : Unit => U i)
    (inter U fun _ : Fin 1 => i) (fun _ => homOfLE (le_inter_const U i)) ?_ _ _ fun _ => ?_
  · exact fun x hx => Opens.mem_iSup.2 ⟨(), inter_const_le U i hx⟩
  · have := hσ i
    change F.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op σ = cochain0 F φ U c i at this
    exact (pm_pm F (le_top : inter U (fun _ : Fin 1 => i) ≤ ⊤) (le_inter_const U i) le_top σ).trans
      this

/-- A global section is determined by its restrictions to a covering. -/
theorem glue0_injective (hU : ⊤ = ⨆ i, U i) {σ τ : (sectionsK X φ F).obj (op ⊤)}
    (h : glue0 F φ U σ = glue0 F φ U τ) : σ = τ := by
  refine Stacks.AmpleThickeningAscent.modules_eq_of_locally_eq F U ⊤
    (fun i => homOfLE le_top) hU.le σ τ fun i => ?_
  have := congrFun h (fun _ : Fin 1 => i)
  have h2 := congrArg (res (sectionsK X φ F) (le_inter_const U i)) this
  have e1 := res_res (sectionsK X φ F) (le_top : inter U (fun _ : Fin 1 => i) ≤ ⊤)
    (le_inter_const U i) σ
  have e2 := res_res (sectionsK X φ F) (le_top : inter U (fun _ : Fin 1 => i) ≤ ⊤)
    (le_inter_const U i) τ
  exact e1.symm.trans (h2.trans e2)

end Glue0

end KLOS.MordellWeil.Height.Asm.Kun
end
