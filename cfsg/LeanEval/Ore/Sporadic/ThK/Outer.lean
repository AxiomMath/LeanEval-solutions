module

public import CFSG.Certificates.Kernel.ThCent.OuterModel
public import CFSG.Sporadic.Th.KernelCentOuter
import CFSG.Certificates.Kernel.Th.Spec.Dce
import CFSG.Certificates.Kernel.Th.Spec.DceHsw

public section

namespace CFSG.LeanEval.Ore.ThK

open CFSG.KC.Th CFSG.KC.Th.DceS CFSG.KC.Th.Spec.Dce CFSG.Certificates.DceTw CFSG.KC.Th.Spec.DceStr
  CFSG.Certificates.LCE CFSG.KC.Loop CFSG.KC.Th.Gen CFSG.KC.ThCent CFSG.KC

section Model

variable {G : Type*} [Group G] (xg : ℕ → G)
  (hrel : ∀ k < 39, bval xg (LceS.wWord (Hsw.sel k)) (LceS.wLen (Hsw.sel k)) = 1)
  (hgen : Subgroup.closure (xg '' {g | g < 8}) = ⊤)

include hrel hgen in
theorem outer_class_inv (D : DceStructData) (h : dceStructChk D = true)
    (hG : Nat.card G = 90745943887872000) {CJ : ℕ → ℕ} {B MU o r : ℕ} {w : List ℕ}
    (hsh : sharedOK D.ThB_LT B D.ThA_CB CJ D.ThB_om = true) (hmu : muOK MU D.ThB_LT = true)
    (hw14 : ∀ c ∈ w, c < 14) (hr : ordRank o r (wordM D.ThB_LT w) = true)
    (hj : jv2 MU (wordM D.ThB_LT w) = true) :
    ∃ _ : wval xg w ∈ Subgroup.closure (xg '' {g | g < 7}),
      ∀ g ∈ Subgroup.closure (xg '' {g | g < 7}), ∀ w' : List ℕ, (∀ c ∈ w', c < 14) →
        g * wval xg w * g⁻¹ = wval xg w' → jv2 MU (wordM D.ThB_LT w') = true := by
  classical
  obtain ⟨φ, v, hφinj, hφN, hNφ, hlet, hLgen, hv0, hcov, hstab, hInT, hex, -, -, -, -, -⟩ :=
    struct_model xg hrel hgen D h hG
  have hinvL := letInvOK_spec (Gen.andB_right (Gen.andB_left hsh))
  have hcls := classOK_spec (Gen.andB_right (Gen.andB_right hsh)) (by norm_num)
  have hword : ∀ u : List ℕ, (∀ c ∈ u, c < 14) →
      InM (Mgrp D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL) (wordM D.ThB_LT u) ∧
        rc φ (wordM D.ThB_LT u) = wval xg u := by
    intro u
    induction u with
    | nil =>
      intro _
      exact ⟨InM_one, by rw [show wordM D.ThB_LT [] = ident24 from rfl, rc_one]; rfl⟩
    | cons c u ih =>
      intro hu
      obtain ⟨h1, h2⟩ := ih fun c' hc' => hu c' (List.mem_cons_of_mem _ hc')
      have hc := hlet c (hu c List.mem_cons_self)
      have e : wordM D.ThB_LT (c :: u) = mul24 (let24 D.ThB_LT c) (wordM D.ThB_LT u) := rfl
      rw [e, wval_cons, ← h2, ← hc.2]
      exact ⟨InM_mul hc.1 h1, rc_mul φ hc.1 h1⟩
  obtain ⟨hT, hrcT⟩ := hword w hw14
  have ht : wval xg w ∈ Subgroup.closure (xg '' {g | g < 7}) := by
    rw [← hrcT]
    exact hφN _
  have hletInv : ∀ c < 14, toMat (let24 D.ThB_LT c) * toMat (let24 D.ThB_LT (c ^^^ 1)) = 1 := by
    intro c hc
    rw [← toMat_mul24, hinvL c hc, toMat_ident24]
  have hgen1 : ∀ g < 7,
      (((Lgen D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL g)⁻¹ : Mat24ˣ) : Mat24) =
        toMat (let24 D.ThB_LT (2 * g ^^^ 1)) := by
    intro g hg
    have h1 := hletInv (2 * g) (by omega)
    rw [← hLgen g hg] at h1
    have h2 := Units.inv_mul (Lgen D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL g)
    calc (((Lgen D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL g)⁻¹ : Mat24ˣ) : Mat24)
        = (((Lgen D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL g)⁻¹ : Mat24ˣ) : Mat24) *
          (((Lgen D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL g : Mat24ˣ) : Mat24) *
            toMat (let24 D.ThB_LT (2 * g ^^^ 1))) := by rw [h1, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hx1 : ∀ g < 7, (2 * g ^^^ 1) = 2 * g + 1 := by decide
  have hLi : ∀ g < 7,
      (((Lgen D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL g)⁻¹ : Mat24ˣ) : Mat24) =
        toMat (let24 D.ThB_LT (2 * g + 1)) := fun g hg => by rw [hgen1 g hg, hx1 g hg]
  have hconjM : ∀ {A : ℕ}, InM (Mgrp D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL) A →
      ∀ g ∈ Subgroup.closure (xg '' {g | g < 7}), g * wval xg w * g⁻¹ = rc φ A →
        ∃ m : Mgrp D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL,
          toMat A = ((m : Mat24ˣ) : Mat24) * toMat (wordM D.ThB_LT w) *
            (((m⁻¹ : Mgrp D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL) : Mat24ˣ) : Mat24) := by
    intro A hA g hg e
    obtain ⟨m, rfl⟩ := hNφ g hg
    rw [← hrcT] at e
    have e2 : mEl _ A = m * mEl _ (wordM D.ThB_LT w) * m⁻¹ := by
      apply hφinj
      rw [map_mul, map_mul, map_inv]
      exact e.symm
    have e3 := congrArg (fun y : Mgrp D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL =>
      ((y : Mat24ˣ) : Mat24)) e2
    simp only [Subgroup.coe_mul, Units.val_mul, mEl_val hA, mEl_val hT] at e3
    exact ⟨m, e3⟩
  have hQ : ∀ {A : ℕ} (m : Mgrp D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL),
      toMat A = ((m : Mat24ˣ) : Mat24) * toMat (wordM D.ThB_LT w) *
        (((m⁻¹ : Mgrp D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL) : Mat24ˣ) : Mat24) →
      jv2 MU A = true := by
    intro A m hA
    exact jv2_conj (Lu := Lgen D.ThB_LT D.ThB_LI D.ThB_TL D.ThB_VL D.ThB_NL) hmu rfl hLgen hLi m hA hj
  refine ⟨ht, ?_⟩
  intro g hg w' hw' e
  obtain ⟨h1, h2⟩ := hword w' hw'
  obtain ⟨m, hm⟩ := hconjM h1 g hg (e.trans h2.symm)
  exact hQ m hm


end Model

end CFSG.LeanEval.Ore.ThK

namespace CFSG.Sporadic.Th.Kernel

open CFSG.Sporadic.Bridge CFSG.Sporadic.Th CFSG.KC.Th CFSG.KC.ThCent CFSG.KC.Th.Spec.DceStr
  CFSG.KC.Th.Spec.Dce CFSG.KC.Th.Gen CFSG.KC.Th.Spec TauCeti Pointwise

theorem outer_inv_P [Finite P] (hP : Nat.card P = thOrder)
    (D : DceStructData) (hD : dceStructChk D = true) {CJ : ℕ → ℕ} {B MU o r : ℕ} {w : List ℕ}
    (hsh : sharedOK D.ThB_LT B D.ThA_CB CJ D.ThB_om = true) (hmu : muOK MU D.ThB_LT = true)
    (hw14 : ∀ c ∈ w, c < 14) (hr : ordRank o r (wordM D.ThB_LT w) = true)
    (hj : jv2 MU (wordM D.ThB_LT w) = true) :
    ∃ ht : wval gen w ∈ K,
      ∀ g ∈ K, ∀ w' : List ℕ, (∀ c ∈ w', c < 14) →
        g * wval gen w * g⁻¹ = wval gen w' → jv2 MU (wordM D.ThB_LT w') = true := by
  obtain ⟨h1, h2, h3⟩ := hsw_th
  have hrel := CFSG.KC.Th.Spec.Dce.hsw_rel_of_pres _ h1 h2 h3
  have hgen := CFSG.KC.Th.Spec.Dce.presGen_closure _ h1
  have hG : Nat.card P = 90745943887872000 := hP
  have key := CFSG.LeanEval.Ore.ThK.outer_class_inv gen hrel hgen D hD hG hsh hmu hw14 hr hj
  rw [← K_eq] at key
  exact key

end CFSG.Sporadic.Th.Kernel

end
