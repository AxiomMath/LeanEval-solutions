module

public import LeanEval.Ore.Sporadic.J4D.Gen
public import LeanEval.Ore.Sporadic.J4.Loc.EgWord
public import CFSG.Sporadic.J4
public import Certificates.Kernel.J4Count.StarsBase

/-!
# J4-2: words in the letters of `Hj`, their `M24`-images as lists of images

* `lp ℓ : Perm (Fin 24)` the `M24`-image of the letter `XJ ℓ` (`tauOf`);
* `tl σ` the list of images, `pmul` the product of image lists, `tl (σ * τ) = pmul (tl σ) (tl τ)`;
* `pw w` the image list of `w` (a product of the letter lists `Ltab`), `tl (starHom (wordProd xJ w)) = pw w`.
-/

public section

namespace CFSG.LeanEval.Ore.J4Two

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.QuasithinUnique.Vol2Native.L239.J4Pairs
  CertificateChecks.KernelJ4Count.Stars

/-- list of images of a permutation of `Fin 24` -/
@[expose] def tl (σ : Equiv.Perm (Fin 24)) : List Nat :=
  (List.range 24).map fun i => if h : i < 24 then (σ ⟨i, h⟩).val else 0

/-- product of image lists: `(f * g)[i] = f[g[i]]` -/
@[expose] def pmul (f g : List Nat) : List Nat := g.map fun x => f.getD x 0

/-- identity image list -/
@[expose] def idl : List Nat := List.range 24

theorem tl_getD (σ : Equiv.Perm (Fin 24)) (i : Fin 24) : (tl σ).getD i.val 0 = (σ i).val := by
  simp [tl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2]

theorem tl_mul (σ τ : Equiv.Perm (Fin 24)) : tl (σ * τ) = pmul (tl σ) (tl τ) := by
  unfold pmul
  conv_rhs => unfold tl
  simp only [List.map_map]
  unfold tl
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < 24 := List.mem_range.1 hi
  simp only [Function.comp, dif_pos hi', Equiv.Perm.mul_apply]
  have := tl_getD σ (τ ⟨i, hi'⟩)
  simpa using this.symm

theorem tl_one : tl (1 : Equiv.Perm (Fin 24)) = idl := by
  unfold tl idl
  rw [← List.map_id (List.range 24)]
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < 24 := List.mem_range.1 hi
  simp [hi']

theorem tl_injective : Function.Injective tl := by
  intro σ τ h
  ext i
  have := congrArg (fun l => l[i.val]?) h
  simpa [tl, List.getElem?_map, List.getElem?_range i.2, i.2] using this


/-- the `M24`-image of the letter `XJ ℓ` -/
@[expose] noncomputable def lp (ℓ : ℤ) : Equiv.Perm (Fin 24) :=
  if 0 < ℓ then tauOf (ℓ.toNat - 1) else (tauOf ((-ℓ).toNat - 1))⁻¹

/-- image lists of the six letters -/
@[expose] def Ltab (ℓ : ℤ) : List Nat :=
  if ℓ = 1 then [9, 4, 18, 12, 13, 20, 1, 6, 5, 8, 21, 19, 11, 10, 23, 3, 16, 0, 22, 2, 14, 15, 17, 7] else
  if ℓ = 2 then [15, 14, 23, 20, 18, 17, 22, 21, 5, 4, 16, 7, 8, 10, 19, 6, 2, 13, 0, 12, 11, 9, 3, 1] else
  if ℓ = 3 then [19, 9, 12, 10, 7, 17, 2, 5, 4, 16, 23, 15, 22, 18, 1, 21, 13, 14, 0, 6, 8, 11, 3, 20] else
  if ℓ = -1 then [17, 6, 19, 15, 1, 8, 7, 23, 9, 0, 13, 12, 3, 4, 20, 21, 16, 22, 2, 11, 5, 10, 18, 14] else
  if ℓ = -2 then [18, 23, 16, 22, 9, 8, 15, 11, 12, 21, 13, 20, 19, 17, 1, 0, 10, 5, 4, 14, 3, 7, 6, 2] else
  if ℓ = -3 then [18, 14, 6, 22, 8, 7, 19, 4, 20, 1, 3, 21, 2, 16, 17, 11, 9, 5, 13, 0, 23, 15, 12, 10] else
  idl

theorem tl_lp : ∀ ℓ ∈ letters, tl (lp ℓ) = Ltab ℓ := by
  intro ℓ hℓ
  simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- the image list of a word (product of the letter lists) -/
@[expose] def pw (w : List ℤ) : List Nat := w.foldr (fun ℓ acc => pmul (Ltab ℓ) acc) idl

theorem XJ_mem_Hj {ℓ : ℤ} (hℓ : ℓ ∈ letters) : XJ ℓ ∈ Hj := by
  simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [XJ_one]; exact xJ_mem (by norm_num)
  · rw [XJ_two]; exact xJ_mem (by norm_num)
  · rw [XJ_three]; exact xJ_mem (by norm_num)
  · rw [XJ_neg_one]; exact Hj.inv_mem (xJ_mem (by norm_num))
  · rw [XJ_neg_two]; exact Hj.inv_mem (xJ_mem (by norm_num))
  · rw [XJ_neg_three]; exact Hj.inv_mem (xJ_mem (by norm_num))

theorem wordProd_mem_Hj {w : List ℤ} (hw : ∀ ℓ ∈ w, ℓ ∈ letters) : wordProd xJ w ∈ Hj := by
  rw [wordProd_xJ]
  induction w with
  | nil => exact Hj.one_mem
  | cons ℓ w ih =>
    rw [List.map_cons, List.prod_cons]
    exact Hj.mul_mem (XJ_mem_Hj (hw ℓ (List.mem_cons_self ..)))
      (ih fun ℓ' h => hw ℓ' (List.mem_cons_of_mem _ h))

theorem starHom_XJ {ℓ : ℤ} (hℓ : ℓ ∈ letters) : starHom ⟨XJ ℓ, XJ_mem_Hj hℓ⟩ = lp ℓ := by
  simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  have h0 : starHom ⟨xJ 0, xJ_mem (by norm_num)⟩ = tauOf 0 := starHom_xJ (by norm_num)
  have h1 : starHom ⟨xJ 1, xJ_mem (by norm_num)⟩ = tauOf 1 := starHom_xJ (by norm_num)
  have h2 : starHom ⟨xJ 2, xJ_mem (by norm_num)⟩ = tauOf 2 := starHom_xJ (by norm_num)
  rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [XJ_one, lp]; simpa using h0
  · simp only [XJ_two, lp]; simpa using h1
  · simp only [XJ_three, lp]; simpa using h2
  · rw [show (⟨XJ (-1), XJ_mem_Hj (by simp [letters])⟩ : Hj) = (⟨xJ 0, xJ_mem (by norm_num)⟩ : Hj)⁻¹ from
      Subtype.ext (by simp [XJ_neg_one]), map_inv, h0]; simp [lp]
  · rw [show (⟨XJ (-2), XJ_mem_Hj (by simp [letters])⟩ : Hj) = (⟨xJ 1, xJ_mem (by norm_num)⟩ : Hj)⁻¹ from
      Subtype.ext (by simp [XJ_neg_two]), map_inv, h1]; simp [lp]
  · rw [show (⟨XJ (-3), XJ_mem_Hj (by simp [letters])⟩ : Hj) = (⟨xJ 2, xJ_mem (by norm_num)⟩ : Hj)⁻¹ from
      Subtype.ext (by simp [XJ_neg_three]), map_inv, h2]; simp [lp]

theorem starHom_word : ∀ (w : List ℤ) (hw : ∀ ℓ ∈ w, ℓ ∈ letters),
    tl (starHom ⟨wordProd xJ w, wordProd_mem_Hj hw⟩) = pw w := by
  intro w
  induction w with
  | nil =>
    intro hw
    simp only [pw, List.foldr_nil]
    have : (⟨wordProd xJ [], wordProd_mem_Hj hw⟩ : Hj) = 1 := Subtype.ext (by simp [wordProd_xJ])
    rw [this, map_one, tl_one]
  | cons ℓ w ih =>
    intro hw
    have hℓ := hw ℓ (List.mem_cons_self ..)
    have hw' : ∀ ℓ' ∈ w, ℓ' ∈ letters := fun ℓ' h => hw ℓ' (List.mem_cons_of_mem _ h)
    have e : (⟨wordProd xJ (ℓ :: w), wordProd_mem_Hj hw⟩ : Hj) =
        ⟨XJ ℓ, XJ_mem_Hj hℓ⟩ * ⟨wordProd xJ w, wordProd_mem_Hj hw'⟩ :=
      Subtype.ext (by simp [wordProd_xJ])
    rw [e, map_mul, tl_mul, starHom_XJ hℓ, tl_lp ℓ hℓ, ih hw']
    simp only [pw, List.foldr_cons]

end CFSG.LeanEval.Ore.J4Two
