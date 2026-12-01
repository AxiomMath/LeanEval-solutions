module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.DivisorAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.SerreChi
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Positivity
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Needs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Pos

set_option maxSynthPendingDepth 3

/-!
# Existence of `D_x ∈ |x ⊗ H^m|` with Hilbert polynomial independent of `x`

On a regular integral proper surface with ample `H`: for `m ≫ 0` and `L` numerically trivial,
`h²(L ⊗ H^m) = 0`, `h⁰(L ⊗ H^m) > 0`, a nonzero section is regular, and the zero scheme `D` of a
regular section has `χ(D, H^n|_D) = P(n)` with `P` depending only on `m`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Opposite MonoidalCategory

universe u

namespace KLOS.Descent.Lnt.G3

attribute [local instance] AlgebraicGeometry.isInvertible_update

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))

/-- A nonzero section of `M` forces `(A·M) ≥ 0` for `A` ample. -/
theorem intersect2_nonneg_of_section [IsProper g] [IsIntegral Y]
    (hdim : topologicalKrullDim Y = 2) (A M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    (hA : Scheme.Modules.IsAmple Y A)
    (s : Γ(M, ⊤)) (hs : s ≠ 0) : 0 ≤ intersect2 g hdim.le M A := by
  let t : M.sections := M.val.sectionsMk
    (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
      intro U V f
      show M.presheaf.map f (M.presheaf.map (homOfLE le_top).op s) =
        M.presheaf.map (homOfLE le_top).op s
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
  have heval : t.eval (op ⊤) = s := by
    show M.presheaf.map (𝟙 (op ⊤)) s = s
    simp
  have ht : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t :=
    isRegularSection_of_eval_top_ne_zero M t (by rwa [heval])
  have hC : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme Y M (t.eval (op ⊤))) :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y M t).mpr ht
  set Dv := zeroScheme Y M (t.eval (op ⊤)) with hDv
  haveI : Stacks.Divisors.IsEffectiveCartierDivisor Dv := hC
  have e : M ≅ Stacks.Divisors.invertibleSheaf' Dv :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection M t ht
  have hL : (Scheme.Modules.pullback (𝟙 Y)).obj M ≅ (Stacks.Divisors.invertibleSheaf Dv : Y.Modules) :=
    (Scheme.Modules.pullbackId Y).app M ≪≫ e
  have hd2 : topologicalKrullDim Y ≤ ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hdim]; norm_num
  have hle := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k g (𝟙 Y) 1
    hd2 Dv
  haveI iMA : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (![M, A] j) :=
    fun j => by fin_cases j <;> assumption
  have k1 := intersectionNumber_eq_of_isEffectiveCartierDivisor' k g (𝟙 Y) 1 hd2 ![M, A] Dv hL
  have r1 : intersect2 g hdim.le M A = intersectionNumber k g (𝟙 Y) (1 + 1) hd2 ![M, A] := rfl
  rw [r1, k1]
  rcases hle.lt_or_eq with hlt | heq
  · rw [intersectionNumber_eq_zero_of_topologicalKrullDim_lt k g _ 1 _ hlt _]
  · have hpos := intersectionNumber_pos k g (Dv.subschemeι ≫ 𝟙 Y) 1 (by exact_mod_cast heq)
      (fun t : Fin 1 => ![M, A] t.succ) (fun t => by fin_cases t; exact hA)
    exact hpos.le


theorem exists_ne_zero_section_of_hh_pos (M : Y.Modules) (h : 0 < HI.hh g M 0) :
    ∃ s : Γ(M, ⊤), s ≠ 0 := by
  have : Nontrivial (cohomologyOverField k g M 0) := by
    by_contra h'
    rw [not_nontrivial_iff_subsingleton] at h'
    have : Module.finrank k (cohomologyOverField k g M 0) = 0 :=
      Module.finrank_zero_of_subsingleton
    exact absurd h (by unfold HI.hh; omega)
  obtain ⟨a, ha⟩ := exists_ne (0 : cohomologyOverField k g M 0)
  refine ⟨(cohomologyOverFieldZeroIsoSections k g M).hom a, fun h0 => ha ?_⟩
  have h1 := (ConcreteCategory.injective_of_mono_of_preservesPullback
    (cohomologyOverFieldZeroIsoSections k g M).hom)
  exact h1 (h0.trans ((cohomologyOverFieldZeroIsoSections k g M).hom.hom.map_zero).symm)

theorem exists_regularSection_of_ne_zero [IsIntegral Y] (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    ∃ t : M.sections, IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t := by
  let t : M.sections := M.val.sectionsMk
    (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
      intro U V f
      show M.presheaf.map f (M.presheaf.map (homOfLE le_top).op s) =
        M.presheaf.map (homOfLE le_top).op s
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
  have heval : t.eval (op ⊤) = s := by
    show M.presheaf.map (𝟙 (op ⊤)) s = s
    simp
  exact ⟨t, isRegularSection_of_eval_top_ne_zero M t (by rwa [heval])⟩


section
variable [IsProper g] [IsIntegral Y] [IsNoetherian Y] (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2)
  (H : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 H]
  (hH : Scheme.Modules.IsAmple Y H)

include hreg hdim hH

theorem h2_eq_zero_aux :
    ∃ m₁ : ℕ, ∀ m ≥ m₁, ∀ (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L],
      Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf L inferInstance ∈
        numTrivSubgroup g hdim →
      HI.hh g (L.tensorObj (HodgeRR.tpow H m)) 2 = 0 := by
  haveI hωinv := HI.isInvertible_dualizingModule (g := g) hreg hdim
  have hd := hdim.le
  set ω := Stacks.Duality.dualizingModule g with hω
  set a := intersect2 g hd H H
  set b := intersect2 g hd H ω
  have ha : 0 < a := HodgeRR.intersect2_self_pos g hdim H hH
  refine ⟨b.toNat + 1, fun m hm L _ hL => ?_⟩
  by_contra hne
  have hL0 := numTriv_intersect2_zero g hdim L hL
  have hQH : intersect2 g hd (L.tensorObj (HodgeRR.tpow H m)) H = m * a := by
    simp only [HodgeRR.intersect2_tensor_left, HodgeRR.intersect2_tpow_left, hL0, a]
    ring
  set Q := L.tensorObj (HodgeRR.tpow H m) with hQ
  have h0 : 0 < HI.hh g (Stacks.Duality.tensorModule ω (Stacks.Duality.dualModule Q)) 0 := by
    rw [hh_dual_eq g hreg hdim Q 0 2 (by norm_num)]
    omega
  obtain ⟨s, hs⟩ := exists_ne_zero_section_of_hh_pos g _ h0
  have hnn := intersect2_nonneg_of_section g hdim H _ hH s hs
  have e1 : intersect2 g hd (Stacks.Duality.tensorModule ω (Stacks.Duality.dualModule Q)) H =
      b - m * a := by
    rw [HI.need_tensor_left, HI.need_dual_left, HodgeRR.intersect2_comm' g hd ω H, hQH]
    ring
  rw [e1] at hnn
  have : (b.toNat : ℤ) + 1 ≤ m := by exact_mod_cast hm
  have hb : b ≤ b.toNat := Int.self_le_toNat b
  nlinarith


theorem h0_pos_aux :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L],
      Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf L inferInstance ∈
        numTrivSubgroup g hdim →
      0 < HI.hh g (L.tensorObj (HodgeRR.tpow H m)) 0 := by
  haveI hωinv := HI.isInvertible_dualizingModule (g := g) hreg hdim
  have hd := hdim.le
  set ω := Stacks.Duality.dualizingModule g with hω
  set a := intersect2 g hd H H
  set b := intersect2 g hd H ω
  set c := HodgeRR.chiInv g (HodgeRR.unitMod Y)
  have ha : 0 < a := HodgeRR.intersect2_self_pos g hdim H hH
  obtain ⟨m₁, hm₁⟩ := h2_eq_zero_aux g hreg hdim H hH
  refine ⟨max m₁ ((|b| + 2 * |c| + 1).toNat), fun m hm L _ hL => ?_⟩
  have hmm₁ : m ≥ m₁ := le_trans (le_max_left _ _) hm
  have hmb : (|b| + 2 * |c| + 1 : ℤ) ≤ m := by
    have := le_trans (le_max_right _ _) hm
    have h2 := Int.self_le_toNat (|b| + 2 * |c| + 1)
    exact le_trans h2 (by exact_mod_cast this)
  have hL0 := numTriv_intersect2_zero g hdim L hL
  have hSD := fun (F : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 F] =>
    chiInv_serre g hreg hdim ω hω F
  have hK1 := chi_tensor_of_numTriv g hd L (HodgeRR.tpow H m) ω hSD hL0
  have hr := HodgeRR.rr_of_duality g hd (HodgeRR.tpow H m) ω hSD
  simp only [HodgeRR.intersect2_tpow_left, HodgeRR.intersect2_tpow_right] at hr
  have hsum := HodgeRR.chiInv_eq_sum g hd (L.tensorObj (HodgeRR.tpow H m))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  have h2 := hm₁ m hmm₁ L hL
  unfold HI.hh at h2
  rw [h2] at hsum
  have hpos : 0 < HI.hh g (L.tensorObj (HodgeRR.tpow H m)) 0 ∨ True := Or.inr trivial
  by_contra hn
  have h00 : Module.finrank k (cohomologyOverField k g (L.tensorObj (HodgeRR.tpow H m)) 0) = 0 := by
    unfold HI.hh at hn; omega
  rw [h00] at hsum
  have h1 := Nat.zero_le (Module.finrank k (cohomologyOverField k g (L.tensorObj (HodgeRR.tpow H m)) 1))
  have hm1 : (1 : ℤ) ≤ m := by
    have := abs_nonneg b; have := abs_nonneg c; linarith
  have habs1 := le_abs_self b
  have haa : a = intersect2 g hd H H := rfl
  have hbb : b = intersect2 g hd H ω := rfl
  rw [← haa, ← hbb] at hr
  have hm0 : (0 : ℤ) ≤ m := by linarith
  have hA : (m : ℤ) * m ≤ m * m * a := by nlinarith
  have hB : (m : ℤ) * b ≤ m * |b| := mul_le_mul_of_nonneg_left habs1 hm0
  have hC : (m : ℤ) * (2 * |c| + 1) ≤ m * (m - |b|) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  have hD : |c| ≤ m * |c| := by nlinarith [abs_nonneg c]
  have hE := neg_abs_le c
  have hF : (0 : ℤ) ≤ Module.finrank k (cohomologyOverField k g (L.tensorObj (HodgeRR.tpow H m)) 1) := by
    positivity
  push_cast at hsum
  nlinarith

end


section
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
variable [IsProper f] [IsIntegral X] [IsNoetherian X] (hreg : IsRegular X) (hdim : topologicalKrullDim X = 2)
  (H : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]

include hreg in
theorem hilbertPolynomial_aux (m : ℕ) :
    ∃ P : Polynomial ℚ, ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
      Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L inferInstance ∈
        numTrivSubgroup f hdim →
      ∀ s : (L.tensorObj (HodgeRR.tpow H m)).sections,
        IsRegularSection X.sheaf.obj X.ringCatSheaf.property s →
      ∀ n : ℤ, (chiRestrict (k := k) f (zeroScheme X (L.tensorObj (HodgeRR.tpow H m)) (s.eval (op ⊤))) (HodgeRR.tpow H n) : ℚ)
        = P.eval (n : ℚ) := by
  haveI hωinv := HI.isInvertible_dualizingModule (g := f) hreg hdim
  set ω := Stacks.Duality.dualizingModule f with hω
  have hSD := fun (F : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 F] =>
    chiInv_serre f hreg hdim ω hω F
  have hd := hdim.le
  set a := KLOS.intersect2 f hd H H
  set b := KLOS.intersect2 f hd H ω
  set c := HodgeRR.chiInv f (HodgeRR.unitMod X)
  refine ⟨(Polynomial.C (c : ℚ) + Polynomial.C ((a : ℚ) / 2) * Polynomial.X ^ 2 -
      Polynomial.C ((b : ℚ) / 2) * Polynomial.X) -
    (Polynomial.C (c : ℚ) + Polynomial.C ((a : ℚ) / 2) * (Polynomial.X - Polynomial.C (m : ℚ)) ^ 2 -
      Polynomial.C ((b : ℚ) / 2) * (Polynomial.X - Polynomial.C (m : ℚ))), ?_⟩
  intro L _ hL s hs n
  have hL0 := numTriv_intersect2_zero f hdim L hL
  have comm : ∀ E : X.Modules, [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E] →
      KLOS.intersect2 f hd E L = 0 := fun E _ => by
    rw [HodgeRR.intersect2_comm']; exact hL0 E
  have key := chiRestrict_tensor f (L.tensorObj (HodgeRR.tpow H m))
    ((HodgeRR.tpow H n).tensorObj (HodgeRR.tpow (L.tensorObj (HodgeRR.tpow H m)) (-1))) s hs
  have e := twistCancelIso (HodgeRR.tpow H n) (L.tensorObj (HodgeRR.tpow H m))
  have hNH : KLOS.intersect2 f hd (L.tensorObj (HodgeRR.tpow H m)) H = m * a := by
    simp only [HodgeRR.intersect2_tensor_left, HodgeRR.intersect2_tpow_left, hL0, a]
    ring
  have hHN : KLOS.intersect2 f hd H (L.tensorObj (HodgeRR.tpow H m)) = m * a := by
    rw [HodgeRR.intersect2_comm' f hd H (L.tensorObj (HodgeRR.tpow H m))]; exact hNH
  have hNN : KLOS.intersect2 f hd (L.tensorObj (HodgeRR.tpow H m)) (L.tensorObj (HodgeRR.tpow H m)) = m * (m * a) := by
    simp only [HodgeRR.intersect2_tensor_left, HodgeRR.intersect2_tensor_right,
      HodgeRR.intersect2_tpow_left, HodgeRR.intersect2_tpow_right, hL0, comm, a]
    ring
  have hNω : KLOS.intersect2 f hd (L.tensorObj (HodgeRR.tpow H m)) ω = m * b := by
    simp only [HodgeRR.intersect2_tensor_left, HodgeRR.intersect2_tpow_left, hL0, b]
    ring
  set N := L.tensorObj (HodgeRR.tpow H m) with hN
  rw [chiRestrict_congr f _ e, HodgeRR.chiInv_congr f e] at key
  rw [key]
  have r1 := HodgeRR.rr_of_duality f hd (HodgeRR.tpow H n) ω hSD
  have r2 := HodgeRR.rr_of_duality f hd ((HodgeRR.tpow H n).tensorObj (HodgeRR.tpow N (-1))) ω hSD
  simp only [HodgeRR.intersect2_tensor_left, HodgeRR.intersect2_tensor_right,
    HodgeRR.intersect2_tpow_left, HodgeRR.intersect2_tpow_right, hL0, comm] at r1 r2
  rw [hNH, hHN, hNN, hNω] at r2
  have ha : a = KLOS.intersect2 f hd H H := rfl
  have hb : b = KLOS.intersect2 f hd H ω := rfl
  rw [← ha, ← hb] at r1 r2
  have hZ : 2 * (HodgeRR.chiInv f (HodgeRR.tpow H n) -
      HodgeRR.chiInv f ((HodgeRR.tpow H n).tensorObj (HodgeRR.tpow N (-1)))) =
      n * n * a - n * b - ((n - m) * (n - m) * a - (n - m) * b) := by
    linarith
  have hZ' := congrArg (Int.cast : ℤ → ℚ) hZ
  push_cast at hZ'
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  push_cast
  linarith

end

end KLOS.Descent.Lnt.G3
end
