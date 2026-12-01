module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.CartierRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Kleiman

set_option maxSynthPendingDepth 3

/-!
# Bertini curves (leaves `exists_curve`, `exists_curve_pencil` of the Hodge cluster)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- `T_j = ⋂_{i < j} Z(s_i)`. -/
def Tj {L : X.Modules} {d : ℕ} (s : Fin d → Γ(L, ⊤)) (j : ℕ) : Set X :=
  ⋂ (i : Fin d) (_ : i.val < j), zeroSupp L (s i)

theorem Tj_zero {L : X.Modules} {d : ℕ} (s : Fin d → Γ(L, ⊤)) : Tj s 0 = Set.univ := by
  simp [Tj]

theorem dim_closure_le_of_subset {w : X} {T : Set X} (h : closure ({w} : Set X) ⊆ T) :
    (height w : WithBot ℕ∞) ≤ topologicalKrullDim T := by
  rw [← topologicalKrullDim_closure_singleton_eq_height]
  exact (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

theorem dim_integralComponentAt_eq {w : X} {r : ℕ} (hw : height w = r) :
    topologicalKrullDim (Stacks.Chow.integralComponentAt w).subscheme = (r : WithBot ℕ∞) := by
  rw [KLOS.topologicalKrullDim_integralComponentAt, hw]; rfl

open KLOS.P648.Step in
/-- The intersection number `(M · L^{e} · closure {w})` of the integral closed subscheme of
dimension `e + 1` with generic point `w` (junk `0` if `dim ≠ e + 1`). -/
def cutNum (M L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (w : X) (e : ℕ) : ℤ :=
  if h : height w = ((e + 1 : ℕ) : ℕ∞) then
    intersectionNumber k f (Stacks.Chow.integralComponentAt w).subschemeι (e + 1)
      (dim_integralComponentAt_eq h).le
      (Fin.cons (α := fun _ => X.Modules) M (fun _ : Fin e => L))
  else 0

open KLOS.P648.Step in
/-- The base case of the cutting induction: a one-dimensional integral closed subscheme contained
in `closure {c}` is `closure {c}`, and its intersection number is `cycleDegree`. -/
theorem cut_base (M L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (c w : X) (hc : height c = 1)
    (hw : height w = ((0 + 1 : ℕ) : ℕ∞)) (hsub : closure ({w} : Set X) ⊆ closure {c}) :
    cutNum f M L w 0 = cycleDegree k f M c := by
  have hcw : c ⤳ w := specializes_iff_mem_closure.2 (hsub (subset_closure rfl))
  have hwc : w = c := by
    by_contra hne
    have hlt : w < c := lt_of_le_not_ge (show w ≤ c from hcw)
      (fun h => hne (hcw.antisymm (show w ⤳ c from h)).eq.symm)
    have h1 : height w < height c := by
      have hfin : height w < ⊤ := by rw [hw]; exact ENat.coe_lt_top _
      exact Order.height_strictMono hlt hfin
    rw [hc, hw] at h1
    exact absurd h1 (by simp)
  subst hwc
  have hts : (height w).toNat = 0 + 1 := by rw [hw]; rfl
  unfold cutNum
  rw [dif_pos hw]
  rw [KLOS.cycleDegree_eq_intersectionNumber (k := k) M w (0 + 1) hts (dim_integralComponentAt_eq hw).le]
  exact intersectionNumber_eq_of_forall_iso k f _ _ _ _ _ (fun q => ⟨eqToIso (by
    have : q = 0 := Fin.ext (by have := q.2; omega)
    subst this; simp)⟩)

/-- Facts about a `r`-dimensional integral component of the support of a module. -/
theorem dimComponent_facts {F : X.Modules} {r : ℕ} (W : DimIntegralSubscheme F r) :
    height W.genericPt = (r : ℕ∞) ∧ Stacks.Chow.integralComponentAt W.genericPt = W.1 ∧
      ((W.1.support : Set X) = closure {W.genericPt}) := by
  have hW := W.2.1
  have hgen : W.genericPt = Stacks.Chow.genericPointOf W.1 hW := rfl
  have hdimF : topologicalKrullDim W.1.subscheme = (r : WithBot ℕ∞) := W.2.2.2
  have e : Stacks.Chow.integralComponentAt W.genericPt = W.1 := by
    rw [hgen]; exact Stacks.Chow.integralComponentAt_genericPointOf W.1 hW
  refine ⟨?_, e, ?_⟩
  · have := KLOS.topologicalKrullDim_integralComponentAt W.genericPt
    rw [e, hdimF] at this
    exact_mod_cast this.symm
  · rw [hgen]; exact Stacks.Chow.support_eq_closure_genericPointOf W.1 hW

open KLOS.P648.Step in
/-- **The cutting step**: for `w` of dimension `e + 2` and a section `t` of `L` not vanishing at
`w`, the intersection number of `closure {w}` with `(M, L, …, L)` is a nonnegative combination of
those of the `(e+1)`-dimensional integral components `closure {w' l}` of `closure {w} ∩ Z(t)`
(Stacks 0BEU for the effective Cartier divisor `t|_Z`, then 0BES). -/
theorem cut_step (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (t : Γ(L, ⊤)) (e : ℕ) (w : X) (hw : height w = ((e + 2 : ℕ) : ℕ∞)) (hwt : w ∉ zeroSupp L t) :
    ∃ (Λ : Type u) (_ : Finite Λ) (m : Λ → ℤ) (w' : Λ → X), (∀ l, 0 ≤ m l) ∧
      (∀ l, height (w' l) = ((e + 1 : ℕ) : ℕ∞) ∧
        closure ({w' l} : Set X) ⊆ closure {w} ∩ zeroSupp L t) ∧
      ∀ (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M],
        cutNum f M L w (e + 1) = ∑ᶠ l, m l * cutNum f M L (w' l) e := by
  obtain ⟨Dv, hDv, ⟨hiso⟩, hrange⟩ := exists_effectiveCartier_of_section L t w hwt
  haveI := hDv
  have hdimZ : topologicalKrullDim (Stacks.Chow.integralComponentAt w).subscheme = ((e + 2 : ℕ) : WithBot ℕ∞) :=
    dim_integralComponentAt_eq hw
  have hdD : topologicalKrullDim Dv.subscheme ≤ ((e + 1 : ℕ) : WithBot ℕ∞) :=
    AlgebraicGeometry.topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper
      k f (Stacks.Chow.integralComponentAt w).subschemeι (e + 1) hdimZ.le Dv
  haveI : IsClosedImmersion (Dv.subschemeι ≫ (Stacks.Chow.integralComponentAt w).subschemeι) := inferInstance
  have hdD2 : topologicalKrullDim Dv.subscheme ≤ ((e + 1 : ℕ) : WithBot ℕ∞) := hdD
  -- the first step: cut by `t`
  have step1 : ∀ (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M],
      intersectionNumber k f (Stacks.Chow.integralComponentAt w).subschemeι (e + 2) hdimZ.le
          (Fin.cons (α := fun _ => X.Modules) M (fun _ : Fin (e + 1) => L)) =
        intersectionNumber k f (Dv.subschemeι ≫ (Stacks.Chow.integralComponentAt w).subschemeι) (e + 1) hdD2
          (Fin.cons (α := fun _ => X.Modules) M (fun _ : Fin e => L)) := by
    intro M _
    let F : Fin (e + 2) → X.Modules := Fin.cons (α := fun _ => X.Modules) M (fun _ : Fin (e + 1) => L)
    let F' : Fin (e + 2) → X.Modules := Fin.cons (α := fun _ => X.Modules) L
      (Fin.cons (α := fun _ => X.Modules) M (fun _ : Fin e => L))
    have eq1 : ∀ j : Fin (e + 2), F j = F' (Equiv.swap 0 1 j) := by
      intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [F, F']
      · refine Fin.cases ?_ (fun j'' => ?_) j'
        · simp [F, F']
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun h => Fin.succ_ne_zero j'' (Fin.succ_injective _ (by simpa using h)))]
          simp [F, F']
    have hF' : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F' j) := by
      intro j
      exact finCons_inv' L _ j
    have hperm := intersectionNumber_comp_perm k f (Stacks.Chow.integralComponentAt w).subschemeι (e + 2)
      hdimZ.le F' (Equiv.swap 0 1)
    have h1 : intersectionNumber k f (Stacks.Chow.integralComponentAt w).subschemeι (e + 2) hdimZ.le F =
        intersectionNumber k f (Stacks.Chow.integralComponentAt w).subschemeι (e + 2) hdimZ.le F' := by
      refine Eq.trans ?_ hperm
      exact intersectionNumber_eq_of_forall_iso k f _ _ _ _ _ (fun j => ⟨eqToIso (eq1 j)⟩)
    have hiso' : (Scheme.Modules.pullback (Stacks.Chow.integralComponentAt w).subschemeι).obj (F' 0) ≅
        (Stacks.Divisors.invertibleSheaf Dv : (Stacks.Chow.integralComponentAt w).subscheme.Modules) := by
      simpa [F'] using hiso
    have h2 := intersectionNumber_eq_of_isEffectiveCartierDivisor' k f
      (Stacks.Chow.integralComponentAt w).subschemeι (e + 1) hdimZ.le F' Dv hiso'
    refine h1.trans (h2.trans ?_)
    exact intersectionNumber_eq_of_forall_iso k f _ _ _ _ _ (fun j => ⟨eqToIso (by simp [F'])⟩)
  -- the components of the divisor
  let i0 : Dv.subscheme ⟶ X := Dv.subschemeι ≫ (Stacks.Chow.integralComponentAt w).subschemeι
  have hfin := finite_dimIntegralSubscheme k f i0 (e + 1) hdD2
  refine ⟨DimIntegralSubscheme ((Scheme.Modules.pushforward i0).obj
      (Stacks.Ample.unitModule Dv.subscheme)) (e + 1), hfin,
    fun W => Stacks.Chow.sheafMultiplicity ((Scheme.Modules.pushforward i0).obj
      (Stacks.Ample.unitModule Dv.subscheme)) W.genericPt,
    fun W => W.genericPt, ?_, ?_, ?_⟩
  · intro W
    unfold Stacks.Chow.sheafMultiplicity
    exact Int.natCast_nonneg _
  · intro W
    obtain ⟨hh, he, hsupp⟩ := dimComponent_facts W
    refine ⟨hh, ?_⟩
    have h1 : closure ({W.genericPt} : Set X) ⊆ Set.range i0.base := by
      rw [← hsupp, ← Stacks.Chow.supp_pushforwardStructureSheaf i0]
      exact W.2.2.1
    rw [hrange] at h1
    exact h1
  · intro M _
    have hw' : height w = ((e + 1 + 1 : ℕ) : ℕ∞) := hw
    unfold cutNum
    rw [dif_pos hw']
    rw [step1 M]
    rw [intersectionNumber_eq_sum_dimComponents k f i0 (e + 1) hdD2]
    refine finsum_congr fun W => ?_
    congr 1
    obtain ⟨hh, he, hsupp⟩ := dimComponent_facts W
    rw [dif_pos hh]
    exact (intersectionNumber_congr_ideal (k := k) (f := f) he.symm (e + 1) W.topologicalKrullDim_le
      (dim_integralComponentAt_eq hh).le _)

/-- **The cutting induction.**  If the sections `s_0, …, s_{d-1}` of `L` cut properly
(`dim T_j ≤ d + 1 - j`) and `T_d = closure {c}` for a curve point `c`, then every
`(e+1)`-dimensional integral `closure {w} ⊆ T_{d-e}` has `cutNum M w e = μ_w · deg_M(c)` with
`μ_w ≥ 0` independent of `M`. -/
theorem cut_induction (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {d : ℕ} (s : Fin d → Γ(L, ⊤)) (c : X) (hc : height c = 1) (hTd : Tj s d = closure {c})
    (hdim : ∀ j, j ≤ d → topologicalKrullDim (Tj s j) ≤ ((d + 1 - j : ℕ) : WithBot ℕ∞)) :
    ∀ (e j : ℕ), j + e = d → ∀ w : X, height w = ((e + 1 : ℕ) : ℕ∞) → closure ({w} : Set X) ⊆ Tj s j →
      ∃ μ : ℤ, 0 ≤ μ ∧ ∀ (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M],
        cutNum f M L w e = μ * cycleDegree k f M c := by
  intro e
  induction e with
  | zero =>
    intro j hj w hw hsub
    have hjd : j = d := by omega
    subst hjd
    refine ⟨1, zero_le_one, fun M _ => ?_⟩
    rw [one_mul]
    exact cut_base f M L c w hc hw (hTd ▸ hsub)
  | succ e ih =>
    intro j hj w hw hsub
    have hjd : j < d := by omega
    set t := s ⟨j, hjd⟩ with ht
    have hwt : w ∉ zeroSupp L t := by
      intro hmem
      have hcl : closure ({w} : Set X) ⊆ zeroSupp L t :=
        closure_minimal (Set.singleton_subset_iff.2 hmem)
          (Stacks.Chow.zeroSchemeOfSection X L t).support.isClosed
      have hsub' : closure ({w} : Set X) ⊆ Tj s (j + 1) := by
        intro x hx
        simp only [Tj, Set.mem_iInter]
        intro i hi
        by_cases hij : i.val < j
        · have := hsub hx
          simp only [Tj, Set.mem_iInter] at this
          exact this i hij
        · have : i = ⟨j, hjd⟩ := Fin.ext (by show i.val = j; omega)
          rw [this]; exact hcl hx
      have h1 := dim_closure_le_of_subset hsub'
      have h2 := hdim (j + 1) (by omega)
      have h3 : (height w : WithBot ℕ∞) ≤ ((e + 1 : ℕ) : WithBot ℕ∞) := by
        refine h1.trans (h2.trans ?_)
        have : d + 1 - (j + 1) = e + 1 := by omega
        rw [this]
      rw [hw] at h3
      have h4 : ((e + 1 + 1 : ℕ) : ℕ∞) ≤ ((e + 1 : ℕ) : ℕ∞) := by exact_mod_cast h3
      have : e + 1 + 1 ≤ e + 1 := by exact_mod_cast h4
      omega
    obtain ⟨Λ, hΛ, m, w', hm0, hw', hform⟩ := cut_step f L t e w hw hwt
    have hsubs : ∀ l, closure ({w' l} : Set X) ⊆ Tj s (j + 1) := by
      intro l x hx
      have := (hw' l).2 hx
      simp only [Tj, Set.mem_iInter]
      intro i hi
      by_cases hij : i.val < j
      · have := hsub this.1
        simp only [Tj, Set.mem_iInter] at this
        exact this i hij
      · have : i = ⟨j, hjd⟩ := Fin.ext (by show i.val = j; omega)
        rw [this]; exact (hw' l).2 hx |>.2
    have hIH := fun l => ih (j + 1) (by omega) (w' l) (hw' l).1 (hsubs l)
    choose μ' hμ0 hμ using hIH
    haveI := hΛ
    refine ⟨∑ᶠ l, m l * μ' l, finsum_nonneg fun l => mul_nonneg (hm0 l) (hμ0 l), fun M _ => ?_⟩
    rw [hform M, finsum_mul]
    refine finsum_congr fun l => ?_
    rw [hμ l M, mul_assoc]

theorem height_genericPoint {d : ℕ} (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    height (genericPoint X) = ((d + 1 : ℕ) : ℕ∞) := by
  have h1 : closure ({genericPoint X} : Set X) = Set.univ := by
    simpa using (genericPoint_spec X).def
  have h2 := topologicalKrullDim_closure_singleton_eq_height (genericPoint X)
  rw [h1] at h2
  have h3 : topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X :=
    IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph
  rw [h3, hdX] at h2
  exact_mod_cast h2.symm

/-- The intersection number over `X` itself, in terms of `cutNum` at the generic point. -/
theorem cutNum_generic (M L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] {d : ℕ}
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    cutNum f M L (genericPoint X) d =
      intersectionNumber k f (𝟙 X) (d + 1) hdX.le
        (Fin.cons (α := fun _ => X.Modules) M (fun _ : Fin d => L)) := by
  unfold cutNum
  rw [dif_pos (height_genericPoint hdX)]
  have hrange : Set.range (Stacks.Chow.integralComponentAt (genericPoint X)).subschemeι.base =
      Set.univ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
    simpa using (genericPoint_spec X).def
  haveI : Surjective (Stacks.Chow.integralComponentAt (genericPoint X)).subschemeι :=
    ⟨fun x => by
      have : x ∈ Set.range (Stacks.Chow.integralComponentAt (genericPoint X)).subschemeι.base := by
        rw [hrange]; trivial
      exact this⟩
  haveI : IsIso (Stacks.Chow.integralComponentAt (genericPoint X)).subschemeι :=
    isIso_of_isClosedImmersion_of_surjective _
  have hX' : topologicalKrullDim X ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := hdX.le
  have := AlgebraicGeometry.intersectionNumber_eq_intersectionNumber_id k f
    (Stacks.Chow.integralComponentAt (genericPoint X)).subschemeι (d + 1)
    (dim_integralComponentAt_eq (height_genericPoint hdX)).le hX'
    (Fin.cons (α := fun _ => X.Modules) M (fun _ : Fin d => L))
  exact this

open Stacks.SheafOfModules.Invertible (tensorPower) in
/-- Replacing a slot `A` by `L ≅ A^{⊗m}` multiplies the intersection number by `m`. -/
theorem inum_slot {n : ℕ} (hn : topologicalKrullDim X ≤ n) (Ls : Fin n → Inv X) (j : Fin n)
    (A L : Inv X) (m : ℕ) (hA : Ls j = A)
    (hL : Nonempty (L.1 ≅ tensorPower X.presheaf X.ringCatSheaf.2 A.1 (m : ℤ))) :
    inum f n hn (Function.update Ls j L) = m * inum f n hn Ls := by
  subst hA
  haveI : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (Ls q).1 := fun q => (Ls q).2
  obtain ⟨e⟩ := hL
  have hupd := intersectionNumber_update_tensorPower k f (𝟙 X) n hn (fun q => (Ls q).1) j m
  unfold inum
  rw [← hupd]
  haveI : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Function.update (fun q => (Ls q).1)  j
        (tensorPower X.presheaf X.ringCatSheaf.2 (Ls j).1 (m : ℤ)) q) :=
    isInvertible_update _ j _
  refine intersectionNumber_eq_of_forall_iso k f _ n hn _ _ (fun q => ?_)
  by_cases hq : q = j
  · subst hq
    have h1 := Function.update_self q (tensorPower X.presheaf X.ringCatSheaf.2 (Ls q).1 (m : ℤ))
      (fun q => (Ls q).1)
    have h2 := Function.update_self q L Ls
    exact ⟨eqToIso (congrArg Subtype.val h2) ≪≫ e ≪≫ eqToIso h1.symm⟩
  · have h1 := Function.update_of_ne hq (tensorPower X.presheaf X.ringCatSheaf.2 (Ls j).1 (m : ℤ))
      (fun q => (Ls q).1)
    have h2 := Function.update_of_ne hq L Ls
    exact ⟨eqToIso (congrArg Subtype.val h2) ≪≫ eqToIso h1.symm⟩

open Stacks.SheafOfModules.Invertible (tensorPower) in
/-- `(L^d · M)` for `L ≅ A^{⊗m}` is `m^d (A^d · M)`. -/
theorem inum_scale {d : ℕ} (hn : topologicalKrullDim X ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    (A L M : Inv X) (m : ℕ)
    (hL : Nonempty (L.1 ≅ tensorPower X.presheaf X.ringCatSheaf.2 A.1 (m : ℤ))) :
    inum f (d + 1) hn (fun j => if j.val < d then L else M) =
      (m : ℤ) ^ d * inum f (d + 1) hn (fam A M (d + 1) d) := by
  let G : ℕ → Fin (d + 1) → Inv X := fun r j => if j.val < r then A else if j.val < d then L else M
  have key : ∀ r, r ≤ d → inum f (d + 1) hn (G 0) = (m : ℤ) ^ r * inum f (d + 1) hn (G r) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hrd : r < d + 1 := by omega
      have hG : G r = Function.update (G (r + 1)) ⟨r, hrd⟩ L := by
        funext j
        by_cases hj : j = ⟨r, hrd⟩
        · subst hj
          rw [Function.update_self]
          simp [G]; omega
        · rw [Function.update_of_ne hj]
          have hjr : j.val ≠ r := fun h => hj (Fin.ext h)
          simp only [G]
          by_cases h1 : j.val < r
          · simp [h1, show j.val < r + 1 by omega]
          · simp [h1, show ¬ j.val < r + 1 by omega]
      have hA : G (r + 1) ⟨r, hrd⟩ = A := by simp [G]
      have := inum_slot f hn (G (r + 1)) ⟨r, hrd⟩ A L m hA hL
      rw [← hG] at this
      rw [ih (by omega), this, pow_succ]
      ring
  have h := key d le_rfl
  have e0 : G 0 = fun j => if j.val < d then L else M := by funext j; simp [G]
  have ed : G d = fam A M (d + 1) d := by funext j; simp only [G, fam]; split_ifs <;> rfl
  rw [← e0, h, ed]

/-- Moving `M` from the first to the last slot (symmetry of the intersection number). -/
theorem inum_cons_eq {d : ℕ} (hn : topologicalKrullDim X ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    (L M : Inv X) :
    intersectionNumber k f (𝟙 X) (d + 1) hn
        (Fin.cons (α := fun _ => X.Modules) M.1 (fun _ : Fin d => L.1)) =
      inum f (d + 1) hn (fun j => if j.val < d then L else M) := by
  let F : Fin (d + 1) → X.Modules := Fin.cons (α := fun _ => X.Modules) M.1 (fun _ : Fin d => L.1)
  haveI : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F j) := fun j =>
    KLOS.P648.Step.finCons_inv' M.1 (fun _ : Fin d => L.1) j
  have hperm := intersectionNumber_comp_perm k f (𝟙 X) (d + 1) hn F (finRotate (d + 1))
  unfold inum
  haveI : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (F (finRotate (d + 1) j)) := fun j => inferInstance
  refine hperm.symm.trans ?_
  refine intersectionNumber_eq_of_forall_iso k f _ _ _ _ _ (fun j => ⟨eqToIso ?_⟩)
  by_cases hj : j.val < d
  · have hne : j ≠ Fin.last d := fun h => by rw [h] at hj; simp at hj
    have : finRotate (d + 1) j = Fin.succ ⟨j.val, hj⟩ :=
      Fin.ext (by rw [coe_finRotate_of_ne_last hne]; simp)
    simp only [this, hj, if_true, F, Fin.cons_succ]
  · have : j = Fin.last d := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
    subst this
    simp [F, finRotate_last]

open Stacks.SheafOfModules.Invertible (tensorPower) in
/-- **From a properly cutting tuple to the degree formula.** -/
theorem curve_of_good_tuple {d : ℕ} (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞))
    (A : Inv X) (hA : Scheme.Modules.IsAmple X A.1) (m : ℕ) (L : Inv X)
    (hL : Nonempty (L.1 ≅ tensorPower X.presheaf X.ringCatSheaf.2 A.1 (m : ℤ)))
    (hm : 1 ≤ m) (s : Fin d → Γ(L.1, ⊤)) (c : X) (hc : height c = 1)
    (hTd : Tj s d = closure {c})
    (hdim : ∀ j, j ≤ d → topologicalKrullDim (Tj s j) ≤ ((d + 1 - j : ℕ) : WithBot ℕ∞)) :
    ∃ N μ : ℕ, 0 < N ∧ 0 < μ ∧
      ∀ M : Inv X, (μ : ℤ) * cdeg f M c = N * inum f (d + 1) hdX.le (fam A M (d + 1) d) := by
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L.1 := L.2
  obtain ⟨μ0, hμ0, hμ⟩ := cut_induction f L.1 s c hc hTd hdim d 0 (by omega) (genericPoint X)
    (height_genericPoint hdX) (by rw [Tj_zero]; exact Set.subset_univ _)
  have hform : ∀ M : Inv X, μ0 * cdeg f M c =
      (m : ℤ) ^ d * inum f (d + 1) hdX.le (fam A M (d + 1) d) := by
    intro M
    haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M.1 := M.2
    have h1 := hμ M.1
    rw [cutNum_generic f M.1 L.1 hdX, inum_cons_eq f hdX.le L M] at h1
    rw [inum_scale f hdX.le A L M m hL] at h1
    exact h1.symm
  have hpos : (0 : ℤ) < inum f (d + 1) hdX.le (fam A A (d + 1) d) := by
    haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A.1 := A.2
    have h1 := AlgebraicGeometry.intersectionNumber_pos k f (𝟙 X) (d + 1) hdX
      (fun _ : Fin (d + 1) => A.1) (fun _ => hA)
    unfold inum
    refine lt_of_lt_of_eq h1 ?_
    exact intersectionNumber_eq_of_forall_iso k f _ _ _ _ _ (fun j => ⟨eqToIso (by simp [fam])⟩)
  have hAc := hform A
  have hrhs : (0 : ℤ) < (m : ℤ) ^ d * inum f (d + 1) hdX.le (fam A A (d + 1) d) :=
    mul_pos (pow_pos (by exact_mod_cast hm) d) hpos
  have hμpos : 0 < μ0 := by
    rcases hμ0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hAc
      rw [← hAc] at hrhs
      exact absurd hrhs (lt_irrefl _)
  have hcast : ((μ0.toNat : ℕ) : ℤ) = μ0 := Int.toNat_of_nonneg hμ0
  refine ⟨m ^ d, μ0.toNat, pow_pos hm d, by omega, fun M => ?_⟩
  rw [hcast]
  push_cast
  exact hform M

end KLOS.P648.Hodge

end
