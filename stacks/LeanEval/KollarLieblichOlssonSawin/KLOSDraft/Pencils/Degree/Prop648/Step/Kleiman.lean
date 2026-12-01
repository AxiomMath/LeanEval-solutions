module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Curves
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.AmpleTwist
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ComponentsVanishing

set_option maxSynthPendingDepth 3

/-!
# Numerically proportional invertible sheaves have proportional intersection numbers

(Kleiman; Lazarsfeld 1.4.) If `a·deg_M = b·deg_L` on all integral curves then
`a·(M·P_1⋯P_s·Z) = b·(L·P_1⋯P_s·Z)` for all invertible `P_j` and all closed subschemes `Z` of
dimension `≤ s+1`.  First for ample `P_j` by induction on `s`, cutting `Z` by an effective Cartier
divisor in `A_1^n` (Stacks 0BEU), then for arbitrary `P_j` by writing `P ⊗ H^n` ample.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open Stacks.SheafOfModules.Invertible (tensorPower)
open Order
open KLOS.P648.AmpleTwist (tens)

universe u

namespace KLOS.P648.Step

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

instance finCons_inv' (M : X.Modules) {s : ℕ} (P : Fin s → X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (P q)] (t : Fin (s + 1)) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Fin.cons (α := fun _ => X.Modules) M P t) :=
  isInvertible_finCons M P t

/-- The cutting step: for an integral `Z` of dimension `s + 2` and ample `P`, replace the first
ample slot by an effective Cartier divisor. -/
theorem integral_step (a b : ℕ) (M L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : ℕ)
    (IH : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
      (hdim : topologicalKrullDim Z ≤ ((s + 1 : ℕ) : WithBot ℕ∞)) (P : Fin s → X.Modules)
      [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (P j)],
      (∀ j, Scheme.Modules.IsAmple X (P j)) →
      (a : ℤ) * intersectionNumber k f i (s + 1) hdim (Fin.cons (α := fun _ => X.Modules) M P) =
        b * intersectionNumber k f i (s + 1) hdim (Fin.cons (α := fun _ => X.Modules) L P))
    {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (hdimZ : topologicalKrullDim Z = ((s + 2 : ℕ) : WithBot ℕ∞)) (P : Fin (s + 1) → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (P j)]
    (hP : ∀ j, Scheme.Modules.IsAmple X (P j)) :
    (a : ℤ) * intersectionNumber k f i (s + 2) hdimZ.le (Fin.cons (α := fun _ => X.Modules) M P) =
      b * intersectionNumber k f i (s + 2) hdimZ.le (Fin.cons (α := fun _ => X.Modules) L P) := by
  have hposdim : 0 < topologicalKrullDim Z := by
    rw [hdimZ]; exact_mod_cast Nat.succ_pos _
  have hMample : Scheme.Modules.IsAmple Z ((Scheme.Modules.pullback i).obj (P 0)) :=
    Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple _ _
      (Stacks.AmplePullbackCovering.isAmple_modulePullback_of_immersion_or_isEmbedding
        i (P 0)
        (Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X (P 0) (hP 0))
        (Or.inl ⟨inferInstance, inferInstance⟩))
  obtain ⟨n, D, hn, hDcartier, hDne, ⟨e⟩⟩ :=
    exists_effectiveCartierDivisor_tensorPower_of_isAmple k (i ≫ f) hposdim
      ((Scheme.Modules.pullback i).obj (P 0)) hMample
  have hDdim : topologicalKrullDim D.subscheme = ((s + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k (i ≫ f) D hDcartier hdimZ
  have : Stacks.Divisors.IsEffectiveCartierDivisor D := hDcartier
  -- the two families
  let Pt : Fin s → X.Modules := fun t => P t.succ
  have hPt : ∀ j, Scheme.Modules.IsAmple X (Pt j) := fun j => hP j.succ
  have : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (Pt j) := fun j => inferInstance
  -- generic argument, for `E ∈ {M, L}`
  have key : ∀ (E : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E],
      (n : ℤ) * intersectionNumber k f i (s + 2) hdimZ.le (Fin.cons (α := fun _ => X.Modules) E P) =
        intersectionNumber k f (D.subschemeι ≫ i) (s + 1) hDdim.le
          (Fin.cons (α := fun _ => X.Modules) E Pt) := by
    intro E _
    let F : Fin (s + 2) → X.Modules := Fin.cons (α := fun _ => X.Modules) E P
    let σ : Equiv.Perm (Fin (s + 2)) := Equiv.swap 0 1
    let G : Fin (s + 2) → X.Modules := fun j => F (σ j)
    have : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (G j) := fun j => inferInstance
    have hperm : intersectionNumber k f i (s + 2) hdimZ.le G =
        intersectionNumber k f i (s + 2) hdimZ.le F :=
      intersectionNumber_comp_perm k f i (s + 2) hdimZ.le F σ
    have hG0 : G 0 = P 0 := rfl
    obtain ⟨N, hN⟩ : ∃ N : Fin (s + 2) → X.Modules,
        N = Function.update G 0 (tensorPower X.presheaf X.ringCatSheaf.2 (G 0) (n : ℤ)) := ⟨_, rfl⟩
    have hNinst : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (N q) := by
      intro q; rw [hN]; exact isInvertible_update G 0 _ q
    have hNsucc : (fun t : Fin (s + 1) => N t.succ) =
        Fin.cons (α := fun _ => X.Modules) E Pt := by
      funext t
      refine (congrFun hN t.succ).trans ((Function.update_of_ne (Fin.succ_ne_zero t) _ G).trans ?_)
      refine Fin.cases ?_ (fun q => ?_) t
      · simp [G, F, σ]
      · simp [G, F, σ, Pt]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun h => Fin.succ_ne_zero q (Fin.succ_injective _ (by simpa using h)))]
        simp
    have hN0 : N 0 = tensorPower X.presheaf X.ringCatSheaf.2 (P 0) (n : ℤ) := by
      exact (congrFun hN 0).trans (Function.update_self (0 : Fin (s + 2)) _ G)
    have hNiso : (Scheme.Modules.pullback i).obj (N 0) ≅
        (Stacks.Divisors.invertibleSheaf D : Z.Modules) :=
      eqToIso (congrArg (Scheme.Modules.pullback i).obj hN0) ≪≫
        Scheme.Modules.pullbackTensorPowerIso i (P 0) n ≪≫ e
    haveI := hNinst
    have hBEU := intersectionNumber_eq_of_isEffectiveCartierDivisor k f i (s + 1)
      hdimZ.le N D hDdim.le hNiso
    have hmul := intersectionNumber_update_tensorPower k f i (s + 2) hdimZ.le G 0 n
    haveI hUpd : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
        (Function.update G 0 (tensorPower X.presheaf X.ringCatSheaf.2 (G 0) (n : ℤ)) q) :=
      isInvertible_update G 0 _
    have h1 : intersectionNumber k f i (s + 2) hdimZ.le N =
        intersectionNumber k f i (s + 2) hdimZ.le
          (Function.update G 0 (tensorPower X.presheaf X.ringCatSheaf.2 (G 0) (n : ℤ))) :=
      intersectionNumber_eq_of_forall_iso k f i (s + 2) hdimZ.le _ _
        (fun q => ⟨eqToIso (congrFun hN q)⟩)
    have h2 : intersectionNumber k f (D.subschemeι ≫ i) (s + 1) hDdim.le
          (fun t : Fin (s + 1) => N t.succ) =
        intersectionNumber k f (D.subschemeι ≫ i) (s + 1) hDdim.le
          (Fin.cons (α := fun _ => X.Modules) E Pt) :=
      intersectionNumber_eq_of_forall_iso k f _ (s + 1) hDdim.le _ _
        (fun q => ⟨eqToIso (congrFun hNsucc q)⟩)
    calc (n : ℤ) * intersectionNumber k f i (s + 2) hdimZ.le F
        = n * intersectionNumber k f i (s + 2) hdimZ.le G := by rw [hperm]
      _ = _ := hmul.symm
      _ = intersectionNumber k f i (s + 2) hdimZ.le N := h1.symm
      _ = _ := hBEU
      _ = _ := h2
  have hM := key M
  have hL := key L
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hdiv : (n : ℤ) * ((a : ℤ) * intersectionNumber k f i (s + 2) hdimZ.le
        (Fin.cons (α := fun _ => X.Modules) M P)) =
      (n : ℤ) * (b * intersectionNumber k f i (s + 2) hdimZ.le
        (Fin.cons (α := fun _ => X.Modules) L P)) := by
    calc (n : ℤ) * ((a : ℤ) * intersectionNumber k f i (s + 2) hdimZ.le
          (Fin.cons (α := fun _ => X.Modules) M P))
        = a * ((n : ℤ) * intersectionNumber k f i (s + 2) hdimZ.le
          (Fin.cons (α := fun _ => X.Modules) M P)) := by ring
      _ = a * intersectionNumber k f (D.subschemeι ≫ i) (s + 1) hDdim.le
          (Fin.cons (α := fun _ => X.Modules) M Pt) := by rw [hM]
      _ = b * intersectionNumber k f (D.subschemeι ≫ i) (s + 1) hDdim.le
          (Fin.cons (α := fun _ => X.Modules) L Pt) :=
        IH (D.subschemeι ≫ i) hDdim.le Pt hPt
      _ = b * ((n : ℤ) * intersectionNumber k f i (s + 2) hdimZ.le
          (Fin.cons (α := fun _ => X.Modules) L P)) := by rw [hL]
      _ = _ := by ring
  exact mul_left_cancel₀ hn0.ne' hdiv

/-- The ideal sheaf determines the intersection number. -/
theorem ι_congr_ideal {I I' : X.IdealSheafData} (e : I = I') (d : ℕ)
    (hd : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞))
    (hd' : topologicalKrullDim I'.subscheme ≤ (d : WithBot ℕ∞)) (M : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)] :
    intersectionNumber k f I.subschemeι d hd M = intersectionNumber k f I'.subschemeι d hd' M := by
  subst e; rfl

/-- A one-dimensional integral component: its intersection number with one invertible sheaf is
the `cycleDegree` at its generic point. -/
theorem dim_one_component (E : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E] (P : Fin 0 → X.Modules)
    [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (P q)]
    {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (W : DimIntegralSubscheme ((Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z)) 1) :
    IsCurvePt W.genericPt ∧
    intersectionNumber k f W.1.subschemeι 1 W.topologicalKrullDim_le
        (Fin.cons (α := fun _ => X.Modules) E P) = cycleDegree k f E W.genericPt := by
  have hW := W.2.1
  have hgen : W.genericPt = Stacks.Chow.genericPointOf W.1 hW := rfl
  have hdimF : topologicalKrullDim W.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := W.2.2.2
  have e : Stacks.Chow.integralComponentAt W.genericPt = W.1 := by
    rw [hgen]; exact Stacks.Chow.integralComponentAt_genericPointOf W.1 hW
  have hh : height W.genericPt = 1 := by
    have := KLOS.topologicalKrullDim_integralComponentAt W.genericPt
    rw [e, hdimF] at this
    exact_mod_cast this.symm
  refine ⟨hh, ?_⟩
  have hdim' : topologicalKrullDim (Stacks.Chow.integralComponentAt W.genericPt).subscheme ≤
      ((1 : ℕ) : WithBot ℕ∞) := by rw [e]; exact hdimF.le
  have hts : (height W.genericPt).toNat = 1 := by rw [hh]; rfl
  rw [KLOS.cycleDegree_eq_intersectionNumber (k := k) E W.genericPt 1 hts hdim']
  refine (intersectionNumber_eq_of_forall_iso k f _ 1 _ _ (fun _ => E) (fun q => ⟨eqToIso (by
    have : q = 0 := Subsingleton.elim _ _
    subst this; simp)⟩)).trans ?_
  exact ι_congr_ideal (k := k) (f := f) e.symm 1 W.topologicalKrullDim_le hdim' (fun _ => E)

/-- Ample slots: `a·(M·P·Z) = b·(L·P·Z)`. -/
theorem prop_ample (a b : ℕ) (M L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hc : ∀ c : X, IsCurvePt c → (a : ℤ) * cycleDegree k f M c = b * cycleDegree k f L c) :
    ∀ (s : ℕ) {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
      (hdim : topologicalKrullDim Z ≤ ((s + 1 : ℕ) : WithBot ℕ∞)) (P : Fin s → X.Modules)
      [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (P j)],
      (∀ j, Scheme.Modules.IsAmple X (P j)) →
      (a : ℤ) * intersectionNumber k f i (s + 1) hdim (Fin.cons (α := fun _ => X.Modules) M P) =
        b * intersectionNumber k f i (s + 1) hdim (Fin.cons (α := fun _ => X.Modules) L P) := by
  intro s
  induction s with
  | zero =>
    intro Z i _ hdim P _ _
    rw [intersectionNumber_eq_sum_dimComponents k f i 1 hdim,
      intersectionNumber_eq_sum_dimComponents k f i 1 hdim]
    have := finite_dimIntegralSubscheme k f i 1 hdim
    rw [mul_finsum _ _, mul_finsum _ _]
    refine finsum_congr fun W => ?_
    obtain ⟨hcur, h1⟩ := dim_one_component f M P i W
    obtain ⟨-, h2⟩ := dim_one_component f L P i W
    rw [h1, h2]
    have := hc _ hcur
    linear_combination (Stacks.Chow.sheafMultiplicity
      ((Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z)) W.genericPt) * this
  | succ s ih =>
    intro Z i _ hdim P _ hP
    rw [intersectionNumber_eq_sum_dimComponents k f i (s + 2) hdim,
      intersectionNumber_eq_sum_dimComponents k f i (s + 2) hdim]
    have := finite_dimIntegralSubscheme k f i (s + 2) hdim
    rw [mul_finsum _ _, mul_finsum _ _]
    refine finsum_congr fun W => ?_
    haveI := W.2.1
    have hstep := integral_step f a b M L s (fun {Z'} i' _ hd' P' _ hP' => ih i' hd' P' hP')
      W.1.subschemeι W.2.2.2 P hP
    linear_combination (Stacks.Chow.sheafMultiplicity
      ((Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z)) W.genericPt) * hstep

/-- Arbitrary slots, assuming every invertible sheaf becomes ample after tensoring with a suitable
ample one (Stacks 0892 (1)). -/
theorem prop_general (a b : ℕ) (M L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hc : ∀ c : X, IsCurvePt c → (a : ℤ) * cycleDegree k f M c = b * cycleDegree k f L c)
    (hTw : ∀ (P : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P],
      ∃ (B : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B),
        Scheme.Modules.IsAmple X B ∧ Scheme.Modules.IsAmple X (tens P B)) :
    ∀ (m s : ℕ) {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
      (hdim : topologicalKrullDim Z ≤ ((s + 1 : ℕ) : WithBot ℕ∞)) (P : Fin s → X.Modules)
      [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (P j)],
      (∀ j : Fin s, m ≤ j.val → Scheme.Modules.IsAmple X (P j)) →
      (a : ℤ) * intersectionNumber k f i (s + 1) hdim (Fin.cons (α := fun _ => X.Modules) M P) =
        b * intersectionNumber k f i (s + 1) hdim (Fin.cons (α := fun _ => X.Modules) L P) := by
  intro m
  induction m with
  | zero =>
    intro s Z i _ hdim P _ hP
    exact prop_ample f a b M L hc s i hdim P (fun j => hP j (Nat.zero_le _))
  | succ m ih =>
    intro s Z i _ hdim P _ hP
    by_cases hm : m < s
    · let jm : Fin s := ⟨m, hm⟩
      obtain ⟨B, iB, hB, hQ⟩ := hTw (P jm)
      let Q := tens (P jm) B
      let PQ := Function.update P jm Q
      let PR := Function.update P jm B
      haveI : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (PQ q) :=
        isInvertible_update P jm Q
      haveI : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (PR q) :=
        isInvertible_update P jm B
      have hPQ : ∀ j : Fin s, m ≤ j.val → Scheme.Modules.IsAmple X (PQ j) := by
        intro j hj
        by_cases h : j = jm
        · subst h; simpa [PQ] using hQ
        · simp only [PQ, Function.update_of_ne h]
          exact hP j (by
            have : j.val ≠ m := fun e => h (Fin.ext e)
            omega)
      have hPR : ∀ j : Fin s, m ≤ j.val → Scheme.Modules.IsAmple X (PR j) := by
        intro j hj
        by_cases h : j = jm
        · subst h; simpa [PR] using hB
        · simp only [PR, Function.update_of_ne h]
          exact hP j (by
            have : j.val ≠ m := fun e => h (Fin.ext e)
            omega)
      have add : ∀ (E : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E],
          intersectionNumber k f i (s + 1) hdim (Fin.cons (α := fun _ => X.Modules) E PQ) =
            intersectionNumber k f i (s + 1) hdim (Fin.cons (α := fun _ => X.Modules) E P) +
            intersectionNumber k f i (s + 1) hdim (Fin.cons (α := fun _ => X.Modules) E PR) := by
        intro E _
        refine intersectionNumber_tensor k f i (s + 1) hdim jm.succ _ _ _ ?_ ?_ ?_
        · intro q
          refine Fin.cases (fun _ => rfl) (fun q' hq => ?_) q
          have : q' ≠ jm := fun h => hq (congrArg Fin.succ h)
          simpa using (Function.update_of_ne this Q P).symm
        · intro q
          refine Fin.cases (fun _ => rfl) (fun q' hq => ?_) q
          have : q' ≠ jm := fun h => hq (congrArg Fin.succ h)
          simpa using (Function.update_of_ne this B P).trans (Function.update_of_ne this Q P).symm
        · simp [PQ, PR, Q]
          exact Iso.refl _
      have hMq := ih s i hdim PQ hPQ
      have hMr := ih s i hdim PR hPR
      have a1 := add M
      have a2 := add L
      rw [a1] at hMq
      rw [a2] at hMq
      linear_combination hMq - hMr
    · exact ih s i hdim P (fun j hj => absurd j.2 (by omega))

end KLOS.P648.Step

end
