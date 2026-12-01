module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.Cover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.TPencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Pos
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODTensor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODMulBy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# Step C of book 6.4.7: transfer of the degree from `𝒪(m' Δ)` to `𝒪(E)`

Bridge facts on `ψ(D)(z) = deg_{𝒪(D)}(z)` for locally principal `D` and a curve point `z`:
additivity in `D`, invariance under linear equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- `cycleDegree` is invariant under isomorphism of the invertible sheaf. -/
theorem cycleDegree_congr_iso {L L' : X.Modules}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L'] (e : L ≅ L') (z : X) :
    cycleDegree k f L z = cycleDegree k f L' z := by
  unfold cycleDegree
  split_ifs with h
  · exact intersectionNumber_eq_of_forall_iso k f _ _ h _ _ (fun _ => ⟨e⟩)
  · rfl

/-- On a curve point, `cycleDegree` is additive under tensor product. -/
theorem cycleDegree_add_curve {L M N : X.Modules}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    (e : L ≅ (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        (X.ringCatSheaf.2)⟩).obj M).obj N))
    {z : X} (hz : IsCurvePt z) :
    cycleDegree k f L z = cycleDegree k f M z + cycleDegree k f N z := by
  have h1 : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme ≤
      ((height z).toNat : WithBot ℕ∞) := by
    rw [DegFacts.dim_integralComponentAt, hz]; simp
  unfold cycleDegree
  rw [dif_pos h1, dif_pos h1, dif_pos h1]
  have hd : (height z).toNat = 1 := by rw [hz]; rfl
  generalize (height z).toNat = d at h1 hd ⊢
  subst hd
  exact intersectionNumber_tensor k f (Stacks.Chow.integralComponentAt z).subschemeι 1 h1 0
    (fun _ => L) (fun _ => M) (fun _ => N)
    (fun q hq => absurd (Subsingleton.elim q 0) hq) (fun q hq => absurd (Subsingleton.elim q 0) hq) e

section Normal

variable [IsNormal X]

theorem odCond_mul {D D' : Div X} {g : X.functionField} (hg : g ≠ 0)
    (hord : ∀ Z : CodimOne X, X.ord g Z.1 = D Z - D' Z) {U : X.Opens} {x : X.functionField}
    (h : ODCond D U x) : ODCond D' U (g * x) := by
  by_cases hx : x = 0
  · left; simp [hx]
  · right
    obtain ⟨hne, h⟩ := h.resolve_left hx
    refine ⟨hne, fun Z hZ => ?_⟩
    rw [Scheme.ord_mul hg hx, hord Z]
    have := h Z hZ
    omega

theorem odCond_mul_inv {D D' : Div X} {g : X.functionField} (hg : g ≠ 0)
    (hord : ∀ Z : CodimOne X, X.ord g Z.1 = D Z - D' Z) {U : X.Opens} {x : X.functionField}
    (h : ODCond D' U x) : ODCond D U (g⁻¹ * x) :=
  odCond_mul (inv_ne_zero hg) (D := D') (D' := D) (fun Z => by
    rw [ord_inv hg, hord Z]; ring) h

/-- Multiplication by `g` with `div g = D - D'` is an isomorphism `𝒪(D) ≅ 𝒪(D')`. -/
def odIsoOfDivEq {D D' : Div X} {g : X.functionField} (hg : g ≠ 0)
    (hord : ∀ Z : CodimOne X, X.ord g Z.1 = D Z - D' Z) : OD D ≅ OD D' where
  hom := odMulBy g D D' (fun _ _ h => odCond_mul hg hord h)
  inv := odMulBy g⁻¹ D' D (fun _ _ h => odCond_mul_inv hg hord h)
  hom_inv_id := by
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.Hom.ext
    funext U
    obtain ⟨U⟩ := U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    have e1 := odMulBy_val_app g D D' (fun _ _ h => odCond_mul hg hord h) U a
    have e2 := odMulBy_val_app g⁻¹ D' D (fun _ _ h => odCond_mul_inv hg hord h) U
      (((odMulBy g D D' (fun _ _ h => odCond_mul hg hord h)).val.app (Opposite.op U)).hom a)
    exact e2.trans (by rw [e1]; change _ = a.1; simp [hg])
  inv_hom_id := by
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.Hom.ext
    funext U
    obtain ⟨U⟩ := U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    have e1 := odMulBy_val_app g⁻¹ D' D (fun _ _ h => odCond_mul_inv hg hord h) U a
    have e2 := odMulBy_val_app g D D' (fun _ _ h => odCond_mul hg hord h) U
      (((odMulBy g⁻¹ D' D (fun _ _ h => odCond_mul_inv hg hord h)).val.app (Opposite.op U)).hom a)
    exact e2.trans (by rw [e1]; change _ = a.1; simp [hg])

variable (k f) in
/-- `deg_{𝒪(D)}(z)` for a locally principal divisor `D`. -/
def psi {D : Div X} (hD : D.IsLocPrincipal) (z : X) : ℤ :=
  haveI := OD_isInvertibleModule hD
  cycleDegree k f (OD D) z

theorem psi_eq_of_eq {D D' : Div X} (h : D = D') (hD : D.IsLocPrincipal)
    (hD' : D'.IsLocPrincipal) (z : X) : psi k f hD z = psi k f hD' z := by
  subst h; rfl

theorem psi_linEquiv {D D' : Div X} (h : LinEquiv X D D') (hD : D.IsLocPrincipal)
    (hD' : D'.IsLocPrincipal) (z : X) : psi k f hD z = psi k f hD' z := by
  obtain ⟨g, hg, hord⟩ := h
  haveI := OD_isInvertibleModule hD
  haveI := OD_isInvertibleModule hD'
  exact cycleDegree_congr_iso (odIsoOfDivEq hg hord) z

theorem psi_add {D D' : Div X} (hD : D.IsLocPrincipal) (hD' : D'.IsLocPrincipal)
    {z : X} (hz : IsCurvePt z) :
    psi k f (hD.add hD') z = psi k f hD z + psi k f hD' z := by
  haveI := OD_isInvertibleModule hD
  haveI := OD_isInvertibleModule hD'
  haveI := OD_isInvertibleModule (hD.add hD')
  obtain ⟨e⟩ := OD_tensor hD hD'
  exact cycleDegree_add_curve e.symm hz

theorem psi_zero {z : X} (hz : IsCurvePt z) : psi k f (Div.IsLocPrincipal.zero (X := X)) z = 0 := by
  have := psi_add (k := k) (f := f) (Div.IsLocPrincipal.zero (X := X)) Div.IsLocPrincipal.zero hz
  rw [psi_eq_of_eq (add_zero (0 : Div X)) ((Div.IsLocPrincipal.zero (X := X)).add
    Div.IsLocPrincipal.zero) Div.IsLocPrincipal.zero z] at this
  omega

theorem psi_nsmul {D : Div X} (hD : D.IsLocPrincipal) (n : ℕ) {z : X} (hz : IsCurvePt z) :
    psi k f (hD.nsmul n) z = n * psi k f hD z := by
  induction n with
  | zero =>
    rw [psi_eq_of_eq (zero_smul ℕ D) (hD.nsmul 0) Div.IsLocPrincipal.zero z, psi_zero hz]; simp
  | succ n ih =>
    rw [psi_eq_of_eq (succ_nsmul D n) (hD.nsmul (n + 1)) ((hD.nsmul n).add hD) z,
      psi_add (hD.nsmul n) hD hz, ih]
    push_cast; ring

end Normal

theorem linEquiv_neg {D D' : Div X} (h : LinEquiv X D D') : LinEquiv X (-D) (-D') := by
  have := h.symm
  unfold LinEquiv at *
  rwa [neg_sub_neg]

/-- Sign normalisation of `a • Δ ~ b • H` (`a, b ≠ 0`). -/
theorem linSimilar_sign_cases {Δ H : Div X} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : LinEquiv X (a • Δ) (b • H)) :
    (∃ a' b' : ℕ, 0 < a' ∧ 0 < b' ∧ LinEquiv X (a' • Δ) (b' • H)) ∨
    (∃ a' b' : ℕ, 0 < a' ∧ 0 < b' ∧ LinEquiv X (a' • Δ + b' • H) 0) := by
  have hpa : 0 < a.natAbs := Int.natAbs_pos.2 ha
  have hpb : 0 < b.natAbs := Int.natAbs_pos.2 hb
  have mixed : ∀ {a' b' : ℕ}, 0 < a' → 0 < b' → LinEquiv X (a' • Δ) (-(b' • H)) →
      LinEquiv X (a' • Δ + b' • H) 0 := by
    intro a' b' _ _ h'
    unfold LinEquiv at *
    rw [sub_neg_eq_add] at h'
    rwa [sub_zero]
  rcases Int.natAbs_eq a with h1 | h1 <;> rcases Int.natAbs_eq b with h2 | h2
  · left
    refine ⟨a.natAbs, b.natAbs, hpa, hpb, ?_⟩
    rw [h1, h2] at h
    simpa [natCast_zsmul] using h
  · right
    refine ⟨a.natAbs, b.natAbs, hpa, hpb, mixed hpa hpb ?_⟩
    rw [h1, h2] at h
    simpa [natCast_zsmul, neg_smul] using h
  · right
    refine ⟨a.natAbs, b.natAbs, hpa, hpb, mixed hpa hpb ?_⟩
    rw [h1, h2] at h
    have := linEquiv_neg h
    simpa [natCast_zsmul, neg_smul] using this
  · left
    refine ⟨a.natAbs, b.natAbs, hpa, hpb, ?_⟩
    rw [h1, h2] at h
    have := linEquiv_neg h
    simpa [natCast_zsmul, neg_smul] using this

open KLOS.P648.TDeg in
/-- **Step C** (see `KLOS.HP647.tDeg_cycleDegree_of_HP`). -/
theorem tDeg_cycleDegree_of_HP' (hX : NPVar X k f) (H E : Div X) (m : ℕ) (hm : 1 ≤ m)
    (hE : LinEquiv X E (m • H)) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : SheafModel S E) (F : PencilField f)
    (hF : F.IsPencil f) (hrc : F.IsRelClosed f)
    (hfib : ∀ y, pVertical f F y → IsQCartier (fibreDiv F y) ∧ LinSimilar (fibreDiv F y) H),
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ c : X, IsCurvePt c → Disjoint (closure {c}) (pBase f F) →
      (q : ℕ∞) * tDeg (pTPencil f F) c = ((p * (cycleDegree k f Mo.M c).toNat : ℕ) : ℕ∞) := by
  letI := functionFieldAlgebra f
  intro S Mo F hF hrc hfib
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hEl : E.IsLocPrincipal := Mo.isLocPrincipal
  obtain ⟨y, hy⟩ := KLOS.Pcore.exists_vertical hX F hF
  obtain ⟨hQ, a, b, ha, hb, hab⟩ := hfib y hy
  obtain ⟨m', hm', hloc⟩ := exists_isLocPrincipal_multiple hX F hF hy hQ
  have hB := isTPencilWith_pTPencil hX F hF
  obtain ⟨p₁, q₁, hp₁, hq₁, hrel⟩ :=
    tDeg_proportional hX F hF hrc _ rfl (pBase f F) hB hy m' hm' hloc
  have hnef := cycleDegree_OD_nonneg hX F hF hrc _ rfl (pBase f F) hB hy m' hm' hloc
  haveI := OD_isInvertibleModule hloc
  haveI := OD_isInvertibleModule hEl
  -- `deg_L = ψ(E)`
  have hMo : ∀ z, cycleDegree k f Mo.M z = psi k f hEl z := fun z =>
    cycleDegree_congr_iso Mo.isoOD z
  have hepos : ∀ z, 0 < psi k f hEl z := fun z => by
    rw [← hMo]
    haveI := hX.isProper
    exact DegFacts.cycleDegree_pos' hX Mo.M Mo.isAmple z
  change IsPrincipal X _ at hE
  have hE' : LinEquiv X E (m • H) := hE
  -- the integer relation `n₁ δ = n₂ e`
  have key : ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧ ∀ c : X, IsCurvePt c →
      Disjoint (closure {c}) (pBase f F) →
      (n₁ : ℤ) * psi k f hloc c = n₂ * psi k f hEl c := by
    have hE'' : LinEquiv X (m' • E) (m' • (m • H)) := LinEquiv.nsmul m' hE'
    rcases linSimilar_sign_cases ha hb hab with ⟨a', b', ha', hb', h⟩ | ⟨a', b', ha', hb', h⟩
    · refine ⟨m * a', m' * b', Nat.mul_pos hm ha', Nat.mul_pos hm' hb', fun c hc _ => ?_⟩
      have h1 : LinEquiv X ((m * a') • (m' • fDiv f F y)) ((m' * b') • E) := by
        have h2 := LinEquiv.nsmul (m' * m) h
        have h3 := LinEquiv.nsmul (m' * b') hE'
        have e1 : (m * a') • (m' • fDiv f F y) = (m' * m) • (a' • fDiv f F y) := by
          simp only [smul_smul]; congr 1; ring
        have e2 : (m' * m) • (b' • H) = (m' * b') • (m • H) := by
          simp only [smul_smul]; congr 1; ring
        rw [e1]
        exact h2.trans (e2 ▸ h3.symm)
      have := psi_linEquiv (k := k) (f := f) h1 (hloc.nsmul _) (hEl.nsmul _) c
      rw [psi_nsmul hloc _ hc, psi_nsmul hEl _ hc] at this
      exact_mod_cast this
    · by_cases hex : ∃ c : X, IsCurvePt c ∧ Disjoint (closure {c}) (pBase f F)
      · exfalso
        obtain ⟨c, hc, hcB⟩ := hex
        have h2 := LinEquiv.nsmul (m' * m) h
        have h3 := LinEquiv.nsmul (m' * b') hE'
        have e1 : (m * a') • (m' • fDiv f F y) + (m' * b') • (m • H) =
            (m' * m) • (a' • fDiv f F y + b' • H) := by
          rw [smul_add]; simp only [smul_smul]
          congr 2 <;> ring
        have h4 : LinEquiv X ((m * a') • (m' • fDiv f F y) + (m' * b') • E) 0 := by
          have := (LinEquiv.refl ((m * a') • (m' • fDiv f F y))).add h3
          rw [smul_zero] at h2
          exact this.trans (by rw [e1]; exact h2)
        have h5 := psi_linEquiv (k := k) (f := f) h4 ((hloc.nsmul _).add (hEl.nsmul _))
          Div.IsLocPrincipal.zero c
        rw [psi_add (hloc.nsmul _) (hEl.nsmul _) hc, psi_nsmul hloc _ hc, psi_nsmul hEl _ hc,
          psi_zero hc] at h5
        have h6 := hnef c hc hcB
        have h7 := hepos c
        have : (0 : ℤ) < (m' * b' : ℕ) := by exact_mod_cast Nat.mul_pos hm' hb'
        change 0 ≤ psi k f hloc c at h6
        have : 0 ≤ ((m * a' : ℕ) : ℤ) * psi k f hloc c :=
          mul_nonneg (by positivity) h6
        nlinarith
      · exact ⟨1, 1, one_pos, one_pos, fun c hc hcB => absurd ⟨c, hc, hcB⟩ hex⟩
  obtain ⟨n₁, n₂, hn₁, hn₂, hk⟩ := key
  refine ⟨p₁ * n₂, n₁ * q₁, Nat.mul_pos hp₁ hn₂, Nat.mul_pos hn₁ hq₁, fun c hc hcB => ?_⟩
  have h1 := hk c hc hcB
  have h2 := hnef c hc hcB
  have h3 := hepos c
  have h4 : n₁ * (psi k f hloc c).toNat = n₂ * (psi k f hEl c).toNat := by
    have e1 : ((psi k f hloc c).toNat : ℤ) = psi k f hloc c := Int.toNat_of_nonneg h2
    have e2 : ((psi k f hEl c).toNat : ℤ) = psi k f hEl c := Int.toNat_of_nonneg h3.le
    have : ((n₁ * (psi k f hloc c).toNat : ℕ) : ℤ) = ((n₂ * (psi k f hEl c).toNat : ℕ) : ℤ) := by
      push_cast; rw [e1, e2]; exact h1
    exact_mod_cast this
  have h5 := hrel c hc hcB
  rw [hMo]
  have h6 : ((n₁ * q₁ : ℕ) : ℕ∞) * tDeg (pTPencil f F) c =
      (n₁ : ℕ∞) * ((q₁ : ℕ∞) * tDeg (pTPencil f F) c) := by
    push_cast; ring
  rw [h6, h5]
  have : (p₁ * n₂ * (psi k f hEl c).toNat : ℕ) = n₁ * (p₁ * (psi k f hloc c).toNat) := by
    calc p₁ * n₂ * (psi k f hEl c).toNat = p₁ * (n₂ * (psi k f hEl c).toNat) := by ring
      _ = p₁ * (n₁ * (psi k f hloc c).toNat) := by rw [h4]
      _ = _ := by ring
  rw [this]
  push_cast
  rfl

end KLOS.HP647.Leaf

end
