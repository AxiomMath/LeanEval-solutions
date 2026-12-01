module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionLeaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreMultOne
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.G2.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.LengthPow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.StalkPrime
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreSectionBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.BridgeConv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.IntercompsHeight
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaves

set_option maxSynthPendingDepth 3

/-!
# `fibre_restriction_mult` (book 6.4.12, node RC), proof from the two leaves of
`RestrictionLeaves.lean`

For `D = {y}` over a reduced fibre (`fibreMult = 1`), at a component `w` of `Z ∩ D` off the base locus
the fibre divisor is `div g` for some `g ∈ 𝒪_{X,w}` (`isCartierAt_fibreDiv` + algebraic Hartogs),
the zero scheme of `σ_D` is cut out by `g^{m_D}` at `w` (same orders at all codimension-one points
through `w`), so `𝒪_w / (I_σ + I_Z) = 𝒪_w / (g^{m} , I_Z)` has length `m` times that of
`𝒪_w / (g, I_Z)`, which is `1` by the reducedness leaf.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim

universe u

namespace KLOS.Lift6410.RM

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- The local computation at one component. -/
theorem restrLen_eq_of_local [IsNormal X] (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (t : Γ(M, ⊤))
    (ht : genVal M t ≠ 0) (z w : X) (hwz : w ∈ closure ({z} : Set X)) (y : CodimOne X) (m : ℕ)
    (hord : ∀ y' : CodimOne X, ordAt M (genVal M t) y'.1 = if y' = y then (m : ℤ) else 0)
    (g : X.presheaf.stalk w)
    (hg : ∀ y' : CodimOne X, w ∈ closure ({y'.1} : Set X) →
      X.ord (algebraMap (X.presheaf.stalk w) X.functionField g) y'.1 = if y' = y then 1 else 0)
    (hg0 : algebraMap (X.presheaf.stalk w) X.functionField g ≠ 0)
    (hgJ : g ∉ IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w)
    (hlen1 : Module.length (X.presheaf.stalk w) (X.presheaf.stalk w ⧸
      (Ideal.span {g} ⊔ IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w)) = 1) :
    Module.length (X.presheaf.stalk w) (X.presheaf.stalk w ⧸
      (IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M t) w ⊔
        IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w)) = (m : ℕ∞) := by
  obtain ⟨a, hspan, ha0, hao⟩ := KLOS.ODB.exists_stalk_zeroScheme_eq_span M t ht w
  haveI := SP.isPrime_stalk_integralComponentAt z w hwz
  have hgm0 : algebraMap (X.presheaf.stalk w) X.functionField (g ^ m) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ hg0
  have hspan' : Ideal.span {a} = Ideal.span {g ^ m} := by
    refine RL.span_eq_of_ord_eq w a (g ^ m) ha0 hgm0 fun y' hy' hyw => ?_
    have hcl : w ∈ closure ({y'} : Set X) := specializes_iff_mem_closure.1 hyw
    rw [hao ⟨y', hy'⟩ hcl, hord ⟨y', hy'⟩, map_pow, Scheme.ord_pow hg0, hg ⟨y', hy'⟩ hcl]
    split_ifs <;> simp
  rw [hspan, hspan', LP.length_span_pow_sup _ g hgJ m, hlen1]
  simp

theorem lt_of_specializes_ne {a b : X} (h : b ⤳ a) (hne : a ≠ b) : a < b :=
  lt_of_le_not_ge (Scheme.le_iff_specializes.2 h) fun h' =>
    hne ((h.antisymm (Scheme.le_iff_specializes.1 h')).eq.symm)

theorem coheight_genericPoint_eq_zero : coheight (genericPoint X) = 0 := by
  rw [Order.coheight_eq_zero]
  intro b _
  exact Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 (by
    rw [(genericPoint_spec X).def]; trivial))

theorem genericPoint_notMem_closure_codimOne (y : CodimOne X) :
    genericPoint X ∉ closure ({y.1} : Set X) := by
  intro h
  have h1 : y.1 ⤳ genericPoint X := specializes_iff_mem_closure.2 h
  have h2 : genericPoint X ⤳ y.1 := specializes_iff_mem_closure.2 (by
    rw [(genericPoint_spec X).def]; trivial)
  have := (h2.antisymm h1).eq
  have hy := y.2
  rw [← this, coheight_genericPoint_eq_zero] at hy
  exact zero_ne_one hy

theorem fibre_restriction_mult_aux (hX : NPVar X k f) (𝒟 : Set (Set (CodimOne X)))
    (hQ : IsQCartierPencilCof f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B)
    (N : 𝒟 → InvMod X) (σ : ∀ D : 𝒟, Γ((N D).M, ⊤)) (m : 𝒟 → ℕ)
    (Ex0 : Set 𝒟) (hEx0 : Ex0.Finite)
    (hFS : ∀ D : 𝒟, D ∉ Ex0 →
      ((Stacks.Chow.zeroSchemeOfSection X (N D).M (σ D)).support : Set X) = tSupp D.1 ∧
      ∀ y ∈ D.1, Module.length (X.presheaf.stalk y.1) (X.presheaf.stalk y.1 ⧸
        IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X (N D).M (σ D)) y.1) = (m D : ℕ∞))
    (s : ℕ) (z : X) (hz : height z = ((s + 1 : ℕ) : ℕ∞)) (hGP : InGeneralPosition 𝒟 B z) :
    ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex → ∀ w ∈ interComps D.1 z,
      Module.length (X.presheaf.stalk w) (X.presheaf.stalk w ⧸
        (IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X (N D).M (σ D)) w ⊔
          IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w)) = (m D : ℕ∞) := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  letI := functionFieldAlgebra f
  have hQ0 := hQ
  obtain ⟨ExH, hExH, hH⟩ := KLOS.Pdeg.interComps_height_aux hX 𝒟 hQ0 B hB
  obtain ⟨F, hF1, hFrc, rfl, hfib⟩ := hQ
  have hBeq : B = pBase f F := KLOS.P648.TDeg.eq_pBase_of_isTPencilWith hX F hF1 hFrc _ rfl B hB
  subst hBeq
  have hfin := KLOS.finite_reducible hX F hF1 hFrc
  set M : CodimOne X → Set (CodimOne X) := fun y =>
    {y' | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1 ∧
      connectedComponentIn (pencilFibre F y \ pencilBase F) y'.1 =
        connectedComponentIn (pencilFibre F y \ pencilBase F) y.1} with hM
  have hz1 : 1 ≤ height z := by rw [hz]; exact_mod_cast Nat.succ_pos s
  have hzv : ∀ y : CodimOne X, pVertical f F y → z ∉ closure ({y.1} : Set X) := by
    intro y hy hzy
    have hyM : y ∈ M y := ⟨hy, rfl, rfl⟩
    exact hGP.1 hz1 (M y) ⟨y, hy, rfl⟩ (Set.mem_iUnion₂.2 ⟨y, hyM, hzy⟩)
  obtain ⟨Ex2, hEx2, hleaf⟩ := G2.exists_reduced_trace_proof hX F hF1 hFrc s z hz hzv hGP.2
  have hEx1 := FM1.finite_multiple_fibres_proof hX F hF1 hFrc
  set badAll : Set (CodimOne X) :=
    {y | pVertical f F y ∧ ¬ (pComponents f F y).Subsingleton} ∪
      {y | pVertical f F y ∧ 2 ≤ fibreMult F y} ∪ Ex2 with hbad
  refine ⟨Ex0 ∪ ExH ∪ {D | D.1 ∈ M '' badAll}, ?_, ?_⟩
  · exact (hEx0.union hExH).union
      (((hfin.union hEx1).union hEx2).image M |>.preimage Subtype.val_injective.injOn)
  intro D hD w hw
  simp only [Set.mem_union, not_or] at hD
  obtain ⟨⟨hD0, hDH⟩, hDM⟩ := hD
  obtain ⟨y, hyv, hDy0⟩ := D.2
  have hDy : D.1 = M y := hDy0
  have hy_not : y ∉ badAll := fun h => hDM ⟨y, h, hDy.symm⟩
  have hyb1 : y ∉ {y | pVertical f F y ∧ ¬ (pComponents f F y).Subsingleton} :=
    fun h => hy_not (Or.inl (Or.inl h))
  have hyb2 : y ∉ {y | pVertical f F y ∧ 2 ≤ fibreMult F y} :=
    fun h => hy_not (Or.inl (Or.inr h))
  have hy2 : y ∉ Ex2 := fun h => hy_not (Or.inr h)
  have hsub : (pComponents f F y).Subsingleton := by
    by_contra h; exact hyb1 ⟨hyv, h⟩
  have hepos := KLOS.Pdeg.fibreMult_pos F hyv
  have he : fibreMult F y = 1 := by
    by_contra h; exact hyb2 ⟨hyv, by omega⟩
  have hy_mem : y ∈ M y := ⟨hyv, rfl, rfl⟩
  have hMeq : M y = {y} := by
    ext y'
    constructor
    · intro hy'
      exact hsub ⟨hy'.1, hy'.2.1⟩ ⟨hyv, rfl⟩
    · intro hy'
      rw [Set.mem_singleton_iff] at hy'
      rw [hy']; exact hy_mem
  have hfd : ∀ y' : CodimOne X, fibreDiv F y y' = if y' = y then 1 else 0 := by
    intro y'
    unfold fibreDiv
    by_cases h : y' = y
    · subst h; simp [hyv, he]
    · have : ¬ (IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1) := by
        rintro ⟨h1, h2⟩
        exact h (hsub ⟨h1, h2⟩ ⟨hyv, rfl⟩)
      simp [this, h]
  have htS : tSupp D.1 = closure ({y.1} : Set X) := by
    rw [hDy, hMeq]; simp [tSupp]
  obtain ⟨hsupp, hlen⟩ := hFS D hD0
  rw [htS] at hsupp
  have hyD : y ∈ D.1 := by rw [hDy]; exact hy_mem
  have hw' := hw
  obtain ⟨⟨hwirr, hwsub⟩, -⟩ := hw
  have hwmem : w ∈ closure ({z} : Set X) ∩ tSupp D.1 := hwsub (subset_closure rfl)
  rw [htS] at hwmem
  obtain ⟨hwz, hwy⟩ := hwmem
  have hwh : height w = (s : ℕ∞) := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs
    · subst hs0
      have hne : w ≠ z := by
        rintro rfl; exact hzv y hyv hwy
      have hlt : w < z := lt_of_specializes_ne (specializes_iff_mem_closure.2 hwz) hne
      have h1 := Order.height_add_one_le hlt
      rw [hz] at h1
      have h2 : height w + 1 ≤ 0 + 1 := by simpa using h1
      have : height w ≤ 0 := (ENat.add_le_add_iff_right (by simp)).1 h2
      simpa using this
    · exact hH D hDH s z hs hz hGP w hw'
  have hwB : w ∉ pBase f F := by
    intro hwB
    obtain ⟨w', hzw', hw'w, hne1, hne2⟩ := hGP.2 w ⟨hwz, hwB⟩
    have h1 : w < w' := lt_of_specializes_ne hw'w (Ne.symm hne2)
    have h2 : w' < z := lt_of_specializes_ne hzw' hne1
    have h5 := Order.height_add_one_le h1
    have h6 := Order.height_add_one_le h2
    rw [hwh] at h5
    rw [hz] at h6
    have h7 : (s : ℕ∞) + 1 + 1 ≤ ((s + 1 : ℕ) : ℕ∞) := le_trans (by gcongr) h6
    norm_cast at h7
    omega
  set t := σ D with ht_def
  have htg : genVal (N D).M t ≠ 0 := by
    refine RL.genVal_ne_zero_of_notMem_support _ t ?_
    intro hmem
    have hmem' : genericPoint X ∈ ((Stacks.Chow.zeroSchemeOfSection X (N D).M t).support : Set X) :=
      hmem
    rw [hsupp] at hmem'
    exact genericPoint_notMem_closure_codimOne y hmem'
  have hzs : ((Stacks.Chow.zeroSchemeOfSection X (N D).M t).support : Set X) =
      zeroSetOf (N D).M t := KLOS.ODB.zeroSchemeOfSection_support_eq_zeroSetOf _ htg
  have hord : ∀ y' : CodimOne X,
      ordAt (N D).M (genVal (N D).M t) y'.1 = if y' = y then (m D : ℤ) else 0 := by
    intro y'
    have hnn := ordAt_genVal_nonneg t y'.1
    by_cases h : y' = y
    · subst h
      rw [if_pos rfl]
      have h1 := FSB.length_zeroScheme_stalk (N D).M t htg y'
      rw [hlen y' hyD] at h1
      have h2 : m D = (ordAt (N D).M (genVal (N D).M t) y'.1).toNat := by exact_mod_cast h1
      omega
    · rw [if_neg h]
      by_contra hne
      have hpos : 0 < ordAt (N D).M (genVal (N D).M t) y'.1 := lt_of_le_of_ne hnn (Ne.symm hne)
      have hmem := (ordAt_pos_iff_mem_zeroSetOf htg y').1 hpos
      rw [← hzs, hsupp] at hmem
      exact codimOne_notMem_closure h hmem
  obtain ⟨g0, hg0ne, hg0⟩ := KLOS.Pdeg.isCartierAt_fibreDiv hX F hF1 hyv hwB
  obtain ⟨g, hg⟩ := Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord w hg0ne
    (fun y' hy' hyw => by
      have := hg0 ⟨y', hy'⟩ (specializes_iff_mem_closure.1 hyw)
      rw [this, hfd]
      split_ifs <;> simp)
  have hgord : ∀ y' : CodimOne X, w ∈ closure ({y'.1} : Set X) →
      X.ord (algebraMap (X.presheaf.stalk w) X.functionField g) y'.1 = fibreDiv F y y' := by
    intro y' hy'
    rw [hg]
    exact hg0 y' hy'
  obtain ⟨hgJ, hlen1⟩ := hleaf y hyv hy2 he w hwh hwz hwy g hgord
  refine restrLen_eq_of_local (N D).M t htg z w hwz y (m D) hord g (fun y' hy' => by
    rw [hgord y' hy', hfd]) (by rw [hg]; exact hg0ne) hgJ hlen1

end KLOS.Lift6410.RM

end
