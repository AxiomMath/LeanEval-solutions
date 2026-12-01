module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.ZeroSupp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.IntercompsHeight
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.FibreMeets
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Fg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.Cover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Bridge

set_option maxSynthPendingDepth 3

/-!
# The Cartier-ised fibre `(𝒪(mΔ), 1_{mΔ})` of a `ℚ`-Cartier pencil
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim KLOS.ODB

universe u

namespace KLOS.P648.Step

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

theorem supp_fDiv_subset (F : PencilField f) (y : CodimOne X) (m : ℕ) :
    Div.supp (m • TDeg.fDiv f F y) ⊆ ⋃ D ∈ pTPencil f F, tSupp D := by
  intro x hx
  simp only [Div.supp, Set.mem_iUnion, Function.mem_support] at hx
  obtain ⟨y', hy', hxy⟩ := hx
  have h1 : TDeg.fDiv f F y y' ≠ 0 := fun h => hy' (by simp [h])
  have hv : pVertical f F y' := by
    by_contra hn
    apply h1
    unfold TDeg.fDiv fibreDiv
    rw [if_neg]
    exact fun hc => hn hc.1
  refine Set.mem_iUnion₂.2 ⟨_, ⟨y', hv, rfl⟩, ?_⟩
  exact Set.mem_iUnion₂.2 ⟨y', ⟨hv, rfl, rfl⟩, hxy⟩

omit [IsProper f] in
theorem genericPoint_notMem_closure (y : CodimOne X) : genericPoint X ∉ closure {y.1} := by
  intro hy
  have h1 : y.1 ⤳ genericPoint X := specializes_iff_mem_closure.2 hy
  have h2 : genericPoint X ⤳ y.1 := genericPoint_specializes _
  have h3 : y.1 = genericPoint X := (h1.antisymm h2).eq
  have h4 : coheight (genericPoint X) = 0 := by
    rw [Order.coheight_eq_zero]
    intro b hb
    exact genericPoint_specializes b
  have := y.2
  rw [h3, h4] at this
  exact absurd this (by simp)

/-- The members of a t-pencil are infinitely many (a finite union of divisors cannot contain all
closed points). -/
theorem tPencil_infinite (f : X ⟶ Spec (.of k)) [IsProper f] (𝒟 : Set (Set (CodimOne X))) (B : Set X) (hB : IsTPencilWith 𝒟 B) :
    𝒟.Infinite := by
  intro hfin
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hcl : IsClosed (⋃ D ∈ 𝒟, tSupp D) := by
    refine hfin.isClosed_biUnion fun D hD => ?_
    unfold tSupp
    exact (hB.finite_nonempty D hD).1.isClosed_biUnion fun y _ => isClosed_closure
  have huniv : (⋃ D ∈ 𝒟, tSupp D) = Set.univ := by
    by_contra hne
    have hne' : (⋃ D ∈ 𝒟, tSupp D)ᶜ.Nonempty := Set.nonempty_compl.2 hne
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints hne' hcl.isOpen_compl.isLocallyClosed
    obtain ⟨D, hD, hzD⟩ := hB.cover z (mem_closedPoints_iff.mp hzc)
    exact hz (Set.mem_iUnion₂.2 ⟨D, hD, hzD⟩)
  have hη : genericPoint X ∈ ⋃ D ∈ 𝒟, tSupp D := huniv ▸ Set.mem_univ _
  obtain ⟨D, -, hηD⟩ := Set.mem_iUnion₂.1 hη
  obtain ⟨y, -, hy⟩ := Set.mem_iUnion₂.1 hηD
  exact genericPoint_notMem_closure y hy

/-- Some fibre divisor of the pencil has support containing the base locus `B`: pick two distinct
non-exceptional members `D₀ = S_y`, `D₁` (there are infinitely many members); then
`B = tSupp D₀ ∩ tSupp D₁ ⊆ tSupp D₀ ⊆ Div.supp Δ_y`. -/
theorem exists_vertical_base_subset (hX : NPVar X k f) (F : PencilField f)
    (hF : F.IsPencil f) (B : Set X) (hB : IsTPencilWith (pTPencil f F) B)
    (Bad : Set (CodimOne X)) (hBad : Bad.Finite) :
    ∃ y : CodimOne X, pVertical f F y ∧ y ∉ Bad ∧ B ⊆ Div.supp (TDeg.fDiv f F y) := by
  letI := functionFieldAlgebra f
  obtain ⟨Fex, hFex, hinter⟩ := hB.inter_eq
  set mem : CodimOne X → Set (CodimOne X) := fun b =>
    {y' | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F b.1 ∧
      connectedComponentIn (pencilFibre F b \ pencilBase F) y'.1 =
        connectedComponentIn (pencilFibre F b \ pencilBase F) b.1} with hmem
  have hinf : (pTPencil f F \ (Fex ∪ mem '' Bad)).Infinite :=
    (tPencil_infinite f _ B hB).diff (hFex.union (hBad.image mem))
  obtain ⟨D0, hD0⟩ := hinf.nonempty
  obtain ⟨D1, hD1⟩ := (hinf.diff (Set.finite_singleton D0)).nonempty
  have hne : D0 ≠ D1 := fun h => hD1.2 (Set.mem_singleton_iff.2 h.symm)
  have hB' : tSupp D0 ∩ tSupp D1 = B :=
    hinter D0 hD0.1 D1 hD1.1.1 (fun h => hD0.2 (Or.inl h)) (fun h => hD1.1.2 (Or.inl h)) hne
  obtain ⟨y, hy, hS⟩ := hD0.1
  refine ⟨y, hy, fun hyB => hD0.2 (Or.inr ⟨y, hyB, hS.symm⟩), ?_⟩
  intro x hx
  have hx0 : x ∈ tSupp D0 := (hB' ▸ hx : x ∈ tSupp D0 ∩ tSupp D1).1
  obtain ⟨y', hy'D, hxy⟩ := Set.mem_iUnion₂.1 hx0
  rw [hS] at hy'D
  obtain ⟨hv', hring, -⟩ := hy'D
  refine Set.mem_iUnion₂.2 ⟨y', ?_, hxy⟩
  letI := functionFieldAlgebra f
  have hpos := KLOS.Pdeg.fibreMult_pos F hv'
  show TDeg.fDiv f F y y' ≠ 0
  unfold TDeg.fDiv fibreDiv
  rw [if_pos ⟨hv', hring⟩]
  exact_mod_cast hpos.ne'

/-- **Every fibre divisor meets every subvariety `closure {z}` of positive dimension lying in no
member.**  Proof in `Step/FibreMeets.lean` (a function with a pole only at the place of `y` is
regular on `closure {z}` if that misses the fibre, hence algebraic over `k` by properness, hence
`z` lies on a vertical divisor). -/
theorem fibre_meets (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    (B : Set X) (hB : IsTPencilWith (pTPencil f F) B) {y : CodimOne X} (hy : pVertical f F y)
    (z : X) (hz : 1 ≤ height z) (hGP : InGeneralPosition (pTPencil f F) B z) :
        (closure {z} ∩ Div.supp (TDeg.fDiv f F y)).Nonempty := by
  haveI : @Algebra.EssFiniteType k F _ _
      (by letI := functionFieldAlgebra f; exact inferInstance) :=
    KLOS.FibresB.essFiniteType_pencilField hX F hF
  obtain ⟨x, hx, hle⟩ := exists_mem_closure_pFibre f F hF hy z (hGP.1 hz)
  have hxF : x ∈ pFibre f F y := hle
  rw [pFibre_eq_iUnion hX F hF hy] at hxF
  obtain ⟨y', ⟨hv', hring⟩, hxy⟩ := Set.mem_iUnion₂.1 hxF
  refine ⟨x, hx, Set.mem_iUnion₂.2 ⟨y', ?_, hxy⟩⟩
  letI := functionFieldAlgebra f
  have hpos := KLOS.Pdeg.fibreMult_pos F hv'
  show TDeg.fDiv f F y y' ≠ 0
  unfold TDeg.fDiv fibreDiv
  rw [if_pos ⟨hv', hring⟩]
  exact_mod_cast hpos.ne'


omit [IsProper f] in
theorem genericPoint_notMem_supp (D : Div X) : genericPoint X ∉ Div.supp D := by
  intro h
  simp only [Div.supp, Set.mem_iUnion, Function.mem_support] at h
  obtain ⟨y, -, hy⟩ := h
  have h1 : y.1 ⤳ genericPoint X := specializes_iff_mem_closure.2 hy
  have h2 : genericPoint X ⤳ y.1 := genericPoint_specializes _
  have h3 : y.1 = genericPoint X := (h1.antisymm h2).eq
  have h4 : coheight (genericPoint X) = 0 := by
    rw [Order.coheight_eq_zero]
    intro b hb
    exact genericPoint_specializes b
  have := y.2
  rw [h3, h4] at this
  exact absurd this (by simp)

omit [IsProper f] in
/-- The zero locus of the canonical section `1` of `𝒪(D)` is `Supp D`. -/
theorem zeroSetOf_odOne' {D : Div X} (hD : D.IsLocPrincipal) (hD0 : 0 ≤ D) :
    haveI := OD_isInvertibleModule hD
    zeroSetOf (OD D) (odOne D hD0) = Div.supp D := by
  haveI := OD_isInvertibleModule hD
  have hs : odSecVal D (odOne D hD0) ≠ 0 := by
    show (1 : X.functionField) ≠ 0
    exact one_ne_zero
  ext z
  have := mem_nonvanishingLocus_od_iff hD (odOne D hD0) hs z
  unfold zeroSetOf
  rw [Set.mem_compl_iff, this, not_not]
  have h1 : odSecVal D (odOne D hD0) = 1 := rfl
  rw [h1]
  have : divisorOf (1 : X.functionField) + D = D := by
    funext y; simp [divisorOf, ord_one]
  rw [this]

omit [IsProper f] in
/-- `genVal` of the canonical section `1` of `𝒪(D)` is nonzero. -/
theorem genVal_odOne_ne_zero {D : Div X} (hD : D.IsLocPrincipal) (hD0 : 0 ≤ D) :
    haveI := OD_isInvertibleModule hD
    genVal (OD D) (odOne D hD0) ≠ 0 := by
  haveI := OD_isInvertibleModule hD
  refine genVal_ne_zero_of_notMem_zeroSetOf (y := genericPoint X) ?_
  rw [zeroSetOf_odOne' hD hD0]
  exact genericPoint_notMem_supp D

theorem supp_nsmul (D : Div X) {m : ℕ} (hm : 0 < m) : Div.supp (m • D) = Div.supp D := by
  unfold Div.supp
  congr 1
  ext y
  simp [Function.mem_support, Nat.pos_iff_ne_zero.mp hm]

/-- **The Cartier-ised fibre** of a `ℚ`-Cartier pencil: `M = 𝒪(mΔ)` with its canonical section
`1_{mΔ}`. -/
theorem exists_fibre_section_aux (hX : NPVar X k f) (𝒟 : Set (Set (CodimOne X)))
    (hQ : IsQCartierPencilCof f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B) :
    ∃ (M : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M)
      (t : Γ(M, ⊤)) (p q : ℕ), 0 < p ∧ 0 < q ∧
      B ⊆ zeroSupp M t ∧ zeroSupp M t ⊆ B ∪ ⋃ D ∈ 𝒟, tSupp D ∧
      (∀ c : X, IsCurvePt c → Disjoint (closure {c}) B → (∀ D ∈ 𝒟, c ∉ tSupp D) →
        (p : ℤ) * cycleDegree k f M c = (q : ℤ) * ((tDeg 𝒟 c).toNat : ℤ)) ∧
      (∀ z : X, 1 ≤ height z → InGeneralPosition 𝒟 B z → (closure {z} ∩ zeroSupp M t).Nonempty) := by
  obtain ⟨F, hFtr, hFc, h𝒟, hfib⟩ := hQ
  have hF : PencilField.IsPencil f F := hFtr
  have h𝒟' : 𝒟 = pTPencil f F := h𝒟
  subst h𝒟'
  obtain ⟨y, hy, hyB, hBy⟩ := exists_vertical_base_subset hX F hF B hB _ hfib
  have hyQ : IsQCartier (TDeg.fDiv f F y) := by
    by_contra hbad; exact hyB ⟨hy, hbad⟩
  obtain ⟨m, hm, hloc⟩ := TDeg.exists_isLocPrincipal_multiple hX F hF hy hyQ
  haveI := OD_isInvertibleModule hloc
  have hE0 : 0 ≤ m • TDeg.fDiv f F y := by
    intro y'
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
    refine mul_nonneg (Nat.cast_nonneg m) ?_
    unfold TDeg.fDiv fibreDiv
    split_ifs <;> simp
  have hzs : zeroSupp (OD (m • TDeg.fDiv f F y)) (odOne _ hE0) = Div.supp (TDeg.fDiv f F y) := by
    have h1 := ODB.zeroSchemeOfSection_support_eq_zeroSetOf (OD (m • TDeg.fDiv f F y))
      (genVal_odOne_ne_zero hloc hE0)
    change ((Stacks.Chow.zeroSchemeOfSection X _ _).support : Set X) = _
    rw [h1, zeroSetOf_odOne' hloc hE0, supp_nsmul _ hm]
  obtain ⟨p0, q0, hp0, hq0, hpq0⟩ := TDeg.tDeg_proportional hX F hF hFc _ rfl B hB hy m hm hloc
  refine ⟨OD (m • TDeg.fDiv f F y), inferInstance, odOne _ hE0, p0, q0, hp0, hq0, ?_, ?_, ?_, ?_⟩
  · rw [hzs]; exact hBy
  · rw [hzs]
    intro x hx
    exact Or.inr (by simpa using supp_fDiv_subset F y 1 (by simpa using hx))
  · intro c hc hdisj hmem
    have hnn := TDeg.cycleDegree_OD_nonneg hX F hF hFc _ rfl B hB hy m hm hloc c hc hdisj
    have h := hpq0 c hc hdisj
    have hne : tDeg (pTPencil f F) c ≠ ⊤ := by
      intro htop
      rw [htop] at h
      have : (q0 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by exact_mod_cast hq0.ne')
      rw [this] at h
      exact ENat.coe_ne_top _ h.symm
    obtain ⟨n, hn⟩ : ∃ n : ℕ, tDeg (pTPencil f F) c = n := ⟨_, (ENat.coe_toNat hne).symm⟩
    rw [hn] at h
    have hnat : q0 * n = p0 * (cycleDegree k f (OD (m • TDeg.fDiv f F y)) c).toNat := by
      exact_mod_cast h
    rw [hn, ENat.toNat_coe]
    generalize cycleDegree k f (OD (m • TDeg.fDiv f F y)) c = d at hnn hnat ⊢
    obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
    rw [Int.toNat_natCast] at hnat
    exact_mod_cast hnat.symm
  · intro z hz hGP
    rw [hzs]
    exact fibre_meets hX F hF B hB hy z hz hGP

end KLOS.P648.Step

end
