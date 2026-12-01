module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.Topology.Algebra.Group.Subgroup
public import CFSG.Walter.W67.Section5.Lemma57

/-!
# D1 node NVS: basic facts about not virtually solvable subgroups

Blueprint node NVS. Main results: `NotVirtuallySolvable.of_surjective`, `NotVirtuallySolvable.mono`, `isSolvable_topologicalClosure`, `NVS.comp_injective`, `NVS.comp_surjective`, `not_isSolvable_of_finiteIndex`. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Sections 4–6 (Zariski-density replaced by not virtual solvability).
-/

@[expose] public section

open Matrix
open scoped Pointwise
set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

/-- Not virtual solvability pulls back along a surjection of the subgroups. -/
theorem NotVirtuallySolvable.of_surjective {G G' : Type} [Group G] [Group G'] {L : Subgroup G}
    {L' : Subgroup G'} (f : L →* L') (hf : Function.Surjective f)
    (h : NotVirtuallySolvable L') : NotVirtuallySolvable L := by
  intro H hH hsol
  haveI : Group.IsSolvable H := hsol
  have := Subgroup.FiniteIndex.map_of_surjective H hf
  refine h (H.map f) this ?_
  exact solvable_of_surjective (f := f.subgroupMap H) (f.subgroupMap_surjective H)

/-- Not virtual solvability passes to larger subgroups. -/
theorem NotVirtuallySolvable.mono {G : Type} [Group G] {L M : Subgroup G} (hLM : L ≤ M)
    (hL : NotVirtuallySolvable L) : NotVirtuallySolvable M := by
  intro H hH hsol
  haveI : Group.IsSolvable H := hsol
  refine hL (H.comap (Subgroup.inclusion hLM)) inferInstance ?_
  exact solvable_of_solvable_injective (f := (Subgroup.inclusion hLM).subgroupComap H)
    (fun x y hxy => Subtype.ext
      (Subgroup.inclusion_injective hLM (congrArg Subtype.val hxy)))


section closure

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The `n`-th term of the derived series of `T`, as a subgroup of `H`. -/
def dser (n : ℕ) (T : Subgroup H) : Subgroup H := (derivedSeries T n).map T.subtype

/-- The zeroth derived-series term of `T` is `T`. -/
theorem dser_zero (T : Subgroup H) : dser 0 T = T := by
  rw [dser, derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- The `(n+1)`-st term of the derived series is the commutator of the `n`-th with itself. -/
theorem dser_succ (n : ℕ) (T : Subgroup H) : dser (n + 1) T = ⁅dser n T, dser n T⁆ := by
  simp [dser, derivedSeries_succ, Subgroup.map_commutator]

/-- A subgroup is solvable iff some term of its derived series is trivial. -/
theorem isSolvable_iff_dser (T : Subgroup H) : IsSolvable T ↔ ∃ n, dser n T = ⊥ := by
  change Group.IsSolvable T ↔ _
  rw [Group.isSolvable_def]
  refine exists_congr fun n => ?_
  rw [dser, Subgroup.map_eq_bot_iff, Subgroup.ker_subtype, le_bot_iff]

/-- The derived series commutes with topological closure up to inclusion. -/
theorem dser_closure_le (n : ℕ) (T : Subgroup H) :
    dser n T.topologicalClosure ≤ (dser n T).topologicalClosure := by
  induction n with
  | zero => simpa [dser_zero] using Subgroup.topologicalClosure_mono (le_refl T)
  | succ n ih =>
    rw [dser_succ]
    refine Subgroup.commutator_le.2 fun x hx y hy => ?_
    have hx' : x ∈ closure ((dser n T : Subgroup H) : Set H) := ih hx
    have hy' : y ∈ closure ((dser n T : Subgroup H) : Set H) := ih hy
    have hc : Continuous (Function.uncurry fun a b : H => a * b * a⁻¹ * b⁻¹) := by
      show Continuous (fun p : H × H => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)
      fun_prop
    have := map_mem_closure₂ (u := ((dser (n + 1) T : Subgroup H) : Set H)) hc hx' hy'
      (fun a ha b hb => by
        rw [dser_succ]; exact Subgroup.commutator_mem_commutator ha hb)
    exact this

variable [T2Space H]

/-- The topological closure of a solvable subgroup is solvable. -/
theorem isSolvable_topologicalClosure (T : Subgroup H) (hT : IsSolvable T) :
    IsSolvable T.topologicalClosure := by
  obtain ⟨n, hn⟩ := (isSolvable_iff_dser T).1 hT
  refine (isSolvable_iff_dser _).2 ⟨n, ?_⟩
  have := dser_closure_le n T
  rw [hn] at this
  refine le_antisymm (this.trans ?_) bot_le
  intro x hx
  have : x ∈ closure ((⊥ : Subgroup H) : Set H) := hx
  rw [Subgroup.coe_bot, closure_singleton] at this
  simpa using this

end closure

/-- A subgroup whose closure contains a not virtually solvable subgroup `M` is itself not
virtually solvable (closures of solvable subgroups are solvable in a Hausdorff group). -/
theorem NotVirtuallySolvable.of_le_closure {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] {L M : Subgroup H} (hM : M ≤ L.topologicalClosure)
    (h : NotVirtuallySolvable M) : NotVirtuallySolvable L := by
  intro H0 hH0 hsol
  haveI : Group.IsSolvable H0 := hsol
  set A : Subgroup H := H0.map L.subtype with hA
  have hAsol : IsSolvable A := by
    change Group.IsSolvable A
    exact solvable_of_solvable_injective (f := (H0.equivMapOfInjective L.subtype
      L.subtype_injective).symm.toMonoidHom) (MulEquiv.injective _)
  set C : Subgroup H := A.topologicalClosure with hC
  have hCsol : IsSolvable C := isSolvable_topologicalClosure A hAsol
  -- `C` has finite index in `closure L`
  set CL : Subgroup H := L.topologicalClosure with hCL
  have hLCL : L ≤ CL := Subgroup.le_topologicalClosure L
  have hAC : A ≤ C := Subgroup.le_topologicalClosure A
  haveI : Finite (L ⧸ H0) := H0.finite_quotient_of_finiteIndex
  letI : Fintype (L ⧸ H0) := Fintype.ofFinite _
  let g : (L ⧸ H0) → CL := fun i => ⟨((Quotient.out i : L) : H), hLCL (Quotient.out i).2⟩
  let C' : Subgroup CL := C.comap CL.subtype
  have hcover : ⋃ i ∈ (Finset.univ : Finset (L ⧸ H0)), g i • (C' : Set CL) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have hU : IsClosed (⋃ i : L ⧸ H0, (((g i : CL) : H)) • (C : Set H)) := by
      refine isClosed_iUnion_of_finite fun i => ?_
      exact (Subgroup.isClosed_topologicalClosure A).smul _
    have hLU : (L : Set H) ⊆ ⋃ i : L ⧸ H0, (((g i : CL) : H)) • (C : Set H) := by
      intro l hl
      let l' : L := ⟨l, hl⟩
      obtain ⟨h0, hh0⟩ := QuotientGroup.mk_out_eq_mul H0 l'
      refine Set.mem_iUnion.2 ⟨(QuotientGroup.mk l' : L ⧸ H0), ?_⟩
      rw [mem_leftCoset_iff]
      have h1 : ((g (QuotientGroup.mk l') : CL) : H) = l * (h0 : L) := by
        simp only [g]
        rw [hh0]; rfl
      rw [h1]
      refine hAC ?_
      refine ⟨(h0 : L)⁻¹, H0.inv_mem h0.2, ?_⟩
      simp
    have : (CL : Set H) ⊆ ⋃ i : L ⧸ H0, (((g i : CL) : H)) • (C : Set H) :=
      closure_minimal hLU hU
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (this x.2)
    refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_univ _, ?_⟩
    rw [mem_leftCoset_iff]
    exact (mem_leftCoset_iff ((g i : CL) : H)).1 hi
  haveI : C'.FiniteIndex := Subgroup.finiteIndex_of_leftCoset_cover_const hcover
  let D : Subgroup M := C.comap M.subtype
  have hD : D = C'.comap (Subgroup.inclusion hM) := rfl
  haveI : D.FiniteIndex := by rw [hD]; infer_instance
  refine h D this ?_
  haveI : Group.IsSolvable C := hCsol
  exact solvable_of_solvable_injective (f := M.subtype.subgroupComap C)
    (fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z : C => (z : H)) hxy)))


/-- The surjection of ranges `φ.range → (j ∘ φ).range`. -/
def rangeComp {G H H' : Type} [Group G] [Group H] [Group H'] (φ : G →* H) (j : H →* H') :
    φ.range →* (j.comp φ).range :=
  (j.comp φ.range.subtype).codRestrict (j.comp φ).range (by
    rintro ⟨_, g, rfl⟩
    exact ⟨g, rfl⟩)

/-- `rangeComp φ j` is surjective. -/
theorem rangeComp_surjective {G H H' : Type} [Group G] [Group H] [Group H'] (φ : G →* H)
    (j : H →* H') : Function.Surjective (rangeComp φ j) := by
  rintro ⟨_, g, rfl⟩
  exact ⟨⟨φ g, g, rfl⟩, rfl⟩

/-- `rangeComp φ j` is injective when `j` is. -/
theorem rangeComp_injective {G H H' : Type} [Group G] [Group H] [Group H'] (φ : G →* H)
    (j : H →* H') (hj : Function.Injective j) : Function.Injective (rangeComp φ j) := by
  intro x y hxy
  apply Subtype.ext
  exact hj (congrArg Subtype.val hxy)

/-- If `j ∘ φ` is NVS then so is `φ`. -/
theorem NVS.of_comp {G H H' : Type} [Group G] [Group H] [Group H'] (φ : G →* H)
    (j : H →* H') (h : NVS (j.comp φ)) : NVS φ :=
  NotVirtuallySolvable.of_surjective (rangeComp φ j) (rangeComp_surjective φ j) h

/-- For injective `j`, `j ∘ φ` is NVS iff `φ` is. -/
theorem NVS.comp_injective {G H H' : Type} [Group G] [Group H] [Group H'] (φ : G →* H)
    (j : H →* H') (hj : Function.Injective j) : NVS (j.comp φ) ↔ NVS φ := by
  refine ⟨NVS.of_comp φ j, fun h => ?_⟩
  let e := MulEquiv.ofBijective (rangeComp φ j) ⟨rangeComp_injective φ j hj, rangeComp_surjective φ j⟩
  exact NotVirtuallySolvable.of_surjective e.symm.toMonoidHom e.symm.surjective h

/-- Precomposing with a surjection does not change NVS. -/
theorem NVS.comp_surjective {G G' H : Type} [Group G] [Group G'] [Group H] (q : G' →* G)
    (hq : Function.Surjective q) (φ : G →* H) : NVS (φ.comp q) ↔ NVS φ := by
  have : (φ.comp q).range = φ.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 hq, ← MonoidHom.range_eq_map]
  unfold NVS
  rw [this]


section gamma

open Matrix.SpecialLinearGroup in
/-- Transvection by `m·b` is the `m`-th power of the transvection by `b`. -/
theorem transvection_nsmul {R : Type} [CommRing R] {i j : Fin 2} (h : i ≠ j) (b : R) (m : ℕ) :
    SpecialLinearGroup.transvection h ((m : R) * b) = SpecialLinearGroup.transvection h b ^ m := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    ext
    simp [SpecialLinearGroup.transvection_coe]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, SpecialLinearGroup.transvection_add, ih, pow_succ]

/-- `SpecialLinearGroup.map` carries a transvection to the transvection of the image. -/
theorem map_transvection {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {i j : Fin 2}
    (h : i ≠ j) (b : R) :
    SpecialLinearGroup.map f (SpecialLinearGroup.transvection h b) =
      SpecialLinearGroup.transvection h (f b) := by
  ext a c
  simp [SpecialLinearGroup.transvection_coe, Matrix.single_apply]

/-- If a subgroup `N` of `PSL(2, ℤ)` contains the `k`-th power of the elementary matrices,
and `p ∤ k`, then its image in `PSL(2, 𝔽_p)` is everything. -/
theorem image_top (p k : ℕ) [Fact p.Prime] (hpk : ¬ p ∣ k) (N : Subgroup (PSL2 ℤ))
    (hN : ∀ g : PSL2 ℤ, g ^ k ∈ N) :
    N.map (PSL2.map (Int.castRingHom (ZMod p))) = ⊤ := by
  set θ := PSL2.map (Int.castRingHom (ZMod p)) with hθ
  refine eq_top_iff.2 fun x hx => ?_
  obtain ⟨A, rfl⟩ := PSL2.proj_surjective x
  clear hx
  have hk : ((k : ℕ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  induction A using Matrix.SL2.transvection_induction with
  | htransvec i j h c =>
    set kk : ZMod p := (k : ZMod p)
    have hc : c = ((c * kk⁻¹).val : ZMod p) * kk := by
      rw [ZMod.natCast_zmod_val]; field_simp
    rw [hc, transvection_nsmul, map_pow]
    refine Subgroup.pow_mem _ ?_ _
    have : PSL2.proj (SpecialLinearGroup.transvection h kk) =
        θ ((PSL2.proj (SpecialLinearGroup.transvection h (1 : ℤ))) ^ k) := by
      rw [map_pow, hθ, PSL2.map_proj, map_transvection, map_one, ← map_pow, ← transvection_nsmul, mul_one]
    rw [this]
    exact Subgroup.mem_map_of_mem _ (hN _)
  | hmul A B hA hB =>
    rw [map_mul]
    exact Subgroup.mul_mem _ hA hB

/-- Finite-index subgroups of `Γ` are not solvable. -/
theorem not_isSolvable_of_finiteIndex (H : Subgroup Γ) [H.FiniteIndex] : ¬ IsSolvable H := by
  intro hsol
  haveI : Group.IsSolvable H := hsol
  let ψ : PSL2 ℤ →* Γ := PSL2.map (Int.castRingHom 𝓞)
  have hψ : Function.Injective ψ := PSL2.map_injective (RingHom.injective_int _)
  let K : Subgroup (PSL2 ℤ) := H.comap ψ
  haveI : K.FiniteIndex := inferInstance
  haveI : Group.IsSolvable K := solvable_of_solvable_injective (f := ψ.subgroupComap H)
    (fun x y hxy => Subtype.ext (hψ (congrArg Subtype.val hxy)))
  haveI : K.normalCore.FiniteIndex := K.finiteIndex_normalCore
  haveI : Group.IsSolvable K.normalCore :=
    solvable_of_solvable_injective (f := Subgroup.inclusion K.normalCore_le)
      (Subgroup.inclusion_injective _)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (K.normalCore.index + 5)
  haveI : Fact p.Prime := ⟨hpp⟩
  have hk : 0 < K.normalCore.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hpk : ¬ p ∣ K.normalCore.index := Nat.not_dvd_of_pos_of_lt hk (by omega)
  have hS := image_top p K.normalCore.index hpk K.normalCore
    (fun g => Subgroup.pow_index_mem K.normalCore g)
  let f : K.normalCore →* PSL2 (ZMod p) :=
    (PSL2.map (Int.castRingHom (ZMod p))).comp K.normalCore.subtype
  have hf : Function.Surjective f := by
    intro y
    have : y ∈ K.normalCore.map (PSL2.map (Int.castRingHom (ZMod p))) := by
      rw [hS]; trivial
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨⟨x, hx⟩, rfl⟩
  haveI : Group.IsSolvable (PSL2 (ZMod p)) := solvable_of_surjective hf
  refine CFSG.Walter.W67.Sec57.not_isSolvable_psl2 (F := ZMod p) ?_ this
  rw [Nat.card_zmod]
  omega

end gamma

/-- `Γ = PSL(2, ℤ[ω])` is not virtually solvable (e.g. it contains `PSL(2, ℤ)`, which surjects
onto the simple groups `PSL(2, 𝔽_p)`, `p ≥ 5`, or contains a free group). -/
theorem nvs_Γ : NVS (MonoidHom.id Γ) := by
  intro H' hH' hsol
  haveI : Group.IsSolvable H' := hsol
  let e : (MonoidHom.id Γ).range ≃* Γ :=
    MulEquiv.ofBijective (MonoidHom.id Γ).range.subtype
      ⟨Subgroup.subtype_injective _, fun g => ⟨⟨g, g, rfl⟩, rfl⟩⟩
  haveI : (H'.map e.toMonoidHom).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective H' e.surjective
  refine not_isSolvable_of_finiteIndex (H'.map e.toMonoidHom) ?_
  exact (solvable_of_surjective (f := e.toMonoidHom.subgroupMap H')
    (e.toMonoidHom.subgroupMap_surjective H') : Group.IsSolvable _)

end AbsoluteProfiniteRigidity.Submission.D1
