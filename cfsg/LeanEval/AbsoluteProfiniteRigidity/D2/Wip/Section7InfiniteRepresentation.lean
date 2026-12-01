module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiPresentationGenerators
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7ExceptionalFinite
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SmallTriangleFinite

@[expose] public section

namespace Submission.Section7InfiniteRepresentation

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.Section7Presentation
open Submission.BianchiPresentationGenerators
open Submission.Section7TraceNormalization
open Submission.Section7ExceptionalFinite

universe u

lemma finite_of_first_generator_eq_one
    {G : Type u} [Group G] {x y z : G}
    (hrel : SatisfiesRelators x y z)
    (hgen : Subgroup.closure ({x, y, z} : Set G) = ⊤)
    (hx1 : x = 1) : Finite G := by
  rcases hrel with ⟨hx, hy, hz, hyx, hzx, hyz⟩
  have hyMul : y * y = 1 := by simpa only [pow_two] using hy
  have hpr : (y * (y * z)) ^ 2 = 1 := by
    have hword : y * (y * z) = z := by
      calc
        y * (y * z) = (y * y) * z := by group
        _ = z := by rw [hyMul]; simp
    rw [hword, hz]
  let L : Subgroup G := Subgroup.closure ({y, y * z} : Set G)
  have hyL : y ∈ L := Subgroup.subset_closure (by simp [L])
  have hyrL : y * z ∈ L := Subgroup.subset_closure (by simp [L])
  have hzL : z ∈ L := by
    have h := L.mul_mem (L.inv_mem hyL) hyrL
    simpa [hyMul] using h
  have hxL : x ∈ L := by rw [hx1]; exact L.one_mem
  have hpair : Subgroup.closure ({y, y * z} : Set G) = ⊤ := by
    change L = ⊤
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hxL
    · exact hyL
    · exact hzL
  exact Submission.SmallTriangleFinite.Triangle232.finite_of_pair_generates_of_orders_two_three_two
    hy hyz hpr hpair

lemma finite_of_second_generator_eq_one
    {G : Type u} [Group G] {x y z : G}
    (hrel : SatisfiesRelators x y z)
    (hgen : Subgroup.closure ({x, y, z} : Set G) = ⊤)
    (hy1 : y = 1) : Finite G := by
  rcases hrel with ⟨hx, hy, hz, hyx, hzx, hyz⟩
  have hr : (x⁻¹) ^ 3 = 1 := by rw [inv_pow, hx, inv_one]
  let L : Subgroup G := Subgroup.closure ({z, x⁻¹} : Set G)
  have hzL : z ∈ L := Subgroup.subset_closure (by simp [L])
  have hxiL : x⁻¹ ∈ L := Subgroup.subset_closure (by simp [L])
  have hxL : x ∈ L := by simpa using L.inv_mem hxiL
  have hyL : y ∈ L := by rw [hy1]; exact L.one_mem
  have hpair : Subgroup.closure ({z, x⁻¹} : Set G) = ⊤ := by
    change L = ⊤
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hxL
    · exact hyL
    · exact hzL
  exact Submission.SmallTriangleFinite.Triangle233.finite_of_pair_generates_of_orders_two_three_three
    hz hr hzx hpair

lemma finite_of_third_generator_eq_one
    {G : Type u} [Group G] {x y z : G}
    (hrel : SatisfiesRelators x y z)
    (hgen : Subgroup.closure ({x, y, z} : Set G) = ⊤)
    (hz1 : z = 1) : Finite G := by
  rcases hrel with ⟨hx, hy, hz, hyx, hzx, hyz⟩
  have hr : (x⁻¹) ^ 3 = 1 := by rw [inv_pow, hx, inv_one]
  let L : Subgroup G := Subgroup.closure ({y, x⁻¹} : Set G)
  have hyL : y ∈ L := Subgroup.subset_closure (by simp [L])
  have hxiL : x⁻¹ ∈ L := Subgroup.subset_closure (by simp [L])
  have hxL : x ∈ L := by simpa using L.inv_mem hxiL
  have hzL : z ∈ L := by rw [hz1]; exact L.one_mem
  have hpair : Subgroup.closure ({y, x⁻¹} : Set G) = ⊤ := by
    change L = ⊤
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hxL
    · exact hyL
    · exact hzL
  exact Submission.SmallTriangleFinite.Triangle233.finite_of_pair_generates_of_orders_two_three_three
    hy hr hyx hpair

lemma finite_of_last_product_eq_one
    {G : Type u} [Group G] {x y z : G}
    (hrel : SatisfiesRelators x y z)
    (hgen : Subgroup.closure ({x, y, z} : Set G) = ⊤)
    (hyz1 : y * z = 1) : Finite G := by
  rcases hrel with ⟨hx, hy, hz, hyx, hzx, hyz⟩
  have hr : (x⁻¹) ^ 3 = 1 := by rw [inv_pow, hx, inv_one]
  have hzEq : z = y⁻¹ := eq_inv_of_mul_eq_one_right hyz1
  let L : Subgroup G := Subgroup.closure ({y, x⁻¹} : Set G)
  have hyL : y ∈ L := Subgroup.subset_closure (by simp [L])
  have hxiL : x⁻¹ ∈ L := Subgroup.subset_closure (by simp [L])
  have hxL : x ∈ L := by simpa using L.inv_mem hxiL
  have hzL : z ∈ L := by rw [hzEq]; exact L.inv_mem hyL
  have hpair : Subgroup.closure ({y, x⁻¹} : Set G) = ⊤ := by
    change L = ⊤
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hxL
    · exact hyL
    · exact hzL
  exact Submission.SmallTriangleFinite.Triangle233.finite_of_pair_generates_of_orders_two_three_three
    hy hr hyx hpair

lemma first_generator_eq_one_of_second_mixed_eq_one
    {G : Type u} [Group G] {x y : G}
    (hx : x ^ 3 = 1) (hy : y ^ 2 = 1)
    (hmix : y * x⁻¹ = 1) : x = 1 := by
  have hyx : y = x := by
    have h := eq_inv_of_mul_eq_one_left hmix
    simpa using h
  have hx2 : x ^ 2 = 1 := by simpa [hyx] using hy
  calc
    x = x ^ 3 * (x ^ 2)⁻¹ := by group
    _ = 1 := by rw [hx, hx2]; simp

/-- In an infinite generated model of the six Section 7 relators, none of
the six short words can collapse. -/
theorem short_words_nontrivial_of_infinite
    {G : Type u} [Group G] [Infinite G] {x y z : G}
    (hrel : SatisfiesRelators x y z)
    (hgen : Subgroup.closure ({x, y, z} : Set G) = ⊤) :
    x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 ∧
      y * x⁻¹ ≠ 1 ∧ z * x⁻¹ ≠ 1 ∧ y * z ≠ 1 := by
  rcases hrel with ⟨hx, hy, hz, hyx, hzx, hyz⟩
  have hrel' : SatisfiesRelators x y z := ⟨hx, hy, hz, hyx, hzx, hyz⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx1
    letI : Finite G := finite_of_first_generator_eq_one hrel' hgen hx1
    exact not_finite G
  · intro hy1
    letI : Finite G := finite_of_second_generator_eq_one hrel' hgen hy1
    exact not_finite G
  · intro hz1
    letI : Finite G := finite_of_third_generator_eq_one hrel' hgen hz1
    exact not_finite G
  · intro hmix
    have hx1 := first_generator_eq_one_of_second_mixed_eq_one hx hy hmix
    letI : Finite G := finite_of_first_generator_eq_one hrel' hgen hx1
    exact not_finite G
  · intro hmix
    have hx1 := first_generator_eq_one_of_second_mixed_eq_one hx hz hmix
    letI : Finite G := finite_of_first_generator_eq_one hrel' hgen hx1
    exact not_finite G
  · intro hlast
    letI : Finite G := finite_of_last_product_eq_one hrel' hgen hlast
    exact not_finite G

theorem short_words_nontrivial_of_infinite_closure
    {G : Type u} [Group G] {x y z : G}
    (hrel : SatisfiesRelators x y z)
    [Infinite (Subgroup.closure ({x, y, z} : Set G))] :
    x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 ∧
      y * x⁻¹ ≠ 1 ∧ z * x⁻¹ ≠ 1 ∧ y * z ≠ 1 := by
  let H : Subgroup G := Subgroup.closure ({x, y, z} : Set G)
  have hxH : x ∈ H := Subgroup.subset_closure (by simp [H])
  have hyH : y ∈ H := Subgroup.subset_closure (by simp [H])
  have hzH : z ∈ H := Subgroup.subset_closure (by simp [H])
  let xH : H := ⟨x, hxH⟩
  let yH : H := ⟨y, hyH⟩
  let zH : H := ⟨z, hzH⟩
  letI : Infinite H := inferInstance
  have hrelH : SatisfiesRelators xH yH zH := by
    rcases hrel with ⟨hx, hy, hz, hyx, hzx, hyz⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext
    · exact hx
    · exact hy
    · exact hz
    · exact hyx
    · exact hzx
    · exact hyz
  let L : Subgroup H := Subgroup.closure ({xH, yH, zH} : Set H)
  have hxL : xH ∈ L := Subgroup.subset_closure (by simp [L])
  have hyL : yH ∈ L := Subgroup.subset_closure (by simp [L])
  have hzL : zH ∈ L := Subgroup.subset_closure (by simp [L])
  have hgenH : Subgroup.closure ({xH, yH, zH} : Set H) = ⊤ := by
    change L = ⊤
    apply top_unique
    intro g hg
    refine Subgroup.closure_induction (p := fun w hw ↦
      (⟨w, hw⟩ : H) ∈ L) ?_ L.one_mem ?_ ?_ g.property
    · intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · simpa only [xH] using hxL
      · simpa only [yH] using hyL
      · simpa only [zH] using hzL
    · intro w v hw hv hwL hvL
      exact L.mul_mem hwL hvL
    · intro w hw hwL
      exact L.inv_mem hwL
  rcases short_words_nontrivial_of_infinite hrelH hgenH with
    ⟨hnx, hny, hnz, hnyx, hnzx, hnyz⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx1
    apply hnx
    apply Subtype.ext
    exact hx1
  · intro hy1
    apply hny
    apply Subtype.ext
    exact hy1
  · intro hz1
    apply hnz
    apply Subtype.ext
    exact hz1
  · intro hmix
    apply hnyx
    apply Subtype.ext
    exact hmix
  · intro hmix
    apply hnzx
    apply Subtype.ext
    exact hmix
  · intro hmix
    apply hnyz
    apply Subtype.ext
    exact hmix

lemma isScalar_of_sl2_mem_center
    {K : Type u} [CommRing K] (A : SL2 K)
    (hA : A ∈ Subgroup.center (SL2 K)) :
    IsScalar (A : Matrix (Fin 2) (Fin 2) K) := by
  refine ⟨(A : Matrix (Fin 2) (Fin 2) K) 0 0, ?_⟩
  exact (Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center hA 0).symm

lemma projectivelyNontrivial_of_projectivization_ne_one
    {K : Type u} [Field K] (A : SL2 K)
    (hA : projectivizationHom K A ≠ 1) : ProjectivelyNontrivial A := by
  intro hscalar
  obtain ⟨r, hr⟩ := hscalar
  have hcenter : A ∈ Subgroup.center (SL2 K) := by
    rw [Subgroup.mem_center_iff]
    intro X
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hc := Matrix.scalar_commute r (fun r' ↦ mul_comm r r')
      (X : Matrix (Fin 2) (Fin 2) K)
    change (((X : Matrix (Fin 2) (Fin 2) K) * A) i j) =
      (((A : Matrix (Fin 2) (Fin 2) K) * X) i j)
    rw [hr]
    exact congrFun (congrFun hc.eq.symm i) j
  apply hA
  exact (QuotientGroup.eq_one_iff A).2 hcenter

lemma projectivePowerScalar_of_projectivization_pow_eq_one
    {K : Type u} [Field K] (A : SL2 K) (n : ℕ)
    (hpow : (projectivizationHom K A) ^ n = 1) :
    ProjectivePowerScalar A n := by
  have hquot : projectivizationHom K (A ^ n) = 1 := by
    simpa only [map_pow] using hpow
  have hcenter : A ^ n ∈ Subgroup.center (SL2 K) :=
    (QuotientGroup.eq_one_iff (A ^ n)).1 hquot
  exact isScalar_of_sl2_mem_center (A ^ n) hcenter

/-- An infinite projective triple satisfying the six Bianchi relators has
special-linear lifts whose normalized traces lie on the Eisenstein Fricke
component.  Both the original lifts and their exact central-sign changes
are retained. -/
theorem exists_eisenstein_normalized_lifts_of_infinite_projective_relators
    {K : Type u} [Field K] [CharZero K]
    (x y z : PSL2 K)
    (hrel : SatisfiesRelators x y z)
    [Infinite (Subgroup.closure ({x, y, z} : Set (PSL2 K)))] :
    ∃ A B C A' B' C' : SL2 K,
      projectivizationHom K A = x ∧
      projectivizationHom K B = y ∧
      projectivizationHom K C = z ∧
      SameProjectiveLift A A' ∧ SameProjectiveLift B B' ∧
      SameProjectiveLift C C' ∧
      slTrace A' = 1 ∧ slTrace B' = 0 ∧ slTrace C' = 0 ∧
      slTrace (A' * B') = -1 ∧ slTrace (A' * C') = -1 ∧
      slTrace (B' * C') = 1 ∧
      let t := slTrace (A' * B' * C')
      t ^ 2 - t + 1 = 0 := by
  rcases short_words_nontrivial_of_infinite_closure hrel with
    ⟨hnx, hny, hnz, hnyx, hnzx, hnyz⟩
  obtain ⟨A, hA⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center (SL2 K)) x
  obtain ⟨B, hB⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center (SL2 K)) y
  obtain ⟨C, hC⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center (SL2 K)) z
  change projectivizationHom K A = x at hA
  change projectivizationHom K B = y at hB
  change projectivizationHom K C = z at hC
  have hcert : ProjectiveRelatorCertificate A B C := by
    rcases hrel with ⟨hx, hy, hz, hyx, hzx, hyz⟩
    refine {
      xNontrivial := ?_
      yNontrivial := ?_
      zNontrivial := ?_
      yxNontrivial := ?_
      zxNontrivial := ?_
      yzNontrivial := ?_
      xCube := ?_
      ySquare := ?_
      zSquare := ?_
      yxCube := ?_
      zxCube := ?_
      yzCube := ?_ }
    · apply projectivelyNontrivial_of_projectivization_ne_one
      simpa only [hA] using hnx
    · apply projectivelyNontrivial_of_projectivization_ne_one
      simpa only [hB] using hny
    · apply projectivelyNontrivial_of_projectivization_ne_one
      simpa only [hC] using hnz
    · apply projectivelyNontrivial_of_projectivization_ne_one
      simpa only [map_mul, map_inv, hA, hB] using hnyx
    · apply projectivelyNontrivial_of_projectivization_ne_one
      simpa only [map_mul, map_inv, hA, hC] using hnzx
    · apply projectivelyNontrivial_of_projectivization_ne_one
      simpa only [map_mul, hB, hC] using hnyz
    · apply projectivePowerScalar_of_projectivization_pow_eq_one
      simpa only [hA] using hx
    · apply projectivePowerScalar_of_projectivization_pow_eq_one
      simpa only [hB] using hy
    · apply projectivePowerScalar_of_projectivization_pow_eq_one
      simpa only [hC] using hz
    · apply projectivePowerScalar_of_projectivization_pow_eq_one
      simpa only [map_mul, map_inv, hA, hB] using hyx
    · apply projectivePowerScalar_of_projectivization_pow_eq_one
      simpa only [map_mul, map_inv, hA, hC] using hzx
    · apply projectivePowerScalar_of_projectivization_pow_eq_one
      simpa only [map_mul, hB, hC] using hyz
  have hclosure :
      Subgroup.closure
        ({projectivizationHom K A, projectivizationHom K B,
          projectivizationHom K C} : Set (PSL2 K)) =
      Subgroup.closure ({x, y, z} : Set (PSL2 K)) := by
    rw [hA, hB, hC]
  letI : Infinite (Subgroup.closure
      ({projectivizationHom K A, projectivizationHom K B,
        projectivizationHom K C} : Set (PSL2 K))) := by
    rw [hclosure]
    infer_instance
  obtain ⟨A', B', C', hsameA, hsameB, hsameC, htA, htB, htC,
    htAB, htAC, htBC, ht⟩ :=
    exists_normalized_lifts_with_eisenstein_of_infinite_projective_closure
      A B C hcert
  exact ⟨A, B, C, A', B', C', hA, hB, hC,
    hsameA, hsameB, hsameC, htA, htB, htC, htAB, htAC, htBC, ht⟩


/-- Every infinite-image projective representation of the Eisenstein Bianchi
group has normalized special-linear lifts of the three explicit presentation
generators on the Eisenstein Fricke component. -/
theorem exists_eisenstein_normalized_lifts_of_infinite_bianchi_representation
    {K : Type u} [Field K] [CharZero K]
    (rho : PSL3 →* PSL2 K) [Infinite rho.range] :
    ∃ A B C A' B' C' : SL2 K,
      projectivizationHom K A = rho x ∧
      projectivizationHom K B = rho y ∧
      projectivizationHom K C = rho z ∧
      SameProjectiveLift A A' ∧ SameProjectiveLift B B' ∧
      SameProjectiveLift C C' ∧
      slTrace A' = 1 ∧ slTrace B' = 0 ∧ slTrace C' = 0 ∧
      slTrace (A' * B') = -1 ∧ slTrace (A' * C') = -1 ∧
      slTrace (B' * C') = 1 ∧
      let t := slTrace (A' * B' * C')
      t ^ 2 - t + 1 = 0 := by
  have hrel : SatisfiesRelators (rho x) (rho y) (rho z) := by
    rcases bianchi_relators with ⟨hx, hy, hz, hyx, hzx, hyz⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [map_pow, map_one] using congrArg rho hx
    · simpa only [map_pow, map_one] using congrArg rho hy
    · simpa only [map_pow, map_one] using congrArg rho hz
    · simpa only [map_pow, map_mul, map_inv, map_one] using congrArg rho hyx
    · simpa only [map_pow, map_mul, map_inv, map_one] using congrArg rho hzx
    · simpa only [map_pow, map_mul, map_one] using congrArg rho hyz
  have himage :
      rho '' ({x, y, z} : Set PSL3) =
        ({rho x, rho y, rho z} : Set (PSL2 K)) := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  have hclosure :
      Subgroup.closure ({rho x, rho y, rho z} : Set (PSL2 K)) =
        rho.range := by
    calc
      Subgroup.closure ({rho x, rho y, rho z} : Set (PSL2 K)) =
          Subgroup.closure (rho '' ({x, y, z} : Set PSL3)) := by
            rw [himage]
      _ = Subgroup.map rho (Subgroup.closure ({x, y, z} : Set PSL3)) :=
        (rho.map_closure _).symm
      _ = Subgroup.map rho ⊤ := by rw [bianchi_generators]
      _ = rho.range := (MonoidHom.range_eq_map rho).symm
  letI : Infinite
      (Subgroup.closure ({rho x, rho y, rho z} : Set (PSL2 K))) := by
    rw [hclosure]
    infer_instance
  exact exists_eisenstein_normalized_lifts_of_infinite_projective_relators
    (rho x) (rho y) (rho z) hrel


end Submission.Section7InfiniteRepresentation
