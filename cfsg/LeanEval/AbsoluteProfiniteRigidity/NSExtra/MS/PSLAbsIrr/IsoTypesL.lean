module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.AbsIrred
public import Mathlib.Algebra.Category.Grp.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineNonab
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.SimpleCount
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.ClassNumber
public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# `PSL_n(K)`, absolutely irreducible case: isomorphism types of non-abelian `L`

Overlay for `NikolovSegal.MS.PSL.isoTypes_L_le_nonabelian` (the Nikolov–Segal development).  The theorem
`isoTypes_L_le_nonabelian'` is proved via `nonabelian_prod_structure` (`L ≅ Π T_i` with simple
factors), the tensor-factor dimension count and `simple_types_le` (CFSG: the simple `T ↪ PSL_n(K)`
have `≤ |K|^{cn}` isomorphism types).

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
* Landazuri–Seitz, *On the minimal degrees of projective representations of the finite Chevalley groups*, Math. Z. 133 (1973), 43–51
* Counting isomorphism types of Lie-type simple groups of bounded order: Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, LMS Lecture Notes 129 (1990), §2.
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open NikolovSegal.MS.PSL CFSG.LocalAnalysis.ComponentInitial.LinearFlag

variable {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]


section Abstract

open Subgroup
open scoped commutatorElement

variable {G T : Type*} [Group G] [Group T] {k : ℕ}

/-- The elements of `G` whose image under `π` is supported on coordinate `i`. -/
def suppSub (π : G →* (Fin k → T)) (i : Fin k) : Subgroup G :=
  (Subgroup.pi {l | l ≠ i} (fun _ => (⊥ : Subgroup T))).comap π

/-- Membership in `suppSub π i`: all coordinates other than `i` of `π a` are trivial. -/
theorem mem_suppSub {π : G →* (Fin k → T)} {i : Fin k} {a : G} :
    a ∈ suppSub π i ↔ ∀ l, l ≠ i → π a l = 1 := by
  simp [suppSub, Subgroup.mem_pi]

/-- Elements supported on distinct coordinates have commutator in the kernel of `π`. -/
theorem comm_mem_ker_of_suppSub {π : G →* (Fin k → T)} {i j : Fin k} (hij : i ≠ j) {a b : G}
    (ha : a ∈ suppSub π i) (hb : b ∈ suppSub π j) : π ⁅a, b⁆ = 1 := by
  rw [mem_suppSub] at ha hb
  funext l
  simp only [commutatorElement_def, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
  by_cases hl : l = i
  · have : π b l = 1 := hb l (by rw [hl]; exact hij)
    simp [this]
  · simp [ha l hl]

/-- Lifts of elements supported on different coordinates commute, when `G → T^k` is a
surjection with central kernel and `T` is perfect. -/
theorem suppSub_commute (π : G →* (Fin k → T)) (hπ : Function.Surjective π)
    (hcen : ∀ g, π g = 1 → ∀ h, h * g = g * h) (hT : ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ = ⊤)
    {i j : Fin k} (hij : i ≠ j) {a b : G} (ha : a ∈ suppSub π i) (hb : b ∈ suppSub π j) :
    a * b = b * a := by
  have hcm : ∀ x ∈ suppSub π i, ⁅x, b⁆ ∈ Subgroup.center G := fun x hx =>
    Subgroup.mem_center_iff.2 fun h => hcen _ (comm_mem_ker_of_suppSub hij hx hb) h
  let f : suppSub π i →* Subgroup.center G :=
    { toFun := fun x => ⟨⁅(x : G), b⁆, hcm x x.2⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        intro x y
        apply Subtype.ext
        have key : ⁅(x : G) * y, b⁆ = x * ⁅(y : G), b⁆ * (x : G)⁻¹ * ⁅(x : G), b⁆ := by
          simp only [commutatorElement_def]; group
        have hc := Subgroup.mem_center_iff.1 (hcm y y.2) x
        show ⁅(x : G) * y, b⁆ = ⁅(x : G), b⁆ * ⁅(y : G), b⁆
        rw [key, hc, mul_inv_cancel_right]
        exact Subgroup.mem_center_iff.1 (hcm x x.2) _ }
  have hcomm : ∀ x ∈ ⁅suppSub π i, suppSub π i⁆, x * b = b * x := by
    intro x hx
    have : ⁅suppSub π i, suppSub π i⁆ ≤ Subgroup.centralizer {b} := by
      rw [Subgroup.commutator_le]
      intro g₁ h₁ g₂ h₂
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have h1 : f ⁅(⟨g₁, h₁⟩ : suppSub π i), ⟨g₂, h₂⟩⁆ = 1 := by
        rw [map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.2 (Subtype.ext
          (Subgroup.mem_center_iff.1 (f ⟨g₂, h₂⟩).2 (f ⟨g₁, h₁⟩)))
      have h2 := congrArg Subtype.val h1
      change ⁅⁅g₁, g₂⁆, z⁆ = 1 at h2
      exact (commutatorElement_eq_one_iff_mul_comm.1 h2).symm
    simpa [Subgroup.mem_centralizer_iff, eq_comm] using
      Subgroup.mem_centralizer_iff.1 (this hx) b rfl
  -- perfectness
  have hRi : (MonoidHom.mulSingle (fun _ : Fin k => T) i).range ≤ ⁅(suppSub π i).map π, (suppSub π i).map π⁆ := by
    have h1 : ⁅(MonoidHom.mulSingle (fun _ : Fin k => T) i).range, (MonoidHom.mulSingle (fun _ : Fin k => T) i).range⁆ =
        (MonoidHom.mulSingle (fun _ : Fin k => T) i).range := by
      rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, hT]
    have h2 : (MonoidHom.mulSingle (fun _ : Fin k => T) i).range ≤ (suppSub π i).map π := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨g, hg⟩ := hπ (MonoidHom.mulSingle (fun _ : Fin k => T) i t)
      refine ⟨g, ?_, hg⟩
      change g ∈ suppSub π i
      rw [mem_suppSub, hg]
      intro l hl
      simp [Pi.mulSingle_eq_of_ne hl]
    exact h1.symm.le.trans (Subgroup.commutator_mono h2 h2)
  have hmem : π a ∈ (MonoidHom.mulSingle (fun _ : Fin k => T) i).range := by
    refine ⟨π a i, ?_⟩
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [Pi.mulSingle_eq_of_ne hl, (mem_suppSub.1 ha) l hl]
  rw [← Subgroup.map_commutator] at hRi
  obtain ⟨d, hd, hda⟩ := hRi hmem
  have hk : π (d⁻¹ * a) = 1 := by rw [map_mul, map_inv, hda, inv_mul_cancel]
  have h3 := hcen _ hk b
  have h4 := hcomm d hd
  calc a * b = d * (d⁻¹ * a) * b := by group
    _ = d * (b * (d⁻¹ * a)) := by rw [mul_assoc, h3]
    _ = (d * b) * (d⁻¹ * a) := by rw [mul_assoc]
    _ = (b * d) * (d⁻¹ * a) := by rw [h4]
    _ = b * a := by group

/-- Rank bound for a central-by-`T^k` finite subgroup of `GL_n(K)`: if `G ≤ GL_n(K)` surjects onto
`T^k` (`T` perfect with an element of prime order `r ≠ char K`) with central kernel, then
`k ≤ n`. -/
theorem card_le_of_central_ext [Finite G] {n : ℕ} {K : Type*} [Field K] (ι : G →* GL (Fin n) K)
    (hι : Function.Injective ι) (π : G →* (Fin k → T)) (hπ : Function.Surjective π)
    (hcen : ∀ g, π g = 1 → ∀ h, h * g = g * h) (hT : ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ = ⊤)
    {r : ℕ} (hr : r.Prime) (hrK : (r : K) ≠ 0) (x : T) (hx : orderOf x = r) : k ≤ n := by
  classical
  have hlift : ∀ i : Fin k, ∃ a : G, π a = Pi.mulSingle i x := fun i => hπ _
  choose a ha using hlift
  have hsupp : ∀ i, a i ∈ suppSub π i := fun i => by
    rw [mem_suppSub, ha]
    intro l hl
    simp [Pi.mulSingle_eq_of_ne hl]
  have hcomm : ∀ i j, a i * a j = a j * a i := fun i j => by
    by_cases hij : i = j
    · rw [hij]
    · exact suppSub_commute π hπ hcen hT hij (hsupp i) (hsupp j)
  let s : Set G := Set.range a
  let A : Subgroup G := Subgroup.closure s
  have hsC : s ≤ Subgroup.centralizer s := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (hcomm j i)
  have hAC : A ≤ Subgroup.centralizer s := (Subgroup.closure_le _).2 hsC
  have hAA : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u := by
    intro u hu v hv
    have h1 : u ∈ Subgroup.centralizer (Subgroup.centralizer s : Set G) :=
      Subgroup.closure_le_centralizer_centralizer s hu
    exact ((Subgroup.mem_centralizer_iff.1 h1) v (hAC hv)).symm
  letI : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun u v => Subtype.ext (hAA u u.2 v v.2) }
  haveI : Finite A := inferInstance
  let ψ : A →* (Fin k → T) := π.comp A.subtype
  haveI : Finite ψ.range := Finite.of_surjective _ ψ.rangeRestrict_surjective
  let pw : A →* A := powMonoidHom r
  -- the image of `ψ` has at least `r ^ k` elements
  have hrange : r ^ k ≤ Nat.card ψ.range := by
    have hUx : Subgroup.pi Set.univ (fun _ : Fin k => Subgroup.zpowers x) ≤ ψ.range := by
      rw [Subgroup.pi_le_iff]
      intro i
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ht
      refine ⟨(⟨a i, Subgroup.subset_closure ⟨i, rfl⟩⟩ : A) ^ m, ?_⟩
      show π (a i ^ m) = _
      rw [map_zpow, ha, map_zpow]
      rfl
    have hmem : ∀ v : Fin k → Fin r, (fun i => x ^ (v i : ℕ)) ∈ ψ.range := by
      intro v
      apply hUx
      rw [Subgroup.mem_pi]
      intro i _
      exact ⟨(v i : ℕ), by simp⟩
    let g : (Fin k → Fin r) → ψ.range := fun v => ⟨_, hmem v⟩
    have hg : Function.Injective g := by
      intro v w hvw
      funext i
      have h3 : x ^ (v i : ℕ) = x ^ (w i : ℕ) := congrFun (congrArg Subtype.val hvw) i
      exact Fin.ext (pow_injOn_Iio_orderOf (x := x) (by rw [hx]; exact (v i).2)
        (by rw [hx]; exact (w i).2) h3)
    have := Nat.card_le_card_of_injective g hg
    simpa using this
  have hxr : x ^ r = 1 := hx ▸ pow_orderOf_eq_one x
  have hex : ∀ u ∈ A, π u ^ r = 1 := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [ha i]
      funext l
      by_cases hl : l = i
      · subst hl; simp [hxr]
      · simp [Pi.mulSingle_eq_of_ne hl]
    | one => simp
    | mul y z hy hz ihy ihz =>
      have hc : Commute (π y) (π z) := by
        show π y * π z = π z * π y
        rw [← map_mul, ← map_mul, hAA y hy z hz]
      rw [map_mul, hc.mul_pow, ihy, ihz, one_mul]
    | inv y hy ih => rw [map_inv, inv_pow, ih, inv_one]
  have hpwle : Nat.card pw.range ≤ Nat.card ψ.ker := by
    apply Subgroup.card_le_of_le
    rintro _ ⟨u, rfl⟩
    show ψ (u ^ r) = 1
    rw [map_pow]
    exact hex u u.2
  have hcardA1 := Subgroup.card_ker_mul_card_range ψ
  have hcardA2 := Subgroup.card_ker_mul_card_range pw
  have hpos : 0 < Nat.card pw.range := Nat.card_pos
  have hker : r ^ k ≤ Nat.card pw.ker := by
    by_contra hlt
    push Not at hlt
    have : Nat.card pw.ker * Nat.card pw.range < Nat.card ψ.ker * Nat.card ψ.range := by
      calc Nat.card pw.ker * Nat.card pw.range < r ^ k * Nat.card pw.range :=
            Nat.mul_lt_mul_of_pos_right hlt hpos
        _ ≤ r ^ k * Nat.card ψ.ker := Nat.mul_le_mul_left _ hpwle
        _ ≤ Nat.card ψ.range * Nat.card ψ.ker := Nat.mul_le_mul_right _ hrange
        _ = Nat.card ψ.ker * Nat.card ψ.range := mul_comm _ _
    omega
  -- transport to `GL`
  let θ : A →* GL (Fin n) K := ι.comp A.subtype
  have hθ : Function.Injective θ := hι.comp A.subtype_injective
  let E : Subgroup (GL (Fin n) K) := pw.ker.map θ
  haveI : Finite E := Finite.of_surjective (fun u : pw.ker => (⟨θ u, u, u.2, rfl⟩ : E))
    (by rintro ⟨_, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩)
  haveI : IsMulCommutative E := ⟨⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    apply Subtype.ext
    show θ a * θ b = θ b * θ a
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩
  have hexp : ∀ y ∈ E, y ^ r = 1 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← map_pow]
    have : u ^ r = 1 := hu
    rw [this, map_one]
  have hle := NikolovSegal.MS.LieC.card_le_pow_of_exponent hr hrK E inferInstance hexp
  have hEc : Nat.card E = Nat.card pw.ker := (Nat.card_congr (pw.ker.equivMapOfInjective θ hθ).toEquiv).symm
  rw [hEc] at hle
  exact (Nat.pow_le_pow_iff_right hr.one_lt).mp (hker.trans hle)

/-- An internal direct product (`SimpleProdIn`) of a finite group is isomorphic to the external
product `Π i, T i`. -/
theorem nonempty_mulEquiv_pi_of_simpleProdIn [Finite G] {M N : Subgroup G} {m : ℕ}
    {T : Fin m → Subgroup G} (h : NikolovSegal.MS.ONS.SimpleProdIn M N m T) :
    Nonempty (N ≃* ((i : Fin m) → T i)) := by
  have hcomm : Pairwise fun i j : Fin m => ∀ x y : G, x ∈ T i → y ∈ T j → Commute x y :=
    fun i j hij x y hx hy => h.comm i j hij x hx y hy
  let φ := Subgroup.noncommPiCoprod hcomm
  have hrange : φ.range = N := by
    rw [Subgroup.noncommPiCoprod_range]
    exact h.sup
  have hcard : Nat.card ((i : Fin m) → T i) = Nat.card φ.range := by
    rw [hrange, h.card, Nat.card_pi]
  have hbij := (φ.rangeRestrict_surjective).bijective_of_nat_card_le hcard.le
  exact ⟨((MulEquiv.subgroupCongr hrange).symm).trans (MulEquiv.ofBijective φ.rangeRestrict hbij).symm⟩

/-- Structure of a non-abelian member `L` of the family: an internal direct product
`L = T₀ × ⋯ × T_{m-1}` of non-abelian simple subgroups, and `L ≅ Π i, T i`. -/
theorem nonabelian_prod_structure (L : Subgroup (projectiveSL n K)) (hL : L ∈ absIrredFamily n K)
    (hab : ¬ (∀ x ∈ L, ∀ y ∈ L, x * y = y * x)) :
    ∃ (m : ℕ) (T : Fin m → Subgroup (projectiveSL n K)), 1 ≤ m ∧
      NikolovSegal.MS.ONS.SimpleProdIn L L m T ∧ Nonempty (L ≃* ((i : Fin m) → T i)) := by
  obtain ⟨⟨-, hcs⟩, -⟩ := hL
  rcases hcs with ⟨hc, -⟩ | ⟨m, T, hm, hT⟩
  · exact absurd (fun x hx y hy => hc.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩ |> congrArg Subtype.val) hab
  · exact ⟨m, T, hm, hT, nonempty_mulEquiv_pi_of_simpleProdIn hT⟩

end Abstract

/-- **Number of factors.**  If `L ≅ T^k` is in the family then `k ≤ n` (pick a prime `r ∣ |T|`,
`r ≠ char K`; `(C_r)^k ≤ L` lifts to an elementary abelian-type subgroup of `GL_n(K)`, so
`k ≤ n` by `LieC.card_le_pow_of_exponent`). -/
theorem nonabelian_pow_card_le (L : Subgroup (projectiveSL n K)) (hL : L ∈ absIrredFamily n K)
    (k : ℕ) (T : GrpCat.{0}) (hT : IsSimpleGroup T)
    (hab : ¬ (∀ x ∈ L, ∀ y ∈ L, x * y = y * x)) (e : L ≃* (Fin k → T)) : k ≤ n := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  have hTn : ¬ ∀ x y : T, x * y = y * x := by
    intro h
    apply hab
    intro x hx y hy
    have := e.injective (a₁ := (⟨x, hx⟩ : L) * ⟨y, hy⟩) (a₂ := ⟨y, hy⟩ * ⟨x, hx⟩)
      (by funext i; simp only [map_mul, Pi.mul_apply]; exact h _ _)
    exact congrArg Subtype.val this
  haveI : Finite (Fin k → T) := Finite.of_equiv L e
  haveI : Finite T := Finite.of_injective (Pi.mulSingle (M := fun _ : Fin k => T) ⟨0, hk⟩)
    (by intro a b h; simpa using congrFun h (⟨0, hk⟩ : Fin k))
  haveI := hT
  have hnc : ¬ IsMulCommutative T := fun h => hTn fun x y => h.is_comm.comm x y
  have hperf : ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆) with h | h
    · exfalso
      apply hTn
      intro x y
      have hm := Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rw [h, Subgroup.mem_bot] at hm
      exact commutatorElement_eq_one_iff_mul_comm.1 hm
    · exact h
  obtain ⟨r, hr, hdvd, hrne⟩ := NikolovSegal.MS.LieC.exists_prime_dvd_ne hnc
    (CharP.char_is_prime K (ringChar K))
  have hrK := NikolovSegal.MS.LieC.natCast_ne_zero_of_ne_ringChar hr hrne
  haveI : Fact r.Prime := ⟨hr⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' r hdvd
  let π : lift L →* (Fin k → T) := e.toMonoidHom.comp ((proj n K).subgroupComap L)
  let ι : lift L →* GL (Fin n) K := Matrix.SpecialLinearGroup.toGL.comp (lift L).subtype
  have hι : Function.Injective ι := Matrix.SpecialLinearGroup.toGL_injective.comp
    (lift L).subtype_injective
  have hπ : Function.Surjective π := by
    intro y
    obtain ⟨g, hg⟩ := proj_surjective n K (e.symm y : L)
    have hgL : proj n K g ∈ L := by rw [hg]; exact (e.symm y).2
    refine ⟨⟨g, hgL⟩, ?_⟩
    have : (⟨proj n K g, hgL⟩ : L) = e.symm y := Subtype.ext hg
    show e ⟨proj n K g, hgL⟩ = y
    rw [this]; exact e.apply_symm_apply y
  have hcen : ∀ g, π g = 1 → ∀ h, h * g = g * h := by
    intro g hg h
    have h1 : (proj n K) g.1 = 1 := by
      have : (⟨proj n K g.1, g.2⟩ : L) = 1 := e.injective (by rw [map_one]; exact hg)
      exact congrArg Subtype.val this
    have h2 := scalars_le_center n K (proj_eq_one_iff.1 h1)
    exact Subtype.ext (Subgroup.mem_center_iff.1 h2 h)
  exact card_le_of_central_ext ι hι π hπ hcen hperf hr hrK x hx

/-- **Simple types (CFSG).**  Non-abelian simple groups embedding in `PSL_n(K)` fall into
`≤ |K|^{cn}` isomorphism types (alternating degree `≤ 3n+3`, Lie type with `q_d^{r+1} ≤ |K|^{cn}`
via element orders, sporadics). -/
theorem simple_types_le (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ∃ (ι : Type) (_ : Fintype ι) (f : ι → GrpCat.{0}), Fintype.card ι ≤ Fintype.card K ^ (c * n) ∧
        ∀ T : GrpCat.{0}, IsSimpleGroup T → (¬ ∀ x y : T, x * y = y * x) →
          (∃ φ : T →* projectiveSL n K, Function.Injective φ) → ∃ i, Nonempty (T ≃* f i) := by
  classical
  refine ⟨Fintype.card TauCeti.SporadicName + 96, fun n hn K _ _ _ => ?_⟩
  set q := Fintype.card K with hqdef
  have hq : 2 ≤ q := Fintype.one_lt_card
  set B := q ^ (30 * n) with hB
  set BA := q ^ (2 * n + 2) with hBA
  let L := {d : TauCeti.ValidLieTypeIndex // d.fieldOrder ≤ B ∧
    NikolovSegal.T1.untwistedRank d.1 + 1 ≤ B}
  obtain ⟨hLcard, hLfin⟩ := card_lieIndex_le B
  haveI : Fintype L := @Fintype.ofFinite L hLfin
  let ι := Fin (BA + 1) ⊕ TauCeti.SporadicName ⊕ L
  let f : ι → GrpCat.{0} := fun
    | Sum.inl m => GrpCat.of (alternatingGroup (Fin m))
    | Sum.inr (Sum.inl s) => GrpCat.of (TauCeti.CFSGIndex.Group (.sporadic s))
    | Sum.inr (Sum.inr d) => GrpCat.of (TauCeti.CFSGIndex.Group (.lie d.1))
  refine ⟨ι, inferInstance, f, ?_, ?_⟩
  · have hBpos : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have hq1 : 1 ≤ q := by omega
    set C₀ := Fintype.card TauCeti.SporadicName
    have hX : ∀ e : ℕ, e ≤ (C₀ + 94) * n → q ^ e ≤ q ^ ((C₀ + 94) * n) :=
      fun e he => Nat.pow_le_pow_right (by omega) he
    have h1 : Fintype.card (Fin (BA + 1)) ≤ q ^ ((C₀ + 94) * n) := by
      rw [Fintype.card_fin]
      calc BA + 1 ≤ q ^ (2 * n + 3) := by
            have : 1 ≤ q ^ (2 * n + 2) := Nat.one_le_pow _ _ (by omega)
            calc BA + 1 ≤ 2 * BA := by omega
              _ ≤ q * q ^ (2 * n + 2) := Nat.mul_le_mul_right _ hq
              _ = _ := by ring
        _ ≤ _ := hX _ (by nlinarith)
    have h2 : Fintype.card TauCeti.SporadicName ≤ q ^ ((C₀ + 94) * n) := by
      calc C₀ ≤ 2 ^ C₀ := Nat.lt_two_pow_self.le
        _ ≤ q ^ C₀ := Nat.pow_le_pow_left hq _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h3 : Fintype.card L ≤ q ^ ((C₀ + 94) * n) := by
      rw [Fintype.card_eq_nat_card]
      refine hLcard.trans ?_
      have hB1 : B + 1 ≤ q ^ (30 * n + 1) := by
        calc B + 1 ≤ 2 * B := by omega
          _ ≤ q * B := Nat.mul_le_mul_right _ hq
          _ = _ := by rw [hB]; ring
      have h17 : 17 ≤ q ^ 5 := by
        calc 17 ≤ 2 ^ 5 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_left hq 5
      calc 17 * (B + 1) ^ 3 ≤ q ^ 5 * (q ^ (30 * n + 1)) ^ 3 :=
            Nat.mul_le_mul h17 (Nat.pow_le_pow_left hB1 3)
        _ = q ^ (90 * n + 8) := by rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ _ := hX _ (by nlinarith)
    have h4 : 3 ≤ q ^ (2 * n) := by
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    calc Fintype.card ι = Fintype.card (Fin (BA + 1)) + (Fintype.card TauCeti.SporadicName +
          Fintype.card L) := by simp only [ι, Fintype.card_sum]
      _ ≤ 3 * q ^ ((C₀ + 94) * n) := by omega
      _ ≤ q ^ (2 * n) * q ^ ((C₀ + 94) * n) := Nat.mul_le_mul_right _ h4
      _ = q ^ ((C₀ + 96) * n) := by rw [← pow_add]; ring_nf
  · intro T hT hab ⟨φ, hφ⟩
    haveI : Finite T := Finite.of_injective φ hφ
    obtain ⟨i, ⟨e⟩⟩ := (TauCeti.classificationStatement_iff.mp hCFSG) T
    cases i with
    | cyclic p hp =>
      exfalso; apply hab; intro x y
      exact e.injective (by simp only [map_mul]; exact mul_comm _ _)
    | alternating m hm =>
      have hc : Nat.card (alternatingGroup (Fin m)) ≤ q ^ (n * n) := by
        calc Nat.card (alternatingGroup (Fin m)) = Nat.card T := (Nat.card_congr e.toEquiv).symm
          _ ≤ Nat.card (projectiveSL n K) := Nat.card_le_card_of_injective φ hφ
          _ ≤ _ := card_projectiveSL_le
      have := alt_degree_le hq hc
      exact ⟨Sum.inl ⟨m, by omega⟩, ⟨e⟩⟩
    | lie d =>
      have h := lie_fieldOrder_pow_le d hab e φ hφ
      have hexp : 10 * (n + 4) ≤ 30 * n := by omega
      have hle : d.fieldOrder ^ (NikolovSegal.T1.untwistedRank d.1 + 1) ≤ B :=
        h.trans (Nat.pow_le_pow_right (by omega) hexp)
      have hQ1 := TauCeti.LieTypeIndex.one_lt_fieldOrder d.1
      refine ⟨Sum.inr (Sum.inr ⟨d, ?_, ?_⟩), ⟨e⟩⟩
      · exact (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans hle
      · calc _ ≤ 2 ^ (NikolovSegal.T1.untwistedRank d.1 + 1) := Nat.lt_two_pow_self.le
          _ ≤ _ := Nat.pow_le_pow_left hQ1 _
          _ ≤ B := hle
    | sporadic s => exact ⟨Sum.inr (Sum.inl s), ⟨e⟩⟩

/-- The tuples `(k, m : Fin k → ℕ)` with all `m i ≥ 2` and `∑ m i ≤ n` form a finite set of
size `≤ 4 ^ n` (they inject into compositions). -/
theorem tuples_finite_card_le (n : ℕ) :
    Finite {p : (Σ k : ℕ, Fin k → ℕ) // (∑ i, p.2 i ≤ n) ∧ ∀ i, 2 ≤ p.2 i} ∧
    Nat.card {p : (Σ k : ℕ, Fin k → ℕ) // (∑ i, p.2 i ≤ n) ∧ ∀ i, 2 ≤ p.2 i} ≤ 4 ^ n := by
  classical
  let g : {p : (Σ k : ℕ, Fin k → ℕ) // (∑ i, p.2 i ≤ n) ∧ ∀ i, 2 ≤ p.2 i} →
      Σ s : Fin (n + 1), Composition s := fun p =>
    ⟨⟨∑ i, p.1.2 i, Nat.lt_succ_of_le p.2.1⟩,
      ⟨List.ofFn p.1.2, by
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        have := p.2.2 i; omega,
       by simp [List.sum_ofFn]⟩⟩
  have hg : Function.Injective g := by
    intro a b h
    have h2 := congrArg (fun x : (Σ s : Fin (n + 1), Composition s) => x.2.blocks) h
    have h3 : List.ofFn a.1.2 = List.ofFn b.1.2 := h2
    exact Subtype.ext (List.ofFn_inj'.1 h3)
  haveI : Finite (Σ s : Fin (n + 1), Composition s) := inferInstance
  refine ⟨Finite.of_injective g hg, ?_⟩
  calc _ ≤ Nat.card (Σ s : Fin (n + 1), Composition s) := Nat.card_le_card_of_injective g hg
    _ = ∑ s : Fin (n + 1), 2 ^ ((s : ℕ) - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        simp [composition_card]
    _ ≤ ∑ s : Fin (n + 1), 2 ^ n := Finset.sum_le_sum fun s _ =>
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (n + 1) * 2 ^ n := by simp
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = 4 ^ n := by rw [← mul_pow]; norm_num

/-- The quotient `Q / Z(Q)` of a quasisimple `Q ≤ SL_m(K)` is non-abelian. -/
theorem quotCenter_nonabelian {m : ℕ} (Q : Subgroup (Matrix.SpecialLinearGroup (Fin m) K))
    (hQ : RandomGeneration.AschLinS.IsQuasisimpleSL Q) :
    ¬ ∀ x y : Q ⧸ Subgroup.center Q, x * y = y * x := by
  intro hc
  obtain ⟨hperf, hsimple⟩ := hQ
  have h1 : ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ = ⊤ := by
    apply Subgroup.map_injective Q.subtype_injective
    rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype, hperf]
  have h2 : ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ ≤ Subgroup.center Q := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    have h := map_commutatorElement (QuotientGroup.mk' (Subgroup.center Q)) a b
    rw [commutatorElement_eq_one_iff_mul_comm.2 (hc _ _)] at h
    exact (QuotientGroup.eq_one_iff _).1 h
  rw [h1] at h2
  have h3 : ∀ x : Q ⧸ Subgroup.center Q, x = 1 := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff a).2 (h2 (Subgroup.mem_top a))
  haveI := hsimple
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (Q ⧸ Subgroup.center Q)
  exact hxy ((h3 x).trans (h3 y).symm)

/-- **`≤ |K|^{cn}` isomorphism types of non-abelian `L`** in the absolutely irreducible family
(overlay for `isoTypes_L_le_nonabelian`).  Proof: `L ≅ ∏ Q_i/Z(Q_i)` with
`Q_i ∈ QS K (m_i)`, `∏ m_i = n`; the isomorphism type is determined by `(m_i)` (`≤ 4^n` choices)
and the simple factor types (`≤ |K|^{c m_i}` each). -/
theorem isoTypes_L_le_nonabelian' (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ∃ S : Set (Subgroup (projectiveSL n K)), S ⊆ absIrredFamily n K ∧
        Nat.card S ≤ Fintype.card K ^ (c * n) ∧
        ∀ L ∈ absIrredFamily n K, ¬ (∀ x ∈ L, ∀ y ∈ L, x * y = y * x) →
          ∃ L' ∈ S, Nonempty (L ≃* L') := by
  classical
  obtain ⟨c, hc⟩ := simple_types_le hCFSG
  refine ⟨c + 2, fun n hn K _ _ _ => ?_⟩
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hι : ∀ m : ℕ, ∃ ι : Type, ∃ _ : Fintype ι, ∃ f : ι → GrpCat.{0},
      Fintype.card ι ≤ q ^ (c * m) ∧ (2 ≤ m → ∀ T : GrpCat.{0}, IsSimpleGroup T →
        (¬ ∀ x y : T, x * y = y * x) → (∃ φ : T →* projectiveSL m K, Function.Injective φ) →
        ∃ i, Nonempty (T ≃* f i)) := by
    intro m
    by_cases hm : 2 ≤ m
    · obtain ⟨ι, hF, f, h1, h2⟩ := hc m hm K
      exact ⟨ι, hF, f, h1, fun _ => h2⟩
    · exact ⟨Unit, inferInstance, fun _ => GrpCat.of PUnit, by
        simp only [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by omega),
        fun h => absurd h hm⟩
  choose ι hF f hcard hf using hι
  haveI hF' : ∀ m, Fintype (ι m) := hF
  obtain ⟨hBfin, hBcard⟩ := tuples_finite_card_le n
  let B := {p : (Σ k : ℕ, Fin k → ℕ) // (∑ i, p.2 i ≤ n) ∧ ∀ i, 2 ≤ p.2 i}
  haveI : Fintype B := @Fintype.ofFinite B hBfin
  let J := Σ b : B, ∀ i : Fin b.1.1, ι (b.1.2 i)
  let P : Set J := {j | ∃ L ∈ absIrredFamily n K,
    (¬ ∀ x ∈ L, ∀ y ∈ L, x * y = y * x) ∧
      Nonempty (L ≃* ((i : Fin j.1.1.1) → f (j.1.1.2 i) (j.2 i)))}
  choose g hg using fun p : P => p.2
  refine ⟨Set.range g, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (hg p).1
  · have h1 : Nat.card (Set.range g) ≤ Nat.card P :=
      Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := g))
    have hJ : Finite J := by
      haveI : ∀ b : B, Finite (∀ i : Fin b.1.1, ι (b.1.2 i)) := fun b => inferInstance
      infer_instance
    have h2 : Nat.card P ≤ Nat.card J :=
      Nat.card_le_card_of_injective (fun p : P => p.1) Subtype.val_injective
    have h3 : Nat.card J ≤ Nat.card B * q ^ (c * n) := by
      rw [Nat.card_sigma]
      calc _ ≤ ∑ b : B, q ^ (c * n) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [Nat.card_pi]
            calc ∏ i : Fin b.1.1, Nat.card (ι (b.1.2 i))
                ≤ ∏ i : Fin b.1.1, q ^ (c * b.1.2 i) := Finset.prod_le_prod' fun i _ => by
                  rw [Nat.card_eq_fintype_card]; convert hcard _
              _ = q ^ (c * ∑ i, b.1.2 i) := by
                  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
              _ ≤ q ^ (c * n) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ b.2.1)
        _ = Nat.card B * q ^ (c * n) := by simp [Nat.card_eq_fintype_card]
    have h4 : 4 ^ n ≤ q ^ (2 * n) := by
      calc 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
        _ ≤ q ^ (2 * n) := Nat.pow_le_pow_left hq _
    calc Nat.card (Set.range g) ≤ Nat.card B * q ^ (c * n) := h1.trans (h2.trans h3)
      _ ≤ q ^ (2 * n) * q ^ (c * n) := Nat.mul_le_mul (hBcard.trans h4) le_rfl
      _ = q ^ ((c + 2) * n) := by rw [← pow_add]; congr 1; ring
  · intro L hL hab
    obtain ⟨k, T, _, _, hT, hnab, ⟨e⟩⟩ := exists_prod_simple_of_absIrred hL hab
    obtain ⟨m, Q, hm2, hprod, hQ, ⟨f2⟩⟩ := exists_tensor_pieces_of_absIrred' hL k T hT hnab e
    haveI : ∀ i, Finite (Q i ⧸ Subgroup.center (Q i)) := fun i => inferInstance
    have key : ∀ i, ∃ t : ι (m i), Nonempty ((Q i ⧸ Subgroup.center (Q i)) ≃* f (m i) t) := by
      intro i
      obtain ⟨φ, hφ⟩ := exists_injective_quotCenter_projectiveSL (Q i) (hQ i).2
      exact hf (m i) (hm2 i) (GrpCat.of (Q i ⧸ Subgroup.center (Q i))) (hQ i).1.2
        (quotCenter_nonabelian (Q i) (hQ i).1) ⟨φ, hφ⟩
    choose t ht using key
    have hsum : ∑ i, m i ≤ n := by
      rw [← hprod]
      exact (sum_le_prod_of_two_le Finset.univ m fun i _ => hm2 i).1
    let b : B := ⟨⟨k, m⟩, hsum, hm2⟩
    have hP : (⟨b, t⟩ : J) ∈ P :=
      ⟨L, hL, hab, ⟨f2.trans (MulEquiv.piCongrRight fun i => (ht i).some)⟩⟩
    obtain ⟨hg1, hg2, ⟨e2⟩⟩ := hg ⟨_, hP⟩
    obtain ⟨e1⟩ : Nonempty (L ≃* ((i : Fin k) → f (m i) (t i))) :=
      ⟨f2.trans (MulEquiv.piCongrRight fun i => (ht i).some)⟩
    exact ⟨g ⟨_, hP⟩, ⟨_, rfl⟩, ⟨e1.trans e2.symm⟩⟩

end NikolovSegal.MS.APR
