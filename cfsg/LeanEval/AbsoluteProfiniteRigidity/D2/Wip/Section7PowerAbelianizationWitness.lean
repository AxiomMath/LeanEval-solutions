module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7FiniteIndexWitness
public import Mathlib.GroupTheory.Schreier

@[expose] public section

open Group

namespace Submission.Section7PowerAbelianizationWitness

open AbsoluteProfiniteRigidity.BianchiSurjectionReduction
open AbsoluteProfiniteRigidity.Section7AbelianQuotients
open Submission.BianchiPresentationGenerators
open Submission.Section7FiniteIndexWitness

noncomputable section

universe u v

/-- The abelianization of a group modulo `n`th powers.  For a finitely
generated group and nonzero `n` this is finite; its cardinality is the
finite-group shadow of the first Betti number used in Section 7. -/
abbrev ModPowerAbelianization (G : Type u) [Group G] (n : ℕ) :=
  Abelianization G ⧸
    (powMonoidHom n : Abelianization G →* Abelianization G).range

theorem modPowerAbelianization_finite
    (G : Type u) [Group G] [Group.FG G] {n : ℕ} (hn : n ≠ 0) :
    Finite (ModPowerAbelianization G n) := by
  have hof : Function.Surjective
      (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective
  letI : Group.FG (Abelianization G) :=
    Group.fg_of_surjective hof
  letI : (powMonoidHom n :
      Abelianization G →* Abelianization G).range.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg
      (Abelianization G) hn
  infer_instance

/-- Every element of the quotient modulo `n`th powers has `n`th power one. -/
theorem modPowerAbelianization_pow_eq_one
    (G : Type u) [Group G] (n : ℕ)
    (x : ModPowerAbelianization G n) : x ^ n = 1 := by
  refine QuotientGroup.induction_on x ?_
  intro a
  change ((QuotientGroup.mk'
    (powMonoidHom n : Abelianization G →* Abelianization G).range) a) ^ n = 1
  rw [QuotientGroup.coe_mk']
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff (a ^ n)).2 ⟨a, rfl⟩

/-- A map to an exponent-`n` commutative group factors through the quotient
of the source abelianization by `n`th powers; surjectivity is preserved. -/
theorem exists_surjective_modPowerAbelianization_lift
    {G : Type u} {Q : Type v} [Group G] [CommGroup Q] {n : ℕ}
    (hpow : ∀ x : Q, x ^ n = 1)
    (f : Abelianization G →* Q) (hf : Function.Surjective f) :
    ∃ fbar : ModPowerAbelianization G n →* Q,
      Function.Surjective fbar := by
  let S : Subgroup (Abelianization G) :=
    (powMonoidHom n : Abelianization G →* Abelianization G).range
  have hS : S ≤ f.ker := by
    rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker]
    change f (a ^ n) = 1
    rw [map_pow]
    exact hpow (f a)
  let fbar : ModPowerAbelianization G n →* Q :=
    QuotientGroup.lift S f hS
  exact ⟨fbar,
    QuotientGroup.lift_surjective_of_surjective S f hf hS⟩

/-- Two integral first-homology directions, phrased without introducing a
separate rank API: the abelianization maps onto `ℤ²`.  This is the exact
algebraic conclusion of the compact-core/half-lives-half-dies argument. -/
def HasTwoIntegralHomologyDirections
    (G : Type u) [Group G] : Prop :=
  ∃ q : Abelianization G →* Multiplicative (Fin 2 → ℤ),
    Function.Surjective q

/-- Coordinatewise reduction of two integral homology classes modulo `n`. -/
def twoCoordinateReduction (n : ℕ) :
    Multiplicative (Fin 2 → ℤ) →*
      Multiplicative (Fin 2 → ZMod n) :=
  AddMonoidHom.toMultiplicative
    (AddMonoidHom.piMap
      (fun _ : Fin 2 ↦ Int.castAddHom (ZMod n)))

theorem twoCoordinateReduction_surjective (n : ℕ) :
    Function.Surjective (twoCoordinateReduction n) := by
  intro y
  choose z hz using fun i : Fin 2 ↦
    ZMod.intCast_surjective (y.toAdd i)
  refine ⟨Multiplicative.ofAdd z, ?_⟩
  apply Multiplicative.toAdd.injective
  ext i
  simpa [twoCoordinateReduction] using hz i

theorem twoCoordinateMod_pow_eq_one (n : ℕ)
    (x : Multiplicative (Fin 2 → ZMod n)) : x ^ n = 1 := by
  apply Multiplicative.toAdd.injective
  change n • x.toAdd = 0
  exact ZModModule.char_nsmul_eq_zero n x.toAdd

theorem twoCoordinateMod_natCard (n : ℕ) :
    Nat.card (Multiplicative (Fin 2 → ZMod n)) = n * n := by
  calc
    Nat.card (Multiplicative (Fin 2 → ZMod n)) =
        Nat.card (Fin 2 → ZMod n) :=
      (Nat.card_congr Multiplicative.ofAdd).symm
    _ = Nat.card (ZMod n) ^ Nat.card (Fin 2) := Nat.card_fun
    _ = n ^ 2 := by rw [Nat.card_zmod, Nat.card_fin]
    _ = n * n := by rw [pow_two]

/-- Two integral homology directions give at least `n²` elements after
passing to the abelianization modulo `n`th powers. -/
theorem square_le_modPowerAbelianization_card_of_twoHomologyDirections
    (G : Type u) [Group G] [Group.FG G]
    {n : ℕ} (hn : 2 ≤ n)
    (htwo : HasTwoIntegralHomologyDirections G) :
    n * n ≤ Nat.card (ModPowerAbelianization G n) := by
  have hn0 : n ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn)
  letI : NeZero n := ⟨hn0⟩
  letI : Finite (ModPowerAbelianization G n) :=
    modPowerAbelianization_finite G hn0
  rcases htwo with ⟨q, hq⟩
  let r : Abelianization G →*
      Multiplicative (Fin 2 → ZMod n) :=
    (twoCoordinateReduction n).comp q
  have hr : Function.Surjective r :=
    (twoCoordinateReduction_surjective n).comp hq
  obtain ⟨rbar, hrbar⟩ :=
    exists_surjective_modPowerAbelianization_lift
      (twoCoordinateMod_pow_eq_one n) r hr
  have hcard : Nat.card (Multiplicative (Fin 2 → ZMod n)) ≤
      Nat.card (ModPowerAbelianization G n) :=
    Nat.card_le_card_of_surjective rbar hrbar
  rwa [twoCoordinateMod_natCard] at hcard

/-- The exact output of an explicit abelianization calculation at one
finite-index subgroup: it has a finite commutative quotient which no
same-index subgroup of the ambient group has at the abelianized level. -/
def FiniteIndexSubgroupAbelianizationGap {G : Type u} [Group G]
    (L : Subgroup G) : Prop :=
  ∃ K : Subgroup L, K.FiniteIndex ∧
    ∃ A : FiniteGrp.{u}, IsMulCommutative A ∧
      (∃ q : Abelianization K →* A, Function.Surjective q) ∧
        ∀ H : Subgroup G, H.index = K.index →
          ∀ r : Abelianization H →* A, ¬ Function.Surjective r

/-- Abelianization computations provide the quotient-gap input required by
the normal-core construction. -/
theorem finiteIndexSubgroupQuotientGap_of_abelianizationGap
    {G : Type u} [Group G] (L : Subgroup G)
    (hgap : FiniteIndexSubgroupAbelianizationGap L) :
    FiniteIndexSubgroupQuotientGap L := by
  rcases hgap with ⟨K, hK, A, hcomm, ⟨q, hq⟩, hno⟩
  letI : IsMulCommutative A := hcomm
  letI : CommGroup A := IsMulCommutative.instCommGroup
  refine ⟨K, hK, A,
    ⟨q.comp Abelianization.of,
      hq.comp QuotientGroup.mk_surjective⟩, ?_⟩
  intro H hindex r hr
  apply hno H hindex (Abelianization.lift r)
  intro a
  obtain ⟨x, hx⟩ := hr a
  refine ⟨Abelianization.of x, ?_⟩
  simpa only [Abelianization.lift_apply_of] using hx

/-- A strict cardinality gap between the mod-`n` abelianizations of `K` and
all same-index ambient subgroups supplies the required explicit
abelianization gap.  This packages all finite-quotient assembly around the
paper's Betti-number and low-index calculations. -/
theorem abelianizationGap_of_modPower_card_lt
    {G : Type u} [Group G] [Group.FG G]
    (L : Subgroup G) [Group.FG L]
    (K : Subgroup L) [K.FiniteIndex]
    {n : ℕ} (hn : n ≠ 0)
    (hcard : ∀ H : Subgroup G, H.index = K.index →
      Nat.card (ModPowerAbelianization H n) <
        Nat.card (ModPowerAbelianization K n)) :
    FiniteIndexSubgroupAbelianizationGap L := by
  letI : Group.FG K := Subgroup.fg_of_index_ne_zero K
  letI : Finite (ModPowerAbelianization K n) :=
    modPowerAbelianization_finite K hn
  refine ⟨K, inferInstance,
    FiniteGrp.of (ModPowerAbelianization K n), ?_,
    ⟨QuotientGroup.mk'
      (powMonoidHom n : Abelianization K →* Abelianization K).range,
      QuotientGroup.mk'_surjective _⟩, ?_⟩
  · change IsMulCommutative (ModPowerAbelianization K n)
    infer_instance
  · intro H hindex
    change ∀ r : Abelianization H →* ModPowerAbelianization K n,
      ¬ Function.Surjective r
    intro r hr
    have hHindex : H.index ≠ 0 := by
      rw [hindex]
      exact Subgroup.FiniteIndex.index_ne_zero
    letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hHindex
    letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
    letI : Finite (ModPowerAbelianization H n) :=
      modPowerAbelianization_finite H hn
    obtain ⟨rbar, hrbar⟩ :=
      exists_surjective_modPowerAbelianization_lift
        (fun x ↦ modPowerAbelianization_pow_eq_one K n x) r hr
    have hle : Nat.card (ModPowerAbelianization K n) ≤
        Nat.card (ModPowerAbelianization H n) :=
      Nat.card_le_card_of_surjective rbar hrbar
    exact (Nat.not_lt_of_ge hle) (hcard H hindex)

/-- A convenient paper-shaped witness.  The compact-core argument supplies
`K`; a lower bound `n²` records at least two surviving mod-`n` homology
directions, while the low-index enumeration bounds every ambient competitor
by `n`. -/
def ModPowerAbelianizationGapWitness {G : Type u} [Group G]
    (L : Subgroup G) : Prop :=
  ∃ K : Subgroup L, K.FiniteIndex ∧
    ∃ n : ℕ, 2 ≤ n ∧
      n * n ≤ Nat.card (ModPowerAbelianization K n) ∧
      ∀ H : Subgroup G, H.index = K.index →
        Nat.card (ModPowerAbelianization H n) ≤ n

theorem finiteIndexSubgroupQuotientGap_of_modPower_witness
    {G : Type u} [Group G] [Group.FG G]
    (L : Subgroup G) [Group.FG L]
    (hwitness : ModPowerAbelianizationGapWitness L) :
    FiniteIndexSubgroupQuotientGap L := by
  rcases hwitness with ⟨K, hK, n, hn, hlarge, hsmall⟩
  letI : K.FiniteIndex := hK
  have hn0 : n ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn)
  apply finiteIndexSubgroupQuotientGap_of_abelianizationGap L
  apply abelianizationGap_of_modPower_card_lt L K hn0
  intro H hindex
  calc
    Nat.card (ModPowerAbelianization H n) ≤ n := hsmall H hindex
    _ < n * n := Nat.lt_mul_self_iff.mpr (by omega)
    _ ≤ Nat.card (ModPowerAbelianization K n) := hlarge

/-- The compact-core output in a bounded-index form.  The witness subgroup
has two integral first-homology directions and index at most `bound` in the
given subgroup. -/
def BoundedIndexTwoHomologyWitness {G : Type u} [Group G]
    (L : Subgroup G) (bound : ℕ) : Prop :=
  ∃ K : Subgroup L, K.FiniteIndex ∧ K.index ≤ bound ∧
    HasTwoIntegralHomologyDirections K

/-- The finite shadow of the low-index enumeration: at each nonzero index
through `bound`, one can choose a modulus avoiding the torsion in the finitely
many ambient abelianizations, so their mod-power abelianizations have at most
one direction. -/
def AmbientLowIndexModPowerBound
    (G : Type u) [Group G] (bound : ℕ) : Prop :=
  ∀ d : ℕ, d ≠ 0 → d ≤ bound →
    ∃ n : ℕ, 2 ≤ n ∧
      ∀ H : Subgroup G, H.index = d →
        Nat.card (ModPowerAbelianization H n) ≤ n

/-- At index one, reduction modulo two kills the ambient abelianization.
The presentation says every finite commutative quotient has order one or
three, while this quotient has exponent two. -/
theorem top_modPowerAbelianization_two_natCard :
    Nat.card (ModPowerAbelianization (⊤ : Subgroup PSL3) 2) = 1 := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  letI : Group.FG (⊤ : Subgroup PSL3) :=
    Subgroup.fg_of_index_ne_zero ⊤
  letI : Finite (ModPowerAbelianization (⊤ : Subgroup PSL3) 2) :=
    modPowerAbelianization_finite (⊤ : Subgroup PSL3) (by norm_num)
  letI : (powMonoidHom 2 :
      Abelianization (⊤ : Subgroup PSL3) →*
        Abelianization (⊤ : Subgroup PSL3)).range.Normal := by
    infer_instance
  let qTop : (⊤ : Subgroup PSL3) →*
      ModPowerAbelianization (⊤ : Subgroup PSL3) 2 :=
    (QuotientGroup.mk'
      (powMonoidHom 2 :
        Abelianization (⊤ : Subgroup PSL3) →*
          Abelianization (⊤ : Subgroup PSL3)).range).comp
      Abelianization.of
  let q : PSL3 →* ModPowerAbelianization (⊤ : Subgroup PSL3) 2 :=
    qTop.comp Subgroup.topEquiv.symm.toMonoidHom
  have hqTop : Function.Surjective qTop :=
    (QuotientGroup.mk'_surjective
      (powMonoidHom 2 :
        Abelianization (⊤ : Subgroup PSL3) →*
          Abelianization (⊤ : Subgroup PSL3)).range).comp
      QuotientGroup.mk_surjective
  have hq : Function.Surjective q :=
    hqTop.comp Subgroup.topEquiv.symm.surjective
  rcases commutative_quotient_natCard
      bianchi_relators bianchi_generators q hq with hone | hthree
  · exact hone
  · letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 (by
      rw [hthree])
    have hdvd : orderOf x ∣ 2 :=
      orderOf_dvd_of_pow_eq_one
        (modPowerAbelianization_pow_eq_one
          (⊤ : Subgroup PSL3) 2 x)
    rw [hx] at hdvd
    norm_num at hdvd

/-- The six-relator presentation completely discharges the low-index
mod-power enumeration through index two: index one is the preceding
exponent argument, and index two subgroups do not exist. -/
theorem ambientLowIndexModPowerBound_two :
    AmbientLowIndexModPowerBound PSL3 2 := by
  intro d hd0 hdle
  have hd : d = 1 ∨ d = 2 := by omega
  rcases hd with rfl | rfl
  · refine ⟨2, by norm_num, ?_⟩
    intro H hH
    have htop : H = ⊤ := Subgroup.index_eq_one.mp hH
    subst H
    rw [top_modPowerAbelianization_two_natCard]
    norm_num
  · refine ⟨2, by norm_num, ?_⟩
    intro H hH
    exact (no_index_two_subgroup
      bianchi_relators bianchi_generators H hH).elim

/-- Compact-core homology together with the corresponding low-index
enumeration produces the paper-shaped `n²`-versus-`n` witness. -/
theorem modPowerWitness_of_boundedIndexTwoHomology
    {G : Type u} [Group G] [Group.FG G]
    (L : Subgroup G) [Group.FG L] {bound : ℕ}
    (hcore : BoundedIndexTwoHomologyWitness L bound)
    (hlow : AmbientLowIndexModPowerBound G bound) :
    ModPowerAbelianizationGapWitness L := by
  rcases hcore with ⟨K, hK, hKbound, htwo⟩
  letI : K.FiniteIndex := hK
  have hKindex : K.index ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero
  rcases hlow K.index hKindex hKbound with
    ⟨n, hn, hsmall⟩
  letI : Group.FG K := Subgroup.fg_of_index_ne_zero K
  refine ⟨K, hK, n, hn, ?_, hsmall⟩
  exact square_le_modPowerAbelianization_card_of_twoHomologyDirections
    K hn htwo

/-- The unavailable compact-core statement, restricted to the
infinite-index exceptional branch where the paper uses a big end and
half-lives-half-dies. -/
def InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology
    (bound : ℕ) : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      BoundedIndexTwoHomologyWitness L bound

/-- The separate finite-index remainder of Section 7.  Proposition 7.3 and
the sister-bundle analysis supply an abelianization quotient gap in this
branch; all induction from that gap is already formalized above. -/
def FiniteIndexExceptionalSubgroupsHaveAbelianizationGap : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index ≠ 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      FiniteIndexSubgroupAbelianizationGap L

/-- Exact paper-shaped split of the exceptional subgroup theorem.  The
formal algebra now consumes only (i) the compact-core two-direction result,
(ii) the low-index enumeration, and (iii) the finite-index sister-bundle
enumeration result. -/
theorem exceptionalGaps_of_compactCore_lowIndex_finiteIndex
    {bound : ℕ}
    (hcore :
      InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology bound)
    (hlow : AmbientLowIndexModPowerBound PSL3 bound)
    (hfinite :
      FiniteIndexExceptionalSubgroupsHaveAbelianizationGap) :
    ExceptionalSubgroupsHaveFiniteIndexQuotientGap := by
  intro L hfg hinfinite hproper hexceptional
  by_cases hindex : L.index = 0
  · letI : Group.FG PSL3 := Submission.bianchiGroup_fg
    letI : Group.FG L := hfg
    exact finiteIndexSubgroupQuotientGap_of_modPower_witness L
      (modPowerWitness_of_boundedIndexTwoHomology L
        (hcore L hfg hinfinite hproper hindex hexceptional) hlow)
  · exact finiteIndexSubgroupQuotientGap_of_abelianizationGap L
      (hfinite L hfg hinfinite hproper hindex hexceptional)

/-- With the numerical bound `12` from Lemma 7.2, the three unavailable
geometric/enumerative inputs imply the full subgroup obstruction. -/
theorem properInfiniteSubgroupsHaveNewFiniteQuotient_of_section7_inputs
    (hcore :
      InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (hfinite :
      FiniteIndexExceptionalSubgroupsHaveAbelianizationGap) :
    ProperInfiniteSubgroupsHaveNewFiniteQuotient :=
  properInfiniteSubgroupsHaveNewFiniteQuotient_of_exceptional_gaps
    (exceptionalGaps_of_compactCore_lowIndex_finiteIndex
      hcore hlow hfinite)

/-- The genuinely geometric/enumerative remainder: only subgroups with the
two exceptional ambient abelianizations need a compact-core/mod-power
witness. -/
def ExceptionalSubgroupsHaveModPowerWitness : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      ModPowerAbelianizationGapWitness L

theorem exceptionalGaps_of_modPowerWitnesses
    (hwitness : ExceptionalSubgroupsHaveModPowerWitness) :
    ExceptionalSubgroupsHaveFiniteIndexQuotientGap := by
  intro L hfg hinfinite hproper hexceptional
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  letI : Group.FG L := hfg
  exact finiteIndexSubgroupQuotientGap_of_modPower_witness L
    (hwitness L hfg hinfinite hproper hexceptional)

theorem properInfiniteSubgroupsHaveNewFiniteQuotient_of_modPowerWitnesses
    (hwitness : ExceptionalSubgroupsHaveModPowerWitness) :
    ProperInfiniteSubgroupsHaveNewFiniteQuotient :=
  properInfiniteSubgroupsHaveNewFiniteQuotient_of_exceptional_gaps
    (exceptionalGaps_of_modPowerWitnesses hwitness)

/-- Every homomorphism from a six-relator model to the sign group is
trivial: the distinguished generator has orders dividing both three and
two. -/
theorem intUnits_hom_eq_one_of_relators
    {G : Type} [Group G] {x y z : G}
    (hrel : AbsoluteProfiniteRigidity.Section7Presentation.SatisfiesRelators x y z)
    (hgen : Subgroup.closure ({x, y, z} : Set G) = ⊤)
    (f : G →* ℤˣ) : f = 1 := by
  refine commutative_hom_ext hrel hgen
    (f := f) (g := (1 : G →* ℤˣ)) ?_
  change f x = 1
  have hx3 : (f x) ^ 3 = 1 := by
    simpa using congrArg f hrel.1
  calc
    f x = (f x) ^ 3 * ((f x) ^ 2)⁻¹ := by group
    _ = 1 := by rw [hx3, Int.units_pow_two]; simp

/-- The elementary `A₃` stabilizer calculation, checked by finite
reduction in the kernel. -/
theorem even_permutation_fin_three_eq_one :
    ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3),
      Equiv.Perm.sign σ = 1 → σ i = i → σ = 1 := by
  decide

/-- If the presentation admits no sign character, every index-three
subgroup is normal.  The coset action lands in `A₃`; its point stabilizer
there is trivial. -/
theorem normal_of_index_three_of_relators
    {G : Type} [Group G] {x y z : G}
    (hrel : AbsoluteProfiniteRigidity.Section7Presentation.SatisfiesRelators x y z)
    (hgen : Subgroup.closure ({x, y, z} : Set G) = ⊤)
    (H : Subgroup G) (hindex : H.index = 3) : H.Normal := by
  let X := G ⧸ H
  letI : Finite X :=
    Subgroup.index_ne_zero_iff_finite.mp (by simpa [hindex])
  letI : Fintype X := Fintype.ofFinite X
  letI : DecidableEq X := Classical.decEq X
  let ρ : G →* Equiv.Perm X := MulAction.toPermHom G X
  let ε : G →* ℤˣ := Equiv.Perm.sign.comp ρ
  have hε : ε = 1 := intUnits_hom_eq_one_of_relators hrel hgen ε
  have hcard : Nat.card X = 3 := by
    rw [← H.index_eq_card]
    exact hindex
  let e : X ≃ Fin 3 := (Finite.equivFin X).trans (finCongr hcard)
  have hle : H ≤ ρ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    have hsign : Equiv.Perm.sign (ρ g) = 1 := by
      have := DFunLike.congr_fun hε g
      simpa [ε] using this
    have hfix : (ρ g) (↑(1 : G) : X) = ↑(1 : G) := by
      change g • (↑(1 : G) : X) = ↑(1 : G)
      rw [← MulAction.mem_stabilizer_iff,
        MulAction.stabilizer_quotient]
      exact hg
    have hsign' : Equiv.Perm.sign (e.permCongr (ρ g)) = 1 := by
      rw [Equiv.Perm.sign_permCongr]
      exact hsign
    have hfix' : (e.permCongr (ρ g)) (e (↑(1 : G) : X)) =
        e (↑(1 : G) : X) := by
      rw [Equiv.permCongr_apply]
      simpa using congrArg e hfix
    have hone : e.permCongr (ρ g) = 1 :=
      even_permutation_fin_three_eq_one _ _ hsign' hfix'
    have hmapOne : e.permCongr (1 : Equiv.Perm X) = 1 := by
      ext a
      simp [Equiv.permCongr_apply]
    exact e.permCongr.injective (hone.trans hmapOne.symm)
  have hge : ρ.ker ≤ H := by
    intro g hg
    rw [← MulAction.stabilizer_quotient H]
    rw [MulAction.mem_stabilizer_iff]
    change (ρ g) (↑(1 : G) : X) = ↑(1 : G)
    rw [MonoidHom.mem_ker.mp hg]
    rfl
  have heq : H = ρ.ker := le_antisymm hle hge
  rw [heq]
  infer_instance

theorem bianchi_index_three_subgroup_normal
    (H : Subgroup PSL3) (hindex : H.index = 3) : H.Normal :=
  normal_of_index_three_of_relators
    bianchi_relators bianchi_generators H hindex

/-- Both involutory presentation generators lie in every index-three
subgroup.  After normality, this is the abelian prime-order quotient
calculation. -/
theorem bianchi_second_third_mem_of_index_three
    (H : Subgroup PSL3) (hindex : H.index = 3) :
    y ∈ H ∧ z ∈ H := by
  letI : H.Normal := bianchi_index_three_subgroup_normal H hindex
  let Q := PSL3 ⧸ H
  letI : Finite Q :=
    Subgroup.index_ne_zero_iff_finite.mp (by simpa [hindex])
  have hcard : Nat.card Q = 3 := by
    rw [← H.index_eq_card]
    exact hindex
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : IsCyclic Q := isCyclic_of_prime_card hcard
  letI : CommGroup Q := IsCyclic.commGroup
  have hkilled := commutative_hom_kills_second_and_third
    bianchi_relators (QuotientGroup.mk' H)
  exact ⟨(QuotientGroup.eq_one_iff y).mp hkilled.1,
    (QuotientGroup.eq_one_iff z).mp hkilled.2⟩

/-- An index-three subgroup is exactly the normal closure of the two
involutory generators.  The reverse inclusion follows because the quotient
by that normal closure is cyclic, generated by the image of `x`, of order
dividing three. -/
theorem bianchi_normalClosure_second_third_eq_of_index_three
    (H : Subgroup PSL3) (hindex : H.index = 3) :
    Subgroup.normalClosure ({y, z} : Set PSL3) = H := by
  letI : H.Normal := bianchi_index_three_subgroup_normal H hindex
  let N : Subgroup PSL3 := Subgroup.normalClosure ({y, z} : Set PSL3)
  letI : N.Normal := Subgroup.normalClosure_normal
  have hyzH := bianchi_second_third_mem_of_index_three H hindex
  have hNH : N ≤ H := by
    apply Subgroup.normalClosure_le_normal
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact hyzH.1
    · exact hyzH.2
  let Q := PSL3 ⧸ N
  let q : PSL3 →* Q := QuotientGroup.mk' N
  have hyN : q y = 1 := by
    apply (QuotientGroup.eq_one_iff y).mpr
    exact Subgroup.subset_normalClosure (by simp)
  have hzN : q z = 1 := by
    apply (QuotientGroup.eq_one_iff z).mpr
    exact Subgroup.subset_normalClosure (by simp)
  have hgenQ : Subgroup.closure ({q x, q y, q z} : Set Q) = ⊤ :=
    closure_image_triple_eq_top bianchi_generators q
      (QuotientGroup.mk'_surjective N)
  have hgenQ' : Subgroup.closure ({q x, 1} : Set Q) = ⊤ := by
    simpa [hyN, hzN] using hgenQ
  have hcyclic : Subgroup.zpowers (q x) = ⊤ := by
    rw [Subgroup.zpowers_eq_closure]
    apply le_antisymm le_top
    rw [← hgenQ', Subgroup.closure_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with hax | ha1
    · exact Subgroup.mem_closure_of_mem
        (Set.mem_singleton_iff.mpr hax)
    · rw [ha1]
      exact Subgroup.one_mem _
  have hxpow : (q x) ^ 3 = 1 := by
    simpa using congrArg q bianchi_relators.1
  have horder : orderOf (q x) ∣ 3 :=
    orderOf_dvd_of_pow_eq_one hxpow
  have hNdiv : N.index ∣ 3 := by
    rw [N.index_eq_card,
      ← orderOf_eq_card_of_zpowers_eq_top hcyclic]
    exact horder
  have hNcases : N.index = 1 ∨ N.index = 3 :=
    Nat.prime_three.eq_one_or_self_of_dvd N.index hNdiv
  have hrel := Subgroup.relIndex_mul_index hNH
  rw [hindex] at hrel
  rcases hNcases with hNone | hNthree
  · rw [hNone] at hrel
    omega
  · rw [hNthree] at hrel
    have hrelone : N.relIndex H = 1 := by omega
    exact le_antisymm hNH (Subgroup.relIndex_eq_one.mp hrelone)

/-- Every exponent-three quotient of an index-three subgroup is trivial.
Indeed that subgroup is generated by conjugates of the two involutions, and
each such conjugate has order dividing two. -/
theorem bianchi_index_three_hom_eq_one_of_exponent_three
    (H : Subgroup PSL3) (hindex : H.index = 3)
    {A : Type} [Group A] (hpow : ∀ a : A, a ^ 3 = 1)
    (f : H →* A) : f = 1 := by
  have hclosure :
      Subgroup.closure
          (Group.conjugatesOfSet ({y, z} : Set PSL3)) = H := by
    change Subgroup.normalClosure ({y, z} : Set PSL3) = H
    exact bianchi_normalClosure_second_third_eq_of_index_three H hindex
  have hcl_le : Subgroup.closure
      (Group.conjugatesOfSet ({y, z} : Set PSL3)) ≤ H :=
    hclosure.le
  apply MonoidHom.ext
  intro h
  change f h = 1
  have hh : (h : PSL3) ∈ Subgroup.closure
      (Group.conjugatesOfSet ({y, z} : Set PSL3)) := by
    rw [hclosure]
    exact h.property
  refine Subgroup.closure_induction
    (p := fun a ha ↦ f ⟨a, hcl_le ha⟩ = 1) ?_ ?_ ?_ ?_ hh
  · intro a ha
    rcases Group.mem_conjugatesOfSet_iff.mp ha with
      ⟨b, hb, hba⟩
    have hb2 : b ^ 2 = 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact bianchi_relators.2.1
      · exact bianchi_relators.2.2.1
    have ha2 : a ^ 2 = 1 := by
      apply isConj_one_right.mp
      rw [← hb2]
      exact hba.pow 2
    have haH2 :
        (⟨a, hcl_le (Subgroup.mem_closure_of_mem ha)⟩ : H) ^ 2 = 1 := by
      apply Subtype.ext
      exact ha2
    have hf2 :
        (f ⟨a, hcl_le (Subgroup.mem_closure_of_mem ha)⟩) ^ 2 = 1 := by
      rw [← map_pow, haH2, map_one]
    have hf3 := hpow
      (f ⟨a, hcl_le (Subgroup.mem_closure_of_mem ha)⟩)
    calc
      f ⟨a, hcl_le (Subgroup.mem_closure_of_mem ha)⟩ =
          (f ⟨a, hcl_le (Subgroup.mem_closure_of_mem ha)⟩) ^ 3 *
            ((f ⟨a, hcl_le (Subgroup.mem_closure_of_mem ha)⟩) ^ 2)⁻¹ := by
              group
      _ = 1 := by rw [hf3, hf2]; simp
  · have honeH :
        (⟨1, hcl_le (Subgroup.one_mem _)⟩ : H) = 1 := by
      apply Subtype.ext
      rfl
    rw [honeH, map_one]
  · intro a b ha hb hfa hfb
    have hmulH :
        (⟨a * b, hcl_le (Subgroup.mul_mem _ ha hb)⟩ : H) =
          (⟨a, hcl_le ha⟩ : H) * ⟨b, hcl_le hb⟩ := by
      apply Subtype.ext
      rfl
    rw [hmulH, map_mul, hfa, hfb, mul_one]
  · intro a ha hfa
    have hinvH :
        (⟨a⁻¹, hcl_le (Subgroup.inv_mem _ ha)⟩ : H) =
          (⟨a, hcl_le ha⟩ : H)⁻¹ := by
      apply Subtype.ext
      rfl
    rw [hinvH, map_inv, hfa, inv_one]

/-- The mod-three abelianization of every index-three subgroup is trivial. -/
theorem index_three_modPowerAbelianization_three_natCard
    (H : Subgroup PSL3) (hindex : H.index = 3) :
    Nat.card (ModPowerAbelianization H 3) = 1 := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  have hindex0 : H.index ≠ 0 := by
    rw [hindex]
    norm_num
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hindex0
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  letI : Finite (ModPowerAbelianization H 3) :=
    modPowerAbelianization_finite H (by norm_num)
  letI : (powMonoidHom 3 : Abelianization H →*
      Abelianization H).range.Normal := by
    infer_instance
  let q : H →* ModPowerAbelianization H 3 :=
    (QuotientGroup.mk'
      (powMonoidHom 3 : Abelianization H →*
        Abelianization H).range).comp Abelianization.of
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective
      (powMonoidHom 3 : Abelianization H →*
        Abelianization H).range).comp QuotientGroup.mk_surjective
  have hqone : q = 1 :=
    bianchi_index_three_hom_eq_one_of_exponent_three H hindex
      (fun a ↦ modPowerAbelianization_pow_eq_one H 3 a) q
  have hall : ∀ a : ModPowerAbelianization H 3, a = 1 := by
    intro a
    obtain ⟨h, rfl⟩ := hq a
    have hone := DFunLike.congr_fun hqone h
    simpa using hone
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ (hall a).trans (hall b).symm⟩, ⟨1⟩⟩

/-- The explicit presentation completely discharges the low-index
mod-power enumeration through index three. -/
theorem ambientLowIndexModPowerBound_three :
    AmbientLowIndexModPowerBound PSL3 3 := by
  intro d hd0 hdle
  by_cases hdle2 : d ≤ 2
  · exact ambientLowIndexModPowerBound_two d hd0 hdle2
  · have hd : d = 3 := by omega
    subst d
    refine ⟨3, by norm_num, ?_⟩
    intro H hH
    rw [index_three_modPowerAbelianization_three_natCard H hH]
    norm_num

end

end Submission.Section7PowerAbelianizationWitness
