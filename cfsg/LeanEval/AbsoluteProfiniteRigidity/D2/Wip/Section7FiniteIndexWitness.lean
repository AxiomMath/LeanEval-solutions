module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleDegreeTwoObstruction

@[expose] public section

open Group

namespace Submission.Section7FiniteIndexWitness

open AbsoluteProfiniteRigidity.BianchiSurjectionReduction
open Submission.BianchiPresentationGenerators
open Submission.Section7SubgroupObstruction

noncomputable section

universe u

/-- A finite-index subgroup of `L` has a finite quotient which no subgroup of
the ambient group of the same index has.  This is the exact finite piece of
data produced by the compact-core and low-index calculations in Section 7. -/
def FiniteIndexSubgroupQuotientGap {G : Type u} [Group G]
    (L : Subgroup G) : Prop :=
  ∃ K : Subgroup L, K.FiniteIndex ∧
    ∃ A : FiniteGrp.{u},
      (∃ q : K →* A, Function.Surjective q) ∧
        ∀ H : Subgroup G, H.index = K.index →
          ∀ r : H →* A, ¬ Function.Surjective r

/-- A quotient gap at a finite-index subgroup can be induced to a new finite
quotient of the containing subgroup.  The quotient is constructed by taking
the normal core of the kernel.  If the ambient group surjected onto it, the
preimage of the distinguished subgroup would contradict the supplied
same-index quotient obstruction. -/
theorem hasNewFiniteQuotient_of_finiteIndexSubgroupQuotientGap
    {G : Type u} [Group G] (L : Subgroup G)
    (hgap : FiniteIndexSubgroupQuotientGap L) :
    HasNewFiniteQuotient L := by
  rcases hgap with ⟨K, hK, A, ⟨q, hq⟩, hno⟩
  letI : K.FiniteIndex := hK
  letI : q.ker.FiniteIndex := Subgroup.finiteIndex_ker q
  let J : Subgroup L := q.ker.map K.subtype
  have hJindex : J.index ≠ 0 := by
    change (q.ker.map K.subtype).index ≠ 0
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero
      Subgroup.FiniteIndex.index_ne_zero
  letI : J.FiniteIndex := Subgroup.finiteIndex_iff.mpr hJindex
  let N : Subgroup L := J.normalCore
  letI : N.Normal := Subgroup.normalCore_normal J
  letI : N.FiniteIndex := Subgroup.finiteIndex_normalCore J
  have hJK : J ≤ K := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hNK : N ≤ K :=
    (Subgroup.normalCore_le J).trans hJK
  let p : L →* L ⧸ N := QuotientGroup.mk' N
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective N
  have hpker : p.ker ≤ K := by
    change (QuotientGroup.mk' N).ker ≤ K
    rw [QuotientGroup.ker_mk']
    exact hNK
  let pK₀ : K →* L ⧸ N := p.comp K.subtype
  let Kbar : Subgroup (L ⧸ N) := pK₀.range
  let pK : K →* Kbar := pK₀.rangeRestrict
  have hpK : Function.Surjective pK :=
    MonoidHom.rangeRestrict_surjective pK₀
  have hpKker : pK.ker ≤ q.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have hxN : (x : L) ∈ N := by
      have hxker : (x : L) ∈ (QuotientGroup.mk' N).ker := by
        rw [MonoidHom.mem_ker]
        have hx₀ : pK₀ x = 1 := by
          calc
            pK₀ x = Kbar.subtype (pK x) := by
              symm
              exact DFunLike.congr_fun
                (MonoidHom.subtype_comp_rangeRestrict pK₀) x
            _ = Kbar.subtype 1 := congrArg Kbar.subtype hx
            _ = 1 := map_one Kbar.subtype
        change QuotientGroup.mk' N (x : L) = 1
        calc
          QuotientGroup.mk' N (x : L) =
              QuotientGroup.mk' N (K.subtype x) := by rfl
          _ = 1 := by
            simpa only [pK₀, p, MonoidHom.comp_apply] using hx₀
      rw [QuotientGroup.ker_mk'] at hxker
      exact hxker
    have hxJ : (x : L) ∈ J :=
      Subgroup.normalCore_le J hxN
    rcases hxJ with ⟨y, hy, hxy⟩
    have hyx : y = x := Subtype.ext hxy
    simpa [hyx] using (MonoidHom.mem_ker.mp hy)
  let qbar : Kbar →* A :=
    (MonoidHom.liftOfSurjective pK hpK) ⟨q, hpKker⟩
  have hqbar : Function.Surjective qbar := by
    intro a
    obtain ⟨x, hx⟩ := hq a
    refine ⟨pK x, ?_⟩
    simpa [qbar] using hx
  have hKbar : Kbar = K.map p := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hKbarIndex : Kbar.index = K.index := by
    rw [hKbar]
    exact Subgroup.index_map_eq K hp hpker
  refine ⟨FiniteGrp.of (L ⧸ N), ⟨p, hp⟩, ?_⟩
  change ∀ r : G →* L ⧸ N, ¬ Function.Surjective r
  intro r hr
  let H : Subgroup G := Kbar.comap r
  have hHindex : H.index = K.index := by
    change (Kbar.comap r).index = K.index
    rw [Subgroup.index_comap_of_surjective Kbar hr, hKbarIndex]
  let rH : H →* Kbar :=
    (r.comp H.subtype).codRestrict Kbar (by
      intro x
      exact x.property)
  have hrH : Function.Surjective rH := by
    intro y
    obtain ⟨x, hx⟩ := hr y
    have hxH : x ∈ H := by
      change r x ∈ Kbar
      rw [hx]
      exact y.property
    refine ⟨⟨x, hxH⟩, ?_⟩
    exact Subtype.ext hx
  exact hno H hHindex (qbar.comp rH) (hqbar.comp hrH)

/-- The only remaining Section 7 input after the presentation calculation:
subgroups with trivial or order-three abelianization must supply a finite-index
quotient gap.  The alternatives are precisely the exceptional
abelianizations not handled by the ambient abelianization `Z/3`. -/
def ExceptionalSubgroupsHaveFiniteIndexQuotientGap : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      FiniteIndexSubgroupQuotientGap L

/-- Thus the full new-finite-quotient theorem reduces to the exceptional
abelianization case.  All induction from finite-index subgroup data to an
actual finite quotient of `L` is discharged above. -/
theorem properInfiniteSubgroupsHaveNewFiniteQuotient_of_exceptional_gaps
    (hexceptional : ExceptionalSubgroupsHaveFiniteIndexQuotientGap) :
    ProperInfiniteSubgroupsHaveNewFiniteQuotient := by
  intro L hfg hinfinite hproper
  letI : Group.FG L := hfg
  rcases subsingleton_or_nontrivial (Abelianization L) with hsub | hnontrivial
  · exact hasNewFiniteQuotient_of_finiteIndexSubgroupQuotientGap L
      (hexceptional L hfg hinfinite hproper (Or.inl hsub))
  · letI : Nontrivial (Abelianization L) := hnontrivial
    by_cases hcard : Nat.card (Abelianization L) = 3
    · exact hasNewFiniteQuotient_of_finiteIndexSubgroupQuotientGap L
        (hexceptional L hfg hinfinite hproper (Or.inr hcard))
    · exact hasNewFiniteQuotient_of_nonexceptional_abelianization L hcard

end

end Submission.Section7FiniteIndexWitness
