module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeC.Reduce
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.CenterHopf

/-!
# Two central commutators generating the centre (for the orthogonal families)
-/

public section

namespace NikolovSegal.Quasisimple.DStar

open NikolovSegal.Quasisimple.DStar.TypeU
open scoped commutatorElement

universe u

/-- The conclusion of `DStarLeafBlau` with `r = 2`. -/
@[expose] def CentralGen2 (S : Type*) [Group S] : Prop :=
  ∃ a b c d : S, ⁅a, b⁆ ∈ Subgroup.center S ∧ ⁅c, d⁆ ∈ Subgroup.center S ∧
    Subgroup.center S ≤ Subgroup.closure {⁅a, b⁆, ⁅c, d⁆}

theorem CentralGen.toGen2 {S : Type*} [Group S] (h : CentralGen S) : CentralGen2 S := by
  obtain ⟨a, b, hc, hg⟩ := h
  refine ⟨a, b, a, b, hc, hc, fun x hx => ?_⟩
  have := hg hx
  exact Subgroup.zpowers_le.2 (Subgroup.subset_closure (by simp)) this

theorem CentralGen2.of_mulEquiv {S T : Type*} [Group S] [Group T] (φ : S ≃* T)
    (h : CentralGen2 T) : CentralGen2 S := by
  obtain ⟨a, b, c, d, ha, hb, hg⟩ := h
  have hcen : ∀ z : S, z ∈ Subgroup.center S → φ z ∈ Subgroup.center T := fun z hz => by
    refine Subgroup.mem_center_iff.2 fun t => ?_
    obtain ⟨s, rfl⟩ := φ.surjective t
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hz s).symm]
  have hcen' : ∀ z : T, z ∈ Subgroup.center T → φ.symm z ∈ Subgroup.center S := fun z hz => by
    refine Subgroup.mem_center_iff.2 fun s => ?_
    apply φ.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact (Subgroup.mem_center_iff.1 hz (φ s))
  refine ⟨φ.symm a, φ.symm b, φ.symm c, φ.symm d, ?_, ?_, ?_⟩
  · rw [← map_commutatorElement]; exact hcen' _ ha
  · rw [← map_commutatorElement]; exact hcen' _ hb
  · intro x hx
    have h1 := hg (hcen x hx)
    have h2 : Subgroup.closure ({⁅a, b⁆, ⁅c, d⁆} : Set T) =
        Subgroup.map φ.toMonoidHom (Subgroup.closure ({⁅φ.symm a, φ.symm b⁆, ⁅φ.symm c, φ.symm d⁆} : Set S)) := by
      rw [MonoidHom.map_closure]
      congr 1
      simp [Set.image_pair, map_commutatorElement]
    rw [h2] at h1
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 h1
    have : y = x := φ.injective hyx
    rwa [← this]

theorem centralGen2_reduce {S : Type u} [Group S] [Finite S] {Q : Type} [Group Q]
    (hperf : Group.IsPerfect S) (e : (S ⧸ Subgroup.center S) ≃* Q)
    (h : ∀ (T : Type) [Group T] [Finite T], Group.IsPerfect T →
      ((T ⧸ Subgroup.center T) ≃* Q) → CentralGen2 T) : CentralGen2 S := by
  obtain ⟨T, _, _, ⟨φ⟩⟩ := exists_mulEquiv_type0 S
  refine CentralGen2.of_mulEquiv φ ?_
  haveI := hperf
  have hperfT : Group.IsPerfect T := Group.IsPerfect.ofSurjective (f := φ.toMonoidHom) φ.surjective
  have hcm : (Subgroup.center S).map φ.toMonoidHom = Subgroup.center T := by
    ext t
    obtain ⟨s, rfl⟩ := φ.surjective t
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨x, hx, hxs⟩
      rw [← φ.injective hxs]
      refine Subgroup.mem_center_iff.2 fun u => ?_
      obtain ⟨v, rfl⟩ := φ.surjective u
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hx v]
    · intro hs
      refine ⟨s, Subgroup.mem_center_iff.2 fun v => φ.injective ?_, rfl⟩
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.1 hs (φ v)
  exact h T hperfT ((QuotientGroup.congr (Subgroup.center S) (Subgroup.center T) φ hcm).symm.trans e)

/-- Two-commutator version of `TypeU.exists_gen_of_cover`. -/
theorem exists_gen2_of_cover {G Q S : Type} [Group G] [Finite G] [Group Q] [Group S]
    (hperf : Group.IsPerfect S) (q : G →* Q) (hqs : Function.Surjective q)
    (hker : q.ker ≤ Subgroup.center G)
    (hsec : ∀ (E : Type) [Group E] [Finite E] (π : E →* G), Function.Surjective π →
      π.ker ≤ Subgroup.center E → ∃ s : G →* E, ∀ g, π (s g) = g)
    [Finite S] (e : (S ⧸ Subgroup.center S) ≃* Q) (A B C D : G)
    (hc : ⁅A, B⁆ ∈ Subgroup.center G) (hc' : ⁅C, D⁆ ∈ Subgroup.center G)
    (hgen : q.ker ≤ Subgroup.closure {⁅A, B⁆, ⁅C, D⁆}) : CentralGen2 S := by
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_hom_of_cover hperf q hqs hker hsec e
  have hcenS : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G → ⁅Φ x, Φ y⁆ ∈ Subgroup.center S :=
    fun x y hxy => by
      rw [← map_commutatorElement]
      exact Subgroup.mem_center_iff.2 fun g => by
        obtain ⟨g, rfl⟩ := hΦs g
        rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hxy g).symm]
  refine ⟨Φ A, Φ B, Φ C, Φ D, hcenS _ _ hc, hcenS _ _ hc', ?_⟩
  intro z hz
  obtain ⟨g, rfl⟩ := hΦs z
  have h1 : QuotientGroup.mk (Φ g) = (1 : S ⧸ Subgroup.center S) :=
    (QuotientGroup.eq_one_iff _).2 hz
  have h2 : q g = 1 := by rw [← hΦ, h1, map_one]
  have h3 := hgen h2
  have h4 : Subgroup.closure ({⁅Φ A, Φ B⁆, ⁅Φ C, Φ D⁆} : Set S) =
      Subgroup.map Φ (Subgroup.closure ({⁅A, B⁆, ⁅C, D⁆} : Set G)) := by
    rw [MonoidHom.map_closure]
    congr 1
    simp [Set.image_pair, map_commutatorElement]
  rw [h4]
  exact Subgroup.mem_map_of_mem Φ h3

/-- If the Hopf multiplier of `X` is trivial, the centre of a perfect `S` with `S/Z(S) ≃* X` is trivial. -/
theorem centralGen_of_hopf_card_one {S : Type u} [Group S] [Finite S] {X : Type} [Group X]
    [Finite X] (hperf : Group.IsPerfect S) (e : (S ⧸ Subgroup.center S) ≃* X)
    (hX : Nat.card (CFSG.Open.griessHopfMultiplier X) = 1) : CentralGen S := by
  refine centralGen_reduce hperf e fun T _ _ hT eT => ?_
  have hdvd := CFSG.AGLEmbedding.card_center_dvd_card_griessHopfMultiplier hT eT
  rw [hX] at hdvd
  have h1 := (Nat.card_eq_one_iff_unique.1 (Nat.dvd_one.1 hdvd)).1
  refine ⟨1, 1, by simp, fun x hx => ?_⟩
  have : (⟨x, hx⟩ : Subgroup.center T) = 1 := Subsingleton.elim _ _
  have h1 : x = 1 := congrArg Subtype.val this
  simp [h1]

end NikolovSegal.Quasisimple.DStar
