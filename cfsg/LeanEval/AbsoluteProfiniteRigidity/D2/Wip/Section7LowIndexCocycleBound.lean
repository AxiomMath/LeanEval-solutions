module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCertificates
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7PowerAbelianizationWitness

@[expose] public section

/-!
# From a recorded coset action to the mod-power cardinality bound
-/

open Group

namespace Submission.Section7LowIndexCocycleBound

open Submission.Section7CocycleLinear
open Submission.Section7SchreierCocycle
open Submission.Section7PowerAbelianizationWitness
open Submission.BianchiPresentationGenerators

noncomputable section

universe u

def bianchiGenerator : Generator → PSL3 := ![x, y, z]

theorem range_bianchiGenerator :
    Set.range bianchiGenerator = ({x, y, z} : Set PSL3) := by
  ext g
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [bianchiGenerator]
  · intro hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨0, by simp [bianchiGenerator]⟩
    · exact ⟨1, by simp [bianchiGenerator]⟩
    · exact ⟨2, by simp [bianchiGenerator]⟩

/-- The certificate controls every commutative exponent-`p` image of the
subgroup represented by the coset action. -/
theorem bianchi_subgroup_hom_range_le_zpowers_of_certificate
    (H : Subgroup PSL3) {p n : ℕ}
    (φ : (PSL3 ⧸ H) ≃ Fin n)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr
        (MulAction.toPermHom PSL3 (PSL3 ⧸ H) (bianchiGenerator g)) =
          permutation g)
    (residual : Coordinate n → ZMod p)
    (hcertificate : HasCocycleCertificate p permutation residual)
    {A : Type u} [CommGroup A] [Module (ZMod p) (Additive A)]
    (q : H →* A) :
    ∃ r : A, MonoidHom.range q ≤ Subgroup.zpowers r := by
  let o : PSL3 ⧸ H := (↑(1 : PSL3) : PSL3 ⧸ H)
  let e := quotientStabilizerEquiv H
  let q' : MulAction.stabilizer PSL3 o →* A :=
    q.comp e.toMonoidHom
  have hgen : Subgroup.closure (Set.range bianchiGenerator) = ⊤ := by
    rw [range_bianchiGenerator]
    exact bianchi_generators
  obtain ⟨r, hr⟩ := schreier_range_le_zpowers_of_certificate
    o φ bianchiGenerator permutation hpermutation hgen
      bianchi_relators q' residual hcertificate
  refine ⟨r, ?_⟩
  intro a ha
  rcases ha with ⟨h, rfl⟩
  let h' : MulAction.stabilizer PSL3 o := e.symm h
  have hh : q' h' ∈ MonoidHom.range q' := ⟨h', rfl⟩
  have hz := hr hh
  change q (e h') ∈ Subgroup.zpowers r at hz
  rw [e.apply_symm_apply h] at hz
  exact hz

/-- Consequently the mod-`p` abelianization of a subgroup with this coset
model has at most `p` elements. -/
theorem modPowerAbelianization_natCard_le_of_coset_certificate
    (H : Subgroup PSL3) [Group.FG H] {p n : ℕ} (hp : 2 ≤ p)
    (φ : (PSL3 ⧸ H) ≃ Fin n)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr
        (MulAction.toPermHom PSL3 (PSL3 ⧸ H) (bianchiGenerator g)) =
          permutation g)
    (residual : Coordinate n → ZMod p)
    (hcertificate : HasCocycleCertificate p permutation residual) :
    Nat.card (ModPowerAbelianization H p) ≤ p := by
  have hp0 : p ≠ 0 := by omega
  letI : Finite (ModPowerAbelianization H p) :=
    modPowerAbelianization_finite H hp0
  let q : H →* ModPowerAbelianization H p :=
    (QuotientGroup.mk'
      (powMonoidHom p : Abelianization H →* Abelianization H).range).comp
        Abelianization.of
  have hq : Function.Surjective q :=
    QuotientGroup.mk'_surjective _ |>.comp QuotientGroup.mk_surjective
  letI : Module (ZMod p) (Additive (ModPowerAbelianization H p)) :=
    additiveZModModuleOfPowEqOne p
      (modPowerAbelianization_pow_eq_one H p)
  obtain ⟨r, hr⟩ :=
    bianchi_subgroup_hom_range_le_zpowers_of_certificate
      H φ permutation hpermutation residual hcertificate q
  exact natCard_le_of_surjective_range_le_zpowers hp
    (modPowerAbelianization_pow_eq_one H p) q hq r hr

end

end Submission.Section7LowIndexCocycleBound
