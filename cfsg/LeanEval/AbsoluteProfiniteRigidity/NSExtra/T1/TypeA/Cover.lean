module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import CFSG.Adapters.LinearCatalog
public import CFSG.LieType.CentralExt.QuaternionCover
public import CFSG.LieType.Steinberg.CentralExt.SL2CentrallyClosed
public import CFSG.LieType.Steinberg.CentralExt.SLCentrallyClosed
public import CFSG.LieType.Steinberg.CentralExt.SLThree
public import CFSG.LieType.Steinberg.CentralExt.SLMilnor

/-!
# T1, type `A`: quasisimple covers of `PSL_{r+1}(q)` are quotients of `SL_{r+1}(q)`

`lift_of_split` and `sl_section` follow `McKay.Lie.SLn` (same license); the `r = 1` case (all
characteristics) uses the corpus `SL2Closed.sl2_exists_section_of_central`.

The valid index `A r q` excludes all small coincidences except `PSL₃(4)`, which is absorbed by `N`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Lie` (type `A`).

Reference: Kleidman–Liebeck, *The subgroup structure of the finite classical groups* (1990), §5.1 (Schur multipliers of `PSL_n(q)`).
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1.TypeA

open Subgroup Matrix
open scoped commutatorElement

universe u

/-- Generic lift: if every central cover of `S` splits and `q : S → P` is onto, then every
finite perfect central cover `f : Y → P` is a quotient of `S` over `P`. -/
theorem lift_of_split {S P : Type} [Group S] [Group P] (q : S →* P) (hq : Function.Surjective q)
    (hsplit : ∀ {E : Type u} [Group E] (π : E →* S), Function.Surjective π → π.ker ≤ center E →
      ∃ σ : S →* E, ∀ g, π (σ g) = g)
    {Y : Type u} [Group Y] (f : Y →* P) (hf : Function.Surjective f)
    (hc : f.ker ≤ center Y) (hp : commutator Y = ⊤) :
    ∃ g : S →* Y, Function.Surjective g ∧ f.comp g = q := by
  let E : Subgroup (Y × S) :=
    (f.comp (MonoidHom.fst _ _)).eqLocus (q.comp (MonoidHom.snd _ _))
  let π : E →* S := (MonoidHom.snd _ _).comp E.subtype
  have hπ : Function.Surjective π := by
    intro s
    obtain ⟨y, hy⟩ := hf (q s)
    exact ⟨⟨(y, s), hy⟩, rfl⟩
  have hcen : π.ker ≤ center E := by
    intro e he
    rw [MonoidHom.mem_ker] at he
    rw [Subgroup.mem_center_iff]
    intro e'
    have h1 : f e.1.1 = 1 := by
      have this : f e.1.1 = q e.1.2 := e.2
      have h2 : e.1.2 = 1 := he
      rw [this, h2, map_one]
    apply Subtype.ext
    apply Prod.ext
    · exact (Subgroup.mem_center_iff.1 (hc h1) e'.1.1)
    · have h2 : e.1.2 = 1 := he
      change e'.1.2 * e.1.2 = e.1.2 * e'.1.2
      rw [h2, mul_one, one_mul]
  obtain ⟨σ, hσ⟩ := hsplit π hπ hcen
  let g : S →* Y := (MonoidHom.fst _ _).comp (E.subtype.comp σ)
  have hfg : f.comp g = q := by
    ext s
    have h1 : f (σ s).1.1 = q (σ s).1.2 := (σ s).2
    have h2 : (σ s).1.2 = s := hσ s
    simp only [g, MonoidHom.comp_apply, MonoidHom.coe_fst, Subgroup.coe_subtype]
    rw [h1, h2]
  refine ⟨g, ?_, hfg⟩
  have hdec : ∀ y : Y, ∃ s, ∃ k ∈ f.ker, y = g s * k := by
    intro y
    obtain ⟨s, hs⟩ := hq (f y)
    refine ⟨s, (g s)⁻¹ * y, ?_, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have : f (g s) = f y := by
      have := DFunLike.congr_fun hfg s
      simp only [MonoidHom.comp_apply] at this
      rw [this, ← hs]
    rw [this, inv_mul_cancel]
  have hcomm : ∀ a b : Y, ⁅a, b⁆ ∈ g.range := by
    intro a b
    obtain ⟨s, k, hk, rfl⟩ := hdec a
    obtain ⟨t, k', hk', rfl⟩ := hdec b
    have : ⁅g s * k, g t * k'⁆ = ⁅g s, g t⁆ :=
      CFSG.LieType.CentralExt.commutatorElement_mul_center (hc hk) (hc hk')
    rw [this, ← map_commutatorElement]
    exact ⟨_, rfl⟩
  intro y
  have : y ∈ commutator Y := by rw [hp]; trivial
  have hle : commutator Y ≤ g.range := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    exact hcomm a b
  exact hle this

open CFSG.LieType.Steinberg.CentralExt.SLClosed in
/-- `SL_{m+1}(F)` (`m ≥ 2`) is centrally closed except for `(m+1, |F|) ∈ {(3,2), (3,4), (4,2)}`. -/
theorem sl_section (F : Type) [Field F] [Finite F] {m : ℕ} (hm : 2 ≤ m)
    (h2 : ¬(m < 4 ∧ Nat.card F = 2)) (h4 : ¬(m = 2 ∧ Nat.card F = 4)) {E : Type*} [Group E]
    {π : E →* SpecialLinearGroup (Fin (m + 1)) F} (hπ : Function.Surjective π)
    (hcen : π.ker ≤ center E) :
    ∃ σ : SpecialLinearGroup (Fin (m + 1)) F →* E, ∀ g, π (σ g) = g := by
  by_cases h4' : 4 ≤ m
  · exact sl_exists_section_of_four_le h4' hπ hcen
  by_cases h33 : m = 3 ∧ Nat.card F = 3
  · exact sl_exists_section_of_card_three (by omega) h33.2 hπ hcen
  exact sl_exists_section_of_separating hm (separating_of_card hm (by omega) h4 h33) hπ hcen

/-- The cardinality of the Galois field of a prime power parameter. -/
theorem card_galoisField (q : TauCeti.PrimePower) [Fact q.p.Prime] :
    Nat.card (GaloisField q.p q.exponent) = q.card := by
  rw [GaloisField.card _ _ q.exponent_pos.ne', TauCeti.PrimePower.card_def]

/-- `|SL_n(F)| ≤ |F|^(n*n)`. -/
theorem card_sl_le (n : ℕ) (F : Type) [Field F] [Finite F] :
    Nat.card (SpecialLinearGroup (Fin n) F) ≤ Nat.card F ^ (n * n) := by
  have hinj : Function.Injective (fun g : SpecialLinearGroup (Fin n) F => (g : Matrix (Fin n) (Fin n) F)) :=
    Subtype.val_injective
  have h := Nat.card_le_card_of_injective _ hinj
  refine h.trans (le_of_eq ?_)
  simp [Matrix, Nat.card_fun, pow_mul]

open TauCeti in
/-- Away from `PSL₃(4)`, a quasisimple cover of `PSL_{r+1}(q)` is a quotient of `SL_{r+1}(F_q)`. -/
theorem exists_SL_surj_of_typeA_ne (r : ℕ) (q : PrimePower) [Fact q.p.Prime]
    (hv : (LieTypeIndex.A r q).Valid) (hbad : ¬(r = 2 ∧ q.card = 4))
    (S : Type u) [Group S] [Finite S] (hqs : IsQuasisimple S)
    (e : S ⧸ Subgroup.center S ≃* ValidLieTypeIndex.Group ⟨.A r q, hv⟩) :
    ∃ f : Matrix.SpecialLinearGroup (Fin (r + 1)) (GaloisField q.p q.exponent) →* S,
      Function.Surjective f := by
  have hvalid := (LieTypeIndex.valid_iff _).1 hv
  have hrange := hvalid.1
  have hdup := hvalid.2
  rw [LieTypeIndex.inStandardRange_iff] at hrange
  rw [LieTypeIndex.isDuplicateRepresentative_iff] at hdup
  have hcard := card_galoisField q
  have hcard' : Nat.card (GaloisField q.p q.exponent) = q.card := hcard
  set F := GaloisField q.p q.exponent
  have hperf : commutator S = ⊤ := hqs.1
  let eP := CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv
  let φ : S →* ProjectiveSpecialLinearGroup (Fin (r + 1)) F :=
    (eP.toMonoidHom.comp e.toMonoidHom).comp (QuotientGroup.mk' (center S))
  have hφs : Function.Surjective φ :=
    (eP.surjective.comp e.surjective).comp (QuotientGroup.mk'_surjective _)
  have hφk : φ.ker ≤ center S := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have : e (QuotientGroup.mk' (center S) x) = 1 := eP.injective (by simpa [φ] using hx)
    have h1 : QuotientGroup.mk' (center S) x = 1 := e.injective (by simpa using this)
    exact (QuotientGroup.eq_one_iff x).1 h1
  have hsplit : ∀ {E : Type u} [Group E] (π : E →* SpecialLinearGroup (Fin (r + 1)) F),
      Function.Surjective π → π.ker ≤ center E →
      ∃ σ : SpecialLinearGroup (Fin (r + 1)) F →* E, ∀ g, π (σ g) = g := by
    intro E _ π hπ hcen
    by_cases h1 : r = 1
    · subst h1
      exact CFSG.LieType.Steinberg.CentralExt.SL2Closed.sl2_exists_section_of_central
        (by omega) (by omega) hπ hcen
    · exact sl_section F (by omega) (by omega) (by omega) hπ hcen
  obtain ⟨g, hg, -⟩ := lift_of_split
    (QuotientGroup.mk' (center (SpecialLinearGroup (Fin (r + 1)) F)))
    (QuotientGroup.mk'_surjective _) hsplit φ hφs hφk hperf
  exact ⟨g, hg⟩

open TauCeti in
/-- A quasisimple cover of `PSL_{r+1}(q)` is a quotient of `SL_{r+1}(F_q)`, except for finitely
many small groups. -/
theorem exists_SL_surj_of_typeA : ∃ N : ℕ, ∀ (r : ℕ) (q : PrimePower) [Fact q.p.Prime]
    (hv : (LieTypeIndex.A r q).Valid) (S : Type u) [Group S] [Finite S], IsQuasisimple S →
    (S ⧸ Subgroup.center S ≃* ValidLieTypeIndex.Group ⟨.A r q, hv⟩) →
    N < Nat.card S →
    ∃ f : Matrix.SpecialLinearGroup (Fin (r + 1)) (GaloisField q.p q.exponent) →* S,
      Function.Surjective f := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 4 ^ 9 := ⟨_, rfl⟩
  refine ⟨B ^ (B ^ 3 + 1), ?_⟩
  intro r q _ hv S _ _ hqs e hN
  have hvalid := (LieTypeIndex.valid_iff _).1 hv
  have hrange := hvalid.1
  have hdup := hvalid.2
  rw [LieTypeIndex.inStandardRange_iff] at hrange
  rw [LieTypeIndex.isDuplicateRepresentative_iff] at hdup
  have hcard := card_galoisField q
  have hcard' : Nat.card (GaloisField q.p q.exponent) = q.card := hcard
  set F := GaloisField q.p q.exponent
  have hperf : commutator S = ⊤ := hqs.1
  by_cases hbad : r = 2 ∧ q.card = 4
  · exfalso
    obtain ⟨rfl, h4⟩ := hbad
    have hle : Nat.card (S ⧸ Subgroup.center S) ≤ B := by
      rw [hB]
      rw [Nat.card_congr e.toEquiv, Nat.card_congr
        (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 2 q hv).toEquiv]
      refine (Nat.card_le_card_of_surjective
        (QuotientGroup.mk' (center (SpecialLinearGroup (Fin (2+1)) F)))
        (QuotientGroup.mk'_surjective _)).trans ?_
      refine (card_sl_le (2 + 1) F).trans ?_
      rw [hcard', h4]
    exact absurd (NikolovSegal.Quasisimple.card_le_of_perfect_center hperf hle) (not_le.2 hN)
  exact exists_SL_surj_of_typeA_ne r q hv hbad S hqs e

end NikolovSegal.KeyThm.T1.TypeA
