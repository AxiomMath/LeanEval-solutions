module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.AlgTrivNum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.Components

set_option maxSynthPendingDepth 3

/-!
# Finiteness of `numTriv / algTriv` and a uniform exponent

Assuming the key statement of the Hilbert-scheme route (S5): there are a finite set `C` of classes
and `m > 0` with `x + m • h ∈ C + algTriv` for every numerically trivial `x` (here `h = [H]`),
the group `numTrivSubgroup / algTrivSubgroup` is finite, hence of finite exponent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt.G3

variable {K : Type u} [Field K] {S : Scheme.{u}} (f : S ⟶ Spec (.of K)) [IsProper f]
  (hdim : topologicalKrullDim S = 2)

/-- `numTriv / algTriv`, as a quotient of the numerically trivial subgroup. -/
abbrev NumTrivModAlg : Type _ :=
  ↥(numTrivSubgroup f hdim) ⧸ (algTrivSubgroup f).addSubgroupOf (numTrivSubgroup f hdim)

/-- Finiteness of `numTriv / algTriv`, given the key statement. -/
theorem finite_numTrivModAlg {h : Pic S} (key : KeyStatement f hdim h) :
    Finite (NumTrivModAlg f hdim) := by
  obtain ⟨C, hC, m, -, hx⟩ := key
  let A := algTrivSubgroup f
  let ψ : ↥(numTrivSubgroup f hdim) →+ Pic S ⧸ A :=
    (QuotientAddGroup.mk' A).comp (numTrivSubgroup f hdim).subtype
  have hker : ψ.ker = A.addSubgroupOf (numTrivSubgroup f hdim) := by
    ext x
    simp [ψ, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  let φ : NumTrivModAlg f hdim →+ Pic S ⧸ A :=
    QuotientAddGroup.lift _ ψ (by rw [← hker])
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro q
    induction q using QuotientAddGroup.induction_on with | _ x
    intro h0
    rw [QuotientAddGroup.eq_zero_iff, ← hker]
    exact h0
  have hfin : (Set.range fun c : C => (QuotientAddGroup.mk (c.1 - m • h) : Pic S ⧸ A)).Finite :=
    (haveI := hC.to_subtype; Set.finite_range _)
  haveI := hfin.to_subtype
  refine Finite.of_injective (fun q : NumTrivModAlg f hdim => (⟨φ q, ?_⟩ : Set.range fun c : C =>
    (QuotientAddGroup.mk (c.1 - m • h) : Pic S ⧸ A))) (fun q q' e => hφ (congrArg Subtype.val e))
  induction q using QuotientAddGroup.induction_on with | _ x
  obtain ⟨c, hc, hmem⟩ := hx x.1 x.2
  refine ⟨⟨c, hc⟩, ?_⟩
  show (QuotientAddGroup.mk (c - m • h) : Pic S ⧸ A) = ψ x
  simp only [ψ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, AddSubgroup.subtype_apply]
  rw [QuotientAddGroup.eq]
  convert hmem using 1
  rw [neg_sub, sub_add_eq_add_sub, add_comm (m • h) (x : Pic S)]

/-- A uniform exponent: some `m > 0` with `m • x ∈ algTriv` for all numerically trivial `x`. -/
theorem exists_nsmul_mem_algTriv {h : Pic S} (key : KeyStatement f hdim h) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ numTrivSubgroup f hdim, m • x ∈ algTrivSubgroup f := by
  haveI := finite_numTrivModAlg f hdim key
  refine ⟨Nat.card (NumTrivModAlg f hdim), Nat.card_pos, fun x hx => ?_⟩
  have h0 : Nat.card (NumTrivModAlg f hdim) • (QuotientAddGroup.mk ⟨x, hx⟩ : NumTrivModAlg f hdim)
      = 0 := card_nsmul_eq_zero'
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
  simpa [AddSubgroup.mem_addSubgroupOf] using h0

end KLOS.Descent.Lnt.G3
