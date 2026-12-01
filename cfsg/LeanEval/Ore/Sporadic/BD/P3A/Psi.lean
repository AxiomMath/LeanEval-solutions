module

public import LeanEval.Ore.Sporadic.BD.P3A.PsiGeneric
public import LeanEval.Ore.Sporadic.BD.P3A.ShatMain

/-!
# P3A: `Ψ : Q ≃* fi22R` for the base-pair stabiliser `Q = vStab v ⊓ vStab w`

`Q` acts by conjugation on `Q′ = cnGroup v w ≃* fi22P`; this gives an isomorphism with
`fi22R ≃ Aut fi22P`.  `Ψ` respects `Q′` (`Ψ q ∈ fi22P ↔ q ∈ cnGroup v w`), and is characterised by
`Ψ q · χ a · (Ψ q)⁻¹ = χ (q a q⁻¹)` where `χ : cnGroup v w ≃* fi22P` is the corpus identification.
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem cn_conj_mem {v w : CVert} (hw : w ∈ sphereThree v) (q : ↥(vStab v ⊓ vStab w))
    (a : ↥(cnGroup v w)) : (q : Shat) * a * (q : Shat)⁻¹ ∈ cnGroup v w := by
  obtain ⟨θ₀, -, hTT⟩ := native_order_three_common_neighbor_three_transposition_group
  obtain ⟨h1, h2, -⟩ := hTT v w hw
  have := h2.conj_mem ⟨a, h1 a.2⟩ (Subgroup.mem_subgroupOf.2 a.2) q
  exact Subgroup.mem_subgroupOf.1 this

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000 in
/-- `Ψ` for an arbitrary identification `χ : Q′ ≃* fi22P`. -/
theorem exists_Psi_of_chi {v w : CVert} (hw : w ∈ sphereThree v) (χ0 : ↥(cnGroup v w) ≃* ↥fi22P) :
    ∃ Ψ : ↥(vStab v ⊓ vStab w) ≃* ↥fi22R,
      (∀ q : ↥(vStab v ⊓ vStab w),
        ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510)) ∈ fi22P ↔ (q : Shat) ∈ cnGroup v w) ∧
      ∀ (q : ↥(vStab v ⊓ vStab w)) (a : ↥(cnGroup v w)),
          ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510)) * (χ0 a : Equiv.Perm (Fin 3510)) *
              ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510))⁻¹ =
            (χ0 ⟨(q : Shat) * a * (q : Shat)⁻¹, cn_conj_mem hw q a⟩ : Equiv.Perm (Fin 3510)) := by
  obtain ⟨θ₀, -, hTT⟩ := native_order_three_common_neighbor_three_transposition_group
  obtain ⟨h1, h2, -, -, -, -, -, -, -, h10, -, -, -, h14, -⟩ := hTT v w hw
  haveI : ((cnGroup v w).subgroupOf (vStab v ⊓ vStab w)).Normal := h2
  let N := (cnGroup v w).subgroupOf (vStab v ⊓ vStab w)
  let χ : N ≃* fi22P := (Subgroup.subgroupOfEquivOfLe h1).trans χ0
  have hC : ∀ q : ↥(vStab v ⊓ vStab w), (∀ h ∈ N, q * h = h * q) → q = 1 := by
    intro q hq
    have := h14 q q.2 (fun h hh => congrArg Subtype.val (hq ⟨h, h1 hh⟩ (Subgroup.mem_subgroupOf.2 hh)))
    exact Subtype.ext this
  have hQc := (native_order_three_common_neighbors_exact_3510.1 v w hw).2.2.2.2.2
  have hcard : Nat.card ↥(vStab v ⊓ vStab w) = Nat.card fi22R := by
    rw [hQc, card_fi22R]
  obtain ⟨Ψ, hchar, hmem⟩ := CFSG.LeanEval.Ore.P3A.psi_generic N χ hC hcard
  refine ⟨Ψ, fun q => ?_, fun q a => ?_⟩
  · rw [hmem q]; exact Subgroup.mem_subgroupOf
  · exact hchar q ⟨⟨a, h1 a.2⟩, Subgroup.mem_subgroupOf.2 a.2⟩

theorem exists_Psi {v w : CVert} (hw : w ∈ sphereThree v) :
    ∃ Ψ : ↥(vStab v ⊓ vStab w) ≃* ↥fi22R,
      (∀ q : ↥(vStab v ⊓ vStab w),
        ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510)) ∈ fi22P ↔ (q : Shat) ∈ cnGroup v w) ∧
      ∃ χ : ↥(cnGroup v w) ≃* ↥fi22P,
        ∀ (q : ↥(vStab v ⊓ vStab w)) (a : ↥(cnGroup v w)),
          ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510)) * (χ a : Equiv.Perm (Fin 3510)) *
              ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510))⁻¹ =
            (χ ⟨(q : Shat) * a * (q : Shat)⁻¹, cn_conj_mem hw q a⟩ : Equiv.Perm (Fin 3510)) := by
  obtain ⟨χ0⟩ := cnGroup_mulEquiv_fi22P hw
  obtain ⟨Ψ, h1, h2⟩ := exists_Psi_of_chi hw χ0
  exact ⟨Ψ, h1, χ0, h2⟩

end CFSG.HardMathSupport.Dickson.I271
