module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Finiteness

set_option maxSynthPendingDepth 3

/-!
# G2, the group-theoretic part: the Shioda–Tate map

`P = Pic(S)`, `ρ : P → G = Pic(T)` surjective with finitely generated kernel (vertical classes),
`N ≤ P` the numerically trivial classes with `P/N` finitely generated (`Num(S)`).  Then there are a
finitely generated torsion-free `Q`, `Ψ : G → Q` and `e > 0` with `ρ(N) ≤ ker Ψ` and
`Ψ x = 0 → e • x ∈ ρ(N)`.
-/

@[expose] public noncomputable section

namespace KLOS.Descent.Glue

universe u v

theorem exists_numMap_abstract {P : Type u} {G : Type v} [AddCommGroup P] [AddCommGroup G] (ρ : P →+ G)
    (hρ : Function.Surjective ρ) (hker : ρ.ker.FG) (N : AddSubgroup P)
    (hN : AddGroup.FG (P ⧸ N)) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : AddGroup.FG Q) (_ : NoZeroSMulDivisors ℤ Q)
      (Ψ : G →+ Q) (e : ℕ), 0 < e ∧ N.map ρ ≤ Ψ.ker ∧ ∀ x, Ψ x = 0 → e • x ∈ N.map ρ := by
  classical
  set W : AddSubgroup P := N ⊔ ρ.ker with hW
  -- saturation of `W`
  let Wsat : AddSubgroup P :=
    { carrier := {y | ∃ m : ℕ, 0 < m ∧ m • y ∈ W}
      zero_mem' := ⟨1, one_pos, by simp⟩
      add_mem' := by
        rintro a b ⟨m1, hm1, h1⟩ ⟨m2, hm2, h2⟩
        refine ⟨m1 * m2, Nat.mul_pos hm1 hm2, ?_⟩
        have : (m1 * m2) • (a + b) = m2 • (m1 • a) + m1 • (m2 • b) := by
          rw [smul_add, smul_smul, smul_smul, mul_comm m2 m1]
        rw [this]
        exact W.add_mem (W.nsmul_mem h1 _) (W.nsmul_mem h2 _)
      neg_mem' := by
        rintro a ⟨m, hm, h⟩
        exact ⟨m, hm, by rw [smul_neg]; exact W.neg_mem h⟩ }
  have hWW : W ≤ Wsat := fun y hy => ⟨1, one_pos, by simpa using hy⟩
  have hNW : N ≤ W := le_sup_left
  have hkW : ρ.ker ≤ W := le_sup_right
  have hNs : N ≤ Wsat := hNW.trans hWW
  have hks : ρ.ker ≤ Wsat := hkW.trans hWW
  -- `P/W` is finitely generated, and the image `T'` of `Wsat` in it is a finite group
  haveI hPW : AddGroup.FG (P ⧸ W) := by
    have hs : Function.Surjective (QuotientAddGroup.map N W (AddMonoidHom.id P) hNW) := by
      intro q; induction q using QuotientAddGroup.induction_on with | _ a => exact ⟨a, rfl⟩
    exact AddGroup.fg_of_surjective hs
  let T' : AddSubgroup (P ⧸ W) := Wsat.map (QuotientAddGroup.mk' W)
  have hTfin : Finite T' := by
    haveI : Module.Finite ℤ (P ⧸ W) := inferInstance
    haveI : IsNoetherian ℤ (P ⧸ W) := inferInstance
    have hfg : T'.FG := by
      have := IsNoetherian.noetherian (AddSubgroup.toIntSubmodule T')
      rwa [Submodule.fg_iff_addSubgroup_fg] at this
    haveI : AddGroup.FG T' := (AddGroup.fg_iff_addSubgroup_fg T').2 hfg
    refine AddCommGroup.finite_of_fg_torsion T' ?_
    rintro ⟨_, y, ⟨m, hm, hmy⟩, rfl⟩
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨m, hm, Subtype.ext ?_⟩
    show m • (QuotientAddGroup.mk' W y) = 0
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 hmy
  obtain ⟨e, he, hexp⟩ : ∃ e : ℕ, 0 < e ∧ ∀ y ∈ Wsat, e • y ∈ W := by
    refine ⟨Nat.card T', Nat.card_pos, fun y hy => ?_⟩
    have h0 : Nat.card T' • (⟨QuotientAddGroup.mk' W y, y, hy, rfl⟩ : T') = 0 := card_nsmul_eq_zero'
    have : (Nat.card T') • (QuotientAddGroup.mk' W y) = 0 := congrArg Subtype.val h0
    rw [← map_nsmul] at this
    exact (QuotientAddGroup.eq_zero_iff _).1 this
  -- the target group
  let Q := P ⧸ Wsat
  haveI hQfg : AddGroup.FG Q := by
    have hs : Function.Surjective (QuotientAddGroup.map N Wsat (AddMonoidHom.id P) hNs) := by
      intro q; induction q using QuotientAddGroup.induction_on with | _ a => exact ⟨a, rfl⟩
    exact AddGroup.fg_of_surjective hs
  haveI hQtf : NoZeroSMulDivisors ℤ Q := by
    refine ⟨fun {n q} h => ?_⟩
    rcases eq_or_ne n 0 with hn | hn
    · exact Or.inl hn
    · right
      induction q using QuotientAddGroup.induction_on with | _ y
      have h' : n • y ∈ Wsat := (QuotientAddGroup.eq_zero_iff _).1 (by
        rw [QuotientAddGroup.mk_zsmul]; exact h)
      obtain ⟨m, hm, hmy⟩ := h'
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨m * n.natAbs, Nat.mul_pos hm (Int.natAbs_pos.2 hn), ?_⟩
      rcases Int.natAbs_eq n with hn' | hn'
      · rw [hn'] at hmy
        have : m • ((n.natAbs : ℤ) • y) = (m * n.natAbs) • y := by
          rw [natCast_zsmul, smul_smul]
        rwa [this] at hmy
      · rw [hn'] at hmy
        have : m • ((-(n.natAbs : ℤ)) • y) = -((m * n.natAbs) • y) := by
          rw [neg_smul, smul_neg, natCast_zsmul, smul_smul]
        rw [this] at hmy
        simpa using W.neg_mem hmy
  -- the map `Ψ`
  let φ : P ⧸ ρ.ker →+ Q := QuotientAddGroup.map ρ.ker Wsat (AddMonoidHom.id P) hks
  let Ψ : G →+ Q := φ.comp (QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ).symm.toAddMonoidHom
  have hΨ : ∀ y : P, Ψ (ρ y) = QuotientAddGroup.mk y := by
    intro y
    have : (QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ).symm (ρ y) =
        QuotientAddGroup.mk y :=
      (QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ).symm_apply_eq.2 rfl
    simp [Ψ, φ, this]
    rfl
  refine ⟨Q, inferInstance, hQfg, hQtf, Ψ, e, he, ?_, ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    rw [AddMonoidHom.mem_ker, hΨ, QuotientAddGroup.eq_zero_iff]
    exact hNs hn
  · intro x hx
    obtain ⟨y, rfl⟩ := hρ x
    rw [hΨ, QuotientAddGroup.eq_zero_iff] at hx
    have hy := hexp y hx
    obtain ⟨n, hn, k, hk, hnk⟩ := AddSubgroup.mem_sup.1 hy
    refine ⟨n, hn, ?_⟩
    have : ρ (e • y) = ρ n := by
      rw [← hnk, map_add, (AddMonoidHom.mem_ker.1 hk), add_zero]
    rw [← map_nsmul]
    exact this.symm

end KLOS.Descent.Glue

end
