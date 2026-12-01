module

public import LeanEval.Ore.Lie.ExcResidue.BitBase
public import LeanEval.Ore.Lie.ExcResidue.GaussTwo
public import LeanEval.Ore.Lie.F4.GaussH2T1

/-!
# Pivot at some node (assembly of the base case)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev

variable {τ : Tag} {K : Type} [Field K]

/-- **Pivot at some node.**  Every non-central element has a cell conjugate with a pivot at some
node (simply-laced types, any field). -/
theorem pivot_some (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) [Finite K]
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    ∃ (k0 : adjointGroup τ K) (V T U : ModGL τ K) (k : Fin τ.rank), V ∈ negUnipotent τ K ∧
      T ∈ torusGroup τ K ∧ U ∈ posUnipotent τ K ∧
      ((k0 * g * k0⁻¹ : adjointGroup τ K) : ModGL τ K) = V * T * U ∧ PivotAt τ K k V U := by
  classical
  obtain ⟨k1, V, hV, T, hT, U, hU, e⟩ := gauss_step1_vtu g hg
  by_cases hany : ∃ k, PivotAt τ K k V U
  · obtain ⟨k, hk⟩ := hany
    exact ⟨k1, V, T, U, k, hV, hT, hU, e, hk⟩
  · push Not at hany
    have hdeg : ∀ k, V ∈ NegRad τ K k ∧ U ∈ Rad τ K k := by
      intro k
      obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp k hV
      obtain ⟨q, hq, b, hUd⟩ := posUnipotent_decomp k hU
      have hc : c = 0 := by
        by_contra h; exact hany k (Or.inl ⟨c, n, hn, hVd, h⟩)
      have hb : b = 0 := by
        by_contra h; exact hany k (Or.inr ⟨q, b, hq, hUd, h⟩)
      exact ⟨by rw [hVd, hc, yUnit_zero, one_mul]; exact hn,
        by rw [hUd, hb, xUnit_zero, mul_one]; exact hq⟩
    -- torus part
    by_cases hnt : ∃ (k : Fin τ.rank) (ε : Kˣ), (∀ x : K, T * xUnit τ K k x * T⁻¹ =
        xUnit τ K k ((ε : K) * x)) ∧ (ε : K) ≠ 1
    · obtain ⟨k, ε, hε, hne⟩ := hnt
      obtain ⟨V', U', hV', hU', hconj, hpiv⟩ :=
        pivotA k (hdeg k).1 hT (hdeg k).2 ε hε hne
      refine ⟨⟨xUnit τ K k 1, posUnipotent_le_adjointGroup (xUnit_mem_pos k 1)⟩ * k1, V', T, U',
        k, hV', hT, hU', ?_, hpiv⟩
      have : ((⟨xUnit τ K k 1, posUnipotent_le_adjointGroup (xUnit_mem_pos k 1)⟩ * k1 * g *
          (⟨xUnit τ K k 1, posUnipotent_le_adjointGroup (xUnit_mem_pos k 1)⟩ * k1)⁻¹ :
            adjointGroup τ K) : ModGL τ K) = xUnit τ K k 1 *
            (((k1 * g * k1⁻¹ : adjointGroup τ K)) : ModGL τ K) * (xUnit τ K k 1)⁻¹ := by
        simp [mul_assoc]
      have hVd : V = yUnit τ K k 0 * V := by rw [yUnit_zero, one_mul]
      rw [this, e, ← hconj]
    · push Not at hnt
      have hT1 : T = 1 := by
        refine torus_eq_one_of_commute hT (fun j x => ?_)
        obtain ⟨ε, hε⟩ := (torus_conj_xy (τ := τ) (K := K) j hT).1
        have h1 : (ε : K) = 1 := hnt j ε hε
        have h2 : T * xUnit τ K j x * T⁻¹ = xUnit τ K j x := by rw [hε x, h1, one_mul]
        calc T⁻¹ * xUnit τ K j x * T⁻¹⁻¹ = T⁻¹ * xUnit τ K j x * T := by rw [inv_inv]
          _ = T⁻¹ * (T * xUnit τ K j x * T⁻¹) * T := by rw [h2]
          _ = xUnit τ K j x := by group
      subst hT1
      by_cases hU1 : U = 1
      · -- then V ≠ 1; conjugate by n0
        have hV1 : V ≠ 1 := by
          intro hV1
          apply hg
          have : ((k1 * g * k1⁻¹ : adjointGroup τ K) : ModGL τ K) = 1 := by
            rw [e, hV1, hU1]; simp
          have h2 : k1 * g * k1⁻¹ = 1 := Subtype.ext (by simpa using this)
          have : g = 1 := by
            have := congrArg (fun z => k1⁻¹ * z * k1) h2
            simpa [mul_assoc] using this
          rw [this]; exact one_mem _
        set U2 := n0 τ K * V * (n0 τ K)⁻¹ with hU2
        have hU2pos : U2 ∈ posUnipotent τ K := n0_conj_neg_mem_pos hV
        have hdlt : Function.Surjective (dlt τ) := Finite.injective_iff_surjective.1 (dlt_inj (τ := τ))
        have hrad : ∀ k, U2 ∈ Rad τ K k := by
          intro k
          obtain ⟨k', rfl⟩ := hdlt k
          obtain ⟨q, hq, hqV⟩ := (hdeg k').1
          have : U2 = q := by
            rw [hU2, ← hqV]; simp [MulAut.conj_apply, mul_assoc]
          rw [this]; exact hq
        have hU2ne : U2 ≠ 1 := by
          intro h; apply hV1
          have : V = (n0 τ K)⁻¹ * U2 * n0 τ K := by rw [hU2]; group
          rw [this, h]; simp
        obtain ⟨Z, hZ, hZpos, j, b', hb', hC⟩ := pivot_of_degenerate_U hτ hU2pos hrad hU2ne
        obtain ⟨q, hq, hUq⟩ := hC
        have hZA : Z ∈ adjointGroup τ K := negUnipotent_le_adjointGroup hZ
        have hnA : n0 τ K ∈ adjointGroup τ K := by
          have h : canonicalRep (coxeterSystem τ) K (w0 τ) ∈ adjointGroup τ K :=
            canonicalRep_mem_adjointGroup _ K _
          exact h
        refine ⟨⟨Z, hZA⟩ * ⟨n0 τ K, hnA⟩ * k1, 1, 1, Z * U2 * Z⁻¹, j, one_mem _, one_mem _, hZpos,
          ?_, Or.inr ⟨q, b', hq, hUq, hb'⟩⟩
        have : ((⟨Z, hZA⟩ * ⟨n0 τ K, hnA⟩ * k1 * g * (⟨Z, hZA⟩ * ⟨n0 τ K, hnA⟩ * k1)⁻¹ :
            adjointGroup τ K) : ModGL τ K) = Z * n0 τ K *
              (((k1 * g * k1⁻¹ : adjointGroup τ K)) : ModGL τ K) * (n0 τ K)⁻¹ * Z⁻¹ := by
          simp [mul_assoc]
        rw [this, e, hU1, hU2]
        group
      · obtain ⟨Z, hZ, hZpos, j, b', hb', hC⟩ :=
          pivot_of_degenerate_U hτ hU (fun k => (hdeg k).2) hU1
        obtain ⟨q, hq, hUq⟩ := hC
        have hZA : Z ∈ adjointGroup τ K := negUnipotent_le_adjointGroup hZ
        refine ⟨⟨Z, hZA⟩ * k1, Z * V * Z⁻¹, 1, Z * U * Z⁻¹, j, ?_, one_mem _, hZpos, ?_,
          Or.inr ⟨q, b', hq, hUq, hb'⟩⟩
        · have hVn : V ∈ negUnipotent τ K := hV
          exact mul_mem (mul_mem hZ hVn) (inv_mem hZ)
        · have : ((⟨Z, hZA⟩ * k1 * g * (⟨Z, hZA⟩ * k1)⁻¹ : adjointGroup τ K) : ModGL τ K) =
              Z * (((k1 * g * k1⁻¹ : adjointGroup τ K)) : ModGL τ K) * Z⁻¹ := by
            simp [mul_assoc]
          rw [this, e]
          group

end CFSG.LeanEval.Ore.ExcResidue
