module

public import LeanEval.Ore.Sporadic.MLoc.G27.Rep

/-!
# H_27b: `Q`-orbits on the coset `h Q`, and the coset lemma

`orbit_decomp`: every `h nf v` is `nf e`-conjugate to some `h nf (repE α β γ)`.
`coset27`: an element `h nf v` of order 27 is inverted by some element of `Gmat`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.G27

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated

@[expose] def EM : Matrix (Fin 12) (Fin 12) (ZMod 3) := tbMat emRows
@[expose] def PM : Matrix (Fin 12) (Fin 12) (ZMod 3) := tbMat pmRows
@[expose] def DM : Matrix (Fin 12) (Fin 12) (ZMod 3) := Matrix.of fun i j => (DhLit.1 i).1 j

theorem mat_id : 1 + EM * (1 - DM) = PM := by decide +kernel

theorem pm_supp_all : (List.finRange 12).all (fun i => (List.finRange 12).all fun j =>
    decide (j.val = 10 ∨ j.val = 11 ∨ PM i j = 0)) = true := by decide +kernel

theorem pm_supp' (i j : Fin 12) : j.val = 10 ∨ j.val = 11 ∨ PM i j = 0 := by
  have h := List.all_eq_true.1 pm_supp_all i (List.mem_finRange i)
  have h2 := List.all_eq_true.1 h j (List.mem_finRange j)
  exact of_decide_eq_true h2

theorem pm_supp (i j : Fin 12) (h10 : j.val ≠ 10) (h11 : j.val ≠ 11) : PM i j = 0 := by
  rcases pm_supp' i j with h | h | h
  · exact absurd h h10
  · exact absurd h h11
  · exact h

theorem orbit_decomp {g : Gmat} (hD : IsAct tbSys g DhLit) (v : Elt 12) :
    ∃ e : Elt 12, ∃ α β γ : ZMod 3,
      (tbSys.nf e)⁻¹ * (g * tbSys.nf v) * tbSys.nf e = g * tbSys.nf (repE α β γ) := by
  set a := v.1 with ha
  let e : Elt 12 := (Matrix.vecMul a EM, 0)
  let w' : Elt 12 := emul tbSys.B (emul tbSys.B (subst tbSys.B DhLit (einv e)) v) e
  have h1 : w'.1 = Matrix.vecMul a PM := by
    show (subst tbSys.B DhLit (einv e)).1 + v.1 + Matrix.vecMul a EM = _
    rw [fst_subst, fst_einv, ← mat_id, Matrix.vecMul_add, Matrix.vecMul_one, ← Matrix.vecMul_vecMul,
      Matrix.vecMul_sub, Matrix.vecMul_one]
    show Matrix.vecMul (-(Matrix.vecMul a EM)) DM + a + Matrix.vecMul a EM = _
    rw [Matrix.neg_vecMul]
    abel
  refine ⟨e, Matrix.vecMul a PM 10, Matrix.vecMul a PM 11, w'.2, ?_⟩
  rw [conj_orbit hD v e]
  have : w' = repE (Matrix.vecMul a PM 10) (Matrix.vecMul a PM 11) w'.2 := by
    refine Prod.ext ?_ rfl
    rw [h1]
    funext j
    show _ = if j = 10 then _ else if j = 11 then _ else 0
    by_cases h10 : j = 10
    · simp [h10]
    · by_cases h11 : j = 11
      · simp [h11]
      · simp only [h10, h11, if_false]
        simp only [Matrix.vecMul, dotProduct]
        exact Finset.sum_eq_zero fun i _ => by
          rw [pm_supp i j (fun h => h10 (Fin.ext h)) (fun h => h11 (Fin.ext h)), mul_zero]
  exact congrArg (fun t => g * tbSys.nf t) this

theorem coset27 {h b : Gmat} (hD : IsAct tbSys h DhLit) (hDb : IsAct tbSys b DbLit)
    (hI1 : h ^ 9 = tbw ^ 2) (hR : h * b * h = b * tbSys.nf c0E) (v : Elt 12)
    (hx : orderOf (h * tbSys.nf v) = 27) :
    ∃ ι : Gmat, ι⁻¹ * (h * tbSys.nf v) * ι = (h * tbSys.nf v)⁻¹ := by
  obtain ⟨e, α, β, γ, he⟩ := orbit_decomp hD v
  have hxe : h * tbSys.nf v = tbSys.nf e * (h * tbSys.nf (repE α β γ)) * (tbSys.nf e)⁻¹ := by
    rw [← he]; group
  rcases repAll α β γ with h9 | hi
  · exfalso
    have h9' : emul tbSys.B ((0 : Fin 12 → ZMod 3), (2 : ZMod 3)) (chain DhLit (repE α β γ) 9) = eone :=
      of_decide_eq_true h9
    have hp : (h * tbSys.nf (repE α β γ)) ^ 9 = 1 := by
      rw [pow_chain hD, hI1]
      have : tbw ^ 2 = tbSys.nf ((0 : Fin 12 → ZMod 3), (2 : ZMod 3)) := by
        rw [tbSys_nf_zero]; rfl
      rw [this, nf_mul', h9', Sys.nf_eone]
    have hp' : (h * tbSys.nf v) ^ 9 = 1 := by
      rw [hxe, conj_pow, hp]; group
    have := orderOf_dvd_of_pow_eq_one hp'
    rw [hx] at this
    omega
  · refine ⟨tbSys.nf e * (b * tbSys.nf (qOf α β γ)) * (tbSys.nf e)⁻¹, ?_⟩
    have hinv := inv_of_check hD hDb hR (repE α β γ) (qOf α β γ) (of_decide_eq_true hi)
    rw [hxe]
    calc (tbSys.nf e * (b * tbSys.nf (qOf α β γ)) * (tbSys.nf e)⁻¹)⁻¹ *
          (tbSys.nf e * (h * tbSys.nf (repE α β γ)) * (tbSys.nf e)⁻¹) *
          (tbSys.nf e * (b * tbSys.nf (qOf α β γ)) * (tbSys.nf e)⁻¹)
        = tbSys.nf e * ((b * tbSys.nf (qOf α β γ))⁻¹ * (h * tbSys.nf (repE α β γ)) *
          (b * tbSys.nf (qOf α β γ))) * (tbSys.nf e)⁻¹ := by group
      _ = _ := by rw [hinv]; group

end CFSG.LeanEval.Ore.M.G27
