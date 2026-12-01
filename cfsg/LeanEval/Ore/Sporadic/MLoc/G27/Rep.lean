module

public import LeanEval.Ore.Sporadic.MLoc.G27.Elt

/-!
# H_27b: the 27 representatives `h nf r` of the `Q`-conjugacy classes in the coset `h Q`

For `r = (α e₁₀ + β e₁₁, γ)`: either `(h nf r)⁹ = 1` or `β nf q` inverts `h nf r`, `q = qOf α β γ`.
Both are checked in the `Elt 12` model (`repAll`, `decide +kernel`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.G27

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated

@[expose] def repE (α β γ : ZMod 3) : Elt 12 :=
  (fun j => if j = 10 then α else if j = 11 then β else 0, γ)

@[expose] def qOf (α β γ : ZMod 3) : Elt 12 := qTab.getD (9 * α.val + 3 * β.val + γ.val) eone

@[expose] noncomputable def invOK (α β γ : ZMod 3) : Bool :=
  decide (emul tbSys.B (emul tbSys.B (emul tbSys.B (einv (qOf α β γ)) c0E)
    (subst tbSys.B DhLit (emul tbSys.B (subst tbSys.B DbLit (repE α β γ)) (qOf α β γ))))
    (repE α β γ) = eone)

@[expose] noncomputable def pow9OK (α β γ : ZMod 3) : Bool :=
  decide (emul tbSys.B ((0 : Fin 12 → ZMod 3), (2 : ZMod 3)) (chain DhLit (repE α β γ) 9) = eone)

theorem repAll : ∀ α β γ : ZMod 3, pow9OK α β γ = true ∨ invOK α β γ = true := by
  decide +kernel

/-- `β nf q` inverts `h nf r` when the `Elt`-level check holds -/
theorem inv_of_check {h b : Gmat} {Dh Db : ActD 12} (hD : IsAct tbSys h Dh) (hDb : IsAct tbSys b Db)
    (hR : h * b * h = b * tbSys.nf c0E) (r q : Elt 12)
    (hchk : emul tbSys.B (emul tbSys.B (emul tbSys.B (einv q) c0E)
      (subst tbSys.B Dh (emul tbSys.B (subst tbSys.B Db r) q))) r = eone) :
    (b * tbSys.nf q)⁻¹ * (h * tbSys.nf r) * (b * tbSys.nf q) = (h * tbSys.nf r)⁻¹ := by
  have hbh : b⁻¹ * h * b = tbSys.nf c0E * h⁻¹ := by
    have e : b⁻¹ * h * b * h = tbSys.nf c0E := by
      calc b⁻¹ * h * b * h = b⁻¹ * (h * b * h) := by group
        _ = tbSys.nf c0E := by rw [hR]; group
    exact eq_mul_inv_of_mul_eq e
  have hs := hDb.conj_nf tbSys_good r
  set s := subst tbSys.B Db r with hs_def
  -- h⁻¹ * nf (s * q) = nf (subst (s*q)) * h⁻¹
  have hc := hD.conj_nf tbSys_good (emul tbSys.B s q)
  have hc' : h⁻¹ * tbSys.nf (emul tbSys.B s q) =
      tbSys.nf (subst tbSys.B Dh (emul tbSys.B s q)) * h⁻¹ := by
    calc h⁻¹ * tbSys.nf (emul tbSys.B s q) = (h⁻¹ * tbSys.nf (emul tbSys.B s q) * h) * h⁻¹ := by
          group
      _ = _ := by rw [hc]
  have step : (b * tbSys.nf q)⁻¹ * (h * tbSys.nf r) * (b * tbSys.nf q) =
      (tbSys.nf q)⁻¹ * (b⁻¹ * h * b) * (b⁻¹ * tbSys.nf r * b) * tbSys.nf q := by group
  rw [step, hbh, hs]
  have e2 : (tbSys.nf q)⁻¹ * (tbSys.nf c0E * h⁻¹) * tbSys.nf s * tbSys.nf q =
      (tbSys.nf q)⁻¹ * tbSys.nf c0E * (h⁻¹ * (tbSys.nf s * tbSys.nf q)) := by group
  rw [e2, nf_mul' s q, hc', ← nf_einv q]
  have e3 : tbSys.nf (einv q) * tbSys.nf c0E *
      (tbSys.nf (subst tbSys.B Dh (emul tbSys.B s q)) * h⁻¹) =
      tbSys.nf (emul tbSys.B (emul tbSys.B (einv q) c0E)
        (subst tbSys.B Dh (emul tbSys.B s q))) * h⁻¹ := by
    calc tbSys.nf (einv q) * tbSys.nf c0E *
          (tbSys.nf (subst tbSys.B Dh (emul tbSys.B s q)) * h⁻¹)
        = (tbSys.nf (einv q) * tbSys.nf c0E * tbSys.nf (subst tbSys.B Dh (emul tbSys.B s q))) *
          h⁻¹ := by group
      _ = _ := by rw [nf_mul', nf_mul']
  rw [e3]
  have hX : tbSys.nf (emul tbSys.B (emul tbSys.B (einv q) c0E)
      (subst tbSys.B Dh (emul tbSys.B s q))) = tbSys.nf (einv r) := by
    have h1 : tbSys.nf (emul tbSys.B (emul tbSys.B (emul tbSys.B (einv q) c0E)
        (subst tbSys.B Dh (emul tbSys.B s q))) r) = 1 := by rw [hchk, Sys.nf_eone]
    rw [← nf_mul'] at h1
    rw [nf_einv]
    exact eq_inv_of_mul_eq_one_left h1
  rw [hX, nf_einv, mul_inv_rev]

end CFSG.LeanEval.Ore.M.G27
