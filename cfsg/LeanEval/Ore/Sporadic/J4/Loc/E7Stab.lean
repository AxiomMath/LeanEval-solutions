module

public import LeanEval.Ore.Sporadic.J4.Loc.E7Hj
public import LeanEval.Ore.Sporadic.J4.Loc.E7Words
public import Certificates.Kernel.J4Count.Fix11
public import CFSG.Certificates.Kernel.J4Q.CovTabSound

/-!
# `x7` and the stabiliser of a fixed point `q0` on the `15180`-orbit

`q0 = T⁻¹ • g5⁻¹ • v` (`g5⁻¹ • v = qv 5`) with `T = wordProd xJ tW`.  The elements `x = x7`, `y`, `z`, `r` (words `yW zW rW`) fix `q0`
(vector computation in the encoded matrices), and satisfy `y x = x y`, `z x = x z`, `r x = x² r`,
`y² = 1`, `z³ = 1`.
-/

public section

namespace CertificateChecks.KernelJ4Count

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.GLQ MulAction
open CFSG.KC.J4Slp CFSG.KS.SporSch.J4B CFSG.KC.J4Q CFSG.KD.J4Q
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch
open CFSG.LeanEval.Ore.J4Loc CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2 CFSG.Sporadic.J4.Native
  CertificateChecks.KernelJ4Q Matrix

@[expose] def q5V : Native.V2 := ⟨q5Lo, q5Hi⟩

theorem q5V_wf : q5V.wf = true := by decide

/-- the word of the generators `a b` with `(signedWord a b w5)⁻¹ • v = qv 5` -/
@[expose] def w5 : List Int := [2, 1, 2, 2, 2]

@[expose] noncomputable def g5 : J := signedWord a b w5

@[expose] noncomputable def n5 : ℕ := vecJ rm CFSG.Sporadic.J4Schreier.rootBits (wFK c rm one A A B Bi w5 one)

theorem q5V_toNat : q5V.toNat = n5 := Nat.eq_of_beq_eq_true (by quickRfl)

theorem g5_eq : g5⁻¹ • v = toRow q5V.toVec := by
  have hP := wordP_ok' J4Real.hK J4InvP.pA J4InvP.pB w5 (by decide)
  have e := inv_smul_toRow (CFSG.Sporadic.J4Schreier.rep_wordP (CFSG.Sporadic.J4Schreier.rep_a j4Facts.mat)
    (CFSG.Sporadic.J4Schreier.rep_b j4Facts.mat) w5) rootBits
  rw [vec_pair J4Real.hK hP] at e
  have hv : toVecD 112 n5 = q5V.toVec := by
    funext j
    rw [toVecD_apply, Native.V2.toVec_apply, ← Native.V2.testBit_toNat _ (by omega), q5V_toNat]
  exact e.trans (congrArg toRow hv)

@[expose] def rowsT (w : List Int) : Array V2 := wordRows (locMats ()) (locInvs ()) w
@[expose] noncomputable def encT (w : List Int) : ℕ := wordJ c rm one [L0, L1, L2] [L0i, L1i, L2i] w

theorem rowsT_enc (w : List Int) : WfA (rowsT w) ∧ encR (rowsT w) = encT w :=
  enc_wordRows hK loc_gens loc_invs w

theorem wordProd_append' (w₁ w₂ : List Int) :
    wordProd xJ (w₁ ++ w₂) = wordProd xJ w₁ * wordProd xJ w₂ := by
  simp [wordProd, List.map_append, List.prod_append]

theorem wordProd_eq_of_enc {w₁ w₂ : List Int} (h : encT w₁ = encT w₂) :
    wordProd xJ w₁ = wordProd xJ w₂ := by
  apply Mx_injective
  rw [Mx_wordProd KernelJ4Q.matFacts, Mx_wordProd KernelJ4Q.matFacts]
  congr 1
  exact CFSG.KS.J4CovTab.eq_of_enc (rowsT_enc w₁).1 (rowsT_enc w₂).1
    ((rowsT_enc w₁).2.trans (h.trans (rowsT_enc w₂).2.symm))

theorem fix_of_vec {w : List Int} {u : Native.V2} (hu : u.wf = true)
    (h : vecJ rm (v2N u) (encT w) = v2N u) : u.toVec ᵥ* Mx (wordProd xJ w) = u.toVec := by
  have e1 : v2N (frApply (frTable (rowsT w)) u) = v2N u := by
    rw [v2N_frApply hK (rowsT_enc w).1 hu, (rowsT_enc w).2]; exact h
  have e2 : frApply (frTable (rowsT w)) u = u :=
    Native.V2.beq_iff.1 (by rw [beq_v2N, e1, Nat.beq_refl])
  have := frApply_toVec_eq_vecMul (rowsT w) u
  rw [e2] at this
  rw [Mx_wordProd KernelJ4Q.matFacts]
  exact this.symm

/-- the fixed point `q0` of `x7` in the `15180`-orbit -/
noncomputable def q0 : Row := (wordProd xJ tW)⁻¹ • (g5⁻¹ • v)

@[expose] def q0V : Native.V2 := frApply (frTable (rowsT tW)) q5V

theorem q0V_wf : q0V.wf = true := wf_frApply (rowsT_enc tW).1 q5V

theorem v2N_q0V : v2N q0V = vecJ rm (v2N q5V) (encT tW) := by
  rw [q0V, v2N_frApply hK (rowsT_enc tW).1 q5V_wf, (rowsT_enc tW).2]

theorem q0_eq : q0 = toRow q0V.toVec := by
  rw [q0, g5_eq, ← ofRow_inj, inv_smul_row, ← Mx_apply, Mx_wordProd KernelJ4Q.matFacts, q0V,
    frApply_toVec_eq_vecMul]
  rfl

theorem q0_mem : q0 ∈ orbit J v := by
  exact ⟨(wordProd xJ tW)⁻¹ * g5⁻¹, (mul_smul _ _ _)⟩

theorem fix_q0 {w : List Int} (h : vecJ rm (v2N q0V) (encT w) = v2N q0V) :
    wordProd xJ w • q0 = q0 := by
  have h2 : (wordProd xJ w)⁻¹ • q0 = q0 := by
    rw [← ofRow_inj, inv_smul_row, ← Mx_apply, q0_eq]
    exact fix_of_vec q0V_wf h
  calc wordProd xJ w • q0 = wordProd xJ w • ((wordProd xJ w)⁻¹ • q0) := by rw [h2]
    _ = q0 := smul_inv_smul _ _

theorem rootV_wf : Native.rootV.wf = true := by decide

theorem q0_ne_v : q0 ≠ v := by
  rw [q0_eq, v_eq_root]
  intro h
  have h1 : q0V = Native.rootV := (Native.V2.toVec_inj q0V_wf rootV_wf).1 (ofRow_inj.2 h)
  have h2 : Nat.beq (v2N q0V) (v2N Native.rootV) = false := by
    rw [v2N_q0V]; decide +kernel
  rw [h1, Nat.beq_refl] at h2
  cases h2

theorem fix_x7 : x7 • q0 = q0 := fix_q0 (w := [2, -3]) (Nat.eq_of_beq_eq_true (by rw [v2N_q0V]; quickRfl))
theorem fix_y : wordProd xJ yW • q0 = q0 :=
  fix_q0 (Nat.eq_of_beq_eq_true (by rw [v2N_q0V]; quickRfl))
theorem fix_z : wordProd xJ zW • q0 = q0 :=
  fix_q0 (Nat.eq_of_beq_eq_true (by rw [v2N_q0V]; quickRfl))
theorem fix_r : wordProd xJ rW • q0 = q0 :=
  fix_q0 (Nat.eq_of_beq_eq_true (by rw [v2N_q0V]; quickRfl))

end CertificateChecks.KernelJ4Count
