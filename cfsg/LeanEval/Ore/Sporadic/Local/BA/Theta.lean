module

public import LeanEval.Ore.Sporadic.Local.BA.Inst2
public import LeanEval.Ore.Sporadic.Local.BA.Co2Grp

/-!
# B-A4: the quotient map `θ : KB → Co2`

`θ = eps⁻¹ ∘ conj_T ∘ kvGL ∘ jbarToKv ∘ (x ↦ (η x).unop⁻¹)`; its kernel is `E`, it is onto the native `Co2`
and `θ cB = evalWord w1`, `θ dB = evalWord w2`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Monster.B CFSG.Monster.B.CTIB MulOpposite CFSG.Blueprint CFSG.Monster.B.Short CFSG.Monster
  CFSG.Monster.Code CFSG.Monster.Griess CFSG.Monster.Spin CFSG.Monster.SpinLattice
  CFSG.Sporadic.Co2Cert

local notation "Mt" => Matrix (Fin 22) (Fin 22) (ZMod 2)

theorem unop_mem_Jbar {x : NativeSporadic.B} (hx : x ∈ KB) : (ηB x).unop ∈ Jbar :=
  Subgroup.mem_op.1 ((mem_H_iff x).1 hx)

/-- `x ↦ (η x).unop⁻¹`, a homomorphism `KB → Jbar` -/
@[expose] noncomputable def kappa : KB →* Jbar where
  toFun x := ⟨((ηB x).unop)⁻¹, Jbar.inv_mem (unop_mem_Jbar x.2)⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp

@[expose] noncomputable def phi : KB →* GL (Fin 22) (ZMod 2) :=
  (kvGL preB.b).comp (jbarToKv.comp kappa)

@[expose] noncomputable def theta0 : KB →* GL (Fin 22) (ZMod 2) :=
  (MulAut.conj Tu).toMonoidHom.comp phi

theorem phi_eq_one (x : KB) : phi x = 1 ↔ (x : NativeSporadic.B) ∈ E := by
  have h1 : phi x = 1 ↔ jbarToKv (kappa x) = 1 :=
    (map_eq_one_iff _ (kvGL_injective KvAct_injective_rStar preB.b))
  rw [h1, ← MonoidHom.mem_ker, ker_jbarToKv, Subgroup.mem_subgroupOf]
  show ((ηB x).unop)⁻¹ ∈ Ebar ↔ _
  rw [inv_mem_iff, ← Subgroup.mem_op]
  rfl

theorem theta0_eq_one (x : KB) : theta0 x = 1 ↔ (x : NativeSporadic.B) ∈ E := by
  rw [← phi_eq_one]
  exact map_eq_one_iff (MulAut.conj Tu) (MulEquiv.injective _)

theorem phi_gen (x : NativeSporadic.B) (hx : x ∈ KB) (rows : Array ℕ)
    (hrows : ∀ i : Fin 22, ∃ h : ((ηB x)⁻¹ * eS gSeq i * ηB x).unop ∈ Ebar,
      psiBar ⟨_, h⟩ = Multiplicative.ofAdd (∑ j, Max2.decMat rows i j •
        Multiplicative.toAdd (psiBar (eE j))))
    (Ru : GL (Fin 22) (ZMod 2)) (hRu : (Ru : Mt) = Max2.decMat rows) :
    phi ⟨x, hx⟩ = Ru := by
  apply Units.ext
  rw [hRu]
  show kvMat preB.b (jbarToKv (kappa ⟨x, hx⟩)) = _
  have hg := Jbar.inv_mem (unop_mem_Jbar hx)
  refine kvMat_of_conj (fun i => (eE i : Cbar)) (fun i => (eE i).2)
    (linearIndependent_eE CTIB.betaS_explicit) (g := ((ηB x).unop)⁻¹) hg _ (fun i => ?_)
  obtain ⟨h, hψ⟩ := hrows i
  have e : (⟨((ηB x).unop)⁻¹⁻¹ * (eE i : Cbar) * ((ηB x).unop)⁻¹,
      conj_mem_Ebar hg (eE i).2⟩ : Ebar) = ⟨((ηB x)⁻¹ * eS gSeq i * ηB x).unop, h⟩ :=
    Subtype.ext (by simp [mul_assoc]; rfl)
  rw [e]
  exact hψ

theorem theta0_gen (x : NativeSporadic.B) (hx : x ∈ KB) (rows : Array ℕ)
    (hrows : ∀ i : Fin 22, ∃ h : ((ηB x)⁻¹ * eS gSeq i * ηB x).unop ∈ Ebar,
      psiBar ⟨_, h⟩ = Multiplicative.ofAdd (∑ j, Max2.decMat rows i j •
        Multiplicative.toAdd (psiBar (eE j))))
    (Ru : GL (Fin 22) (ZMod 2)) (hRu : (Ru : Mt) = Max2.decMat rows) :
    theta0 ⟨x, hx⟩ = Tu * Ru * Tu⁻¹ := by
  show Tu * phi ⟨x, hx⟩ * Tu⁻¹ = _
  rw [phi_gen x hx rows hrows Ru hRu]

theorem cB_mem : cB ∈ KB := Subgroup.subset_closure (by simp)
theorem dB_mem : dB ∈ KB := Subgroup.subset_closure (by simp)

theorem theta0_cB : theta0 ⟨cB, cB_mem⟩ = eps (evalWord w1) := by
  rw [theta0_gen cB cB_mem Max2.Native.r1Rows corpus_rows.1 Max2.R1u Max2.coe_R1u, conj_R1]

theorem theta0_dB : theta0 ⟨dB, dB_mem⟩ = eps (evalWord w2) := by
  rw [theta0_gen dB dB_mem Max2.Native.r2Rows corpus_rows.2 Max2.R2u Max2.coe_R2u, conj_R2]

end CFSG.LeanEval.Ore.Sporadic.Local.BA
