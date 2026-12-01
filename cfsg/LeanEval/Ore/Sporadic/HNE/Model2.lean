module

public import LeanEval.Ore.Sporadic.HNE.Model1

set_option maxRecDepth 100000

/-!
# `C(2B)`: the representation `ρ : <h1, h2> → Sym(1920)`
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open Matrix CFSG.LeanEval.Ore.Sporadic CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNW
  CFSG.LeanEval.Ore.HNData

/-- `E = <h1, h2>`, the (ATLAS maximal subgroup) `2^(1+8).(A5 × A5).2` of `JH` -/
@[expose] noncomputable def E4 : Subgroup JH := Subgroup.closure ({hGen 4 0, hGen 4 1} : Set JH)

theorem h0_mem : hGen 4 0 ∈ E4 := Subgroup.subset_closure (Set.mem_insert _ _)

theorem h1_mem : hGen 4 1 ∈ E4 := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

theorem actPres_E : ∀ g : E4, ActPres vv g := by
  have key := actPres_closure (K := JH) (W := Fin 133 → ZMod 5) vv_inj
    (s := ({hGen 4 0, hGen 4 1} : Set JH)) (by
      intro g hg
      rcases hg with h | h
      · subst h
        intro i; exact ⟨_, act0 i⟩
      · rw [Set.mem_singleton_iff] at h
        subst h
        intro i; exact ⟨_, act1 i⟩)
  intro g
  exact key g.1 g.2

theorem exists_rho : ∃ ρ : E4 →* Equiv.Perm (Fin 1920), ∀ (g : E4) i, vv (ρ g i) = g • vv i :=
  exists_actHom (K := E4) (W := Fin 133 → ZMod 5) vv_inj actPres_E

/-- the permutation representation of `E` on the 1920 vectors -/
noncomputable def rho4 : E4 →* Equiv.Perm (Fin 1920) := exists_rho.choose

theorem rho4_spec (g : E4) (i : Fin 1920) : vv (rho4 g i) = (g : JH) • vv i :=
  exists_rho.choose_spec g i

@[expose] noncomputable def g0 : E4 := ⟨hGen 4 0, h0_mem⟩

@[expose] noncomputable def g1 : E4 := ⟨hGen 4 1, h1_mem⟩

theorem rho4_g0 (i : Fin 1920) : ((rho4 g0 i : Fin 1920) : ℕ) = dg 11 PT0 i := by
  have h := rho4_spec g0 i
  rw [show ((g0 : E4) : JH) = hGen 4 0 from rfl, act0] at h
  exact congrArg Fin.val (vv_inj h)

theorem rho4_g1 (i : Fin 1920) : ((rho4 g1 i : Fin 1920) : ℕ) = dg 11 PT1 i := by
  have h := rho4_spec g1 i
  rw [show ((g1 : E4) : JH) = hGen 4 1 from rfl, act1] at h
  exact congrArg Fin.val (vv_inj h)

end CFSG.LeanEval.Ore.HNE
