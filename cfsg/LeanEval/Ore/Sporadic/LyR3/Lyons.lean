module

public import LeanEval.Ore.Sporadic.LyR3.LyonsPre
public import CFSG.GH74.GLS.Stage12.Interface

/-!
# Ly: one class of involutions, `OneClassDoubleCover J 11`

Shows that all involutions of the Lyons group model `J` are conjugate (central involution `lyz`, Sylow-2 centraliser argument) and deduces the `OneClassDoubleCover` hypothesis of the GLS Stage 12 interface (ATLAS of Finite Groups).
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.GH74.GLS.Stage12

theorem lyz_mem_lySylow : lyz ∈ (lySylow : Subgroup J) := by
  rw [lySylow_coe]; exact lyz_mem_lyS

theorem isCentralInvolution_lyz : CFSG.GH74.IsCentralInvolution lyz :=
  ⟨orderOf_lyz, lySylow, lyz_mem_lySylow, lySylow_comm_lyz⟩

theorem isConj_of_conj_of_conj {G : Type*} [Group G] {z u v : G} (hu : ∃ x, x * z * x⁻¹ = u)
    (hv : ∃ y, y * z * y⁻¹ = v) : IsConj u v := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  exact isConj_iff.2 ⟨y * x⁻¹, by rw [← hy, ← hx]; group⟩

theorem one_class_J : ∀ u v : J, orderOf u = 2 → orderOf v = 2 → IsConj u v := fun u v hu hv =>
  isConj_of_conj_of_conj (involution_centralizer_fusion_generator.2 u hu)
    (involution_centralizer_fusion_generator.2 v hv)

theorem oneClassDoubleCover_J : OneClassDoubleCover J 11 := by
  obtain ⟨hq, hc, he⟩ := involution_centralizers_quasisimple (T := J) (Nonempty.intro (by exact lyEquivJ.symm)) lyz orderOf_lyz
  refine ⟨lyz, isCentralInvolution_lyz, one_class_J, ?_, hc, he⟩
  exact hq

end CFSG.LeanEval.Ore.LyR3
