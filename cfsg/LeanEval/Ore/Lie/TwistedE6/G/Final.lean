module

public import CFSG.ClassicalInvolution.ModelFacts.ChevAutLift
public import LeanEval.Ore.Lie.G2.EllersGordeev
public import LeanEval.Ore.Lie.G2.Regular
public import LeanEval.Ore.Lie.TwistedE6.G.Bridge
public import LeanEval.Ore.Lie.TwistedE6.G.Inputs

/-!
# ²E₆(q): Ellers–Gordeev data from the Steinberg model

`U`, `V` are the images under the surjection `π : fixedGroup k θ →* G` of `Neg`, `Pos`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.LeanEval.Ore.E6T

open CFSG.Blueprint CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6 TauCeti

theorem twistedE6_gaussData_seven (q : TauCeti.PrimePower) (hv : (.twistedE6 q : LieTypeIndex).Valid)
    (hq : 6 < q.p ^ q.exponent)
    [Finite (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :
    Nonempty (GaussData (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) := by
  obtain ⟨k, _, _, θ, hθ, hk, hFr, π, hπ⟩ := e6t_bridge q hv
  have hqc : q.card = q.p ^ q.exponent := TauCeti.PrimePower.card_def q
  have h7 : 7 ≤ q.card := by omega
  have h5 : 5 ≤ q.card := by omega
  set C := ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩
  have hZ : Subgroup.center C = ⊥ := by
    rcases (Subgroup.center C).normal_of_characteristic.eq_bot_or_eq_top with h | h
    · exact h
    · exact absurd ⟨⟨fun a b => by
        have := (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b : b ∈ Subgroup.center C)) a
        exact this⟩⟩ hnc
  obtain ⟨h0, hn1, hc1, hn2, hc2⟩ := e6t_regular θ q.card hθ hk hFr h7
  set Pos := posUnipotent (twistedDatum k θ)
  set Neg := negUnipotent (twistedDatum k θ)
  have : Finite ↥(Minuscule.e6Data_valid.minGroup k) :=
    CFSG.ClassicalInvolution.ModelFacts.ChevAut.finite_minGroup Minuscule.e6Data_valid k
  have hfin : Finite (fixedGroup k θ) := Subtype.finite
  have rU := exists_regU Neg h0 hn2 hc2
  have rV := exists_regV Pos h0 hn1 hc1
  refine ⟨⟨π '' Neg, π '' Pos, π h0, fun c => ?_, ?_, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := hπ c
    by_cases hg : g ∈ Subgroup.center (fixedGroup k θ)
    · have hc : π g ∈ Subgroup.center C := by
        rw [Subgroup.mem_center_iff]
        intro c
        obtain ⟨x, rfl⟩ := hπ c
        rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hg) x]
      rw [hZ] at hc
      have h1 : π g = 1 := hc
      exact ⟨1, 1, 1, ⟨1, Neg.one_mem, map_one π⟩, ⟨1, Pos.one_mem, map_one π⟩, by rw [h1]; simp⟩
    · obtain ⟨kk, V', U', hV', hU', he⟩ := e6t_gauss θ q.card hθ hk hFr h5 g hg
      refine ⟨π kk, π V', π U', ⟨V', hV', rfl⟩, ⟨U', hU', rfl⟩, ?_⟩
      have := congrArg π he
      simpa using this
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, hx, rfl⟩ := rU u hu
    exact ⟨π x, by simp⟩
  · rintro _ ⟨v, hv', rfl⟩
    obtain ⟨z, hz, rfl⟩ := rV v hv'
    exact ⟨π z, by simp⟩

end CFSG.LeanEval.Ore
