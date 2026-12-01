module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkSurv1

/-!
# Fi24' bulk evaluation, (a)(3), part 2: corpus coordinates and the node conditions
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Perm CFSG.Perm.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- the letter word of `g^e` -/
@[expose] def pw (W : List ℕ) (e : ℕ) : List ℕ := (List.replicate e W).flatten

theorem evW_append (a b : List ℕ) (x : ℕ) : evW (a ++ b) x = evW a (evW b x) := by
  unfold evW; rw [List.foldr_append]

theorem evW_pw (W : List ℕ) (e x : ℕ) : evW (pw W e) x = (evW W)^[e] x := by
  induction e generalizing x with
  | zero => rfl
  | succ e ih =>
    unfold pw at *
    rw [List.replicate_succ, List.flatten_cons, evW_append, ih, Function.iterate_succ_apply']

theorem piF_invol (y : ℕ) : piF (piF y) = y := by
  rw [piF_eq, piF_eq, piI_invol]

theorem piF_lt {y : ℕ} (hy : y < 306936) : piF y < 306936 := by
  rw [piF_eq]; exact piI_lt hy

theorem labC_piF {p q : ℕ} (hp : p < 306936) (hq : q < 306936) :
    fi24T.labC p q = labS (piF p) (piF q) := by
  rw [Fi24Tables.labC_eq fi24_checks hp hq]
  unfold labR
  have e : ∀ y, y < 306936 → app fi24T.π⁻¹ y = piF y := by
    intro y hy
    show app piP⁻¹ y = piF y
    rw [piP_inv, app_piP hy, piF_eq]
  rw [e p hp, e q hq]

/-- iterating `F = piF ∘ (g·) ∘ piF` -/
theorem iterF {F : ℕ → ℕ} {W : List ℕ} (hr : ∀ l ∈ W, l < 26)
    (hF : ∀ z < 306936, F z = piF (evW W (piF z))) :
    ∀ e p, p < 306936 → F^[e] p = piF ((evW W)^[e] (piF p)) ∧ (evW W)^[e] (piF p) < 306936 := by
  intro e
  induction e with
  | zero => intro p hp; exact ⟨(piF_invol p).symm, piF_lt hp⟩
  | succ e ih =>
    intro p hp
    obtain ⟨h1, h2⟩ := ih p hp
    have h3 : evW W ((evW W)^[e] (piF p)) < 306936 := (apWord_ev W hr _ h2).2
    refine ⟨?_, by rw [Function.iterate_succ_apply']; exact h3⟩
    rw [Function.iterate_succ_apply', h1, hF _ (piF_lt h2), piF_invol, Function.iterate_succ_apply']

/-- what `condK` says about the child `[(false,i,k)]` of the node `x`: with `Y_j = ev x j` (`j < i`)
and `w = ev x (tev i k i)` -/
theorem node_specN {ord : ℕ} {frc : ℕ → Option (ℕ × ℕ)} {cs x : List PA} {i k : ℕ} (hi : i < 6)
    (hk : k < (Fi24Tables.pathR fi24_checks).cnt i)
    (h : (cfgC ord 0 [] frc cs).condK i x [(false, i, k)] = true) :
    ∀ e < ord, ∀ j < i,
      fi24T.labC ((fun p => (Fi24Tables.pathR fi24_checks).ev cs p)^[e] i)  j =
        fi24T.labC ((fun p => (Fi24Tables.pathR fi24_checks).ev cs p)^[e]
          ((Fi24Tables.pathR fi24_checks).ev x ((Fi24Tables.pathR fi24_checks).tev i k i)))
          ((Fi24Tables.pathR fi24_checks).ev x j) ∧
      fi24T.labC ((fun p => (Fi24Tables.pathR fi24_checks).ev cs p)^[e] j) i =
        fi24T.labC ((fun p => (Fi24Tables.pathR fi24_checks).ev cs p)^[e]
          ((Fi24Tables.pathR fi24_checks).ev x j))
          ((Fi24Tables.pathR fi24_checks).ev x ((Fi24Tables.pathR fi24_checks).tev i k i)) := by
  intro e he j hj
  have hfix : ∀ j' < i, (Fi24Tables.pathR fi24_checks).tev i k j' = j' :=
    fun j' hj' => fi24_checks.fixC i hi k hk j' hj'
  unfold Cfg.condK at h
  simp only [Bool.and_eq_true] at h
  have h2 := loopE_spec _ i _ _ _ _ h.2 e he
  have key := chk_spec _ i _ _ _ h2 j (by omega)
  have hdg0 : ∀ p, (cfgC ord 0 [] frc cs).E.dg x p = (Fi24Tables.pathR fi24_checks).ev x p :=
    fun p => rfl
  have hdg1 : ∀ p, (cfgC ord 0 [] frc cs).E.dg [(false, i, k)] p =
      (Fi24Tables.pathR fi24_checks).tev i k p := fun p => rfl
  have hdgc : (cfgC ord 0 [] frc cs).E.dg (cfgC ord 0 [] frc cs).cg =
      fun p => (Fi24Tables.pathR fi24_checks).ev cs p := rfl
  have hdgc2 : (cfgC ord 0 [] frc cs).E.dg (cfgC ord 0 [] frc cs).cg2 =
      fun p => (Fi24Tables.pathR fi24_checks).ev cs p := rfl
  have hlab : (cfgC ord 0 [] frc cs).lab = fi24T.labC := rfl
  simp only [hdg0, hdg1, hdgc, hdgc2, hlab, List.map_map, Function.comp_def,
    getD_range_map _ (show i < i + 1 by omega), getD_range_map _ (show j < i + 1 by omega),
    hfix j hj] at key
  exact key

end CFSG.LeanEval.Ore.Fi24S
