module

public import LeanEval.Ore.Sporadic.HN5b.OFacts3
public import LeanEval.Ore.Sporadic.HN5b.OGroup
public import LeanEval.Ore.Sporadic.HN5b.Interface

/-! `Ω₂`, the `JH`-orbit of the key vector `key 0` in `F_5^133`, as a `JH`-set `Fin 1539000` with the Beneš nets for `aJ, bJ`. -/

public section

namespace HN5b

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native Matrix CFSG.KC.Benes

theorem closure_JH : Subgroup.closure ({aJ, bJ} : Set JH) = ⊤ := CFSG.Sporadic.F5.closure_ab hnsData

theorem keyV_inj {xs : ℕ → ℕ → ℕ} {r s : ℕ} (hr : ∀ j, j < 133 → xs j r < 5)
    (hs : ∀ j, j < 133 → xs j s < 5) (h : keyV xs r = keyV xs s) :
    ∀ j, j < 133 → xs j r = xs j s := by
  intro j hj
  have := congrFun h ⟨j, hj⟩
  simp only [keyV] at this
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rwa [Nat.mod_eq_of_lt (hr j hj), Nat.mod_eq_of_lt (hs j hj)] at this

/-- the orbit data for `Ω₂` -/
@[expose] noncomputable def omegaData : OrbitData (V := Fin 133 → ZMod 5) aJ bJ 1539000 where
  key := keyV Om.xsO
  α := benesPerm 21 Om.NA0
  β := benesPerm 21 Om.NB0
  α_lt := Om.orbFacts.α_lt
  β_lt := Om.orbFacts.β_lt
  α_inj := Om.orbFacts.α_inj
  β_inj := Om.orbFacts.β_inj
  key_α i hi := by
    rw [smul_vec', mat_aJ]
    exact mulVec_key Om.orbFacts hi matA 0 Om.matA_ent (benesPerm 21 Om.NA0) (Om.orbFacts.rowA i hi)
  key_β i hi := by
    rw [smul_vec', mat_bJ]
    exact mulVec_key Om.orbFacts hi matB 1 Om.matB_ent (benesPerm 21 Om.NB0) (Om.orbFacts.rowB i hi)
  key_inj i hi j hj h :=
    Om.orbFacts.inj i j hi hj (keyV_inj (fun l hl => Om.orbFacts.xs_lt l hl i hi)
      (fun l hl => Om.orbFacts.xs_lt l hl j hj) h)

end HN5b
