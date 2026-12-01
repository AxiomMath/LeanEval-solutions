module

public import LeanEval.Ore.Sporadic.Co1.Sig

/-!
# Non-conjugacy by an empty transporter (or reachable pattern)

`Reach k conds`: some certificate vector `w` has `typ (Σ_{a ∈ S} k^a w) = t` for every `(S, t)`.
This is a conjugacy invariant; the fast check shows `Reach h conds` fails by counting zero
solutions among the 98280 vectors.
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.KC.Co1BBound CFSG.KC.M1F2 CFSG.KC.Co1BSpin CFSG.KC.Co1F2 CFSG.Sporadic.SmallF2
  CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelCo1B CFSG.Sporadic.Co1Schreier
  CFSG.Sporadic.Co1Block Matrix

open CFSG.HardMathSupport.Dickson.I271.TabCo1 (typV typV_mulVec)
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1F (exists_mem_of_certX toVecD_mem_certX)

/-- Sum of the images of `w` under the powers `k^a`, `a ∈ S`, starting from `F`. -/
@[expose] noncomputable def combV (k : GL24) (S : List Nat) (F w : Vec24) : Vec24 :=
  S.foldl (fun acc a => acc + ((k ^ a : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ w) F

/-- Some certificate vector realises the type pattern. -/
abbrev Reach (k : GL24) (conds : List (List Nat × Nat)) : Prop :=
  ∃ w ∈ certX, ∀ c ∈ conds, typV (combV k c.1 0 w) = c.2

theorem conj_pow_mul {G : Type*} [Group G] {g h c : G} (hc : c * g * c⁻¹ = h) (a : Nat) :
    h ^ a * c = c * g ^ a := by
  rw [← hc, conj_pow]
  group

theorem combV_conj {g h c : GL24} (hc : c * g * c⁻¹ = h) (S : List Nat) :
    ∀ (F w : Vec24), combV h S (((c : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ F)
        (((c : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ w) =
      ((c : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ combV g S F w := by
  induction S with
  | nil => intro F w; rfl
  | cons a S ih =>
    intro F w
    unfold combV at ih ⊢
    simp only [List.foldl_cons]
    have hk : h ^ a * c = c * g ^ a := by
      rw [← hc, conj_pow]
      group
    have h1 : ((h ^ a : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ
        (((c : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ w) =
        ((c : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ
          (((g ^ a : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, hk]
    rw [h1, ← Matrix.mulVec_add]
    exact ih _ w

theorem reach_conj {g h : ↥GA} (hgh : IsConj g h) {conds : List (List Nat × Nat)}
    (hr : Reach (g : GL24) conds) : Reach (h : GL24) conds := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hgh
  obtain ⟨w, hw, hcond⟩ := hr
  refine ⟨((c : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ w, mulVec_mem_certX c.2 hw,
    fun cd hcd => ?_⟩
  have := combV_conj (g := (g : GL24)) (h := (h : GL24)) (c := (c : GL24))
    (by rw [← hc]; rfl) cd.1 0 w
  rw [Matrix.mulVec_zero] at this
  rw [this, typV_mulVec c.2, hcond cd hcd]

end CFSG.LeanEval.Ore.Co1S
