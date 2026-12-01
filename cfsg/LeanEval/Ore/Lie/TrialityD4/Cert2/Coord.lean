module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Gen
public import CFSG.LieType.SeitzGeneration.ExcWideThree.D4TwF2Span

/-!
# ³D₄(2): coordinate action of the eight generators on the root module (positive-root coordinates)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

open CFSG.LieType.Chevalley.RootOps CFSG.LieType.Chevalley CFSG.Blueprint CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.TwistedD4
  CFSG.LieType.SeitzGeneration.ExcWideThree.D4TwF2Link
  CFSG.LieType.SeitzGeneration.ExcWideThree.D4TwF2Chain
  CFSG.LieType.SeitzGeneration.ExcWideThree.D4TwF2Span

variable {K : Type} [Field K] [Finite K]

theorem xOrbit_pos_eq0 (σ : K →+* K) (c : K) :
    xOrbit σ (Pi.single (nd 0) 1) c =
      xPar (rootOperatorFamily d4) (Pi.single (nd 0) 1) c *
        xPar (rootOperatorFamily d4) (Pi.single (nd 1) 1) (σ c) *
          xPar (rootOperatorFamily d4) (Pi.single (nd 3) 1) (σ (σ c)) := by
  simp only [xOrbit, rho_single, rhoPerm_zero, rhoPerm_one, twistSign_single, one_mul]

theorem xOrbit_neg_eq0 (σ : K →+* K) (c : K) :
    xOrbit σ (-Pi.single (nd 0) 1) c =
      xPar (rootOperatorFamily d4) (-Pi.single (nd 0) 1) c *
        xPar (rootOperatorFamily d4) (-Pi.single (nd 1) 1) (σ c) *
          xPar (rootOperatorFamily d4) (-Pi.single (nd 3) 1) (σ (σ c)) := by
  simp only [xOrbit, rho_neg_single, rhoPerm_zero, rhoPerm_one, twistSign_neg_single, one_mul]

theorem xOrbit_pos_eq (σ : K →+* K) (c : K) :
    xOrbit σ (Pi.single (nd 0) 1) c =
      xPar (rootOperatorFamily Tag.D4) (Pi.single (nd 0) 1) c *
        xPar (rootOperatorFamily Tag.D4) (Pi.single (nd 1) 1) (σ c) *
          xPar (rootOperatorFamily Tag.D4) (Pi.single (nd 3) 1) (σ (σ c)) :=
  xOrbit_pos_eq0 σ c

theorem xOrbit_neg_eq (σ : K →+* K) (c : K) :
    xOrbit σ (-Pi.single (nd 0) 1) c =
      xPar (rootOperatorFamily Tag.D4) (-Pi.single (nd 0) 1) c *
        xPar (rootOperatorFamily Tag.D4) (-Pi.single (nd 1) 1) (σ c) *
          xPar (rootOperatorFamily Tag.D4) (-Pi.single (nd 3) 1) (σ (σ c)) :=
  xOrbit_neg_eq0 σ c

theorem pcoord_xOrbit_pos (σ : K →+* K) (s : K) (u : RootModule Tag.D4 K) (q : ℕ) :
    pcoord K (endHom K (xOrbit σ (Pi.single (nd 0) 1) s) u) q =
      tpEg (⇑σ) s (fun r => pcoord K u r) q := by
  have e0 : ∀ (V : RootModule Tag.D4 K) (r : ℕ), pcoord K (endHom K (xPar (rootOperatorFamily Tag.D4)
      (Pi.single (nd 0) 1) s) V) r = xEg 0 s (fun t => pcoord K V t) r :=
    fun V r => pcoord_xPar_pos 0 (by decide) s V r
  have e1 : ∀ (V : RootModule Tag.D4 K) (r : ℕ), pcoord K (endHom K (xPar (rootOperatorFamily Tag.D4)
      (Pi.single (nd 1) 1) (σ s)) V) r = xEg 1 (σ s) (fun t => pcoord K V t) r :=
    fun V r => pcoord_xPar_pos 1 (by decide) (σ s) V r
  have e3 : ∀ (V : RootModule Tag.D4 K) (r : ℕ), pcoord K (endHom K (xPar (rootOperatorFamily Tag.D4)
      (Pi.single (nd 3) 1) (σ (σ s))) V) r = xEg 3 (σ (σ s)) (fun t => pcoord K V t) r :=
    fun V r => pcoord_xPar_pos 3 (by decide) (σ (σ s)) V r
  rw [xOrbit_pos_eq]
  change pcoord K (endHom K (xPar (rootOperatorFamily Tag.D4) (Pi.single (nd 0) 1) s *
    xPar (rootOperatorFamily Tag.D4) (Pi.single (nd 1) 1) (σ s) *
    xPar (rootOperatorFamily Tag.D4) (Pi.single (nd 3) 1) (σ (σ s))) u) q = _
  unfold tpEg
  simp only [map_mul, Module.End.mul_apply]
  rw [e0]
  congr 1
  funext q'
  rw [e1]
  congr 1
  funext r
  rw [e3]

theorem pcoord_xOrbit_neg (σ : K →+* K) (s : K) (u : RootModule Tag.D4 K) (q : ℕ) :
    pcoord K (endHom K (xOrbit σ (-Pi.single (nd 0) 1) s) u) q =
      tmEg (⇑σ) s (fun r => pcoord K u r) q := by
  have e0 : ∀ (V : RootModule Tag.D4 K) (r : ℕ), pcoord K (endHom K (xPar (rootOperatorFamily Tag.D4)
      (-Pi.single (nd 0) 1) s) V) r = yEg 0 s (fun t => pcoord K V t) r :=
    fun V r => pcoord_xPar_neg 0 (by decide) s V r
  have e1 : ∀ (V : RootModule Tag.D4 K) (r : ℕ), pcoord K (endHom K (xPar (rootOperatorFamily Tag.D4)
      (-Pi.single (nd 1) 1) (σ s)) V) r = yEg 1 (σ s) (fun t => pcoord K V t) r :=
    fun V r => pcoord_xPar_neg 1 (by decide) (σ s) V r
  have e3 : ∀ (V : RootModule Tag.D4 K) (r : ℕ), pcoord K (endHom K (xPar (rootOperatorFamily Tag.D4)
      (-Pi.single (nd 3) 1) (σ (σ s))) V) r = yEg 3 (σ (σ s)) (fun t => pcoord K V t) r :=
    fun V r => pcoord_xPar_neg 3 (by decide) (σ (σ s)) V r
  rw [xOrbit_neg_eq]
  change pcoord K (endHom K (xPar (rootOperatorFamily Tag.D4) (-Pi.single (nd 0) 1) s *
    xPar (rootOperatorFamily Tag.D4) (-Pi.single (nd 1) 1) (σ s) *
    xPar (rootOperatorFamily Tag.D4) (-Pi.single (nd 3) 1) (σ (σ s))) u) q = _
  unfold tmEg
  simp only [map_mul, Module.End.mul_apply]
  rw [e0]
  congr 1
  funext q'
  rw [e1]
  congr 1
  funext r
  rw [e3]

theorem pcoord_gensE (σ : K →+* K) (a : K) (k : Fin 8) (u : RootModule Tag.D4 K) (q : ℕ) :
    pcoord K (endHom K (gensE σ a k) u) q =
      genR (⇑σ) 1 a (a ^ 2) k (fun r => pcoord K u r) q := by
  fin_cases k
  · exact pcoord_xPar_pos 2 (by decide) 1 u q
  · exact pcoord_xPar_neg 2 (by decide) 1 u q
  · show pcoord K (endHom K (xOrbit σ (Pi.single (nd 0) 1) (a ^ 0)) u) q =
      tpEg (⇑σ) 1 (fun r => pcoord K u r) q
    rw [pow_zero]; exact pcoord_xOrbit_pos σ 1 u q
  · show pcoord K (endHom K (xOrbit σ (-Pi.single (nd 0) 1) (a ^ 0)) u) q =
      tmEg (⇑σ) 1 (fun r => pcoord K u r) q
    rw [pow_zero]; exact pcoord_xOrbit_neg σ 1 u q
  · show pcoord K (endHom K (xOrbit σ (Pi.single (nd 0) 1) (a ^ 1)) u) q =
      tpEg (⇑σ) a (fun r => pcoord K u r) q
    rw [pow_one]; exact pcoord_xOrbit_pos σ a u q
  · show pcoord K (endHom K (xOrbit σ (-Pi.single (nd 0) 1) (a ^ 1)) u) q =
      tmEg (⇑σ) a (fun r => pcoord K u r) q
    rw [pow_one]; exact pcoord_xOrbit_neg σ a u q
  · exact pcoord_xOrbit_pos σ (a ^ 2) u q
  · exact pcoord_xOrbit_neg σ (a ^ 2) u q

/-- `twistedGroup σ` acts on the root module through `endHom`. -/
instance instMulActionRootModule (σ : K →+* K) :
    MulAction (twistedGroup σ) (RootModule Tag.D4 K) where
  smul g v := endHom K (g : adjointGroup d4 K) v
  one_smul v := by
    show endHom K (1 : adjointGroup d4 K) v = v
    rw [map_one]; rfl
  mul_smul g h v := by
    show endHom K ((g : adjointGroup d4 K) * (h : adjointGroup d4 K)) v =
      endHom K (g : adjointGroup d4 K) (endHom K (h : adjointGroup d4 K) v)
    rw [map_mul]; rfl

theorem smul_def (σ : K →+* K) (g : twistedGroup σ) (v : RootModule Tag.D4 K) :
    g • v = endHom K (g : adjointGroup d4 K) v := rfl

end CFSG.LeanEval.Ore.TrialityD4Cert2
