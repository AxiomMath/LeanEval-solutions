module

public import LeanEval.Ore.Lie.ExcResidue.E6FpfLay
public import LeanEval.Ore.Lie.ExcResidue.Q4Map

/-!
# E6(4): transport from `GF4` to a field `K` with four elements
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

variable {R S : Type*} [CommRing R] [CommRing S]

theorem e6ds_map (f : R →+* S) (c : R) :
    (e6ds R c).map (fun p => (p.1, f p.2)) = e6ds S (f c) := by
  simp [e6ds, e6idx, map_one]

/-- transporting a certificate along a ring hom of fields -/
theorem cert_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) {τ : Tag}
    (L : List (Fin τ.rank → ℤ)) (ds : List ((Fin τ.rank → ℤ) × K₁))
    (μ : K₁) (Lft : Matrix (Fin L.length) (Fin L.length) K₁)
    (h : Lft * (layProdK τ K₁ L ds - μ • 1) = 1) :
    Lft.map f * (layProdK τ K₂ L (ds.map fun p => (p.1, f p.2)) - f μ • 1) = 1 := by
  have h0 := congrArg (fun M => M.map f) h
  rw [Matrix.map_mul, Matrix.map_sub f (map_sub f), ← layProdK_map f] at h0
  have h1 : (μ • (1 : Matrix (Fin L.length) (Fin L.length) K₁)).map f =
      f μ • (1 : Matrix (Fin L.length) (Fin L.length) K₂) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1, Matrix.map_one f (map_zero f) (map_one f)] at h0
  exact h0

end CFSG.LeanEval.Ore.ExcResidue
