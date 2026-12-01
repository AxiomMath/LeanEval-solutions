module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.SemilinearZariski

set_option maxSynthPendingDepth 3

/-!
# Polynomial nature of `σ`-multisemilinear maps and the core of KLOS Z4 / N4.2.6b

A function `f : V^m → W` that is additive and `σ`-homogeneous in every slot is, in coordinates of a
basis of `V`, a `k'`-multilinear map of the `σ`-twisted coordinates (`toMultilinear`); hence its
composites with linear functionals are polynomials in those coordinates (`multilinearPoly`).
Combined with `IsZariskiDense.eq_zero_of_eval` this shows that proportionality of two such maps on a
Zariski-dense set propagates everywhere (`minors_eq_zero`).
-/

@[expose] public noncomputable section

open Module MvPolynomial Function

namespace KLOS

section Poly

variable {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M] {m n : ℕ}

theorem multilinear_apply_eq_sum (f : MultilinearMap K (fun _ : Fin m => Fin n → K) M)
    (y : Fin m → Fin n → K) :
    f y = ∑ r : Fin m → Fin n, (∏ i, y i (r i)) • f (fun i => Pi.single (r i) 1) := by
  have hy : y = fun i => ∑ j, y i j • (Pi.single j 1 : Fin n → K) := by
    ext i j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]

/-- The polynomial in the entries of `y` representing a multilinear form. -/
def multilinearPoly (f : MultilinearMap K (fun _ : Fin m => Fin n → K) K) :
    MvPolynomial (Fin m × Fin n) K :=
  ∑ r : Fin m → Fin n, C (f (fun i => Pi.single (r i) 1)) * ∏ i, X (i, r i)

theorem eval_multilinearPoly (f : MultilinearMap K (fun _ : Fin m => Fin n → K) K)
    (y : Fin m → Fin n → K) :
    MvPolynomial.eval (fun ij => y ij.1 ij.2) (multilinearPoly f) = f y := by
  rw [multilinear_apply_eq_sum f y]
  simp [multilinearPoly, map_sum, map_prod, smul_eq_mul, mul_comm]

end Poly

section Semi

variable {k k' : Type*} [Field k] [Field k'] (σ : k ≃+* k')
  {V : Type*} [AddCommGroup V] [Module k V] {W : Type*} [AddCommGroup W] [Module k' W] {m n : ℕ}

/-- `f : V^m → W` is `σ`-multisemilinear: additive and `σ`-homogeneous in each slot. -/
def MultiSemilinear (f : (Fin m → V) → W) : Prop :=
  (∀ v i x y, f (update v i (x + y)) = f (update v i x) + f (update v i y)) ∧
  ∀ v i (a : k) x, f (update v i (a • x)) = σ a • f (update v i x)

/-- The `σ`-twisted coordinate embedding `k'ⁿ → V`. -/
def twistEmb (b : Basis (Fin n) k V) (y : Fin n → k') : V := ∑ j, σ.symm (y j) • b j

theorem twistEmb_add (b : Basis (Fin n) k V) (y z : Fin n → k') :
    twistEmb σ b (y + z) = twistEmb σ b y + twistEmb σ b z := by
  simp [twistEmb, add_smul, Finset.sum_add_distrib]

theorem twistEmb_smul (b : Basis (Fin n) k V) (c : k') (y : Fin n → k') :
    twistEmb σ b (c • y) = σ.symm c • twistEmb σ b y := by
  simp [twistEmb, Finset.smul_sum, smul_smul]

theorem twistEmb_coords (b : Basis (Fin n) k V) (v : V) :
    twistEmb σ b (fun j => σ (b.repr v j)) = v := by
  simp [twistEmb, b.sum_repr]

/-- A `σ`-multisemilinear map becomes `k'`-multilinear in twisted coordinates. -/
def toMultilinear (b : Basis (Fin n) k V) (f : (Fin m → V) → W) (hf : MultiSemilinear σ f) :
    MultilinearMap k' (fun _ : Fin m => Fin n → k') W where
  toFun y := f (fun i => twistEmb σ b (y i))
  map_update_add' := by
    intro inst y i x z
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin m)
    have h1 : (fun j => twistEmb σ b (update y i (x + z) j)) =
        update (fun j => twistEmb σ b (y j)) i (twistEmb σ b x + twistEmb σ b z) := by
      rw [← twistEmb_add]; exact Function.comp_update (twistEmb σ b) y i (x + z)
    have h2 : (fun j => twistEmb σ b (update y i x j)) =
        update (fun j => twistEmb σ b (y j)) i (twistEmb σ b x) :=
      Function.comp_update (twistEmb σ b) y i x
    have h3 : (fun j => twistEmb σ b (update y i z j)) =
        update (fun j => twistEmb σ b (y j)) i (twistEmb σ b z) :=
      Function.comp_update (twistEmb σ b) y i z
    simp only [h1, h2, h3]
    exact hf.1 _ _ _ _
  map_update_smul' := by
    intro inst y i c x
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin m)
    have h1 : (fun j => twistEmb σ b (update y i (c • x) j)) =
        update (fun j => twistEmb σ b (y j)) i (σ.symm c • twistEmb σ b x) := by
      rw [← twistEmb_smul]; exact Function.comp_update (twistEmb σ b) y i (c • x)
    have h2 : (fun j => twistEmb σ b (update y i x j)) =
        update (fun j => twistEmb σ b (y j)) i (twistEmb σ b x) :=
      Function.comp_update (twistEmb σ b) y i x
    simp only [h1, h2]
    rw [hf.2]; simp

theorem toMultilinear_coords (b : Basis (Fin n) k V) (f : (Fin m → V) → W)
    (hf : MultiSemilinear σ f) (v : Fin m → V) :
    toMultilinear σ b f hf (fun i j => σ (b.repr (v i) j)) = f v := by
  show f _ = f v
  congr 1
  ext i
  exact twistEmb_coords σ b (v i)

/-- The product basis of `V^m`, indexed by `Fin m × Fin n`. -/
def prodBasis (b : Basis (Fin n) k V) (m : ℕ) : Basis (Fin m × Fin n) k (Fin m → V) :=
  Basis.ofEquivFun ((LinearEquiv.piCongrRight fun _ : Fin m => b.equivFun).trans
    (LinearEquiv.curry k k (Fin m) (Fin n)).symm)

theorem prodBasis_repr (b : Basis (Fin n) k V) (v : Fin m → V) (i : Fin m) (j : Fin n) :
    (prodBasis b m).repr v (i, j) = b.repr (v i) j := by
  simp [prodBasis, Basis.ofEquivFun_repr_apply]

theorem exists_minor_poly (b : Basis (Fin n) k V) (G H : (Fin m → V) → W)
    (hG : MultiSemilinear σ G) (hH : MultiSemilinear σ H) (φ ψ : Dual k' W) :
    ∃ p : MvPolynomial (Fin m × Fin n) k', ∀ w : Fin m → V,
      MvPolynomial.eval (fun ij => σ ((prodBasis b m).repr w ij)) p =
        φ (G w) * ψ (H w) - ψ (G w) * φ (H w) := by
  have key : ∀ (f : MultilinearMap k' (fun _ : Fin m => Fin n → k') k') (w : Fin m → V),
      MvPolynomial.eval (fun ij => σ ((prodBasis b m).repr w ij)) (multilinearPoly f) =
        f (fun i j => σ (b.repr (w i) j)) := fun f w => by
    have hy : (fun ij : Fin m × Fin n => σ ((prodBasis b m).repr w ij)) =
        fun ij => (fun i j => σ (b.repr (w i) j)) ij.1 ij.2 := by
      funext ⟨i, j⟩
      show σ ((prodBasis b m).repr w (i, j)) = σ (b.repr (w i) j)
      rw [prodBasis_repr]
    rw [hy]; exact eval_multilinearPoly f (fun i j => σ (b.repr (w i) j))
  refine ⟨multilinearPoly (φ.compMultilinearMap (toMultilinear σ b G hG)) *
    multilinearPoly (ψ.compMultilinearMap (toMultilinear σ b H hH)) -
    multilinearPoly (ψ.compMultilinearMap (toMultilinear σ b G hG)) *
    multilinearPoly (φ.compMultilinearMap (toMultilinear σ b H hH)), fun w => ?_⟩
  rw [map_sub, map_mul, map_mul, key, key, key, key]
  simp only [LinearMap.compMultilinearMap_apply, toMultilinear_coords]

/-- **Core of Z4 / N4.2.6b**: if two `σ`-multisemilinear maps have vanishing `2 × 2` minors (i.e. are
pointwise proportional) on a Zariski-dense set, they have vanishing minors everywhere. -/
theorem minors_eq_zero [Infinite k] [FiniteDimensional k V] (G H : (Fin m → V) → W)
    (hG : MultiSemilinear σ G) (hH : MultiSemilinear σ H) {S : Set (Fin m → V)}
    (hS : IsZariskiDense (k := k) S)
    (hprop : ∀ v ∈ S, ∀ φ ψ : Dual k' W, φ (G v) * ψ (H v) = ψ (G v) * φ (H v)) (v : Fin m → V)
    (φ ψ : Dual k' W) : φ (G v) * ψ (H v) = ψ (G v) * φ (H v) := by
  obtain ⟨p, hp⟩ := exists_minor_poly σ (Module.finBasis k V) G H hG hH φ ψ
  have hp0 : p = 0 := by
    refine IsZariskiDense.eq_zero_of_eval σ (prodBasis (Module.finBasis k V) m) hS p
      fun w hw => ?_
    rw [hp, hprop w hw φ ψ, sub_self]
  have := hp v
  rw [hp0, map_zero] at this
  exact sub_eq_zero.1 this.symm

end Semi

end KLOS

end
