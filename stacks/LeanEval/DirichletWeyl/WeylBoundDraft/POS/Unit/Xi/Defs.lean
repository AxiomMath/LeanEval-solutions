module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Shim
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Eigenspace

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ: definitions for the first-coefficient functional `Ξ` (BLUEPRINT-POS-R7.md §1, §3.4)

* `uCoeff μ G v = ∫₀¹ G(u+iv) e(−μu) du`;
* `firstFamily N n j = ((4N/n), j, 0)`: the components `s(n,j)`, `n ∣ 4N`, of the refined residues which carry
  `τ`-frequency `1/n²` (R7 §1); `firstFamily N 1 0 = residueIndex`;
* `Xi b g v` (R7 §1): `Σ_{n∣4N} n^{xiExp b} Σ_j e(−nj/4N) · uCoeff (1/n²) (g (s(n,j))) (n² v)`;
* `cosetPt`, `quadForm`, `delta`, `kernelCoeff`: the lattice description of the `μ`-th `u`-Fourier coefficient of the
  theta kernel `Θ_s(z, ·)` (R7 §1: `V = (A,B,C)`, `Q = A²+BC`, `δ_z(V) = (C|z|² − 2Ax − B)/y`);
* `levelIndex`, `wLocal`, `Ao`, `Ae`: the explicit positive constants of R7 §3.4.

Odd parity: the exponent of the `n`-weight is `oddExp = −2` (R7 §4).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open scoped Classical

/-- `μ`-th `u`-Fourier coefficient of `G` on the horizontal line `Im = v`: `∫₀¹ G(u+iv) e(−μu) du`. -/
def uCoeff (μ : ℝ) (G : ℍ → ℂ) (v : ℝ) : ℂ :=
  ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * G (UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ))

variable (N : ℕ) [NeZero N]

/-- The components `s(n,j) = (4N/n, j, 0)` of the refined residues (R7 §1); `n ∣ 4N`, `j ∈ ℤ/4N`. -/
def firstFamily (n : ℕ) (j : ZMod (period N)) : Residues (width N) (period N) :=
  (((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)), j, 0)

/-- `firstFamily N 1 0` is the Kohnen coset `residueIndex` (`4N = 2·(2N)·1`). -/
theorem firstFamily_one_zero :
    firstFamily N 1 0 = TernaryThetaAffineIndex.residueIndex N := by
  unfold firstFamily TernaryThetaAffineIndex.residueIndex TernaryThetaRamifiedVectorComponents.index
  rw [TernaryThetaAffineIndex.one_val]
  have : 4 * N / 1 = 2 * width N * 1 := by
    simp [width]; ring
  rw [this]

/-- The exponent of the `n`-weight in `Ξ` for the odd parity (R7 §4): `−2`.
Derivation (two independent checks).  (i) `Ξ`-lattice scaling: `kernelCoeff` odd at height `n²v` and frequency `1/n²` is
`(n²v)^{3/2} Σ_{Q(V)=1/n²} δ(V) e^{−π n²v δ(V)²}`; with `V = W/n`, `Q(W) = 1`, `δ(V) = δ(W)/n` this is
`n² · v^{3/2} Σ_{Q(W)=1} δ(W) e^{−πvδ(W)²}`, so the weight must be `n^{−2}` (even: `√(n²v) = n√v`, weight `n^{−1}`).
(ii) Unfolding: the odd `C = 0` term carries the extra Poisson factor `−i k y²/v`, `k = ±n/2`, and the odd weight
`wB = v^{-1/2}`, `v^{3/2}` kernel give the integrand `n v^{−5/2} dv`; `v ↦ n²v` produces `n · n^{−3} = n^{−2}`. -/
def oddExp : ℝ := -2

/-- The exponent of the `n`-weight in `Ξ`: `−1` (even), `oddExp` (odd). -/
def xiExp : Bool → ℝ
  | false => -1
  | true => oddExp

/-- **The first-coefficient functional** `Ξ(g, v) = Σ_{n∣4N} n^{xiExp b} Σ_{j ∈ ℤ/4N} e(−nj/4N) ·
uCoeff (1/n²) (g (s(n,j))) (n² v)` (R7 §1). -/
def Xi (b : Bool) (g : Residues (width N) (period N) → ℍ → ℂ) (v : ℝ) : ℂ :=
  ∑ n ∈ (4 * N).divisors, (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
    ∑ j : ZMod (period N), e (-((n : ℝ) * (j.val : ℝ) / (4 * N))) *
      uCoeff (1 / (n : ℝ) ^ 2) (g (firstFamily N n j)) ((n : ℝ) ^ 2 * v)

/-- The point of the coset `s + R_V` indexed by `w ∈ ℤ³` (R7 §1):
`V = (r₀/4N + 2N w₀, r₁/2N + 2 w₁, r₂/2 + 2N w₂)` in the coordinates `(A,B,C)` of `[[A,B],[C,−A]]`. -/
def cosetPt (s : Residues (width N) (period N)) (w : Fin 3 → ℤ) : Fin 3 → ℝ :=
  ![(s.1.val : ℝ) / (4 * N) + 2 * N * (w 0 : ℝ), (s.2.1.val : ℝ) / (2 * N) + 2 * (w 1 : ℝ),
    (s.2.2.val : ℝ) / 2 + 2 * N * (w 2 : ℝ)]

/-- The quadratic form `Q(A,B,C) = A² + BC`. -/
def quadForm (V : Fin 3 → ℝ) : ℝ := V 0 ^ 2 + V 1 * V 2

/-- `δ_z(V) = (C|z|² − 2Ax − B)/y`. -/
def delta (z : ℍ) (V : Fin 3 → ℝ) : ℝ := (V 2 * Complex.normSq (z : ℂ) - 2 * V 0 * z.re - V 1) / z.im

/-- The `μ`-th `u`-Fourier coefficient (at height `v`) of the theta kernel `Θ_s(z, u+iv)` of the coset `s`:
even `√v e^{−2πμv} Σ_{Q(V)=μ} e^{−πvδ_z(V)²}`; odd `v^{3/2} e^{−2πμv} Σ_{Q(V)=μ} (−δ_z(V)) e^{−πvδ_z(V)²}` (the sign: the odd polynomial of the ported kernel is
`negative z V = −δ_z(V)`, checked in `Lattice.lean`)
(odd normalisation per R7 §4 — to be checked in leaf O). -/
def kernelCoeff (b : Bool) (s : Residues (width N) (period N)) (μ v : ℝ) (z : ℍ) : ℂ :=
  match b with
  | false => ((Real.sqrt v * Real.exp (-2 * Real.pi * μ * v) : ℝ) : ℂ) *
      ∑' w : Fin 3 → ℤ, if quadForm (cosetPt N s w) = μ then
        ((Real.exp (-Real.pi * v * delta z (cosetPt N s w) ^ 2) : ℝ) : ℂ) else 0
  | true => ((v ^ (3 / 2 : ℝ) * Real.exp (-2 * Real.pi * μ * v) : ℝ) : ℂ) *
      ∑' w : Fin 3 → ℤ, if quadForm (cosetPt N s w) = μ then
        ((-delta z (cosetPt N s w) * Real.exp (-Real.pi * v * delta z (cosetPt N s w) ^ 2) : ℝ) : ℂ) else 0

/-- The index `ι(m) = [Γ₀(N) : Γ₀(Nm)] = m ∏_{ℓ ∣ m, ℓ ∤ N} (1 + 1/ℓ)` (R7 §3.4). -/
def levelIndex (m : ℕ) : ℚ :=
  (m : ℚ) * ∏ ℓ ∈ m.primeFactors.filter (fun ℓ => ¬ ℓ ∣ N), (1 + 1 / (ℓ : ℚ))

/-- The inner sum `S_d = Σ_{n ∣ 4N/d} ι(nd)⁻¹` of R7 §3.4. -/
def innerSum (d : ℕ) : ℚ := ∑ n ∈ (4 * N / d).divisors, (levelIndex N (n * d))⁻¹

/-- The local weight `w(u/d) = (μ(d)/φ(d)) · S_d` for `d ∣ 4N`, `gcd(u,d) = 1` (R7 §3.4). -/
def wLocal (d : ℕ) : ℚ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℚ) / (Nat.totient d : ℚ) * innerSum N d

/-- `A_o = Σ_{d ∣ 4N odd} (μ(d)²/φ(d)) · S_d` (R7 §3.4). -/
def Ao : ℚ :=
  ∑ d ∈ (4 * N).divisors.filter Odd,
    (((ArithmeticFunction.moebius d : ℤ) : ℚ) ^ 2) / (Nat.totient d : ℚ) * innerSum N d

/-- `A_e`: the same sum over even `d ∣ 4N` (R7 §3.4). -/
def Ae : ℚ :=
  ∑ d ∈ (4 * N).divisors.filter Even,
    (((ArithmeticFunction.moebius d : ℤ) : ℚ) ^ 2) / (Nat.totient d : ℚ) * innerSum N d

/-- The constant `Λ_q` of the key identity (R7 §0.3, §3.5), `N = q²`, `lam2 = λ₂(F)` (the `T₂` eigenvalue):
`A_o + A_e` if `4 ∣ q`; `A_o + (2 − √2 λ₂) A_e` otherwise. -/
def Lambda (q : ℕ) (lam2 : ℝ) : ℝ :=
  if 4 ∣ q then ((Ao (q * q) + Ae (q * q) : ℚ) : ℝ)
  else ((Ao (q * q) : ℚ) : ℝ) + (2 - Real.sqrt 2 * lam2) * ((Ae (q * q) : ℚ) : ℝ)

/-- The translate `H(· + t)` of a function on `ℍ` by a real number. -/
def transl (t : ℝ) (H : ℍ → ℂ) : ℍ → ℂ := fun z => H (UpperHalfPlane.ofComplex ((z : ℂ) + t))

/-- The test weight of the geodesic integral: `1` (even), `2x/y = −δ_z(Y_0)` (odd; the sign matches the `−δ` in the
odd `kernelCoeff`, so that the constant `c(v)` of `unfold_orbits` is positive). -/
def jWeight : Bool → ℍ → ℂ
  | false, _ => 1
  | true, z => ((2 * z.re / z.im : ℝ) : ℂ)

/-- The geodesic integral `J_v(H) = ∫_ℍ conj(H z) · jWeight(z) · e^{−4πv x²/y²} dμ(z)` (R7 §3.2, §4). -/
def J (b : Bool) (v : ℝ) (H : ℍ → ℂ) : ℂ :=
  ∫ z : ℍ, star (H z) * jWeight b z * ((Real.exp (-4 * Real.pi * v * (z.re / z.im) ^ 2) : ℝ) : ℂ)

/-- The translate combination `Σ_{d ∣ 4N} Σ_{u mod d, (u,d)=1} w(u/d) · H(· − u/d)` (R7 §3.4). -/
def combo (N : ℕ) [NeZero N] (H : ℍ → ℂ) : ℍ → ℂ := fun z =>
  ∑ d ∈ (4 * N).divisors, ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
    (wLocal N d : ℂ) * transl (-((u : ℝ) / d)) H z

/-- `J` of the translate combination, written termwise (the form produced by unfolding, R7 §3.2). -/
def Jcombo (N : ℕ) [NeZero N] (b : Bool) (v : ℝ) (H : ℍ → ℂ) : ℂ :=
  ∑ d ∈ (4 * N).divisors, ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
    (wLocal N d : ℂ) * J b v (transl (-((u : ℝ) / d)) H)

/-- The Gauss twist function `F = u ⊗ χ` of the basis vector `k`. -/
def twistFun {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) : ℍ → ℂ :=
  OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)

/-- The Ramanujan average `R(b) = (1/φ(4N)) Σ_{a ∈ (ℤ/4N)ˣ} e(−a b)` (R7 §2.1); used for `b ∈ (1/4N)ℤ`. -/
def ramanujanAvg (b : ℚ) : ℂ :=
  ((Fintype.card (ZMod (period N))ˣ : ℂ))⁻¹ *
    ∑ a : (ZMod (period N))ˣ, e (-(((a : ZMod (period N)).val : ℝ) * (b : ℝ)))

/-- `W ∈ 𝒮_n` (R7 §2.1): `W_A ∈ 1 + 2Nnℤ`, `W_B ∈ (n/2N)ℤ`, `W_C ∈ 2Nnℤ`, `Q(W) = 1`. -/
def InS (n : ℕ) (W : Fin 3 → ℚ) : Prop :=
  (∃ k : ℤ, W 0 = 1 + 2 * N * n * k) ∧ (∃ k : ℤ, W 1 = n * k / (2 * N)) ∧
  (∃ k : ℤ, W 2 = 2 * N * n * k) ∧ W 0 ^ 2 + W 1 * W 2 = 1

/-- The matrix `[[A,B],[C,−A]]` of a vector `W = (A,B,C)`. -/
def vecMat (W : Fin 3 → ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![W 0, W 1; W 2, -W 0]

/-- Conjugation `γ W γ⁻¹` of a vector by `γ ∈ SL₂(ℤ)`, in the coordinates `(A,B,C)`. -/
def conjVec (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (W : Fin 3 → ℚ) : Fin 3 → ℚ :=
  let P := ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)) * vecMat W *
    (((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ))
  ![P 0 0, P 0 1, P 1 0]

/-- The basic vector `Y_{b₀} = (1, 2b₀, 0)` (R7 §2.2). -/
def Yvec (b₀ : ℚ) : Fin 3 → ℚ := ![1, 2 * b₀, 0]

end DirichletWeylBound.POS.Unit.Xi
