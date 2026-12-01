module

public import LeanEval.Ore.Lie.TwistedE6.G.FourCert0

/-!
# ²E₆(4), node 0: the linear-algebra core of the layer-1 certificate

A `20 × 20` matrix `Q` of entries `c F R_i + R_i F` at chosen positions, with a left inverse `L`
(over `GF16`), shows that `c F X = X F` has only the trivial solution `X = Σ x_i R_i`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcResidue

local instance : NeZero e6Data.d := ⟨by decide +kernel⟩

/-- matrix from a list of rows of `GF16` numerals -/
@[expose] def matL (n m : ℕ) (rows : List (List ℕ)) : Matrix (Fin n) (Fin m) GF16 :=
  Matrix.of fun a b => GF16.ofN ((rows.getD a []).getD b 0)

@[expose] def idx (n : ℕ) : Fin e6Data.d := Fin.ofNat e6Data.d n

/-- the `(b, a)` entry of `c F R + R F` -/
@[expose] def Qent (F : Matrix (Fin e6Data.d) (Fin e6Data.d) GF16) (c : GF16) (k0 : ℕ)
    (b a : Fin e6Data.d) : GF16 :=
  c * (F * Rm GF16 k0) b a + (Rm GF16 k0 * F) b a

/-- the certificate: positions, the entries `Q`, and a left inverse `L` -/
@[expose] def CertOK (F : Matrix (Fin e6Data.d) (Fin e6Data.d) GF16) (c : GF16) (ks : List ℕ)
    (pos : List (ℕ × ℕ)) (Q L : List (List ℕ)) : Prop :=
  (∀ p : Fin 20 × Fin 20, matL 20 20 Q p.1 p.2 =
      Qent F c (ks.getD p.2 0) (idx (pos.getD p.1 (0, 0)).1) (idx (pos.getD p.1 (0, 0)).2)) ∧
    ∀ l i : Fin 20, ∑ j, matL 20 20 L l j * matL 20 20 Q j i = if l = i then 1 else 0

instance (F c ks pos Q L) : Decidable (CertOK F c ks pos Q L) := by unfold CertOK; infer_instance

variable {K : Type*} [Field K]

theorem Rm_map (e : GF16 →+* K) (k0 : ℕ) : (Rm GF16 k0).map e = Rm K k0 := by
  ext b a
  simp only [Rm, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem two_eq_zero_gf16 : (2 : GF16) = 0 := by decide +kernel

theorem cert_core (e : GF16 →+* K) {F : Matrix (Fin e6Data.d) (Fin e6Data.d) GF16} {c : GF16}
    {ks : List ℕ} {pos : List (ℕ × ℕ)} {Q L : List (List ℕ)} (hcert : CertOK F c ks pos Q L)
    (x : Fin 20 → K)
    (h : (e c) • ((F.map e) * ∑ i, x i • Rm K (ks.getD i 0)) =
      (∑ i, x i • Rm K (ks.getD i 0)) * (F.map e)) : x = 0 := by
  obtain ⟨hQ, hL⟩ := hcert
  have h2 : (2 : K) = 0 := by
    have := congrArg e two_eq_zero_gf16
    rwa [map_ofNat, map_zero] at this
  -- the `j`-th equation
  have hrow : ∀ j : Fin 20, ∑ i, x i * e (matL 20 20 Q j i) = 0 := by
    intro j
    set b := idx (pos.getD j (0, 0)).1
    set a := idx (pos.getD j (0, 0)).2
    have h1 := congrFun (congrFun h b) a
    simp only [Matrix.smul_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, smul_eq_mul] at h1
    have hq : ∀ i : Fin 20, e (matL 20 20 Q j i) =
        e c * (F.map e * Rm K (ks.getD i 0)) b a + (Rm K (ks.getD i 0) * F.map e) b a := by
      intro i
      rw [hQ (j, i), Qent, map_add, map_mul]
      rw [← Rm_map e, ← Matrix.map_mul, ← Matrix.map_mul]
      simp
      rfl
    simp only [hq, mul_add, Finset.sum_add_distrib]
    have h3 : ∑ i, x i * (e c * (F.map e * Rm K (ks.getD i 0)) b a) =
        ∑ i, x i * (Rm K (ks.getD i 0) * F.map e) b a := by
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h3, ← two_mul]
    simp [h2]
  funext l
  have hel : ∀ i : Fin 20, ∑ j, e (matL 20 20 L l j) * e (matL 20 20 Q j i) = if l = i then 1 else 0 := by
    intro i
    have h' := congrArg e (hL l i)
    simp only [map_sum, map_mul] at h'
    rw [h']
    split_ifs <;> simp
  calc x l = ∑ i, (if l = i then (1 : K) else 0) * x i := by simp
    _ = ∑ i, (∑ j, e (matL 20 20 L l j) * e (matL 20 20 Q j i)) * x i := by simp only [hel]
    _ = ∑ j, e (matL 20 20 L l j) * ∑ i, x i * e (matL 20 20 Q j i) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = 0 := by simp [hrow]

end CFSG.LeanEval.Ore.TwistedE6Core
