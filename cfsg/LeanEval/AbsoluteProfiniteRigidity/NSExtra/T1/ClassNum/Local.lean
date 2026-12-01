module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Local.SelfDual
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Local.Paired
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Local.Reverse
public import Mathlib.RingTheory.Artinian.Module

/-!
# Step D2: the key local lemma `exists_twoGen_nondeg`

A nonzero `g`-stable subspace `W` on which `B` is nondegenerate contains a nonzero nondegenerate
`twoGen` subspace.  Proof: pick an irreducible `f` with `f(g)` killing a nonzero vector of `W`;
`x = f(g) · \bar{f(g)}` is self-adjoint, so Fitting's decomposition `W = ker x^N ⊕ x^N W` is
orthogonal and `W₀ = W ∩ ker x^N` is nondegenerate, nonzero, `g`-stable.  If `f` divides its
reciprocal we are in the self-dual case (`SelfDual.lean`), else in the paired case (`Paired.lean`).

Blueprint node: step D2 (local lemma) of `BLUEPRINT-ClassNumber.md`.  Main results:
`exists_fitting` (Fitting decomposition for a stable subspace), `isAdj_aeval` (adjoint of `p(g)`),
and `exists_twoGen_nondeg`.

Reference: G. E. Wall, J. Austral. Math. Soc. 3 (1963); Hesselink, Math. Z. 166 (1979) for the
bound on Jordan blocks in characteristic `2` (see `BLUEPRINT-ClassNumber.md`).  The resulting class
number bound is an input to Nikolov–Segal, Ann. of Math. 165 (2007), arXiv:1102.3037.
-/

@[expose] public section

open Polynomial

namespace NikolovSegal.KeyThm.T1.ClassNum

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable {σ : F →+* F} {ε : F} {B : V →ₗ[F] V →ₛₗ[σ] F}

/-- The adjoint of `p(g)` is `(σ p)(g⁻¹)` for an isometry `g` of an `ε`-hermitian form. -/
theorem isAdj_aeval [FiniteDimensional F V] (hB : IsEpsHermitian σ ε B) {g : V ≃ₗ[F] V}
    (hg : IsIsometry B g) (p : F[X]) :
    IsAdj B (aeval (g : Module.End F V) p) (aeval (g.symm : Module.End F V) (p.map σ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add]; exact hp.add hq
  | monomial n c =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial]
    have := (isAdj_algebraMap (V := V) hB c).mul ((isAdj_G g hg).pow n)
    rwa [← Algebra.commutes] at this

/-- Fitting decomposition: for an endomorphism `x` of a finite-dimensional space stabilising `W`,
there is `N ≥ 1` such that every `w ∈ W` is `a + x^N z` with `a, z ∈ W` and `x^N a = 0`. -/
theorem exists_fitting [FiniteDimensional F V] {W : Submodule F V} {x : Module.End F V}
    (hx : ∀ w ∈ W, x w ∈ W) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w ∈ W, ∃ a ∈ W, ∃ z ∈ W, (x ^ N) a = 0 ∧ w = a + (x ^ N) z := by
  let xW : Module.End F W := x.restrict hx
  have hpow : ∀ (n : ℕ) (z : W), (((xW ^ n) z : W) : V) = (x ^ n) z := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl
  obtain ⟨N, hN, hN1⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow xW).and
    (Filter.eventually_ge_atTop 1)).exists
  refine ⟨N, hN1, fun w hw => ?_⟩
  have hcod := hN.codisjoint.eq_top
  have : (⟨w, hw⟩ : W) ∈ LinearMap.ker (xW ^ N) ⊔ LinearMap.range (xW ^ N) := by
    rw [hcod]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp this
  obtain ⟨z, rfl⟩ := hb
  refine ⟨a, a.2, z, z.2, ?_, ?_⟩
  · have := congrArg (fun z : W => (z : V)) (LinearMap.mem_ker.mp ha)
    simpa [hpow] using this
  · have := congrArg (fun z : W => (z : V)) hab
    simp only [hpow, Submodule.coe_add] at this
    exact this.symm


/-- **Key local lemma** (BLUEPRINT-ClassNumber.md, step D2): a nonzero `g`-stable subspace `W`
on which `B` is nondegenerate contains a nonzero nondegenerate `twoGen` subspace. -/
theorem exists_twoGen_nondeg [FiniteDimensional F V] {σ : F →+* F} {ε : F}
    {B : V →ₗ[F] V →ₛₗ[σ] F} (hB : IsEpsHermitian σ ε B) {g : V ≃ₗ[F] V} (hg : IsIsometry B g)
    {W : Submodule F V} (hgW : ∀ x ∈ W, g x ∈ W) (hW : NondegOn B W) (hW0 : W ≠ ⊥) :
    ∃ v ∈ W, ∃ w ∈ W, twoGen g v w ≠ ⊥ ∧ NondegOn B (twoGen g v w) := by
  classical
  set G : Module.End F V := (g : Module.End F V) with hG
  set Gi : Module.End F V := (g.symm : Module.End F V) with hGi
  have comm : ∀ {a b : Module.End F V}, a ∈ adjA g → b ∈ adjA g → a * b = b * a :=
    fun ha hb => adjA_comm g ha hb
  have hGiG : Gi * G = 1 := by ext v; simp [G, Gi]
  have hGA : G ∈ adjA g := G_mem_adjA g
  have hGiA : Gi ∈ adjA g := Gi_mem_adjA g
  obtain ⟨t, htW, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have hint : IsIntegral F G := Algebra.IsIntegral.isIntegral G
  obtain ⟨f, hf, -, r, hr0, hfr⟩ := exists_irreducible_aeval_eq_zero G ht0 _ rfl
    (minpoly.ne_zero hint) (by rw [minpoly.aeval F G]; rfl)
  set y : Module.End F V := aeval G f with hy
  set yb : Module.End F V := aeval Gi (f.map σ) with hyb
  have hyA : y ∈ adjA g := aeval_mem_adjA g f
  have hybA : yb ∈ adjA g := (mem_adjA_iff_symm g _).mpr ⟨_, rfl⟩
  have hyadj : IsAdj B y yb := isAdj_aeval hB hg f
  have hybadj : IsAdj B yb y := hyadj.symm hB
  set x : Module.End F V := y * yb with hx
  have hxA : x ∈ adjA g := mul_mem hyA hybA
  have hxadj : IsAdj B x x := hyadj.mul hybadj
  have hWst : ∀ a ∈ adjA g, ∀ u ∈ W, a u ∈ W := fun a ha u hu => mem_of_mem_adjA g hgW ha hu
  obtain ⟨N, hN1, hfit⟩ := exists_fitting (W := W) (x := x) (fun w hw => hWst x hxA w hw)
  let W₀ : Submodule F V := W ⊓ LinearMap.ker (x ^ N)
  have hmem : ∀ u, u ∈ W₀ ↔ u ∈ W ∧ (x ^ N) u = 0 := fun u => by simp [W₀]
  have hxNA : x ^ N ∈ adjA g := pow_mem hxA N
  have hgW₀ : ∀ z ∈ W₀, g z ∈ W₀ := by
    intro z hz
    rw [hmem] at hz ⊢
    refine ⟨hgW z hz.1, ?_⟩
    have := congrArg (fun m => m z) (comm hxNA hGA)
    simp only [Module.End.mul_apply] at this
    show (x ^ N) (G z) = 0
    rw [this, hz.2]; simp
  have hxNadj : IsAdj B (x ^ N) (x ^ N) := hxadj.pow N
  have hW₀nd : NondegOn B W₀ := by
    intro u hu hB0
    rw [hmem] at hu
    apply hW u hu.1
    intro w hw
    obtain ⟨a, ha, z, hz, haN, rfl⟩ := hfit w hw
    have h1 : B u ((x ^ N) z) = 0 := by rw [← hxNadj u z, hu.2]; simp
    rw [map_add, hB0 a ((hmem a).mpr ⟨ha, haN⟩), zero_add, h1]
  set s0 := aeval G r t with hs0
  have hs0W : s0 ∈ W := hWst _ (aeval_mem_adjA g r) t htW
  have hys0 : y s0 = 0 := hfr
  have hs0ne : s0 ≠ 0 := hr0
  have hxs0 : x s0 = 0 := by
    show (y * yb) s0 = 0
    rw [comm hyA hybA, Module.End.mul_apply, hys0]; simp
  have hs0W₀ : s0 ∈ W₀ := (hmem _).mpr ⟨hs0W, by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [pow_succ, Module.End.mul_apply, hxs0, map_zero]⟩
  have hW₀ne : W₀ ≠ ⊥ := fun h => hr0 ((Submodule.mem_bot F).mp (h ▸ hs0W₀))
  have hrev : yb = aeval G (f.map σ).reverse * Gi ^ (f.map σ).natDegree := aeval_symm_eq g _
  set f' := (f.map σ).reverse with hf'
  set d := (f.map σ).natDegree with hd
  have hpowGiG : Gi ^ d * G ^ d = 1 := by
    rw [← (Commute.mul_pow (show Commute Gi G from comm hGiA hGA) d), hGiG, one_pow]
  have hy1 : aeval G f' = yb * G ^ d := by
    rw [hrev, mul_assoc, hpowGiG, mul_one]
  by_cases hdvd : f ∣ f'
  · obtain ⟨r1, hr1⟩ := hdvd
    have hf0 : f ≠ 0 := hf.ne_zero
    have hfm0 : f.map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr hf0
    have hf'0 : f' ≠ 0 := by simpa [hf'] using hfm0
    have hr10 : r1 ≠ 0 := right_ne_zero_of_mul (hr1 ▸ hf'0)
    have hdeg : f'.natDegree ≤ f.natDegree :=
      (Polynomial.reverse_natDegree_le _).trans (by rw [Polynomial.natDegree_map])
    have hr1deg : r1.natDegree = 0 := by
      have := Polynomial.natDegree_mul hf0 hr10
      rw [← hr1] at this; omega
    have hr1C : r1 = C (r1.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr1deg
    set c := r1.coeff 0 with hc
    have hc0 : c ≠ 0 := fun h => hr10 (by rw [hr1C, h]; simp)
    set e : Module.End F V := c • Gi ^ d with he
    set e' : Module.End F V := c⁻¹ • G ^ d with he'
    have heA : e ∈ adjA g := Subalgebra.smul_mem _ (pow_mem hGiA d) c
    have he'A : e' ∈ adjA g := Subalgebra.smul_mem _ (pow_mem hGA d) c⁻¹
    have hee' : e * e' = 1 := by
      rw [he, he', smul_mul_smul_comm, hpowGiG, mul_inv_cancel₀ hc0, one_smul]
    have hyb_e : yb = e * y := by
      have h1 : aeval G f' = c • y := by
        rw [hr1, hr1C, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      rw [hrev, h1, smul_mul_assoc, he, smul_mul_assoc, comm hyA (pow_mem hGiA d)]
    have hadj : IsAdj B y (e * y) := hyb_e ▸ hyadj
    have hee'1 : e' * e = 1 := by rw [comm he'A heA]; exact hee'
    have hxe : x = e * y ^ 2 := by
      rw [hx, hyb_e, ← mul_assoc, comm hyA heA, mul_assoc, sq]
    have hxN : x ^ N = e ^ N * y ^ (2 * N) := by
      rw [hxe, Commute.mul_pow (show Commute e (y ^ 2) from comm heA (pow_mem hyA 2)), ← pow_mul]
    have hnil : ∃ n, ∀ u ∈ W₀, (y ^ n) u = 0 := by
      refine ⟨2 * N, fun u hu => ?_⟩
      have hu' := ((hmem u).mp hu).2
      have : (e' ^ N * e ^ N) = 1 := by
        rw [← Commute.mul_pow (show Commute e' e from comm he'A heA), hee'1, one_pow]
      calc (y ^ (2 * N)) u = (e' ^ N * (e ^ N * y ^ (2 * N))) u := by
            rw [← mul_assoc, this, one_mul]
        _ = 0 := by rw [← hxN, Module.End.mul_apply, hu', map_zero]
    obtain ⟨v, hv, w, hw, hres⟩ := exists_twoGen_nondeg_local hB hg hgW₀ hW₀nd hW₀ne hf heA he'A
      hee' hadj hnil
    exact ⟨v, ((hmem v).mp hv).1, w, ((hmem w).mp hw).1, hres⟩
  · have hcop : IsCoprime f f' := (hf.coprime_iff_not_dvd).mpr hdvd
    obtain ⟨a, b, hab⟩ := (hcop.pow (m := N) (n := N))
    have hab' := congrArg (aeval G) hab
    have hy1N : (aeval G f') ^ N = (G ^ d) ^ N * yb ^ N := by
      rw [hy1, Commute.mul_pow (show Commute yb (G ^ d) from comm hybA (pow_mem hGA d))]
      exact comm (pow_mem hybA N) (pow_mem (pow_mem hGA d) N)
    simp only [map_add, map_mul, map_pow, map_one, hy1N] at hab'
    have hαβ : aeval G a * y ^ N + (aeval G b * (G ^ d) ^ N) * yb ^ N = 1 := by
      rw [← hab', mul_assoc]
    have hker : ∀ u ∈ W₀, (y ^ N) ((yb ^ N) u) = 0 := by
      intro u hu
      have := ((hmem u).mp hu).2
      rw [hx, Commute.mul_pow (show Commute y yb from comm hyA hybA), Module.End.mul_apply] at this
      exact this
    obtain ⟨v, hv, w, hw, hres⟩ := exists_twoGen_nondeg_paired hB hg hgW₀ hW₀nd hf hyadj (N := N)
      (α := aeval G a) (β := aeval G b * (G ^ d) ^ N) (aeval_mem_adjA g a)
      (mul_mem (aeval_mem_adjA g b) (pow_mem (pow_mem hGA d) N)) hαβ hker hs0W₀ hs0ne hys0
    exact ⟨v, ((hmem v).mp hv).1, w, ((hmem w).mp hw).1, hres⟩

end NikolovSegal.KeyThm.T1.ClassNum
