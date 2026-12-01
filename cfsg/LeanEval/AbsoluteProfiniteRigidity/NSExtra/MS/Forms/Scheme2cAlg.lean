module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Scheme2cAux
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Scheme2cSimple
public import TauCeti.Algebra.CentralSimple.Centralizer.Basic
public import TauCeti.Algebra.CentralSimple.Centralizer.Simple
public import TauCeti.Algebra.CentralSimple.Wedderburn

/-! # Forms families: the automorphism-group bound for central simple commutants (`Scheme2c`)

`BLUEPRINT-MSForms.md` §2, case 2c.  Algebraic input: if `H ≤ GL ι K` acts semisimply on `K^ι`
with commutant `C` central simple (`Z(C) = K`) and `K^ι ≅ U ⊗ U'` with `C = End(U)`,
`C' = End(U')` (`dim U · dim U' = |ι|`), then one of `C`, `C'` has at most `|K|^(2|ι|)`
automorphisms (Skolem–Noether: `|Aut M_k(K)| = |PGL_k(K)| < |K|^(k²)`, `k = min(dim U, dim U')`,
`k² ≤ |ι|`).

**References.** Skolem–Noether and `|PGL_k(K)| < |K|^(k²)`; Aschbacher (1984), class C4; Kleidman–Liebeck §4.4.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]


/-- Matrix structure of a central simple subalgebra of `M_ι(K)` over a finite field, together with
its centraliser. -/
theorem matrix_structure_of_central_simple [Nonempty ι] (C : Subalgebra K (Matrix ι ι K))
    [Algebra.IsCentral K C] [IsSimpleRing C] :
    ∃ k k' : ℕ, k * k' = Fintype.card ι ∧
      Nonempty (C ≃ₐ[K] Matrix (Fin k) (Fin k) K) ∧
      Nonempty (Subalgebra.centralizer K (C : Set (Matrix ι ι K)) ≃ₐ[K]
        Matrix (Fin k') (Fin k') K) := by
  have hCs := C.isSimpleRing_centralizer_of_isSimpleRing_tensorProduct
  have hCc := TauCeti.centralizer_isCentral C
  obtain ⟨k, -, hk, ⟨e⟩⟩ := TauCeti.IsSimpleRing.exists_algEquiv_matrix_of_finite K C
  obtain ⟨k', -, hk', ⟨e'⟩⟩ := TauCeti.IsSimpleRing.exists_algEquiv_matrix_of_finite K
    (Subalgebra.centralizer K (C : Set (Matrix ι ι K)))
  refine ⟨k, k', ?_, ⟨e⟩, ⟨e'⟩⟩
  have h := TauCeti.finrank_mul_finrank_centralizer C
  rw [hk, hk', Module.finrank_matrix] at h
  rw [Module.finrank_self, mul_one] at h
  have : (k * k') ^ 2 = (Fintype.card ι) ^ 2 := by rw [mul_pow, sq (Fintype.card ι)]; exact h
  exact (Nat.pow_left_injective two_ne_zero) this

/-- **Wedderburn structure of a central simple commutant** (sorried; own task).
`H` semisimple, centre of the commutant `C` scalar, `C` non-scalar, `C ≠ M_ι(K)`:
`C ≅ M_k(K)` and the centraliser `C' ≅ M_{k'}(K)` with `k · k' = |ι|`
(`K^ι ≅ U ⊗ U'`). -/
theorem commutant_matrix_structure {H : Subgroup (GL ι K)} (hss : IsSemisimpleRep H)
    (hZ : IsScalarAlg (commCenter H)) (hnon : ¬ IsScalarCommutant H)
    (htop : commutant H ≠ ⊤) :
    ∃ k k' : ℕ, k * k' = Fintype.card ι ∧
      Nonempty (commutant H ≃ₐ[K] Matrix (Fin k) (Fin k) K) ∧
      Nonempty (Subalgebra.centralizer K (commutant H : Set (Matrix ι ι K)) ≃ₐ[K]
        Matrix (Fin k') (Fin k') K) := by
  haveI : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact htop (eq_top_iff.2 fun X _ => by
      have : Subsingleton (Matrix ι ι K) := inferInstance
      rw [Subsingleton.elim X 0]; exact Subalgebra.zero_mem _)
  haveI := isSemisimpleRing_commutant hss
  haveI : Algebra.IsCentral K (commutant H) := ⟨fun z hz => by
    rw [Subalgebra.mem_center_iff] at hz
    obtain ⟨c, hc⟩ := hZ z.1 ⟨z.2, fun Y hY => congrArg Subtype.val (hz ⟨Y, hY⟩).symm⟩
    refine Algebra.mem_bot.2 ⟨c, Subtype.ext ?_⟩
    simp [hc, Algebra.algebraMap_eq_smul_one]⟩
  haveI : IsSimpleRing (commutant H) :=
    isSimpleRing_of_semisimple_central_idem _ fun e he hee => by
      obtain ⟨c, hc⟩ := hZ e.1 ⟨e.2, fun Y hY => congrArg Subtype.val (he ⟨Y, hY⟩)⟩
      have h2 : (c * c) • (1 : Matrix ι ι K) = c • 1 := by
        have := congrArg Subtype.val hee
        change e.1 * e.1 = e.1 at this
        rw [hc] at this
        simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] using this
      have h3 : c * c = c := by
        have := congrFun (congrFun h2 (Classical.arbitrary ι)) (Classical.arbitrary ι)
        simpa using this
      have h4 : c * (c - 1) = 0 := by rw [mul_sub, mul_one, h3, sub_self]
      rcases mul_eq_zero.1 h4 with h0 | h1
      · left; exact Subtype.ext (by simp [hc, h0])
      · right; exact Subtype.ext (by simp [hc, sub_eq_zero.1 h1])
  exact matrix_structure_of_central_simple (commutant H)

/-- **Skolem–Noether bound** (sorried; own task): `|Aut_K M_k(K)| ≤ |K|^(k²)`
(all automorphisms are inner, `Aut = PGL_k(K)`). -/
theorem card_algAut_matrix_le (k : ℕ) :
    Nat.card (Matrix (Fin k) (Fin k) K ≃ₐ[K] Matrix (Fin k) (Fin k) K) ≤
      Fintype.card K ^ (k * k) := by
  classical
  let e : Matrix (Fin k) (Fin k) K ≃ₐ[K] Module.End K (Fin k → K) := Matrix.toLinAlgEquiv'
  have hfin : Finite (Module.End K (Fin k → K)) := Finite.of_equiv _ e.toEquiv
  have hsurj := Module.End.mulSemiringActionToAlgEquiv_conjAct_surjective (K := K) (V := Fin k → K)
  have h1 : Nat.card (Module.End K (Fin k → K) ≃ₐ[K] Module.End K (Fin k → K)) ≤
      Nat.card (ConjAct (Module.End K (Fin k → K))ˣ) := by
    haveI : Finite (ConjAct (Module.End K (Fin k → K))ˣ) :=
      Finite.of_equiv (Module.End K (Fin k → K))ˣ ConjAct.toConjAct.toEquiv
    exact Nat.card_le_card_of_surjective _ hsurj
  have h2 : Nat.card (ConjAct (Module.End K (Fin k → K))ˣ) ≤
      Nat.card (Module.End K (Fin k → K)) := by
    rw [Nat.card_congr ConjAct.toConjAct.toEquiv.symm]
    exact Nat.card_le_card_of_injective _ Units.val_injective
  have h3 : Nat.card (Module.End K (Fin k → K)) = Fintype.card K ^ (k * k) := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    show Fintype.card (Fin k → Fin k → K) = _
    simp [Fintype.card_fun, pow_mul]
  rw [Nat.card_congr e.autCongr.toEquiv]
  omega

/-- **Automorphism bound.**  `H` semisimple, centre of the commutant `C` scalar, `C` non-scalar and
`C ≠ M_ι(K)`: the algebra `C` or its centraliser `C'` has at most `|K|^(2|ι|)` `K`-algebra
automorphisms. -/
theorem aut_small {H : Subgroup (GL ι K)} (hss : IsSemisimpleRep H)
    (hZ : IsScalarAlg (commCenter H)) (hnon : ¬ IsScalarCommutant H)
    (htop : commutant H ≠ ⊤) :
    Nat.card (commutant H ≃ₐ[K] commutant H) ≤ Fintype.card K ^ (2 * Fintype.card ι) ∨
    Nat.card (Subalgebra.centralizer K (commutant H : Set (Matrix ι ι K)) ≃ₐ[K]
      Subalgebra.centralizer K (commutant H : Set (Matrix ι ι K))) ≤
        Fintype.card K ^ (2 * Fintype.card ι) := by
  obtain ⟨k, k', hkk, ⟨e⟩, ⟨e'⟩⟩ := commutant_matrix_structure hss hZ hnon htop
  have hq : 0 < Fintype.card K := Fintype.card_pos
  have hn : Fintype.card ι ≤ 2 * Fintype.card ι := by omega
  rcases le_total k k' with h | h
  · left
    calc _ = Nat.card (Matrix (Fin k) (Fin k) K ≃ₐ[K] Matrix (Fin k) (Fin k) K) :=
          Nat.card_congr (e.autCongr).toEquiv
      _ ≤ Fintype.card K ^ (k * k) := card_algAut_matrix_le k
      _ ≤ Fintype.card K ^ (k * k') :=
          Nat.pow_le_pow_right hq (Nat.mul_le_mul_left k h)
      _ ≤ _ := by rw [hkk]; exact Nat.pow_le_pow_right hq hn
  · right
    calc _ = Nat.card (Matrix (Fin k') (Fin k') K ≃ₐ[K] Matrix (Fin k') (Fin k') K) :=
          Nat.card_congr (e'.autCongr).toEquiv
      _ ≤ Fintype.card K ^ (k' * k') := card_algAut_matrix_le k'
      _ ≤ Fintype.card K ^ (k * k') :=
          Nat.pow_le_pow_right hq (Nat.mul_le_mul_right k' h)
      _ ≤ _ := by rw [hkk]; exact Nat.pow_le_pow_right hq hn

end NikolovSegal.MS.Forms
