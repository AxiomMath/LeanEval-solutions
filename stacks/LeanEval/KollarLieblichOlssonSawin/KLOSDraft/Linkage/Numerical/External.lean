module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.SingLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.HasDivClass
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.AmpleCriterion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.PrimeMember

set_option maxSynthPendingDepth 3

/-!
# External black boxes for L-num (book 8.9)

Each statement below belongs to ANOTHER cluster (named in its docstring) and is stated here as a
proved theorem in the form that L-num uses; B-lead reconciles them with the owners' versions.
Standing hypotheses of every theorem: `NPVar` on both sides, `IsIntegral`/`IsLocallyNoetherian`
/`IsProper`, `Admissible r k l`, `r + 1 ≤ d`, `topologicalKrullDim X = d + 1`,
a homeomorphism `φ : X ≃ₜ Y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS

section Single

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **The non-regular locus of an `NPVar` is closed of codimension `≥ 2`** (normal ⇒ regular in
codimension one; excellence of varieties over a field). Owner: Picard / Setup. -/
theorem exists_singLocus (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X] :
    ∃ S : Set X, IsCodimTwo S ∧ ∀ x, ¬ IsRegPt x → x ∈ S :=
  exists_singLocus_aux hX

/-- **Existence of an ample invertible sheaf** on an `NPVar` (it is projective).
Owner: B0 setup / Bridge. -/
theorem NPVar.exists_ample (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X] :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      Scheme.Modules.IsAmple X L :=
  hX.exists_ample_aux

/-- **Bertini representatives of ample classes** (book 8.9.9.4; 10.1.15 applied to a very ample
power): for an ample invertible sheaf `L` on an `NPVar` of dimension `≥ 2` some power `L^{⊗ n}`
(`n ≥ 1`) is very ample, and a general member of `|L^{⊗ n}|` is a prime divisor `H`, which is an
ample ℚ-Cartier divisor, with `L^{⊗ n}` of class `[H]`. -/
theorem exists_prime_of_ample (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    ∃ (n : ℕ) (H : CodimOne X) (P : X.Modules)
      (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P),
      1 ≤ n ∧ IsAmpleDiv (primeDiv H) ∧
      P = tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ) ∧ HasDivClass P (1 • primeDiv H) :=
  KLOS.ODB.exists_prime_of_ample_aux hX d hd hdX L hL

/-- **Ample prime divisor exists** (Bertini 10.1.15 applied to a very ample `|L^N|`, `dim ≥ 2`; book
8.9.9.4 / Gap G4(d)); derived from `exists_prime_of_ample`. -/
theorem exists_ample_prime (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    [IsProper f] (d : ℕ) (hd : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    ∃ H : CodimOne X, IsAmpleDiv (primeDiv H) := by
  obtain ⟨L, hLi, hL⟩ := NPVar.exists_ample hX
  obtain ⟨-, H, -, -, -, hH, -⟩ := exists_prime_of_ample hX d hd hdX L hL
  exact ⟨H, hH⟩

/-- **Ample ℚ-Cartier prime divisors and ample sheaves** (bridge between `IsAmpleDiv` and
`Scheme.Modules.IsAmple`): (a) a prime `H` that is an ample ℚ-Cartier divisor has an invertible
sheaf of class `[mH]`; (b) any such sheaf is ample; (c) conversely if `L` is ample of class
`[m H]`, `H` is ample. Owner: L-sim / Picard. -/
theorem exists_hasDivClass (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    {H : CodimOne X} (hH : IsAmpleDiv (primeDiv H)) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L) (m : ℕ),
      1 ≤ m ∧ HasDivClass L (m • primeDiv H) := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : CompactSpace X := compactSpace_of_isProjectiveHom hX.proj
  obtain ⟨N, hN, hCart⟩ := exists_cartier_multiple H hH
  obtain ⟨L, hL, hcl⟩ := exists_invertible_multPrime H N hCart
  exact ⟨L, hL, N, hN, hcl⟩

theorem isAmple_of_hasDivClass (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    {H : CodimOne X} (hH : IsAmpleDiv (primeDiv H)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) (hm : 1 ≤ m)
    (hL : HasDivClass L (m • primeDiv H)) : Scheme.Modules.IsAmple X L := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : CompactSpace X := compactSpace_of_isProjectiveHom hX.proj
  exact isAmple_of_hasDivClass_aux H hH L m hm hL

/-- **Book 6.3.2** (`algTPencil` is a t-pencil). Owner: P-core. -/
theorem isTPencil_algTPencil_num (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    [IsProper f] (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsAlgTPencil f 𝒟) : IsTPencil 𝒟 :=
  isTPencil_algTPencil hX 𝒟 h𝒟

-- `hpFamily_good` and `exists_numEq_family` (book 6.4.7, 6.3.4) moved to
-- `Linkage/Numerical/HPFamily.lean` (they need `Pencils.Degree.Nodes`, which imports this file).

end Single

section Pair

variable {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)}
  {g : Y ⟶ Spec (.of l)}

-- B-recon: `sim_transport` moved to `Linkage/Numerical/SimTransport.lean` (proved from L-sim's
-- `Similarity/Main.lean`; this file must stay upstream of L-sim, which uses `exists_hasDivClass`).

/-- Admissibility seen from one base field (for the interpretation clauses). -/
def AdmissibleAt (r : ℕ) (k : Type u) [Field k] : Prop :=
  r = 2 ∨ (r = 1 ∧ IsHilbertian k)

theorem Admissible.left {r : ℕ} {k l : Type u} [Field k] [Field l] (h : Admissible r k l) :
    AdmissibleAt r k := by
  rcases h with h | ⟨h, hk, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, hk⟩

theorem Admissible.right {r : ℕ} {k l : Type u} [Field k] [Field l] (h : Admissible r k l) :
    AdmissibleAt r l := by
  rcases h with h | ⟨h, _, hl⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, hl⟩

theorem Admissible.one_le {r : ℕ} {k l : Type u} [Field k] [Field l] (h : Admissible r k l) :
    1 ≤ r := by
  rcases h with h | ⟨h, _, _⟩ <;> omega

-- B-recon: `TopQueries` and `exists_topQueries` moved to `Linkage/Numerical/TopQueries.lean`,
-- where `exists_topQueries` is proved from the L-link interface (`Linkage/Link/Main.lean`).

end Pair

end KLOS

end
