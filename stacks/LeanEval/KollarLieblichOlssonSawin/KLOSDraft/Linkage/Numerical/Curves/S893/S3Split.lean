module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S3Proofs.Scheme

set_option maxSynthPendingDepth 3

/-!
# S3: simultaneous complete splitting for finitely many covers (book 6.2.1 + the product trick)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.S893

/-- **S3** (book 8.9.3, "to handle all components simultaneously", from 6.2.1).
Let `X` be an integral `k`-variety (`k` of char 0) with `X` non-trivial, and
`πᵢ : Yᵢ ⟶ X` finitely many dominant, quasi-finite, quasi-compact morphisms of integral
`k`-varieties.  Then the set of closed points `t` of `X` over which *every* `πᵢ` is completely
split is dense.

Proof sketch (single `Y` is the proved black box `KLOS.dense_completelySplit`).  Shrink `X` to a
dense open `W` over which every `πᵢ` is finite étale (generic finiteness + char 0), take a connected
(=integral, `W` normal after shrinking to the smooth locus) component `Y` of the finite étale
fibre product `Y₁ ×_W ⋯ ×_W Y_r`; `Y ⟶ W` is dominant quasi-finite.  If `t ∈ W` is completely split
for `Y → W`, then each `Yᵢ` is completely split at `t`: `Y → Yᵢ` is finite étale hence surjective
(`Yᵢ` connected), so for `c ∈ Yᵢ` over `t` pick `y ↦ c`, and `κ(t) ⊆ κ(c) ⊆ κ(y) = κ(t)`; the
unramifiedness condition `𝔪_t 𝒪_{Yᵢ,c} = 𝔪_c` follows from `Yᵢ → W` étale.  (Alternatively: induct
on `r` with the two-factor case.) -/
theorem dense_completelySplit_family {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    [IsIntegral X] [Nontrivial X] (fX : X ⟶ Spec (.of k)) [LocallyOfFiniteType fX]
    {ι : Type u} [Finite ι] (Y : ι → Scheme.{u}) [∀ i, IsIntegral (Y i)]
    (fY : ∀ i, Y i ⟶ Spec (.of k)) [∀ i, LocallyOfFiniteType (fY i)]
    (π : ∀ i, Y i ⟶ X) (hπ : ∀ i, π i ≫ fX = fY i)
    [∀ i, LocallyQuasiFinite (π i)] [∀ i, QuasiCompact (π i)]
    (hdom : ∀ i, π i (genericPoint (Y i)) = genericPoint X) :
    Dense {t : X | IsClosed ({t} : Set X) ∧ ∀ i, IsCompletelySplitAt (π i) t} := by
  let Y' : Option ι → Scheme.{u} := fun o => o.elim X Y
  let π' : ∀ o, Y' o ⟶ X := fun o => match o with
    | none => 𝟙 X
    | some i => π i
  let fY' : ∀ o, Y' o ⟶ Spec (.of k) := fun o => π' o ≫ fX
  haveI : ∀ o, IsIntegral (Y' o) := fun o => by cases o <;> simp only [Y', Option.elim] <;> infer_instance
  haveI : ∀ o, LocallyOfFiniteType (fY' o) := fun o => by
    rcases o with _ | i
    · exact (inferInstance : LocallyOfFiniteType (𝟙 X ≫ fX))
    · have : fY' (some i) = fY i := (hπ i)
      rw [this]; exact ‹∀ i, LocallyOfFiniteType (fY i)› i
  haveI : ∀ o, LocallyQuasiFinite (π' o) := fun o => by
    rcases o with _ | i
    · exact (inferInstance : LocallyQuasiFinite (𝟙 X))
    · exact ‹∀ i, LocallyQuasiFinite (π i)› i
  haveI : ∀ o, QuasiCompact (π' o) := fun o => by
    rcases o with _ | i
    · exact (inferInstance : QuasiCompact (𝟙 X))
    · exact ‹∀ i, QuasiCompact (π i)› i
  haveI : Nonempty (Option ι) := ⟨none⟩
  have := S3.family_nonempty (Y := Y') π' fY' (fun o => rfl)
    (fun o => by
      rcases o with _ | i
      · exact (genericPoint_spec X |> fun _ => rfl)
      · exact hdom i)
  refine this.mono ?_
  rintro t ⟨h1, h2⟩
  exact ⟨h1, fun i => h2 (some i)⟩

end KLOS.S893

end
