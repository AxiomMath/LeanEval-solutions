module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.OrbitsIsoLeCardAux
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.AbsIrrSpanTop

/-!
# Absolutely irreducible subgroups: classes of copies of a fixed group

Node 2 (A4) of `BLUEPRINT-AbsIrr.md` (§1; split from `CaseA.lean`).

Main result `orbits_iso_le_card`: for a finite group `Γ`, the absolutely irreducible subgroups
`H ≤ GL ι F` isomorphic to `Γ` fall into at most `|Γ|` `GL ι F`-conjugacy classes.  A subgroup
`H ≅ Γ` gives a faithful absolutely irreducible representation `Γ → GL_n(F)`
(`absIrr_span_top`); two such that are conjugate over the algebraic closure are conjugate over `F`
(descent, `OrbitsIsoLeCardAux.lean`, using that finite fields have trivial Brauer group), and `Γ`
has at most `k(Γ) ≤ |Γ|` simple modules over `F̄`.  The helper `orbitsIsoLeCard_map_eq` transports
a conjugating element along the isomorphisms.

Literature: Wedderburn's little theorem / Schur index one over finite fields; Isaacs, *Character
Theory of Finite Groups*, Ch. 1-2; the random generation development nodes N1-N3
(`ClassSN3.lean` of the random generation development; see
`OrbitsIsoLeCardAux.lean`).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- Conjugating a subgroup of `GL ι F` by an element carries the image of `ψ` to that of `ψ'`
when `ψ' x = g ψ x g⁻¹`. -/
theorem orbitsIsoLeCard_map_eq {Γ : Type} [Group Γ] (H H' : Subgroup (GL ι F)) (ψ : Γ ≃* H)
    (ψ' : Γ ≃* H') (g : GL ι F) (hg : ∀ x, g * (ψ x : GL ι F) * g⁻¹ = (ψ' x : GL ι F)) :
    H.map (MulAut.conj g).toMonoidHom = H' := by
  ext h'
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨x, hx⟩ := ψ.surjective ⟨h, hh⟩
    have : h = (ψ x : GL ι F) := by rw [hx]
    rw [this, hg x]
    exact (ψ' x).2
  · intro hh'
    obtain ⟨x, hx⟩ := ψ'.surjective ⟨h', hh'⟩
    refine ⟨(ψ x : GL ι F), (ψ x).2, ?_⟩
    rw [hg x, hx]

/-- **Node 2 (A4, N1+N2+N3 of the random generation development).**  The subgroups `H ≤ GL ι F` that are absolutely
irreducible and isomorphic to a fixed finite group `Γ` lie in at most `|Γ|` `GL ι F`-classes:
`H ↦` the isomorphism `Γ ≅ H` is a faithful abs. irreducible representation over `F`; two such
that are equivalent over `F̄` are equivalent over `F` (descent, finite fields have trivial Brauer
group), and `Γ` has at most `k(Γ) ≤ |Γ|` simple `F̄ Γ`-modules. -/
theorem orbits_iso_le_card [Fintype F] (Γ : Type) [Group Γ] [Finite Γ] :
    SubgroupOrbitBound (⊤ : Subgroup (GL ι F))
      {H | IsIrred H ∧ IsScalarCommutant H ∧ Nonempty (H ≃* Γ)} (Nat.card Γ) := by
  classical
  set n := Fintype.card ι with hn
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let σ : GL ι F ≃* GL (Fin n) F := Units.mapEquiv (Matrix.reindexAlgEquiv F F e).toMulEquiv
  let 𝒮 : Set (Subgroup (GL ι F)) :=
    {H | IsIrred H ∧ IsScalarCommutant H ∧ Nonempty (H ≃* Γ)}
  have key : ∀ H : 𝒮, ∃ (ρ : OrbitsIso.AbsIrrHom Γ n F) (ψ : Γ ≃* (H : Subgroup (GL ι F))),
      ∀ x, ρ.1 x = σ (ψ x : GL ι F) := by
    rintro ⟨H, hI, hS, ⟨φ⟩⟩
    have hspan := absIrr_span_top H hI hS
    refine ⟨⟨(σ.toMonoidHom.comp H.subtype).comp φ.symm.toMonoidHom, ?_⟩, φ.symm, fun x => rfl⟩
    show Submodule.span F _ = ⊤
    have hr : (Set.range fun g : Γ => ((((σ.toMonoidHom.comp H.subtype).comp φ.symm.toMonoidHom) g :
        GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) =
        (Matrix.reindexAlgEquiv F F e).toLinearMap '' (Set.range fun h : H => ((h : GL ι F) :
          Matrix ι ι F)) := by
      ext M
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨_, ⟨φ.symm g, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        exact ⟨φ h, by simp [σ]⟩
    rw [hr, ← Submodule.map_span, hspan, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (Matrix.reindexAlgEquiv F F e).surjective
  choose ρ ψ hρ using key
  have hconj : ∀ H H' : 𝒮, OrbitsIso.HomConj (ρ H).1 (ρ H').1 →
      ∃ g ∈ (⊤ : Subgroup (GL ι F)), (H : Subgroup (GL ι F)).map (MulAut.conj g).toMonoidHom = H' := by
    intro H H' ⟨g, hg⟩
    refine ⟨σ.symm g, trivial, orbitsIsoLeCard_map_eq _ _ (ψ H) (ψ H') _ fun x => ?_⟩
    have := hg x
    rw [hρ, hρ] at this
    apply σ.injective
    simpa using this
  obtain ⟨hfin, hcard⟩ := OrbitsIso.finite_and_card_le Γ n F
  let f : 𝒮 → Quotient (OrbitsIso.homConjSetoid Γ n F) := fun H => Quotient.mk _ (ρ H)
  let pick : Quotient (OrbitsIso.homConjSetoid Γ n F) → Subgroup (GL ι F) := fun q =>
    if h : ∃ H : 𝒮, f H = q then (h.choose : Subgroup (GL ι F)) else ⊥
  refine ⟨Set.range pick, ?_, ?_⟩
  · have hs : Function.Surjective (Set.rangeFactorization pick) := Set.rangeFactorization_surjective
    have := Nat.card_le_card_of_surjective _ hs
    have h2 : Nat.card (ConjClasses Γ) ≤ Nat.card Γ :=
      Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective
    omega
  · intro Y hY
    have hex : ∃ H : 𝒮, f H = f ⟨Y, hY⟩ := ⟨⟨Y, hY⟩, rfl⟩
    refine ⟨pick (f ⟨Y, hY⟩), ⟨_, rfl⟩, ?_⟩
    have hp : pick (f ⟨Y, hY⟩) = (hex.choose : Subgroup (GL ι F)) := by simp only [pick, dif_pos hex]
    rw [hp]
    have hq : OrbitsIso.HomConj (ρ hex.choose).1 (ρ ⟨Y, hY⟩).1 :=
      Quotient.exact hex.choose_spec
    exact hconj _ _ hq

end NikolovSegal.MS.Forms.AbsIrr
