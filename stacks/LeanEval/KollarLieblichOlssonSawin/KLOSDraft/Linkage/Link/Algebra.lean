module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.NilExp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.UnitsLift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.QRank
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.FieldRank
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.Reduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.Final

set_option maxSynthPendingDepth 3

/-!
# Units of Artin algebras (book 10.4.1–10.4.11, 6.2.8): the elementary algebra behind linkage

Everything here is pure commutative algebra/field theory (no schemes).  Notation:
`QRankFinite G` says the abelian group `G` has finite `ℚ`-rank (`ℚ ⊗ G` finite dimensional).

The book proves 10.4.9 / 10.4.11 through commutative algebraic groups (Weil restriction,
Barsotti–Chevalley, Brion's exactness 10.4.5).  Here they are decomposed into elementary pieces
for *finite-dimensional commutative algebras over a field of characteristic `0`*
(so "`k` not locally finite" is automatic):

* `units_map_surjective_of_surjective`: units lift along surjections of Artinian rings.
* `nilUnits_addEquiv`: `1 + N ≅ N` (exp/log), hence `rank_ℚ (1+N) = [k:ℚ]·dim_k N` (10.4.2(3)).
* `qRankFinite_units_quot_field_iff` (= 6.2.8 / 10.4.2(4) in field form, **hard**): for a finite
  field extension `K/k` with `K ≠ k`, `K^×/k^×` has infinite `ℚ`-rank.  The book's proof reduces to
  finitely generated `k` and uses Chebotarev (number fields) or 6.2.2 (function fields).
* `reduced_coker_infinite` (**medium/hard**): the same for non-surjective maps of finite *reduced*
  `k`-algebras (products of fields).
* `torsion_coker_iff` and `finiteRank_coker_iff` (= 10.4.9).
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace KLOS

namespace Link

/-- An abelian group has finite `ℚ`-rank. -/
def QRankFinite (G : Type*) [CommGroup G] : Prop :=
  Module.Finite ℚ (ℚ ⊗[ℤ] Additive G)

/-- Every element of `u : Bˣ` has a positive power in the image of `Aˣ`: the cokernel of
`Aˣ → Bˣ` is torsion. -/
def CokerTorsion {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) : Prop :=
  ∀ b : Bˣ, ∃ n : ℕ, 0 < n ∧ b ^ n ∈ (Units.map (φ : A →* B)).range

/-- The cokernel of `Aˣ → Bˣ` has finite `ℚ`-rank. -/
def CokerQRankFinite {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) : Prop :=
  QRankFinite (Bˣ ⧸ (Units.map (φ : A →* B)).range)

/-- The units `1 + x`, `x` nilpotent, of a commutative ring. -/
def nilUnits (B : Type*) [CommRing B] : Subgroup Bˣ where
  carrier := {u | (u : B) - 1 ∈ nilradical B}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have : ((a * b : Bˣ) : B) - 1 = ((a : B) - 1) * b + ((b : B) - 1) := by simp; ring
    rw [Set.mem_setOf_eq, this]
    exact add_mem (Ideal.mul_mem_right _ _ ha) hb
  inv_mem' := fun {a} ha => by
    have : ((a⁻¹ : Bˣ) : B) - 1 = -(((a : B) - 1) * (a⁻¹ : Bˣ)) := by
      simp [sub_mul]
    rw [Set.mem_setOf_eq, this]
    exact neg_mem (Ideal.mul_mem_right _ _ ha)

/-- **Units lift along surjections of Artinian rings** (10.4.9, easy direction). -/
theorem units_map_surjective_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    [IsArtinianRing A] (φ : A →+* B) (hφ : Function.Surjective φ) :
    Function.Surjective (Units.map (φ : A →* B)) :=
  KLOS.Link.UnitsLift.units_map_surjective φ hφ

/-- **exp/log** (10.4.2(3), characteristic `0`): for a commutative `ℚ`-algebra `B` the group of
unipotent units `1 + N` of a nilpotent ideal... here for the whole nilradical of a Noetherian ring:
`nilUnits B ≅ nilradical B` as groups. -/
theorem nilUnits_addEquiv (B : Type*) [CommRing B] [Algebra ℚ B] [IsNoetherianRing B] :
    Nonempty (Additive (nilUnits B) ≃+ (nilradical B)) := by
  have hnil : ∀ x : nilradical B, IsNilpotent (x : B) := fun x => mem_nilradical.1 x.2
  let E : nilradical B →+ Additive (nilUnits B) :=
    { toFun := fun x => Additive.ofMul
        ⟨⟨IsNilpotent.exp (x : B), IsNilpotent.exp (-(x : B)),
          (hnil x).exp_mul_exp_neg_self, (hnil x).exp_neg_mul_exp_self⟩,
          mem_nilradical.2 (hnil x).isNilpotent_exp_sub_one⟩
      map_zero' := by
        apply Additive.toMul.injective
        ext
        simp [IsNilpotent.exp_zero]
      map_add' := fun x y => by
        apply Additive.toMul.injective
        ext
        simp only [AddMemClass.coe_add, toMul_add, Subgroup.coe_mul, Units.val_mul, Units.val_mk,
          toMul_ofMul]
        exact IsNilpotent.exp_add_of_commute (Commute.all _ _) (hnil x) (hnil y) }
  have hinj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : IsNilpotent.exp (x : B) = 1 := by
      have := congrArg (fun z => ((Additive.toMul z : nilUnits B) : Bˣ).val) hx
      simpa [E] using this
    exact Subtype.ext (KLOS.Link.NilExp.exp_injOn _ (hnil x) h1)
  have hsurj : Function.Surjective E := by
    intro v
    obtain ⟨⟨u, hu⟩, rfl⟩ : ∃ w : nilUnits B, v = Additive.ofMul w := ⟨Additive.toMul v, rfl⟩
    obtain ⟨m, hm⟩ : IsNilpotent ((u : B) - 1) := mem_nilradical.1 hu
    obtain ⟨x, hxn, hx⟩ := KLOS.Link.NilExp.exists_exp_eq m ((u : B) - 1) hm
    refine ⟨⟨x, mem_nilradical.2 hxn⟩, ?_⟩
    apply Additive.toMul.injective
    ext
    simp only [E, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, Units.val_mk]
    rw [hx]; ring_nf
  exact ⟨(AddEquiv.ofBijective E ⟨hinj, hsurj⟩).symm⟩

/-- **6.2.8 / 10.4.2(4), field form (hard).**  `k` of characteristic `0` (so not locally finite),
`K/k` a finite field extension with `K ≠ k`: the group `K^×/k^×` has infinite `ℚ`-rank.
Book proof: reduce to `k` finitely generated, then Chebotarev (number field) / the existence of
completely split points 6.2.2 (function field), and a norm argument. -/
theorem not_qRankFinite_units_quot_field {k K : Type*} [Field k] [Field K] [Algebra k K]
    [CharZero k] [Module.Finite k K] (h : ¬ Function.Surjective (algebraMap k K)) :
    ¬ CokerQRankFinite (algebraMap k K) :=
  KLOS.Link.FR.not_finite h

/-- **Non-surjective maps of finite reduced algebras have cokernel of infinite rank.**
(`A`, `B` finite reduced `k`-algebras, i.e. finite products of finite field extensions, `char k = 0`.)
Reduces to `not_qRankFinite_units_quot_field` and `ℚ ⊆ k` (`k^×` has infinite rank). -/
theorem reduced_coker_infinite {k A B : Type*} [Field k] [CharZero k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] [IsReduced A]
    [IsReduced B] (φ : A →ₐ[k] B) (hφ : ¬ Function.Surjective φ) :
    ¬ CokerQRankFinite (φ : A →+* B) :=
  KLOS.Link.Red.not_cokFin_of_reduced φ hφ

/-- Surjective `φ` has finite-rank (indeed trivial) cokernel. -/
private theorem cokerQRankFinite_of_surjective {k A B : Type*} [Field k] [CharZero k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Module.Finite k A]
    (φ : A →ₐ[k] B) (hφ : Function.Surjective φ) : CokerQRankFinite (φ : A →+* B) := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  apply KLOS.Link.QR.finite_of_torsion
  intro x
  refine ⟨1, one_pos, ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : Bˣ, x = Additive.ofMul (QuotientGroup.mk u) :=
    ⟨_, (QuotientGroup.mk_surjective (Additive.toMul x)).choose_spec.symm⟩
  obtain ⟨v, hv⟩ := units_map_surjective_of_surjective (φ : A →+* B) hφ u
  have : QuotientGroup.mk u = (1 : Bˣ ⧸ (Units.map (φ : A →* B)).range) :=
    (QuotientGroup.eq_one_iff _).2 ⟨v, hv⟩
  rw [one_smul]; exact congrArg Additive.ofMul this

/-- **10.4.9 (torsion case).** `φ : A → B` a homomorphism of finite `k`-algebras, `char k = 0`:
`coker(Aˣ → Bˣ)` is torsion iff `φ` is surjective. -/
theorem torsion_coker_iff {k A B : Type*} [Field k] [CharZero k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] (φ : A →ₐ[k] B) :
    CokerTorsion (φ : A →+* B) ↔ Function.Surjective φ := by
  constructor
  · intro htor
    have hfin : CokerQRankFinite (φ : A →+* B) := by
      apply KLOS.Link.QR.finite_of_torsion
      intro x
      obtain ⟨u, rfl⟩ : ∃ u : Bˣ, x = Additive.ofMul (QuotientGroup.mk u) :=
        ⟨_, (QuotientGroup.mk_surjective (Additive.toMul x)).choose_spec.symm⟩
      obtain ⟨n, hn, hmem⟩ := htor u
      refine ⟨n, hn, ?_⟩
      have : QuotientGroup.mk (u ^ n) = (1 : Bˣ ⧸ (Units.map (φ : A →* B)).range) :=
        (QuotientGroup.eq_one_iff _).2 hmem
      have h2 : n • Additive.ofMul (QuotientGroup.mk u :
          Bˣ ⧸ (Units.map (φ : A →* B)).range) =
          Additive.ofMul (QuotientGroup.mk (u ^ n)) := by
        rw [QuotientGroup.mk_pow]; rfl
      exact h2.trans (congrArg Additive.ofMul this)
    by_contra hs
    have honto := KLOS.Link.Fin.onto_mod_nil φ hfin
    obtain ⟨n₀, hn₀⟩ := KLOS.Link.Fin.exists_nil_not_range φ honto hs
    letI : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
    haveI : IsScalarTower ℚ k B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    obtain ⟨u, hu⟩ := KLOS.Link.Fin.not_torsion φ n₀ hn₀
    obtain ⟨n, hn, hmem⟩ := htor u
    exact hu n hn hmem
  · intro hφ b
    haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
    obtain ⟨v, hv⟩ := units_map_surjective_of_surjective (φ : A →+* B) hφ b
    exact ⟨1, one_pos, by simpa using ⟨v, hv⟩⟩

/-- **10.4.9 (finite rank case).** `coker(Aˣ → Bˣ)` has finite `ℚ`-rank iff `φ` is surjective, or
`[k:ℚ] < ∞` and `φ` is surjective modulo nilradicals. -/
theorem finiteRank_coker_iff {k A B : Type*} [Field k] [CharZero k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] (φ : A →ₐ[k] B) :
    CokerQRankFinite (φ : A →+* B) ↔
      Function.Surjective φ ∨
        (Module.Finite ℚ k ∧ ∀ b : B, ∃ a : A, b - φ a ∈ nilradical B) := by
  constructor
  · intro hfin
    have honto := KLOS.Link.Fin.onto_mod_nil φ hfin
    by_cases hs : Function.Surjective φ
    · exact Or.inl hs
    · refine Or.inr ⟨?_, honto⟩
      by_contra hk
      obtain ⟨n₀, hn₀⟩ := KLOS.Link.Fin.exists_nil_not_range φ honto hs
      letI : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
      haveI : IsScalarTower ℚ k B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact KLOS.Link.Fin.not_cokFin_of_infinite φ n₀ hn₀ hk hfin
  · rintro (hs | ⟨hk, honto⟩)
    · exact cokerQRankFinite_of_surjective φ hs
    · letI : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
      haveI : IsScalarTower ℚ k B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact KLOS.Link.Fin.cokFin_of_onto_mod_nil φ hk honto

end Link

end KLOS

end
