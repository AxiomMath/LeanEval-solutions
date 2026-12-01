module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.QS2DSubfield
public import CFSG.CGT.PushingUpLit.CGT6.EmbModule.SL2Alt5
public import CFSG.CharacterTheory.Semidihedral.OddFieldSL2

/-!
# `qs_two_dim_dickson`, step 4: the `A₅` case

Part of node 11 (`quasisimple_two_dim`, B5, `n = 2`) of `BLUEPRINT-AbsIrr.md` (§2).  The theorem
`qs_a5` treats a quasisimple absolutely irreducible `T ≤ SL_2(F)` whose image in `PSL_2(F)` is
isomorphic to `A₅`: either `T` is `GL_2(F)`-conjugate to `SL_2(K)` for a subfield `K` (this
happens in characteristic 2, where `A₅ ≅ SL_2(4)`), or `T ≅ SL_2(5)`, the binary icosahedral group
`2.A₅`.  Private helpers establish `PSL_2(GF 4) ≅ A₅` and the arithmetic `5 ∣ 2^f (4^f - 1) → 2 ∣ f`.

Literature: Dickson's theorem on subgroups of `PSL_2(q)` (Dickson, *Linear Groups*, 1901;
Huppert, *Endliche Gruppen I*, II.8.27); `SL_2(5) ≅ 2.A_5` as the unique perfect double cover of
`A_5` (Schur multiplier of `A_5` is `C_2`).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS
open CFSG.BenderSuzuki.MatrixGroups

variable {F : Type} [Field F]

private lemma psl_gf4_equiv_alt5 :
    Nonempty (PSL2MatrixGroup (GaloisField 2 2) ≃* alternatingGroup (Fin 5)) := by
  have hK : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 (by norm_num)]
    norm_num
  have hcen := CFSG.CGT.PushingUpLit.CGT6.sl2_center_eq_bot (GaloisField 2 2)
  have hinj : Function.Injective (QuotientGroup.mk' (Subgroup.center
      (SpecialLinearGroup (Fin 2) (GaloisField 2 2)))) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hcen]
  let e₀ : SpecialLinearGroup (Fin 2) (GaloisField 2 2) ≃*
      ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 2) :=
    MulEquiv.ofBijective _ ⟨hinj, QuotientGroup.mk'_surjective _⟩
  obtain ⟨g⟩ := CFSG.CGT.PushingUpLit.CGT6.sl2_four_equiv_alt5
  exact ⟨e₀.symm.trans g⟩

private lemma two_dvd_of_five_dvd {f : ℕ}
    (h : 5 ∣ 2 ^ f * ((2 ^ f) ^ 2 - 1)) : 2 ∣ f := by
  by_contra hf
  obtain ⟨k, rfl⟩ : ∃ k, f = 2 * k + 1 := ⟨f / 2, by omega⟩
  have hx0 : ∀ k : ℕ, 4 ^ k % 5 = 1 ∨ 4 ^ k % 5 = 4 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have h2 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have hx := hx0 k
  rw [h2] at h
  generalize 4 ^ k = x at hx h
  have hy : (x * x) % 5 = 1 := by
    rcases hx with hx | hx <;> simp [Nat.mul_mod, hx]
  have hsq : (2 * x) ^ 2 = 4 * (x * x) := by ring
  rw [hsq] at h
  generalize x * x = y at hy h
  have h5 : Nat.Prime 5 := by norm_num
  rcases (Nat.Prime.dvd_mul h5).1 h with h | h
  · omega
  · omega

/-- If a quasisimple absolutely irreducible `T ≤ SL_2(F)` has image `≅ A₅` in `PSL_2(F)`, then
`T ≅ SL_2(5)` (`p` odd: `-1 ∈ T` as `A₅` has involutions and `-1` is the only involution of
`SL_2(F)`; a perfect central extension of `A₅` by `C₂` is `SL_2(5)`), or `p = 2` and
`T ≅ A₅ ≅ SL_2(4)` is conjugate to `SL_2(GF(4))` (use `qs_psl2_subfield` with `m = 2`). -/
theorem qs_a5 [Finite F] {p f : ℕ} [Fact p.Prime]
    (T : Subgroup (SpecialLinearGroup (Fin 2) F)) (hT : T ∈ QS F 2)
    (hF : Nat.card F = p ^ f) (e : qsImage T ≃* alternatingGroup (Fin 5)) :
    (∃ K : Subfield F, glClass T = glClass (sl2Sub K)) ∨
      Nonempty (T ≃* SpecialLinearGroup (Fin 2) (ZMod 5)) := by
  classical
  by_cases hp : p = 2
  · subst hp
    left
    obtain ⟨g⟩ := psl_gf4_equiv_alt5
    refine qs_psl2_subfield (m := 2) T hT hF (by norm_num) ?_ (e.trans g.symm)
    apply two_dvd_of_five_dvd
    have h60 : 60 ∣ Nat.card (PSL2MatrixGroup F) := by
      have := Subgroup.card_subgroup_dvd_card (qsImage T)
      rwa [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card (α := alternatingGroup (Fin 5)),
        card_alternatingGroup] at this
    have hq : Nat.card (PSL2MatrixGroup F) ∣ Nat.card (SpecialLinearGroup (Fin 2) F) := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup
        (Subgroup.center (SpecialLinearGroup (Fin 2) F))
      exact ⟨_, by rw [this]⟩
    rw [CFSG.SL2MinimalFaithful.card_specialLinearGroup_fin_two, hF] at hq
    exact (Dvd.dvd.trans (by norm_num : 5 ∣ 60) h60).trans hq
  · right
    have hchar : (2 : F) ≠ 0 := by
      intro h0
      haveI := Fintype.ofFinite F
      obtain ⟨n, hn, hcard⟩ := FiniteField.card F (ringChar F)
      have hf : f ≠ 0 := by
        rintro rfl
        have := Fintype.one_lt_card (α := F)
        rw [← Nat.card_eq_fintype_card, hF] at this
        simp at this
      have hpr : p ∣ ringChar F := by
        have : p ∣ (ringChar F) ^ (n : ℕ) := by
          rw [← hcard, ← Nat.card_eq_fintype_card, hF]; exact dvd_pow_self p hf
        exact (Fact.out : p.Prime).dvd_of_dvd_pow this
      have h2 : ringChar F ∣ 2 := by
        rw [← CharP.cast_eq_zero_iff F (ringChar F) 2]; exact_mod_cast h0
      have : p ∣ 2 := hpr.trans h2
      exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 this)
    haveI : Finite T := inferInstance
    obtain ⟨hperf, hsimp⟩ := hT.1
    -- the map `T → A₅`
    let ρ : T →* alternatingGroup (Fin 5) :=
      e.toMonoidHom.comp ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) F))).subgroupMap T)
    have hρs : Function.Surjective ρ :=
      e.surjective.comp (MonoidHom.subgroupMap_surjective _ _)
    have hρk : ∀ t : T, ρ t = 1 ↔ (t : SpecialLinearGroup (Fin 2) F) ∈
        Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
      intro t
      show e _ = 1 ↔ _
      rw [MulEquiv.map_eq_one_iff, ← Subtype.coe_inj]
      exact QuotientGroup.eq_one_iff _
    have hkerc : ρ.ker ≤ Subgroup.center T := by
      intro t ht
      have h := (hρk t).1 ht
      rw [Subgroup.mem_center_iff] at h ⊢
      intro g
      exact Subtype.ext (h g.1)
    have hker2 : IsPGroup 2 ρ.ker := by
      intro x
      refine ⟨1, ?_⟩
      have h := (hρk x.1).1 x.2
      obtain ⟨r, hr, hrx⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h
      apply Subtype.ext
      apply Subtype.ext
      have h2 : ((x : ρ.ker) : SpecialLinearGroup (Fin 2) F) ^ 2 = 1 := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        rw [Matrix.SpecialLinearGroup.coe_pow, ← hrx, ← map_pow]
        simp only [Fintype.card_fin] at hr
        rw [hr]; simp
      simpa using h2
    have hno2 : ∀ I : Subgroup T, I.Normal → (∀ x : T, ∃ n : ℕ, x ^ 2 ^ n ∈ I) → I = ⊤ := by
      intro I hI hpow
      have hp2 : IsPGroup 2 (T ⧸ I) := by
        intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨n, hn⟩ := hpow x
        exact ⟨n, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hn⟩
      haveI : Group.IsPerfect T := by
        refine ⟨?_⟩
        apply Subgroup.map_injective T.subtype_injective
        have hm : Subgroup.map T.subtype ⊤ = T := by simp [← MonoidHom.range_eq_map]
        rw [commutator_def, Subgroup.map_commutator, hm]
        exact hperf
      haveI : Finite (T ⧸ I) := inferInstance
      have hnil : Group.IsNilpotent (T ⧸ I) := hp2.isNilpotent
      have hsub : Subsingleton (T ⧸ I) := by
        by_contra hns
        rw [not_subsingleton_iff_nontrivial] at hns
        exact Group.IsPerfect.not_isNilpotent (G := T ⧸ I) hnil
      rw [← Subgroup.index_eq_one, Subgroup.index, Nat.card_eq_one_iff_unique]
      exact ⟨inferInstance, ⟨1⟩⟩
    rcases CFSG.CGT.PushingUpLit.CGT6.alt5_cover_cases' ρ hρs hkerc hker2 hno2 with hinj | ⟨h, -⟩
    · exfalso
      let t' : alternatingGroup (Fin 5) :=
        ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
            Equiv.Perm.sign_swap (by decide)]
          rfl⟩
      have ht2 : t' * t' = 1 := by decide
      have ht1 : t' ≠ 1 := by decide
      obtain ⟨g, hg⟩ := hρs t'
      have hg2 : g * g = 1 := hinj (by rw [map_mul, map_one, hg, ht2])
      have hginv : (g : SpecialLinearGroup (Fin 2) F)⁻¹ = g := by
        rw [inv_eq_iff_mul_eq_one]; exact congrArg Subtype.val hg2
      rcases CFSG.Semidihedral.OddFieldSL2.eq_one_or_minusIdentity_of_inv_eq_self F hchar _ hginv
        with h1 | h1
      · apply ht1; rw [← hg, (Subtype.ext h1 : g = 1), map_one]
      · apply ht1; rw [← hg, (hρk g).2]
        rw [h1]; exact CFSG.Semidihedral.OddFieldSL2.minusIdentity_mem_center F
    · exact h

end NikolovSegal.MS.Forms.AbsIrr
