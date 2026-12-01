module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineNonab
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineRLocal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EnginePLocal

/-!
# The bounded-dimension engine for the Mann–Shalev count

`S` finite non-abelian simple with a faithful representation `ρ : S → GL_N(K)` over a finite
field `K` of characteristic `p`, such that a subgroup of index `≤ 6` of `Aut S` acts by
`ρ`-semilinear maps (`LinearModel`), and every proper subgroup of `S` has index `≥ m` with
`|K| ≤ m ^ e`.  Then for every almost simple `A` with socle `≅ S`, `#Fam S t ≤ t ^ C` with
`C = C(c, N, e)` (`c` = generators of simple groups).  See `BLUEPRINT-MSLie.md`.

Proof: for `M ∈ Fam S t`, `K₀ = M ∩ S ≠ 1` (`inf_ne_bot`), `L` minimal normal in `M`, `L ≤ K₀`.
* `L` non-abelian `≅ T^k`: `k ≤ N` (an elementary abelian `r`-subgroup of rank `k`, `r ∣ |T|`,
  `r ≠ p`, `card_le_pow_of_exponent`), so `L` is `c N`-generated: `≤ |S|^{cN}` members
  (`card_fam_gen_le`);
* `L` elementary abelian `r`-group, `r ≠ p`: rank `≤ N`: `≤ |S|^N`;
* `L` a `p`-group: `W` = fixed space of `L` on the first layer of the `ρ(S)`-socle series on
  which `L` acts non-trivially; `M ∩ Γ`-elements map `W` to itself (semilinearity), so
  `X = ⋂_{m ∈ M} m Stab_S(W) m⁻¹` (≤ 6 conjugates) is `M`-invariant with `K₀ ≤ X < S`:
  `≤ |K|^{N²} · |A|^6` members.
Finally `|A| ≤ |Aut S| ≤ |S|^c`, `|S| ≤ |K|^{N²} ≤ m^{e N²} ≤ t^{e N²}`.
-/

@[expose] public section

namespace NikolovSegal.MS.LieC

open NikolovSegal.RelComm

universe u

open NikolovSegal.MS.ONS in
/-- **Engine.**  Assembly of (a)–(e): `#Fam ≤ |S|^{cN} + |S|^N + |K|^{N²}|S|^{6c}` with
`|S| ≤ |K|^{N²}` (`ρ` injective) `≤ m^{eN²} ≤ t^{eN²}` (`t ≥ m`); `F N e := e N² (cN + N + 6c + 1) + 2`.
  Uniform in `S`, `K`: the exponent depends only on `c`, `N`, `e`. -/
theorem classBoundT_of_linearModel (hgen : NikolovSegal.BoundedGenSimple.{u})
    (hO : NikolovSegal.OutDerivedBound.{u}) :
    ∃ F : ℕ → ℕ → ℕ, ∀ (N e : ℕ) (S : Type u) [Group S] [Finite S], IsSimpleGroup S →
      ¬ IsMulCommutative S → ∀ (K : Type) [Field K] [Fintype K], LinearModel S N K →
      ∀ m : ℕ, 2 ≤ m → (∀ H : Subgroup S, H ≠ ⊤ → m ≤ H.index) → Fintype.card K ≤ m ^ e →
      ClassBoundT (F N e) S := by
  classical
  obtain ⟨c, hc⟩ := hgen
  obtain ⟨ℓ, hℓ⟩ := hO
  refine ⟨fun N e => e * (N * N) * (c * N + N + 6 * c + 1) + 2, ?_⟩
  intro N e S _ _ hSs hSn K _ _ D m hm hmin hK A _ _ S' hS he t
  obtain ⟨e'⟩ := he
  have hsol : ∃ l : ℕ, derivedSeries A l ≤ S' := ⟨ℓ, hℓ A S' hS.1 hS.2.1 hS.2.2.1 hS.2.2.2⟩
  have hc' : ∀ (T : Type u) [Group T] [Finite T], IsSimpleGroup T → ¬ IsMulCommutative T →
      ∃ x : Fin c → T, Subgroup.closure (Set.range x) = ⊤ := fun T _ _ h1 h2 => hc T h1 h2
  refine ⟨Fam S' t, ?_, fun M hM => ⟨M, hM, 1, by ext x; simp⟩⟩
  by_cases hne : (Fam S' t).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  obtain ⟨M0, hM0⟩ := hne
  -- t ≥ m
  have htm : m ≤ t := by
    obtain ⟨hMc, hMS, hMt⟩ := hM0
    have h1 : M0 ⊓ S' ≠ S' := by
      intro h
      have : S' ≤ M0 := inf_eq_right.mp h
      rw [sup_eq_left.mpr this] at hMS
      exact hMc.1 hMS
    have h2 : (M0.subgroupOf S').map e'.toMonoidHom ≠ ⊤ := by
      intro h
      apply h1
      have : M0.subgroupOf S' = ⊤ := by
        have := congrArg (Subgroup.comap e'.toMonoidHom) h
        rwa [Subgroup.comap_map_eq_self_of_injective e'.injective, Subgroup.comap_top] at this
      rw [Subgroup.subgroupOf_eq_top] at this
      exact inf_eq_right.mpr this
    have h3 := hmin _ h2
    rw [Subgroup.index_map_of_bijective e'.bijective] at h3
    have h5 : M0.relIndex ⊤ ≠ 0 := by
      rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite
    have h4 : M0.relIndex S' ≤ M0.index :=
      (Subgroup.relIndex_le_of_le_right le_top h5).trans_eq (Subgroup.relIndex_top_right _)
    exact h3.trans (h4.trans hMt.le)
  have ht1 : 1 ≤ t := by omega
  have ht2 : 2 ≤ t := by omega
  -- size bounds
  set P := e * (N * N) with hP
  have hKt : Fintype.card K ≤ t ^ e :=
    hK.trans (Nat.pow_le_pow_left htm e)
  have hKN : Fintype.card K ^ (N * N) ≤ t ^ P := by
    calc _ ≤ (t ^ e) ^ (N * N) := Nat.pow_le_pow_left hKt _
      _ = t ^ P := (pow_mul _ _ _).symm
  have hSK : Nat.card S' ≤ Fintype.card K ^ (N * N) := by
    have hinj : Function.Injective (fun s : S => ((D.ρ s : GL (Fin N) K) :
        Matrix (Fin N) (Fin N) K)) :=
      Units.val_injective.comp D.inj
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_congr e'.toEquiv]
    refine this.trans (le_of_eq ?_)
    simp [Nat.card_eq_fintype_card, Matrix, Fintype.card_pi, Finset.prod_const, pow_mul]
  have hs : Nat.card S' ≤ t ^ P := hSK.trans hKN
  obtain ⟨x, hx⟩ := hc' S' hS.2.1 hS.2.2.1
  have hA : Nat.card A ≤ t ^ (P * c) :=
    (card_le_of_isASSocle hS x hx).trans (by
      calc _ ≤ (t ^ P) ^ c := Nat.pow_le_pow_left hs c
        _ = _ := (pow_mul _ _ _).symm)
  have b1 := card_fam_nonab_le D e' hS hc' t
  have b2 := card_fam_rlocal_le D e' hS t
  have b3 := card_fam_plocal_le D e' hS t
  set A1 := {M : Subgroup A | M ∈ Fam S' t ∧ ∃ L : Subgroup A, IsMinNormalIn L M ∧ L ≤ S' ∧
      ¬ IsMulCommutative L} with hA1
  set A2 := {M : Subgroup A | M ∈ Fam S' t ∧ ∃ L : Subgroup A, IsMinNormalIn L M ∧ L ≤ S' ∧
      IsMulCommutative L ∧ ∃ r : ℕ, r.Prime ∧ r ≠ ringChar K ∧ ∀ x ∈ L, x ^ r = 1} with hA2
  set A3 := {M : Subgroup A | M ∈ Fam S' t ∧ ∃ L : Subgroup A, IsMinNormalIn L M ∧ L ≤ S' ∧
      IsPGroup (ringChar K) L} with hA3
  have hsub : Fam S' t ⊆ A1 ∪ A2 ∪ A3 := by
    intro M hM
    obtain ⟨L, hL, hLS, h⟩ := exists_minNormal_of_mem_fam hS hsol hM
    rcases h with h | ⟨hcm, r, hr, hexp⟩
    · exact Or.inl (Or.inl ⟨hM, L, hL, hLS, h⟩)
    · by_cases hrK : r = ringChar K
      · refine Or.inr ⟨hM, L, hL, hLS, fun g => ⟨1, ?_⟩⟩
        apply Subtype.ext
        have := hexp g.1 g.2
        simpa [hrK] using this
      · exact Or.inl (Or.inr ⟨hM, L, hL, hLS, hcm, r, hr, hrK, hexp⟩)
  have hfin : (A1 ∪ A2 ∪ A3).Finite := Set.toFinite _
  have hcard : Nat.card (Fam S' t) ≤ Nat.card A1 + Nat.card A2 + Nat.card A3 := by
    simp only [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub hfin).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  have e1 : Nat.card A1 ≤ t ^ (P * (c * N)) :=
    b1.trans (by
      calc _ ≤ (t ^ P) ^ (c * N) := Nat.pow_le_pow_left hs _
        _ = _ := (pow_mul _ _ _).symm)
  have e2 : Nat.card A2 ≤ t ^ (P * N) :=
    b2.trans (by
      calc _ ≤ (t ^ P) ^ N := Nat.pow_le_pow_left hs _
        _ = _ := (pow_mul _ _ _).symm)
  have e3 : Nat.card A3 ≤ t ^ (P + P * c * 6) :=
    b3.trans (by
      calc _ ≤ t ^ P * (t ^ (P * c)) ^ 6 :=
            Nat.mul_le_mul hKN (Nat.pow_le_pow_left hA 6)
        _ = _ := by rw [← pow_mul, ← pow_add])
  set X := P * (c * N + N + 6 * c + 1) with hX
  have f1 : t ^ (P * (c * N)) ≤ t ^ X := Nat.pow_le_pow_right ht1 (by rw [hX]; nlinarith)
  have f2 : t ^ (P * N) ≤ t ^ X := Nat.pow_le_pow_right ht1 (by rw [hX]; nlinarith)
  have f3 : t ^ (P + P * c * 6) ≤ t ^ X := Nat.pow_le_pow_right ht1 (by rw [hX]; nlinarith)
  have h3 : 3 * t ^ X ≤ t ^ (X + 2) := by
    rw [pow_add]
    have : 3 ≤ t ^ 2 := by nlinarith
    exact Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ this
  calc Nat.card (Fam S' t) ≤ _ := hcard
    _ ≤ 3 * t ^ X := by omega
    _ ≤ _ := h3

end NikolovSegal.MS.LieC
