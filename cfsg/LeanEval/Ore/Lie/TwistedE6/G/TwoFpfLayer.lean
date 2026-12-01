module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwDatum

/-!
# Layer lemma with layer-wide witnesses (T2-F)

Variant of `Layer.layer_fpf` / `Layer.graded_layer` / `Datum.datum_layer` where `g` need not normalise
each root group: it only normalises the filtration, and the witness `y` with `[g, y] ≡ x` for a
root element `x` of weight `k` is taken in the whole layer `Fil k` (not in the same root group).
-/

public section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Layer

variable {G : Type*} [Group G]
variable {ι : Type*} (X : ι → Subgroup G) (I : Set ι) (N : Subgroup G)

/-- **Layer lemma, layer-wide witnesses.** `g` normalises `A` (not each `X i`) and the witnesses `y`
of `hsurj` lie in `A`. -/
theorem layer_fpf' [Finite G] (g : G) (hNA : N ≤ ⨆ i ∈ I, X i)
    (hnorm : ∀ i ∈ I, ∀ x ∈ X i, ∀ n ∈ N, x * n * x⁻¹ ∈ N)
    (hcomm : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X i, ∀ x' ∈ X j, x * x' * x⁻¹ * x'⁻¹ ∈ N)
    (hgA : ∀ y ∈ ⨆ i ∈ I, X i, g * y * g⁻¹ ∈ ⨆ i ∈ I, X i) (hgN : ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hsurj : ∀ i ∈ I, ∀ x ∈ X i, x ∈ N ∨ ∃ y ∈ ⨆ i ∈ I, X i, (g * y * g⁻¹ * y⁻¹)⁻¹ * x ∈ N) :
    ∀ y ∈ ⨆ i ∈ I, X i, g * y * g⁻¹ * y⁻¹ ∈ N → y ∈ N := by
  set A := ⨆ i ∈ I, X i with hA
  have hcA := comm_mem X I N hnorm hcomm
  let B : Subgroup A := N.subgroupOf A
  have hNn := le_normalizer X I N hnorm
  haveI : B.Normal := ⟨fun n hn a => Subgroup.mem_subgroupOf.2 (by
    have := (Subgroup.mem_normalizer_iff.1 (hNn a.2) n).1 (Subgroup.mem_subgroupOf.1 hn)
    simpa using this)⟩
  have hmk : ∀ a b : A, (a : G)⁻¹ * b ∈ N → (QuotientGroup.mk a : A ⧸ B) = QuotientGroup.mk b :=
    fun a b h => QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa using h))
  let d : A → A := fun y => ⟨g * y * g⁻¹ * (y : G)⁻¹, A.mul_mem (hgA _ y.2) (A.inv_mem y.2)⟩
  let D : A →* A ⧸ B :=
    { toFun := fun y => QuotientGroup.mk (d y)
      map_one' := by
        change (QuotientGroup.mk (d 1) : A ⧸ B) = QuotientGroup.mk 1
        congr 1; ext; simp [d]
      map_mul' := fun y y' => by
        change (QuotientGroup.mk (d (y * y')) : A ⧸ B) = QuotientGroup.mk (d y * d y')
        refine hmk _ _ ?_
        have hc : (g * (y' : G) * g⁻¹ * (y' : G)⁻¹)⁻¹ ∈ A :=
          A.inv_mem (A.mul_mem (hgA _ y'.2) (A.inv_mem y'.2))
        have e : ((d (y * y') : A) : G)⁻¹ * ((d y * d y' : A) : G) =
            (y : G) * (g * (y' : G) * g⁻¹ * (y' : G)⁻¹)⁻¹ * (y : G)⁻¹ *
              (g * (y' : G) * g⁻¹ * (y' : G)⁻¹)⁻¹⁻¹ := by
          simp only [d, Subgroup.coe_mul]; group
        rw [e]
        exact hcA _ y.2 _ hc }
  have hB : B ≤ D.ker := by
    intro y hy
    rw [MonoidHom.mem_ker]
    change (QuotientGroup.mk (d y) : A ⧸ B) = QuotientGroup.mk 1
    refine hmk _ _ ?_
    have hy : (y : G) ∈ N := Subgroup.mem_subgroupOf.1 hy
    have : g * (y : G) * g⁻¹ ∈ N := hgN _ hy
    simp only [d, OneMemClass.coe_one, mul_one]
    exact N.inv_mem (N.mul_mem this (N.inv_mem hy))
  let δ : A ⧸ B →* A ⧸ B := QuotientGroup.lift B D hB
  have hsurjD : Function.Surjective D := by
    let S : Subgroup A := D.range.comap (QuotientGroup.mk' B)
    have hS : A ≤ S.map A.subtype := iSup₂_le fun i hi x hx => by
      have hxA : x ∈ A := mem_biSup X I hi hx
      refine ⟨⟨x, hxA⟩, ?_, rfl⟩
      change (QuotientGroup.mk ⟨x, hxA⟩ : A ⧸ B) ∈ D.range
      rcases hsurj i hi x hx with hxN | ⟨y, hy, hyx⟩
      · have : (QuotientGroup.mk ⟨x, hxA⟩ : A ⧸ B) = 1 :=
          (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hxN)
        rw [this]; exact D.range.one_mem
      · refine ⟨⟨y, hy⟩, ?_⟩
        change (QuotientGroup.mk (d _) : A ⧸ B) = _
        exact hmk _ _ hyx
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨s, hs, hsa⟩ := hS a.2
    have : s = a := Subtype.ext hsa
    subst this
    exact hs
  have hδs : Function.Surjective δ := fun q => by
    obtain ⟨a, rfl⟩ := hsurjD q
    exact ⟨QuotientGroup.mk a, rfl⟩
  haveI : Finite (A ⧸ B) := Finite.of_surjective _ (QuotientGroup.mk_surjective (s := B))
  have hδi : Function.Injective δ := Finite.injective_iff_surjective.2 hδs
  intro y hy hyN
  have h1 : δ (QuotientGroup.mk ⟨y, hy⟩) = δ 1 := by
    rw [map_one]
    change (QuotientGroup.mk (d ⟨y, hy⟩) : A ⧸ B) = 1
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hyN)
  exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 (hδi h1))

/-- **Graded layer lemma.**  A family `X β` (`β ∈ R`) with weights `w β`, commutators of weight
`≥ 1` members landing in weight `≥ w α + w γ`, and `g` normalising every member and acting
nontrivially ("surjectively modulo the next layer") on weight `k`: then `g` has no fixed points on
`Fil k / Fil (k+1)`. -/
theorem graded_layer' [Finite G] (R : Set ι) (w : ι → ℤ) (k : ℤ) (hk : 1 ≤ k)
    (hcomm : ∀ α ∈ R, ∀ γ ∈ R, 1 ≤ w α → 1 ≤ w γ → ∀ x ∈ X α, ∀ y ∈ X γ,
      x * y * x⁻¹ * y⁻¹ ∈ Fil X R w (w α + w γ))
    (g : G) (hgF : ∀ m, 1 ≤ m → ∀ n ∈ Fil X R w m, g * n * g⁻¹ ∈ Fil X R w m)
    (hsurj : ∀ α ∈ R, w α = k → ∀ x ∈ X α, ∃ y ∈ Fil X R w k,
      (g * y * g⁻¹ * y⁻¹)⁻¹ * x ∈ Fil X R w (k + 1)) :
    ∀ y ∈ Fil X R w k, g * y * g⁻¹ * y⁻¹ ∈ Fil X R w (k + 1) → y ∈ Fil X R w (k + 1) := by
  have hconj : ∀ m, 1 ≤ m → ∀ α ∈ R, k ≤ w α → ∀ x ∈ X α, ∀ n ∈ Fil X R w m,
      x * n * x⁻¹ ∈ Fil X R w m := by
    intro m hm α hα hkα x hx
    have : Fil X R w m ≤ (Fil X R w m).comap (MulAut.conj x).toMonoidHom :=
      iSup₂_le fun γ hγ n hn => by
        change x * n * x⁻¹ ∈ Fil X R w m
        have hγ2 := hγ.2
        have e : x * n * x⁻¹ = (x * n * x⁻¹ * n⁻¹) * n := by group
        rw [e]
        exact (Fil X R w m).mul_mem (Fil_mono X R w (by omega)
          (hcomm α hα γ hγ.1 (by omega) (by omega) x hx n hn)) (mem_Fil X R w hγ.1 hγ2 hn)
    exact fun n hn => this hn
  refine layer_fpf' X {β | β ∈ R ∧ k ≤ w β} (Fil X R w (k + 1)) g (Fil_mono X R w (by omega))
    (fun α hα x hx => hconj (k + 1) (by omega) α hα.1 hα.2 x hx)
    (fun α hα γ hγ x hx y hy => by
      have := hα.2; have := hγ.2
      exact Fil_mono X R w (by omega) (hcomm α hα.1 γ hγ.1 (by omega) (by omega) x hx y hy))
    (hgF k hk) (hgF (k + 1) (by omega)) ?_
  intro α hα x hx
  have hα2 := hα.2
  rcases lt_or_eq_of_le hα2 with hlt | heq
  · exact Or.inl (mem_Fil X R w hα.1 (by omega) hx)
  · exact Or.inr (hsurj α hα.1 heq.symm x hx)


end CFSG.LeanEval.Ore.TrialityD4Core.Layer

namespace CFSG.LeanEval.Ore.TrialityD4Core.Datum

open CFSG.LieType.Universal

variable {G : Type*} [Group G] (D : UniversalRootDatum G) (w : (Fin D.rank → ℤ) →+ ℤ)

/-- **Layer lemma for a root datum, layer-wide witnesses.** -/
theorem datum_layer' [Finite G]
    (hcomm : ∀ α ∈ D.roots, ∀ γ ∈ D.roots, 1 ≤ w α → 1 ≤ w γ → ∀ x ∈ D.rootGroup α,
      ∀ y ∈ D.rootGroup γ, x * y * x⁻¹ * y⁻¹ ∈ RFil D w (w α + w γ))
    (k : ℤ) (hk : 1 ≤ k) (g : G)
    (hgF : ∀ m, 1 ≤ m → ∀ n ∈ RFil D w m, g * n * g⁻¹ ∈ RFil D w m)
    (hsurj : ∀ α ∈ D.roots, w α = k → ∀ x ∈ D.rootGroup α, ∃ y ∈ RFil D w k,
      (g * y * g⁻¹ * y⁻¹)⁻¹ * x ∈ RFil D w (k + 1)) :
    ∀ y ∈ RFil D w k, g * y * g⁻¹ * y⁻¹ ∈ RFil D w (k + 1) → y ∈ RFil D w (k + 1) :=
  Layer.graded_layer' D.rootGroup D.roots w k hk hcomm g hgF hsurj

end CFSG.LeanEval.Ore.TrialityD4Core.Datum
