module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Group

/-!
# Fixed-point-freeness on an abelian layer (abstract group theory)

`A = ⨆ i ∈ I, X i` and `N ≤ A` with `[A, A] ≤ N`, `A` normalising `N`.  If `g` normalises every
`X i` and `N`, and every generator is `[g, y]` modulo `N` for some `y` in the same `X i`, then
`y ↦ [g, y]` is a surjective, hence (finiteness) injective, endomorphism of `A / N`: `g` has no
fixed point on `A / N` other than `1`.
-/

public section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Layer

variable {G : Type*} [Group G]

/-- elements normalising `N` whose commutator with `b` lies in `N` -/
def commSub (N : Subgroup G) (b : G) : Subgroup G where
  carrier := {a | a ∈ (Subgroup.normalizer (N : Set G)) ∧ a * b * a⁻¹ * b⁻¹ ∈ N}
  mul_mem' := by
    rintro a a' ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨(Subgroup.normalizer (N : Set G)).mul_mem ha hb, ?_⟩
    have e : a * a' * b * (a * a')⁻¹ * b⁻¹ =
        a * (a' * b * a'⁻¹ * b⁻¹) * a⁻¹ * (a * b * a⁻¹ * b⁻¹) := by group
    rw [e]
    exact N.mul_mem ((Subgroup.mem_normalizer_iff.1 ha _).1 hb') ha'
  one_mem' := ⟨(Subgroup.normalizer (N : Set G)).one_mem, by simp⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨(Subgroup.normalizer (N : Set G)).inv_mem ha, ?_⟩
    have e : a⁻¹ * b * a⁻¹⁻¹ * b⁻¹ = a⁻¹ * (a * b * a⁻¹ * b⁻¹)⁻¹ * a⁻¹⁻¹ := by group
    rw [e]
    exact (Subgroup.mem_normalizer_iff.1 ((Subgroup.normalizer (N : Set G)).inv_mem ha) _).1 (N.inv_mem ha')

theorem comm_symm {N : Subgroup G} {a b : G} (h : a * b * a⁻¹ * b⁻¹ ∈ N) :
    b * a * b⁻¹ * a⁻¹ ∈ N := by
  have e : b * a * b⁻¹ * a⁻¹ = (a * b * a⁻¹ * b⁻¹)⁻¹ := by group
  rw [e]; exact N.inv_mem h

variable {ι : Type*} (X : ι → Subgroup G) (I : Set ι) (N : Subgroup G)

theorem mem_biSup {i : ι} (hi : i ∈ I) {x : G} (hx : x ∈ X i) : x ∈ ⨆ i ∈ I, X i :=
  (le_iSup₂ (f := fun i (_ : i ∈ I) => X i) i hi) hx

theorem le_normalizer (hnorm : ∀ i ∈ I, ∀ x ∈ X i, ∀ n ∈ N, x * n * x⁻¹ ∈ N) :
    (⨆ i ∈ I, X i) ≤ (Subgroup.normalizer (N : Set G)) := by
  refine iSup₂_le fun i hi x hx => Subgroup.mem_normalizer_iff.2 fun n => ⟨hnorm i hi x hx n, ?_⟩
  intro h
  have := hnorm i hi x⁻¹ ((X i).inv_mem hx) _ h
  simpa [mul_assoc] using this

theorem comm_mem (hnorm : ∀ i ∈ I, ∀ x ∈ X i, ∀ n ∈ N, x * n * x⁻¹ ∈ N)
    (hcomm : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X i, ∀ x' ∈ X j, x * x' * x⁻¹ * x'⁻¹ ∈ N) :
    ∀ a ∈ ⨆ i ∈ I, X i, ∀ b ∈ ⨆ i ∈ I, X i, a * b * a⁻¹ * b⁻¹ ∈ N := by
  have hN := le_normalizer X I N hnorm
  -- every generator commutes modulo `N` with every element of `A`
  have h1 : ∀ i ∈ I, ∀ x ∈ X i, (⨆ i ∈ I, X i) ≤ commSub N x := fun i hi x hx =>
    iSup₂_le fun j hj x' hx' => ⟨hN (mem_biSup X I hj hx'), hcomm j hj i hi x' hx' x hx⟩
  intro a ha b hb
  have h2 : (⨆ i ∈ I, X i) ≤ commSub N b := iSup₂_le fun i hi x hx =>
    ⟨hN (mem_biSup X I hi hx), comm_symm (h1 i hi x hx hb).2⟩
  exact (h2 ha).2

/-- **Layer lemma.** -/
theorem layer_fpf [Finite G] (g : G) (hNA : N ≤ ⨆ i ∈ I, X i)
    (hnorm : ∀ i ∈ I, ∀ x ∈ X i, ∀ n ∈ N, x * n * x⁻¹ ∈ N)
    (hcomm : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X i, ∀ x' ∈ X j, x * x' * x⁻¹ * x'⁻¹ ∈ N)
    (hgX : ∀ i ∈ I, ∀ x ∈ X i, g * x * g⁻¹ ∈ X i) (hgN : ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hsurj : ∀ i ∈ I, ∀ x ∈ X i, x ∈ N ∨ ∃ y ∈ X i, (g * y * g⁻¹ * y⁻¹)⁻¹ * x ∈ N) :
    ∀ y ∈ ⨆ i ∈ I, X i, g * y * g⁻¹ * y⁻¹ ∈ N → y ∈ N := by
  set A := ⨆ i ∈ I, X i with hA
  have hcA := comm_mem X I N hnorm hcomm
  have hgA : ∀ y ∈ A, g * y * g⁻¹ ∈ A := by
    have : A ≤ A.comap (MulAut.conj g).toMonoidHom := iSup₂_le fun i hi x hx =>
      mem_biSup X I hi (hgX i hi x hx)
    exact fun y hy => this hy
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
      · refine ⟨⟨y, mem_biSup X I hi hy⟩, ?_⟩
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

/-- the filtration of a weighted family of subgroups: generated by the members of weight `≥ m` -/
@[expose] def Fil (R : Set ι) (w : ι → ℤ) (m : ℤ) : Subgroup G := ⨆ β ∈ {β | β ∈ R ∧ m ≤ w β}, X β

theorem mem_Fil (R : Set ι) (w : ι → ℤ) {m : ℤ} {β : ι} (hβ : β ∈ R) (hm : m ≤ w β) {x : G}
    (hx : x ∈ X β) : x ∈ Fil X R w m :=
  mem_biSup X {β | β ∈ R ∧ m ≤ w β} (i := β) ⟨hβ, hm⟩ hx

theorem Fil_mono (R : Set ι) (w : ι → ℤ) {m m' : ℤ} (h : m ≤ m') : Fil X R w m' ≤ Fil X R w m :=
  iSup₂_le fun _ hβ _ hx => mem_Fil X R w hβ.1 (h.trans hβ.2) hx

/-- **Graded layer lemma.**  A family `X β` (`β ∈ R`) with weights `w β`, commutators of weight
`≥ 1` members landing in weight `≥ w α + w γ`, and `g` normalising every member and acting
nontrivially ("surjectively modulo the next layer") on weight `k`: then `g` has no fixed points on
`Fil k / Fil (k+1)`. -/
theorem graded_layer [Finite G] (R : Set ι) (w : ι → ℤ) (k : ℤ) (hk : 1 ≤ k)
    (hcomm : ∀ α ∈ R, ∀ γ ∈ R, 1 ≤ w α → 1 ≤ w γ → ∀ x ∈ X α, ∀ y ∈ X γ,
      x * y * x⁻¹ * y⁻¹ ∈ Fil X R w (w α + w γ))
    (g : G) (hgX : ∀ α ∈ R, 1 ≤ w α → ∀ x ∈ X α, g * x * g⁻¹ ∈ X α)
    (hsurj : ∀ α ∈ R, w α = k → ∀ x ∈ X α, ∃ y ∈ X α,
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
  have hgF : ∀ m, 1 ≤ m → ∀ n ∈ Fil X R w m, g * n * g⁻¹ ∈ Fil X R w m := by
    intro m hm
    have : Fil X R w m ≤ (Fil X R w m).comap (MulAut.conj g).toMonoidHom :=
      iSup₂_le fun γ hγ n hn => by
        have hγ2 := hγ.2
        exact mem_Fil X R w hγ.1 hγ2 (hgX γ hγ.1 (by omega) n hn)
    exact fun n hn => this hn
  refine layer_fpf X {β | β ∈ R ∧ k ≤ w β} (Fil X R w (k + 1)) g (Fil_mono X R w (by omega))
    (fun α hα x hx => hconj (k + 1) (by omega) α hα.1 hα.2 x hx)
    (fun α hα γ hγ x hx y hy => by
      have := hα.2; have := hγ.2
      exact Fil_mono X R w (by omega) (hcomm α hα.1 γ hγ.1 (by omega) (by omega) x hx y hy))
    (fun α hα x hx => by have := hα.2; exact hgX α hα.1 (by omega) x hx)
    (hgF (k + 1) (by omega)) ?_
  intro α hα x hx
  have hα2 := hα.2
  rcases lt_or_eq_of_le hα2 with hlt | heq
  · exact Or.inl (mem_Fil X R w hα.1 (by omega) hx)
  · exact Or.inr (hsurj α hα.1 heq.symm x hx)

/-- fixed modulo a `c`-stable `H` is inherited by powers of `c` -/
theorem pow_comm_mem {H : Subgroup G} {c y : G} (hc : ∀ n ∈ H, c * n * c⁻¹ ∈ H)
    (h : c * y * c⁻¹ * y⁻¹ ∈ H) (n : ℕ) : c ^ n * y * (c ^ n)⁻¹ * y⁻¹ ∈ H := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : c ^ (n + 1) * y * (c ^ (n + 1))⁻¹ * y⁻¹ =
        c * (c ^ n * y * (c ^ n)⁻¹ * y⁻¹) * c⁻¹ * (c * y * c⁻¹ * y⁻¹) := by
      rw [pow_succ']; group
    rw [e]
    exact H.mul_mem (hc _ ih) h

/-- `z b` with `b` of order dividing `M` commuting with `z`: `(z b)^M = z^M` -/
theorem mul_pow_of_pow_eq_one {z b : G} (hzb : z * b = b * z) {M : ℕ} (hb : b ^ M = 1) :
    (z * b) ^ M = z ^ M := by
  rw [(Commute.mul_pow hzb M), hb, mul_one]

end CFSG.LeanEval.Ore.TrialityD4Core.Layer
