module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Split
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Pos
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Wire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaves

set_option maxSynthPendingDepth 3

/-!
# Nodes of the degree cluster P-deg (all proved; see `blueprint/B-Pdeg.md`)

Dimension/positivity facts (`F*`), book 6.4.8 (`N648*`), 6.4.10 (`N6410`), book 6.4.7 (`N647*`).
Standing hypotheses: `hX : NPVar X k f`, `dim X = d + 1`, `1 ≤ d`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

section Facts

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- (F1) There is a prime divisor. -/
theorem exists_codimOne (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) : Nonempty (CodimOne X) := by
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  obtain ⟨w, hw⟩ := DegFacts.exists_height (f := f) d hdX d (by omega)
  have h := DegFacts.height_add_coheight (f := f) d hdX w
  rw [hw] at h
  have h1 : coheight w = 1 := by
    have : coheight w + (d : ℕ∞) = 1 + (d : ℕ∞) := by
      rw [add_comm, h, add_comm]; push_cast; rfl
    exact (ENat.add_left_injective_of_ne_top (ENat.coe_ne_top d)) this
  exact ⟨⟨w, h1⟩⟩

/-- (F2) There are points of every height `≤ dim X`. -/
theorem exists_point_height (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (r : ℕ) (hr : r ≤ d + 1) : ∃ w : X, height w = r := by
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  exact DegFacts.exists_height (f := f) d hdX r hr

/-- (F3) Codimension-one points have height `d` (finite type over a field, irreducible). -/
theorem height_of_codimOne (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (x : CodimOne X) : height x.1 = d := by
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  exact DegFacts.height_codimOne (f := f) d hdX x.1 x.2

/-- (F4) `degree` of a prime divisor is the `cycleDegree` of its generic point. -/
theorem degree_eq_cycleDegree (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (x : CodimOne X) :
    degree k f d L x = cycleDegree k f L x.1 := by
  exact DegFacts.degree_eq_cycleDegree' hX d hdX L x

/-- (F5) Snapper/Kleiman positivity: an ample line bundle has positive degree on every
positive-dimensional closed integral subscheme. -/
theorem cycleDegree_pos (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (z : X) (hz : 1 ≤ height z) : 0 < cycleDegree k f L z := by
  exact DegFacts.cycleDegree_pos' hX L hL z

end Facts

section Pencil

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- **Book 6.4.8, numerical part** (uses 6.2.6, 6.4.3 (Kleiman, Hodge index), 6.4.4,
10.3.19–20, Gap G10).  For a complete compatible family `P` of non-composite algebraic t-pencils
with (all but finitely many) `ℚ`-Cartier fibres there is an invertible sheaf `L` such that every
member of `P` has `tDeg` proportional to `deg_L` on curves missing its base locus. -/
theorem exists_proportional_of_family (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (P : Set (Set (Set (CodimOne X))))
    (hcomp : IsCompatibleFamily P) (hcompl : IsCompleteFamily P)
    (hQ : ∀ 𝒟 ∈ P, IsQCartierPencilCof f 𝒟) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      ∀ 𝒟 ∈ P, ∀ B, IsTPencilWith 𝒟 B → ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ c : X, IsCurvePt c →
          Disjoint (closure {c}) B →
            (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞) := by
  obtain ⟨𝒟₀, h0P, B₀, hB₀, -⟩ := hcompl ∅
  obtain ⟨L₀, i₀, hnn₀, p₀, q₀, hp₀, hq₀, h₀⟩ :=
    P648.exists_invertible_tDeg hX d hdX 𝒟₀ (hQ _ h0P) B₀ hB₀
  refine ⟨L₀, i₀, fun 𝒟 hP B hB => ?_⟩
  obtain ⟨L, i, hnn, p, q, hp, hq, h⟩ := P648.exists_invertible_tDeg hX d hdX 𝒟 (hQ _ hP) B hB
  obtain ⟨a, b, ha, hb, hab⟩ := hcomp 𝒟₀ h0P 𝒟 hP
  -- integer relation off `B₀ ∪ B`
  have h1 : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) (B₀ ∪ B) →
      ((q * a * p₀ : ℕ) : ℤ) * cycleDegree k f L₀ c =
        ((q₀ * b * p : ℕ) : ℤ) * cycleDegree k f L c := by
    intro c hc hdis
    have hn := P648.nat_rel (tDeg 𝒟₀ c) (tDeg 𝒟 c) a b p₀ q₀ p q (cycleDegree k f L₀ c).toNat
      (cycleDegree k f L c).toNat (hab c hc B₀ B hB₀ hB hdis)
      (h₀ c hc (hdis.mono_right Set.subset_union_left))
      (h c hc (hdis.mono_right Set.subset_union_right))
    rw [← Int.toNat_of_nonneg (hnn₀ c hc (hdis.mono_right Set.subset_union_left)),
      ← Int.toNat_of_nonneg (hnn c hc (hdis.mono_right Set.subset_union_right))]
    exact_mod_cast hn
  have h2 := P648.degree_proportional_of_off_codimTwo hX d hd1 hdX L₀ L (q * a * p₀) (q₀ * b * p)
    (B₀ ∪ B) (P648.isCodimTwo_union hB₀.codimTwo hB.codimTwo) h1
  refine ⟨p * (q * a * p₀), (q₀ * b * p) * q, by positivity, by positivity, ?_⟩
  intro c hc hdis
  have e := h2 c hc
  have hn : (q * a * p₀) * (cycleDegree k f L₀ c).toNat =
      (q₀ * b * p) * (cycleDegree k f L c).toNat := by
    have hd := hnn c hc hdis
    have hd₀ : 0 ≤ cycleDegree k f L₀ c := by
      by_contra hneg
      have hpos : (0 : ℤ) < ((q * a * p₀ : ℕ) : ℤ) := by positivity
      have : ((q * a * p₀ : ℕ) : ℤ) * cycleDegree k f L₀ c < 0 := mul_neg_of_pos_of_neg hpos (not_le.mp hneg)
      have h3 : (0 : ℤ) ≤ ((q₀ * b * p : ℕ) : ℤ) * cycleDegree k f L c := by positivity
      linarith
    rw [← Int.toNat_of_nonneg hd₀, ← Int.toNat_of_nonneg hd] at e
    exact_mod_cast e
  exact P648.final_arith _ _ _ _ _ _ _ hn (h c hc hdis)

/-- **Book 6.4.8, ampleness** (Nakai–Moishezon + the ampleness of `P`). -/
theorem isAmple_of_proportional (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (P : Set (Set (Set (CodimOne X))))
    (hcomp : IsCompatibleFamily P) (hcompl : IsCompleteFamily P)
    (hQ : ∀ 𝒟 ∈ P, IsQCartierPencilCof f 𝒟) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLE : ∀ 𝒟 ∈ P, ∀ B, IsTPencilWith 𝒟 B → ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ c : X, IsCurvePt c →
          Disjoint (closure {c}) B →
            (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞)) :
    Scheme.Modules.IsAmple X L := by
  apply P648.isAmple_of_cycleDegree_pos hX L
  have key : ∀ n : ℕ, ∀ z : X, height z = ((n + 1 : ℕ) : ℕ∞) → 0 < cycleDegree k f L z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro z hz
    obtain ⟨𝒟, hP, B, hB, hGP⟩ := hcompl {z}
    have hGPz := hGP z (Finset.mem_singleton_self _)
    obtain ⟨p, q, hp, hq, hpq⟩ := hLE 𝒟 hP B hB
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc : IsCurvePt z := hz
      have h := hpq z hc (P648.disjoint_of_gp_curve hc hGPz)
      have ht := P648.one_le_tDeg hX 𝒟 B hB z hc hGPz
      by_contra hle
      have h0 : (cycleDegree k f L z).toNat = 0 := Int.toNat_of_nonpos (not_lt.mp hle)
      rw [h0, mul_zero, Nat.cast_zero] at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact hq.ne' (by exact_mod_cast h')
      · rw [h'] at ht; exact absurd ht (by simp)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hle := P648.height_le_of_dim hX d hdX z
      rw [hz] at hle
      have hrd : m + 1 + 1 ≤ d + 1 := by exact_mod_cast hle
      refine P648.cycleDegree_pos_step hX d hd1 hdX L 𝒟 (hQ _ hP) B hB p q hp hq hpq (m + 1 + 1)
        (by omega) hrd ?_ z hz hGPz
      intro w hw
      exact ih m (by omega) w (by simpa using hw)
  intro z hz
  have hle := P648.height_le_of_dim hX d hdX z
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top _) hle)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by
    rw [← hr] at hz; have : 1 ≤ r := by exact_mod_cast hz
    omega⟩
  exact key n z hr.symm

/-- **Book 6.4.10 (one induction step).**  `𝒟` is a `ℚ`-Cartier algebraic t-pencil with base locus
`B` whose `tDeg` is proportional to `deg_L`, `L` ample.  For `2 ≤ r ≤ d` there is `μ > 0` such that
for every `c > 0` and every `g` equal to `c · deg_L` on points of height `r - 1`, and every `z`
of height `r` in general position for `(𝒟, B)`:
`genmin_{D ∈ 𝒟} Σ_{w ∈ Z ∩ D} g w = c μ deg_L(Z)`.  (Includes: the components of `Z ∩ D` all have
height `r - 1`, `Z ∩ D` reduced for almost all `D`, and `D ≡ q L`.) -/
theorem liftDeg_cycleDegree (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpq : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
      (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞))
    (r : ℕ) (hr2 : 2 ≤ r) (hrd : r ≤ d) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (c : ℝ), 0 < c → ∀ g : X → ℝ,
      (∀ w, height w = ((r - 1 : ℕ) : ℕ∞) → g w = c * cycleDegree k f L w) →
      ∀ z : X, height z = r → InGeneralPosition 𝒟 B z →
        liftDeg 𝒟 g z = c * μ * cycleDegree k f L z :=
  Lift6410.liftDeg_cycleDegree_of_leaves hX d hdX L hL
    (fun z hz => cycleDegree_pos hX L hL z hz) 𝒟 hQ B hB p q hp hq hpq r hr2

end Pencil

section HP

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- **Book 6.4.7, compatibility** (6.2.6 + 6.4.3): for an ample divisor `H` there is an
invertible sheaf `L` (`= 𝒪(H)`) such that every `𝒟 ∈ HP f H` has `tDeg` proportional to
`deg_L` on curves missing its base locus. -/
theorem HP_proportional (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (H : Div X) (hH : IsAmpleDiv H) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      ∀ 𝒟 ∈ HP f H, ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ B, IsTPencilWith 𝒟 B →
        ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
          (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞) := by
  letI := functionFieldAlgebra f
  obtain ⟨S, E, m, hm, hE, hEq, ⟨Mo⟩⟩ := HP647.exists_veryAmple_for_HP hX H hH
  refine ⟨Mo.M, Mo.inv, fun 𝒟 h𝒟 => ?_⟩
  obtain ⟨F, h1, h2, h3, h4⟩ := h𝒟
  obtain ⟨p, q, hp, hq, hpq⟩ :=
    HP647.tDeg_cycleDegree_of_HP hX H E m hm hE S Mo.toSheafModel F h1 h2 (fun y hy => h4 y hy)
  refine ⟨p, q, hp, hq, fun B hB c hc hdisj => ?_⟩
  have hF : IsTPencilWith (pTPencil f F) (pBase f F) := isTPencilWith_pTPencil hX F h1
  have hBB : B = pBase f F := by
    rw [h3] at hB
    exact HP647.IsTPencilWith.base_unique (HP647.IsTPencilWith.infinite hX hF) hB hF
  subst hBB
  rw [h3]
  exact hpq c hc hdisj

/-- **Book 6.4.7, completeness** (general linear pencils in `|mH|`; Bertini 10.1.15/16 for
non-compositeness and general position). -/
theorem HP_complete (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (H : Div X) (hH : IsAmpleDiv H) :
    IsCompleteFamily (HP f H) := by
  letI := functionFieldAlgebra f
  intro Z
  obtain ⟨S, E, m, hm, hE, hEq, ⟨Mo⟩⟩ := HP647.exists_veryAmple_for_HP hX H hH
  obtain ⟨s, t, hst, hgp⟩ := HP647.exists_pair_general hX (by rw [hdX]; exact_mod_cast (by omega : 2 ≤ d + 1)) E Z ⟨S, ⟨Mo⟩⟩
  obtain ⟨hHP, hpen, hbase⟩ := HP647.pairPencil_mem_HP hX H E m hm hE hEq s t hst
  refine ⟨_, hHP, HP647.pairBase E s t, ?_, hgp⟩
  rw [← hbase]
  exact isTPencilWith_pTPencil hX _ hpen

/-- **Book 6.4.7, ampleness** (pencils in `|mH|`, `m ≫ 0`, spanned by sections vanishing at `p`). -/
theorem HP_ample (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (H : Div X) (hH : IsAmpleDiv H) :
    IsAmpleFamily (HP f H) := by
  letI := functionFieldAlgebra f
  intro p q hp hq hpq
  obtain ⟨E, m, hm, hE, hEq, s, t, hst, hpB, hqB⟩ := HP647.exists_pair_separating_family hX
    (by rw [hdX]; exact_mod_cast (by omega : 2 ≤ d + 1)) H hH p q hp hq hpq
  obtain ⟨hHP, hpen, hbase⟩ := HP647.pairPencil_mem_HP hX H E m hm hE hEq s t hst
  refine ⟨_, hHP, HP647.pairBase E s t, ?_, hpB, hqB⟩
  rw [← hbase]
  exact isTPencilWith_pTPencil hX _ hpen

end HP

end KLOS

end
