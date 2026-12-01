module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.DivisorLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.SimTransport

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The topological queries `Q3`, `Q4` for L-num (book 8.8.5, 8.7.11, 8.9.7–8.9.8)

`TopQueries r Q3 Q4` packages transport by a homeomorphism and the interpretation clauses;
`exists_topQueries` is proved from the L-link interface (`Linkage/Link/Main.lean`) and the L-sim
transport theorem `sim_transport` (which provides `SaPreserved`).  The queries are defined on
arbitrary schemes by `Link.Q3`/`Link.Q4` for the relation `saOf` and the ambient dimension.

(B-recon note: the interpretation clauses carry the hypotheses `¬ closure {a} ⊆ closure {D.1}`,
which the only user, `degEqAt_iff_npred`, has available from `NPred`.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

/-- **Queries Q3, Q4 (book 8.8.5, 8.7.11, 8.9.7–8.9.8), as topological predicates `Q3 a h`,
`Q4 Z₁ Z₂`** defined on arbitrary schemes (using the topology and the `~sa` relation only), with
(T) transport by `φ`, and (I) on an `NPVar` with `A = closure {a}` an `H`-isci and ample prime `D`
with `A ∩ D` in the regular locus: `Q3 a D` iff `A ∩ D` is reduced, and (for reduced
intersections with two ample primes) `Q4` iff the two intersections are isomorphic `k`-schemes.
The interpretation clauses are where connectedness of `A` (10.2.3) enters. -/
structure TopQueries (r : ℕ) (Q3 : ∀ Z : Scheme.{u}, Z → Z → Prop)
    (Q4 : ∀ Z : Scheme.{u}, Set Z → Set Z → Prop) : Prop where
  transport : ∀ {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)}
    {g : Y ⟶ Spec (.of l)} (_ : NPVar X k f) (_ : NPVar Y l g) [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsProper f] [IsProper g]
    (_ : Admissible r k l) (d : ℕ) (_ : r + 1 ≤ d)
    (_ : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y),
    (∀ a h : X, Q3 X a h ↔ Q3 Y (φ a) (φ h)) ∧
    (∀ Z₁ Z₂ : Set X, Q4 X Z₁ Z₂ ↔ Q4 Y (φ '' Z₁) (φ '' Z₂))
  interp3 : ∀ {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} (_ : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]
    (_ : AdmissibleAt r k) (d : ℕ) (_ : r + 1 ≤ d)
    (_ : topologicalKrullDim X = (d + 1 : ℕ)) (H D : CodimOne X)
    (_ : IsAmpleDiv (primeDiv H)) (a : X) (_ : IsHIsci d H a) (_ : IsAmpleDiv (primeDiv D))
    (_ : ¬ closure {a} ⊆ closure {D.1})
    (_ : ∀ x ∈ closure {a} ∩ closure {D.1}, IsRegPt x),
    Q3 X a D.1 ↔ IsReducedInter a D.1
  interp4 : ∀ {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} (_ : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]
    (_ : AdmissibleAt r k) (d : ℕ) (_ : r + 1 ≤ d)
    (_ : topologicalKrullDim X = (d + 1 : ℕ)) (H D₁ D₂ : CodimOne X)
    (_ : IsAmpleDiv (primeDiv H)) (a : X) (_ : IsHIsci d H a)
    (_ : IsAmpleDiv (primeDiv D₁)) (_ : IsAmpleDiv (primeDiv D₂))
    (_ : ¬ closure {a} ⊆ closure {D₁.1}) (_ : ¬ closure {a} ⊆ closure {D₂.1})
    (_ : ∀ x ∈ closure {a} ∩ (closure {D₁.1} ∪ closure {D₂.1}), IsRegPt x)
    (_ : IsReducedInter a D₁.1) (_ : IsReducedInter a D₂.1),
    Q4 X (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1}) ↔
      KIsoPts f (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1})

/-! ### Proof of `exists_topQueries` -/

namespace TopQ

/-- The ambient dimension as a natural number (`0` for infinite-dimensional schemes). -/
def nOf (Z : Scheme.{u}) : ℕ := ((topologicalKrullDim Z).unbotD 0).toNat

theorem nOf_of_dim {Z : Scheme.{u}} {n : ℕ} (h : topologicalKrullDim Z = (n : ℕ)) : nOf Z = n := by
  simp [nOf, h]

/-- `Q3` on arbitrary schemes: `Link.Q3` for the true relation `~sa`. -/
def Q3' (r : ℕ) (Z : Scheme.{u}) (a h : Z) : Prop :=
  ∃ (_ : IsIntegral Z) (_ : IsLocallyNoetherian Z) (hh : coheight h = 1),
    Link.Q3 (Link.saOf Z) (nOf Z) r (closure {a}) ⟨h, hh⟩

/-- `Q4` on arbitrary schemes: `Link.Q4` for the true relation `~sa`. -/
def Q4' (r : ℕ) (Z : Scheme.{u}) (Z₁ Z₂ : Set Z) : Prop :=
  ∃ (_ : IsIntegral Z) (_ : IsLocallyNoetherian Z), Link.Q4 (Link.saOf Z) (nOf Z) r Z₁ Z₂

theorem q3'_iff {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] (r : ℕ) (a h : Z) :
    Q3' r Z a h ↔ ∃ hh : coheight h = 1, Link.Q3 (Link.saOf Z) (nOf Z) r (closure {a}) ⟨h, hh⟩ :=
  ⟨fun ⟨_, _, hh, hq⟩ => ⟨hh, hq⟩, fun ⟨hh, hq⟩ => ⟨‹_›, ‹_›, hh, hq⟩⟩

theorem q4'_iff {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] (r : ℕ) (Z₁ Z₂ : Set Z) :
    Q4' r Z Z₁ Z₂ ↔ Link.Q4 (Link.saOf Z) (nOf Z) r Z₁ Z₂ :=
  ⟨fun ⟨_, _, hq⟩ => hq, fun hq => ⟨‹_›, ‹_›, hq⟩⟩

theorem image_closure_singleton {X Y : Scheme.{u}} (φ : X ≃ₜ Y) (a : X) :
    φ '' closure {a} = closure {φ a} := by
  rw [φ.image_closure, Set.image_singleton]

/-- `SaPreserved` for `saOf`, from L-sim's `sim_transport`. -/
theorem saPreserved {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)}
    {g : Y ⟶ Spec (.of l)} (hX : NPVar X k f) (hY : NPVar Y l g) [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsProper f] [IsProper g] (d : ℕ)
    (hd : 2 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) :
    Link.SaPreserved φ (Link.saOf X) (Link.saOf Y) :=
  fun x y => (sim_transport hX hY d hd hdX φ x y).2

theorem q3'_map {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)}
    {g : Y ⟶ Spec (.of l)} (hX : NPVar X k f) (hY : NPVar Y l g) [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsProper f] [IsProper g] (r d : ℕ)
    (hd : 2 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) (a h : X) :
    Q3' r X a h ↔ Q3' r Y (φ a) (φ h) := by
  have hdY : topologicalKrullDim Y = (d + 1 : ℕ) := by
    rw [← topologicalKrullDim_eq_of_homeomorph φ]; exact hdX
  have hsa := saPreserved hX hY d hd hdX φ
  have hc : coheight (φ h) = coheight h := coheight_orderIso (homeoOrderIso φ) h
  rw [q3'_iff, q3'_iff, nOf_of_dim hdX, nOf_of_dim hdY]
  constructor
  · rintro ⟨hh, hq⟩
    have := (Link.q3_map hsa (d + 1) r (closure {a}) ⟨h, hh⟩).1 hq
    rw [image_closure_singleton] at this
    exact ⟨hc.trans hh, this⟩
  · rintro ⟨hh, hq⟩
    have hh' : coheight h = 1 := hc.symm.trans hh
    refine ⟨hh', (Link.q3_map hsa (d + 1) r (closure {a}) ⟨h, hh'⟩).2 ?_⟩
    rw [image_closure_singleton]
    exact hq

theorem q4'_map {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)}
    {g : Y ⟶ Spec (.of l)} (hX : NPVar X k f) (hY : NPVar Y l g) [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsProper f] [IsProper g] (r d : ℕ)
    (hd : 2 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) (Z₁ Z₂ : Set X) :
    Q4' r X Z₁ Z₂ ↔ Q4' r Y (φ '' Z₁) (φ '' Z₂) := by
  have hdY : topologicalKrullDim Y = (d + 1 : ℕ) := by
    rw [← topologicalKrullDim_eq_of_homeomorph φ]; exact hdX
  have hsa := saPreserved hX hY d hd hdX φ
  rw [q4'_iff, q4'_iff, nOf_of_dim hdX, nOf_of_dim hdY]
  exact Link.q4_map hsa (d + 1) r Z₁ Z₂

open TopologicalSpace in
theorem redIdeal_closure_singleton {X : Scheme.{u}} (a : X) :
    Link.redIdeal (closure {a}) = Stacks.Chow.integralComponentAt a := by
  unfold Link.redIdeal Stacks.Chow.integralComponentAt
  refine congrArg Scheme.IdealSheafData.vanishingIdeal (Closeds.ext ?_)
  exact closure_closure

theorem isReducedInter_iff {X : Scheme.{u}} (a h : X) :
    IsReducedInter a h ↔ IsReduced (Link.interSch (closure {a}) (closure {h})) := by
  have key : ∀ I J I' J' : X.IdealSheafData, I = I' → J = J' →
      (IsReduced (Limits.pullback I.subschemeι J.subschemeι) ↔
        IsReduced (Limits.pullback I'.subschemeι J'.subschemeι)) := by
    rintro _ _ _ _ rfl rfl; exact Iff.rfl
  exact (key _ _ _ _ (redIdeal_closure_singleton a) (redIdeal_closure_singleton h)).symm

theorem dim_closure_of_height {X : Scheme.{u}} {a : X} (ha : height a = 1) :
    topologicalKrullDim (closure ({a} : Set X)) = ((1 : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_closure_singleton_eq_height, ha]; rfl

theorem hr_of {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] (hX : NPVar X k f) {r d : ℕ} (hadm : AdmissibleAt r k)
    (hrd : r + 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ)) : Link.Hr X k f (d + 1) r :=
  ⟨hX, hdX, hadm, by omega⟩

theorem geomConn_closure {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] {r d : ℕ} (hr : Link.Hr X k f (d + 1) r) {H : CodimOne X}
    {a : X} (ha : IsHIsci d H a) : Link.GeomConn f (closure {a}) := by
  obtain ⟨hh, s, hs, hcl⟩ := ha
  exact Link.lisci_geomConnected hr (r' := 1) one_pos H (closure {a})
    ⟨isClosed_closure, isIrreducible_singleton.closure, dim_closure_of_height hh, s, hs, hcl⟩

theorem interp3' (r : ℕ) {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]
    (hadm : AdmissibleAt r k) (d : ℕ) (hrd : r + 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (H D : CodimOne X)
    (_ : IsAmpleDiv (primeDiv H)) (a : X) (ha : IsHIsci d H a) (hD : IsAmpleDiv (primeDiv D))
    (hnc : ¬ closure {a} ⊆ closure {D.1})
    (hreg : ∀ x ∈ closure {a} ∩ closure {D.1}, IsRegPt x) :
    Q3' r X a D.1 ↔ IsReducedInter a D.1 := by
  haveI := hX.charZero
  have hr := hr_of hX hadm hrd hdX
  have hD' : Link.saOf X D D := ⟨hD, hD, 1, 1, one_ne_zero, one_ne_zero, LinEquiv.refl _⟩
  have hCc := geomConn_closure hr ha
  rw [q3'_iff, nOf_of_dim hdX, isReducedInter_iff]
  have := Link.q3_iff_reduced hr D hD' (closure {a})
    ⟨isClosed_closure, isIrreducible_singleton.closure⟩ (dim_closure_of_height ha.1) hCc
    hnc (fun x hx => hreg x hx)
  exact ⟨fun ⟨_, hq⟩ => this.1 hq, fun hred => ⟨D.2, this.2 hred⟩⟩

/-- Points of a curve `closure {a}` (`height a = 1`) other than `a` are closed. -/
theorem isClosed_of_mem_inter {X : Scheme.{u}} {a h x : X} (ha : height a = 1)
    (hnc : ¬ closure {a} ⊆ closure {h}) (hx : x ∈ closure {a} ∩ closure {h}) :
    IsClosed ({x} : Set X) := by
  letI : PartialOrder X := Scheme.specializationPartialOrder X
  have hxa : x ≠ a := by
    rintro rfl
    exact hnc (closure_minimal (Set.singleton_subset_iff.2 hx.2) isClosed_closure)
  have hle : x ≤ a := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.2 hx.1)
  have hlt : x < a := lt_of_le_of_ne hle hxa
  have := Order.height_strictMono hlt
    (lt_of_le_of_lt (Order.height_mono hle) (by rw [ha]; exact ENat.one_lt_top))
  rw [ha] at this
  have h0 : height x = 0 := by
    rcases ENat.lt_one_iff_eq_zero.1 this with h; exact h
  exact (isMin_iff_isClosed_singleton x).mp (Order.height_eq_zero.mp h0)

theorem interp4' (r : ℕ) {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]
    (hadm : AdmissibleAt r k) (d : ℕ) (hrd : r + 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {H : CodimOne X} (D₁ D₂ : CodimOne X) (a : X) (ha : IsHIsci d H a)
    (hnc₁ : ¬ closure {a} ⊆ closure {D₁.1}) (hnc₂ : ¬ closure {a} ⊆ closure {D₂.1})
    (hreg : ∀ x ∈ closure {a} ∩ (closure {D₁.1} ∪ closure {D₂.1}), IsRegPt x) :
    Q4' r X (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1}) ↔
      KIsoPts f (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1}) := by
  haveI := hX.charZero
  have hr := hr_of hX hadm hrd hdX
  rw [q4'_iff, nOf_of_dim hdX]
  rw [Link.q4_iff_residueIso hr]
  · exact Iff.rfl
  · exact fun x hx => ⟨isClosed_of_mem_inter ha.1 hnc₁ hx, hreg x ⟨hx.1, Or.inl hx.2⟩⟩
  · exact fun x hx => ⟨isClosed_of_mem_inter ha.1 hnc₂ hx, hreg x ⟨hx.1, Or.inr hx.2⟩⟩

end TopQ

/-- **Owner: L-link** (8.8.5, 8.7.11 and their transport): proved from `Link.q3_map`, `Link.q4_map`,
`Link.q3_iff_reduced`, `Link.q4_iff_residueIso` and `sim_transport`. -/
theorem exists_topQueries (r : ℕ) :
    ∃ (Q3 : ∀ Z : Scheme.{u}, Z → Z → Prop) (Q4 : ∀ Z : Scheme.{u}, Set Z → Set Z → Prop),
      TopQueries r Q3 Q4 :=
  ⟨TopQ.Q3' r, TopQ.Q4' r, {
    transport := by
      intro X Y k l _ _ f g hX hY _ _ _ _ _ _ hadm d hrd hdX φ
      have hd2 : 2 ≤ d := by have := hadm.one_le; omega
      exact ⟨fun a h => TopQ.q3'_map hX hY r d hd2 hdX φ a h,
        fun Z₁ Z₂ => TopQ.q4'_map hX hY r d hd2 hdX φ Z₁ Z₂⟩
    interp3 := by
      intro X k _ f hX _ _ _ hadm d hrd hdX H D hH a ha hD hnc hreg
      exact TopQ.interp3' r hX hadm d hrd hdX H D hH a ha hD hnc hreg
    interp4 := by
      intro X k _ f hX _ _ _ hadm d hrd hdX H D₁ D₂ hH a ha hD₁ hD₂ hnc₁ hnc₂ hreg hr₁ hr₂
      exact TopQ.interp4' r hX hadm d hrd hdX D₁ D₂ a ha hnc₁ hnc₂ hreg }⟩

end KLOS

end
