module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCocycleBound

@[expose] public section

/-!
# Multi-parameter Schreier cocycle certificates

The Proposition 7.3 calculation needs the same reflected linear algebra as
the low-index bounds, but some five-fold covers have two surviving mod-two
cohomology parameters.  This module generalizes the one-residual certificate
checker to a finite family of residual cocycles and converts such a
certificate into the sharp `p ^ r` cardinality bound.
-/

open Group

namespace Submission.Section7CocycleLinearMulti

open scoped BigOperators
open AbsoluteProfiniteRigidity.Section7Presentation
open Submission.BianchiPresentationGenerators
open Submission.Section7CocycleLinear
open Submission.Section7LowIndexCocycleBound
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SchreierCocycle

noncomputable section

universe u v

/-- Parameters are potentials on the finite orbit together with a finite
family of genuine cohomology parameters. -/
abbrev MultiParameter (n r : ℕ) := Fin n ⊕ Fin r

def multiParameterIndex (n : ℕ) {r : ℕ} : MultiParameter n r → ℕ
  | Sum.inl i => i.val
  | Sum.inr j => n + j.val

/-- Matrix whose first block consists of elementary coboundaries and whose
second block consists of the supplied residual cocycles. -/
def coboundaryMultiResidualMatrix {R : Type u} [CommRing R]
    {n r : ℕ} (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Fin r → Coordinate n → R) :
    Matrix (Coordinate n) (MultiParameter n r) R
  | (g, i), Sum.inl j => delta j (permutation g i) - delta j i
  | gi, Sum.inr k => residual k gi

theorem matrixApply_coboundaryMultiResidualMatrix
    {R : Type u} {V : Type v} [CommRing R]
    [AddCommGroup V] [Module R V] {n r : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Fin r → Coordinate n → R)
    (a : MultiParameter n r → V) (g : Generator) (i : Fin n) :
    matrixApply (coboundaryMultiResidualMatrix permutation residual) a (g, i) =
      a (Sum.inl (permutation g i)) - a (Sum.inl i) +
        ∑ k : Fin r, residual k (g, i) • a (Sum.inr k) := by
  classical
  simp [matrixApply, coboundaryMultiResidualMatrix, Fintype.sum_sum_type,
    delta, sub_smul, Finset.sum_sub_distrib]

/-- Balanced entry of the multi-parameter certificate identity. -/
def multiCertificateEntry (p : ℕ) {n r : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Fin r → Coordinate n → ZMod p)
    (extract : Matrix (MultiParameter n r) (Coordinate n) (ZMod p))
    (correct : Matrix (Coordinate n) (Fin 6 × Fin n) (ZMod p))
    (i j : Coordinate n) : ZMod p :=
  ((∑ k : Fin n,
      coboundaryMultiResidualMatrix permutation residual i (Sum.inl k) *
        extract (Sum.inl k) j) +
    ∑ k : Fin r,
      coboundaryMultiResidualMatrix permutation residual i (Sum.inr k) *
        extract (Sum.inr k) j) +
    ∑ s : Fin 6, ∑ k : Fin n,
      correct i (s, k) * relatorMatrix p permutation (s, k) j

/-- A finite exactness certificate with `r` residual directions. -/
def HasMultiCocycleCertificate (p : ℕ) {n r : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Fin r → Coordinate n → ZMod p) : Prop :=
  ∃ extract : Matrix (MultiParameter n r) (Coordinate n) (ZMod p),
    ∃ correct : Matrix (Coordinate n) (Fin 6 × Fin n) (ZMod p),
      ∀ i j,
        multiCertificateEntry p permutation residual extract correct i j =
          delta i j

theorem multiCertificateMatrix_eq_one {p n r : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Fin r → Coordinate n → ZMod p)
    (extract : Matrix (MultiParameter n r) (Coordinate n) (ZMod p))
    (correct : Matrix (Coordinate n) (Fin 6 × Fin n) (ZMod p))
    (hcertificate : ∀ i j,
      multiCertificateEntry p permutation residual extract correct i j =
        delta i j) :
    coboundaryMultiResidualMatrix permutation residual * extract +
      correct * relatorMatrix p permutation = 1 := by
  apply Matrix.ext
  intro i j
  simpa only [multiCertificateEntry, Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.one_apply, delta,
    add_assoc] using hcertificate i j

/-- Every solution of the relator equations is a coboundary plus the
recorded finite family of residual cocycles. -/
theorem decompose_of_multi_certificate
    {p n r : ℕ} {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Fin r → Coordinate n → ZMod p)
    (hcertificate : HasMultiCocycleCertificate p permutation residual)
    (c : Coordinate n → V)
    (hrelator : matrixApply (relatorMatrix p permutation) c = 0) :
    ∃ b : Fin n → V, ∃ a : Fin r → V,
      ∀ g i, c (g, i) =
        b (permutation g i) - b i +
          ∑ k : Fin r, residual k (g, i) • a k := by
  rcases hcertificate with ⟨extract, correct, hentries⟩
  have hcorrect :
      coboundaryMultiResidualMatrix permutation residual * extract +
        correct * relatorMatrix p permutation = 1 :=
    multiCertificateMatrix_eq_one permutation residual extract correct hentries
  obtain ⟨a, ha⟩ := exists_parameters_of_certificate
    (relatorMatrix p permutation)
    (coboundaryMultiResidualMatrix permutation residual)
    extract correct hcorrect c hrelator
  refine ⟨fun i => a (Sum.inl i), fun k => a (Sum.inr k), ?_⟩
  intro g i
  rw [ha]
  exact matrixApply_coboundaryMultiResidualMatrix
    permutation residual a g i

/-- Evaluate a vector of scalar coefficients at a family of elements of an
exponent-`p` commutative group. -/
def multiGeneratorEval {A : Type v} [CommGroup A] {p r : ℕ}
    [Module (ZMod p) (Additive A)] (a : Fin r → Additive A) :
    Multiplicative (Fin r → ZMod p) →* A where
  toFun v := (∑ k : Fin r, v.toAdd k • a k).toMul
  map_one' := by simp
  map_mul' x y := by
    apply Additive.ofMul.injective
    change (∑ k : Fin r, (x.toAdd k + y.toAdd k) • a k) =
      (∑ k : Fin r, x.toAdd k • a k) +
        ∑ k : Fin r, y.toAdd k • a k
    simp only [add_smul, Finset.sum_add_distrib]

/-- A multi-residual decomposition places the whole stabilizer image in the
range of `multiGeneratorEval`. -/
theorem schreier_range_le_multiGeneratorEval_of_decomposition
    {G : Type u} {T : Type*} {A : Type v}
    [Group G] [MulAction G T] [MulAction.IsPretransitive G T]
    [CommGroup A] {p n r : ℕ} [Module (ZMod p) (Additive A)]
    (o : T) (φ : T ≃ Fin n)
    (generator : Generator → G)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr (MulAction.toPermHom G T (generator g)) = permutation g)
    (hgenerator : Subgroup.closure (Set.range generator) = ⊤)
    (q : MulAction.stabilizer G o →* A)
    (residual : Fin r → Coordinate n → ZMod p)
    (b : Fin n → Additive A) (a : Fin r → Additive A)
    (hdecompose : ∀ g i,
      Additive.ofMul
          (q (schreierCocycle o (generator g) (φ.symm i))) =
        b (permutation g i) - b i +
          ∑ k : Fin r, residual k (g, i) • a k) :
    MonoidHom.range q ≤
      MonoidHom.range (multiGeneratorEval (p := p) a) := by
  let bm : T → A := fun t => (b (φ t)).toMul
  apply range_le_of_generator_cocycle_mod_subgroup
    o (Set.range generator) hgenerator q
      (multiGeneratorEval (p := p) a).range bm
  intro g hg t
  rcases hg with ⟨j, rfl⟩
  have hcoord : φ (generator j • t) = permutation j (φ t) := by
    have h := DFunLike.congr_fun (hpermutation j) (φ t)
    simpa [Equiv.permCongr_apply] using h
  refine ⟨Multiplicative.ofAdd (fun k => residual k (j, φ t)), ?_⟩
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_toMul]
  dsimp only [bm, multiGeneratorEval]
  simp only [ofMul_toMul, toAdd_ofAdd]
  have h := hdecompose j (φ t)
  simp only [φ.symm_apply_apply] at h
  rw [h, hcoord]
  abel

/-- End-to-end multi-residual certificate for a Schreier stabilizer. -/
theorem schreier_range_le_multiGeneratorEval_of_certificate
    {G : Type u} {T : Type*} {A : Type v}
    [Group G] [MulAction G T] [MulAction.IsPretransitive G T]
    [CommGroup A] {p n r : ℕ} [Module (ZMod p) (Additive A)]
    (o : T) (φ : T ≃ Fin n)
    (generator : Generator → G)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr (MulAction.toPermHom G T (generator g)) = permutation g)
    (hgenerator : Subgroup.closure (Set.range generator) = ⊤)
    (hrel : SatisfiesRelators
      (generator 0) (generator 1) (generator 2))
    (q : MulAction.stabilizer G o →* A)
    (residual : Fin r → Coordinate n → ZMod p)
    (hcertificate : HasMultiCocycleCertificate p permutation residual) :
    ∃ a : Fin r → Additive A,
      MonoidHom.range q ≤
        MonoidHom.range (multiGeneratorEval (p := p) a) := by
  let c : Coordinate n → Additive A := fun j => Additive.ofMul
    (q (schreierCocycle o (generator j.1) (φ.symm j.2)))
  have hc : matrixApply (relatorMatrix p permutation) c = 0 :=
    schreierCocycle_relatorMatrix_eq_zero o φ generator permutation
      hpermutation hrel q
  obtain ⟨b, a, hdecompose⟩ :=
    decompose_of_multi_certificate permutation residual hcertificate c hc
  exact ⟨a, schreier_range_le_multiGeneratorEval_of_decomposition
    o φ generator permutation hpermutation hgenerator q residual b a
      hdecompose⟩

/-- The multi-certificate controls every exponent-`p` commutative image of
the subgroup represented by the coset action. -/
theorem bianchi_subgroup_hom_range_le_multiGeneratorEval_of_certificate
    (H : Subgroup PSL3) {p n r : ℕ}
    (φ : (PSL3 ⧸ H) ≃ Fin n)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr
        (MulAction.toPermHom PSL3 (PSL3 ⧸ H) (bianchiGenerator g)) =
          permutation g)
    (residual : Fin r → Coordinate n → ZMod p)
    (hcertificate : HasMultiCocycleCertificate p permutation residual)
    {A : Type u} [CommGroup A] [Module (ZMod p) (Additive A)]
    (q : H →* A) :
    ∃ a : Fin r → Additive A,
      MonoidHom.range q ≤
        MonoidHom.range (multiGeneratorEval (p := p) a) := by
  let o : PSL3 ⧸ H := (↑(1 : PSL3) : PSL3 ⧸ H)
  let e := quotientStabilizerEquiv H
  let q' : MulAction.stabilizer PSL3 o →* A :=
    q.comp e.toMonoidHom
  have hgen : Subgroup.closure (Set.range bianchiGenerator) = ⊤ := by
    rw [range_bianchiGenerator]
    exact bianchi_generators
  obtain ⟨a, ha⟩ := schreier_range_le_multiGeneratorEval_of_certificate
    o φ bianchiGenerator permutation hpermutation hgen
      bianchi_relators q' residual hcertificate
  refine ⟨a, ?_⟩
  intro z hz
  rcases hz with ⟨h, rfl⟩
  let h' : MulAction.stabilizer PSL3 o := e.symm h
  have hh : q' h' ∈ MonoidHom.range q' := ⟨h', rfl⟩
  have hz := ha hh
  change q (e h') ∈
    MonoidHom.range (multiGeneratorEval (p := p) a) at hz
  rw [e.apply_symm_apply h] at hz
  exact hz

/-- A multi-certificate with `r` residual directions bounds the mod-`p`
abelianization by `p ^ r`. -/
theorem modPowerAbelianization_natCard_le_of_multi_coset_certificate
    (H : Subgroup PSL3) [Group.FG H] {p n r : ℕ} (hp : 2 ≤ p)
    (φ : (PSL3 ⧸ H) ≃ Fin n)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr
        (MulAction.toPermHom PSL3 (PSL3 ⧸ H) (bianchiGenerator g)) =
          permutation g)
    (residual : Fin r → Coordinate n → ZMod p)
    (hcertificate : HasMultiCocycleCertificate p permutation residual) :
    Nat.card (ModPowerAbelianization H p) ≤ p ^ r := by
  have hp0 : p ≠ 0 := by omega
  letI : NeZero p := ⟨hp0⟩
  letI : Finite (ModPowerAbelianization H p) :=
    modPowerAbelianization_finite H hp0
  let q : H →* ModPowerAbelianization H p :=
    (QuotientGroup.mk'
      (powMonoidHom p : Abelianization H →* Abelianization H).range).comp
        Abelianization.of
  have hq : Function.Surjective q :=
    QuotientGroup.mk'_surjective _ |>.comp QuotientGroup.mk_surjective
  letI : Module (ZMod p) (Additive (ModPowerAbelianization H p)) :=
    additiveZModModuleOfPowEqOne p
      (modPowerAbelianization_pow_eq_one H p)
  obtain ⟨a, ha⟩ :=
    bianchi_subgroup_hom_range_le_multiGeneratorEval_of_certificate
      H φ permutation hpermutation residual hcertificate q
  have heval : Function.Surjective
      (multiGeneratorEval (p := p) a) := by
    intro z
    obtain ⟨h, rfl⟩ := hq z
    rcases ha ⟨h, rfl⟩ with ⟨v, hv⟩
    exact ⟨v, hv⟩
  calc
    Nat.card (ModPowerAbelianization H p) ≤
        Nat.card (Multiplicative (Fin r → ZMod p)) :=
      Nat.card_le_card_of_surjective
        (multiGeneratorEval (p := p) a) heval
    _ = Nat.card (Fin r → ZMod p) :=
      Nat.card_congr Multiplicative.ofAdd
    _ = Nat.card (ZMod p) ^ Nat.card (Fin r) := Nat.card_fun
    _ = p ^ r := by rw [Nat.card_zmod, Nat.card_fin]

end

end Submission.Section7CocycleLinearMulti
