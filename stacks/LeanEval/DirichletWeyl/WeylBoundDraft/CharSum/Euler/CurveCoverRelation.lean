module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.CurveCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.Assembly

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `χ` of the Kummer covers `t^D = w^{b₀}(w-1)^{b₁}(xw-1)^{b₂}` of the fibre curve (CS-E Steps A + C,
curve)

Curve transposition of `Euler/CoverRelationChi.lean` and of `Assembly.cover_relation`.
`exists_chi_cover_curve`: for `ℓ^β c ∣ p - 1`, the covers `Y = {t^{ℓ^β c} = U_b}` and
`W = {s^c = U_b}` of `C° = 𝔸¹_{𝔽_{p^N}} ∖ {0,1,1/x}` have `χ(Y) = ℓ^β χ(W)` and these are the total
multiplicities of their point counts.  `curve_cover_relation_aux` is the resulting relation
`∑_{k<D} E(cs^k) = q^β ∑_{k<c} E((cs^{q^β})^k)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology DirichletWeylBound.CharSum
  DirichletWeylBound.CharSum.Kummer.Cover DirichletWeylBound.CharSum.Assembly

namespace DirichletWeylBound.CharSum

/-- Point count of the Kummer cover over the `n`-th extension, in terms of `curveCount`. -/
theorem pointCountOfDegree_curveKummer {p : ℕ} [Fact p.Prime] {N : ℕ} (hN : N ≠ 0)
    (x : GaloisField p N) (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n))
    (D : ℕ) [NeZero D] (b : Fin 3 → ℕ) (n : ℕ) [NeZero n] :
    haveI : Fintype (GaloisField p N) := Fintype.ofFinite _
    pointCountOfDegree (Spec.map (CommRingCat.ofHom
      (algebraMap (GaloisField p N) (KRing D (curveUnit x b))))) n =
      curveCount (N * n) (φ n NeZero.one_le x) D b := by
  have : Fintype (GaloisField p N) := Fintype.ofFinite _
  have : Fact (ringChar (GaloisField p N)).Prime := ⟨by
    rw [ringChar.eq (GaloisField p N) p]; exact Fact.out⟩
  unfold pointCountOfDegree pointCount
  rw [Nat.card_congr (fieldValuedPointsSpecEquiv (GaloisField p N) _ (KRing D (curveUnit x b)))]
  refine natCard_algHom_curveUnit hN (NeZero.ne n) x (φ n NeZero.one_le) D b ?_
  rw [Nat.card_congr Equiv.ulift, FiniteField.natCard_extension, GaloisField.card p N hN, ← pow_mul]

/-- **`χ` of the Kummer covers of the fibre curve** (curve version of `exists_chi_cover`). -/
theorem exists_chi_cover_curve (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    (β c : ℕ) [NeZero c] {N : ℕ} (hN : 1 ≤ N) (x : GaloisField p N) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n))
    (hDk : ℓ ^ β * c ∣ p - 1) (b : Fin 3 → ℕ)
    (hb : ∀ ℓ' : ℕ, ℓ'.Prime → ℓ' ∣ ℓ ^ β * c → ¬ ∀ i, ℓ' ∣ b i) :
    ∃ χY χW : ℤ, χY = (ℓ ^ β : ℤ) * χW ∧
      (∀ {κ : Type} [Fintype κ] (cc a : κ → ℂ), (∀ z, a z ≠ 0) →
        (∀ (n : ℕ) (hn : 1 ≤ n), (curveCount (N * n) (φ n hn x) (ℓ ^ β * c) b : ℂ) = ∑ z, cc z
          * a z ^ n) →
        ∑ z, cc z = χY) ∧
      (∀ {κ : Type} [Fintype κ] (cc a : κ → ℂ), (∀ z, a z ≠ 0) →
        (∀ (n : ℕ) (hn : 1 ≤ n), (curveCount (N * n) (φ n hn x) c b : ℂ) = ∑ z, cc z * a z ^ n) →
        ∑ z, cc z = χW) := by
  classical
  have hN0 : N ≠ 0 := by omega
  let : Fintype (GaloisField p N) := Fintype.ofFinite _
  set A := famRing x with hA
  set m := ℓ ^ β with hm
  set D := m * c with hD
  set U := curveUnit x b with hU
  have : NeZero m := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have : NeZero D := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne c)⟩
  have hcardk : Fintype.card (GaloisField p N) = p ^ N := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p N hN0
  have hDk' : D ∣ Fintype.card (GaloisField p N) - 1 := by
    rw [hcardk]; exact hDk.trans (by simpa using Nat.sub_dvd_pow_sub_pow p 1 N)
  have hcD : c ∣ Fintype.card (GaloisField p N) - 1 := (Dvd.intro_left m rfl).trans hDk'
  have hmD : m ∣ Fintype.card (GaloisField p N) - 1 := (Dvd.intro c rfl).trans hDk'
  have hDu : IsUnit (D : A) := isUnit_natCast_of_dvd (k := GaloisField p N) hDk'
  have hcu : IsUnit (c : A) := isUnit_natCast_of_dvd (k := GaloisField p N) hcD
  let Z : Scheme.{0} := Spec (.of (KRing D U))
  let W : Scheme.{0} := Spec (.of (KRing c U))
  let B : BigEtaleSite.{0} := BigEtaleSite.ofSet {Z, W}
  have : Algebra.FiniteType (GaloisField p N) A := finiteType_famRing (GaloisField p N) x
  have : Algebra.FiniteType (GaloisField p N) (KRing D U) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : Algebra.FiniteType (GaloisField p N) (KRing c U) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : IsNoetherianRing (KRing D U) := Algebra.FiniteType.isNoetherianRing (GaloisField p N) _
  have : IsNoetherianRing (KRing c U) := Algebra.FiniteType.isNoetherianRing (GaloisField p N) _
  have hZB : B.Contains Z := BigEtaleSite.contains_ofSet {Z, W} (by simp)
  have hWB : B.Contains W := BigEtaleSite.contains_ofSet {Z, W} (by simp)
  let Zo : B.Scheme := ⟨Z, hZB⟩
  let Wo : B.Scheme := ⟨W, hWB⟩
  have : IsNoetherian Zo.1 := by change IsNoetherian (Spec (.of (KRing D U))); infer_instance
  have : IsNoetherian Wo.1 := by change IsNoetherian (Spec (.of (KRing c U))); infer_instance
  let fZ : Zo.1 ⟶ Spec (.of (GaloisField p N)) := Spec.map
    (CommRingCat.ofHom (algebraMap (GaloisField p N) (KRing D U)))
  let fW : Wo.1 ⟶ Spec (.of (GaloisField p N)) := Spec.map
    (CommRingCat.ofHom (algebraMap (GaloisField p N) (KRing c U)))
  have : LocallyOfFiniteType fZ := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have : LocallyOfFiniteType fW := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have : QuasiCompact fZ := inferInstanceAs (QuasiCompact (Spec.map _))
  have : QuasiCompact fW := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsSeparated fZ := inferInstanceAs (IsSeparated (Spec.map _))
  have : IsSeparated fW := inferInstanceAs (IsSeparated (Spec.map _))
  let jZ : CompactificationOf (Over.mk fZ) := Classical.choice IsCofiltered.nonempty
  let jW : CompactificationOf (Over.mk fW) := Classical.choice IsCofiltered.nonempty
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot (D := m) (GaloisField p N) hmD
  have hUp : ∀ ℓ' : ℕ, ℓ'.Prime → ℓ' ∣ D → ∀ v : FractionRing A,
      v ^ ℓ' ≠ algebraMap A _ (U : A) := fun ℓ' hℓ' hd v =>
    not_pow_curveUnit x hx0 hx1 ℓ' hℓ' b (hb ℓ' hℓ' hd) v
  have hDm : m * c = D := rfl
  have hetale := etale_powSpec (U := U) hDm hDu hcu
  have : IsFinite (powSpec (U := U) hDm) := by
    rw [powSpec, IsFinite.SpecMap_iff]
    let := powAlgebra (U := U) hDm
    have := isScalarTower_pow (U := U) hDm
    have : Module.Finite (KRing c U) (KRing D U) := Module.Finite.of_restrictScalars_finite A _ _
    exact RingHom.finite_algebraMap.2 this
  let G := galoisCovering (U := U) hDm hξ hDk' hUp hDu hcu
  have : ConnectedSpace G.cover.left
    := by have := G.irreducibleSpace; exact IrreducibleSpace.connectedSpace _
  have : IsFinite G.cover.hom := inferInstanceAs (IsFinite (powSpec (U := U) hDm))
  have : IsDomain (KRing D U) := isDomain_kummer hDk' hUp
  have : IsReduced Zo.1 := by
    change IsReduced (Spec (.of (KRing D U))); infer_instance
  let e : Zo.1 ≅ G.cover.left := Iso.refl _
  have he : fZ = e.hom ≫ G.cover.hom ≫ fW := by
    change _ = 𝟙 _ ≫ powSpec (U := U) hDm ≫ _
    have h : CommRingCat.ofHom (algebraMap (GaloisField p N) (KRing D U)) =
        CommRingCat.ofHom (algebraMap (GaloisField p N) (KRing c U)) ≫
          CommRingCat.ofHom (powHom (U := U) hDm).toRingHom := by
      ext y
      change algebraMap (GaloisField p N) (KRing D U) y = powHom (U := U) hDm
        (algebraMap (GaloisField p N) (KRing c U) y)
      rw [IsScalarTower.algebraMap_apply (GaloisField p N) A (KRing c U), AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply]
    rw [Category.id_comp, powSpec, ← Spec.map_comp]
    exact congrArg Spec.map h
  let kbar := AlgebraicClosure (GaloisField p N)
  have hH : IsPGroup ℓ (Multiplicative (ZMod m)) := by
    refine IsPGroup.of_card (n := β) ?_
    simp [hm]
  have hmul := chi_mul_of_qGroupCover B ℓ kbar p N hcardk Wo Zo fW jW fZ jZ G e he hH
    (fun n => powExact_etaleLevel_constantSystem B Wo ℓ n)
    (fun n => isPerfect_levelComplex_constantSystem B Wo ℓ fW jW kbar p N hcardk hℓp n)
    (fun n => powExact_etaleLevel_constantSystem B Zo ℓ n)
    (fun n => isPerfect_levelComplex_constantSystem B Zo ℓ fZ jZ kbar p N hcardk hℓp n)
    (fun n => hasFiniteLength_constantSheaf_residue B ℓ kbar Wo fW jW n)
  obtain ⟨ι⟩ := Padic.nonempty_ringHom_complex ℓ
  refine ⟨eulerChar B Zo ℓ fZ jZ kbar (LAdicSheaf.constantSystem B Zo ℓ),
    eulerChar B Wo ℓ fW jW kbar (LAdicSheaf.constantSystem B Wo ℓ), ?_, ?_, ?_⟩
  · rw [hmul]
    congr 1
    simp [hm]
  · intro κ _ cc a ha h
    have := chi_eq_totalMult_pointCount B Zo ℓ fZ jZ kbar p N hcardk hℓp ι cc a ha (fun n hn => by
      rw [pointCountOfDegree_curveKummer hN0 x φ D b n]
      exact h n (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)))
    rw [this]; rfl
  · intro κ _ cc a ha h
    have := chi_eq_totalMult_pointCount B Wo ℓ fW jW kbar p N hcardk hℓp ι cc a ha (fun n hn => by
      rw [pointCountOfDegree_curveKummer hN0 x φ c b n]
      exact h n (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)))
    rw [this]; rfl

section Glue

open Finset

variable {p : ℕ} [Fact p.Prime]

theorem tuple3_pow_card_sub_one (cs : Fin 3 → MulChar (ZMod p) ℂ) : cs ^ (p - 1) = 1 := by
  funext i
  ext a
  rw [Pi.pow_apply, MulChar.pow_apply_coe, Pi.one_apply, MulChar.one_apply_coe]
  exact mulChar_apply_pow_card_sub_one _ a.ne_zero

/-- A triple of characters is `(ε^{(p-1)/D · bᵢ})ᵢ` for `D = orderOf cs`. -/
theorem exists_exponents3 (cs : Fin 3 → MulChar (ZMod p) ℂ) (ε : MulChar (ZMod p) ℂ)
    (hε : orderOf ε = p - 1) :
    orderOf cs ∣ p - 1 ∧ ∃ b : Fin 3 → ℕ, cs = fun i => ε ^ ((p - 1) / orderOf cs * b i) := by
  have hε' : orderOf ε = Fintype.card (ZMod p) - 1 := by simpa using hε
  choose j hj using fun i => exists_pow_eq_of_orderOf (ZMod p) ε hε' (cs i)
  have hεp : ε ^ (p - 1) = 1 := hε ▸ pow_orderOf_eq_one ε
  have h1 : cs ^ (p - 1) = 1 := tuple3_pow_card_sub_one cs
  have hdvd : orderOf cs ∣ p - 1 := orderOf_dvd_of_pow_eq_one h1
  refine ⟨hdvd, ?_⟩
  obtain ⟨m', hm'⟩ := hdvd
  set D := orderOf cs with hD
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0] at hm'
      have : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
      omega
    · exact h0
  have hdiv : (p - 1) / D = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hDpos
  have h2 : ∀ i, m' ∣ j i := by
    intro i
    have h3 : cs ^ D = 1 := pow_orderOf_eq_one cs
    have h4 : (cs i) ^ D = 1 := by simpa using congrFun h3 i
    rw [← hj i, ← pow_mul] at h4
    have := orderOf_dvd_of_pow_eq_one h4
    rw [hε, hm', mul_comm (j i) D] at this
    exact Nat.dvd_of_mul_dvd_mul_left hDpos this
  choose b hb using h2
  refine ⟨b, funext fun i => ?_⟩
  rw [hdiv, ← hb i, hj i]

/-- **Cover relation (curve)** (Steps A + C): for sums `S cs n = ∑_w ∏ᵢ (csᵢ)_{Nn}(fᵢ(w))` over the
fibre curve with total multiplicities `E cs`, `∑_{k<D} E(cs^k) = q^β ∑_{k<c} E((cs^{q^β})^k)`. -/
theorem curve_cover_relation_aux (_hp : p ≠ 2) {N : ℕ} (hN : 1 ≤ N) (x : GaloisField p N)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n))
    (S : (Fin 3 → MulChar (ZMod p) ℂ) → ℕ → ℂ)
    (hS : ∀ cs n (hn : 1 ≤ n), S cs n = ∑ w : GaloisField p (N * n),
      ∏ i, Assembly.liftChar (cs i) (N * n) (![w, w - 1, φ n hn x * w - 1] i))
    (E : (Fin 3 → MulChar (ZMod p) ℂ) → ℂ) (hE : ∀ cs, HasTotalMult (S cs) (E cs))
    (cs : Fin 3 → MulChar (ZMod p) ℂ)
    (hD : 1 < orderOf cs) (q : ℕ) (hq : q.Prime) (hqD : q ∣ orderOf cs) (β c : ℕ)
    (hDc : orderOf cs = q ^ β * c) (_hqc : ¬ q ∣ c) :
    ∑ k ∈ range (orderOf cs), E (cs ^ k) = (q ^ β : ℂ) * ∑ k ∈ range c, E ((cs ^ (q ^ β)) ^ k) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨ε, hε⟩ := exists_mulChar_orderOf (ZMod p)
  rw [ZMod.card] at hε
  obtain ⟨hDdvd, b, hb⟩ := exists_exponents3 cs ε hε
  have hDpos : 0 < orderOf cs := by omega
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hDc; omega
    · exact h0
  have : NeZero c := ⟨hcpos.ne'⟩
  have : NeZero (q ^ β * c) := ⟨by rw [← hDc]; exact hDpos.ne'⟩
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨m', hm'⟩ := hDdvd
  have hdiv : (p - 1) / orderOf cs = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hDpos
  rw [hdiv] at hb
  have hqp : q ≠ p := by
    intro h
    have : q ∣ p - 1 := hqD.trans ⟨m', hm'⟩
    rw [h] at this
    have := Nat.le_of_dvd hp1 this
    omega
  have hDk : q ^ β * c ∣ p - 1 := ⟨m', by rw [← hDc]; exact hm'⟩
  have hbq : ∀ ℓ' : ℕ, ℓ'.Prime → ℓ' ∣ q ^ β * c → ¬ ∀ i, ℓ' ∣ b i := by
    intro ℓ' hℓ' hd hall
    rw [← hDc] at hd
    obtain ⟨t, ht⟩ := hd
    have hpow : cs ^ t = 1 := by
      funext i
      obtain ⟨u, hu⟩ := hall i
      have : cs i = ε ^ (m' * b i) := congrFun hb i
      simp only [Pi.pow_apply, Pi.one_apply, this, ← pow_mul]
      have h5 : m' * b i * t = (p - 1) * u := by
        rw [hu, hm', ht]; ring
      rw [h5, pow_mul, ← hε, pow_orderOf_eq_one, one_pow]
    have h6 := orderOf_dvd_of_pow_eq_one hpow
    have htpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, mul_zero] at ht; omega
      · exact h0
    have := Nat.le_of_dvd htpos h6
    have h7 : orderOf cs = ℓ' * t := ht
    have : 2 ≤ ℓ' := hℓ'.two_le
    nlinarith
  obtain ⟨χY, χW, hrel, hY, hW⟩ :=
    exists_chi_cover_curve p q hqp β c hN x hx0 hx1 φ hDk b hbq
  have hbY : ∀ (n : ℕ) (hn : 1 ≤ n), (curveCount (N * n) (φ n hn x) (q ^ β * c) b : ℂ) =
      ∑ k ∈ range (orderOf cs), S (cs ^ k) n := by
    intro n hn
    have hm0 : N * n ≠ 0 := by positivity
    rw [curveCount_eq_sum hm0 (φ n hn x) (D := q ^ β * c) (by simpa using hDk) ε hε b]
    have h' : (fun i => ε ^ ((p - 1) / (q ^ β * c) * b i)) = cs := by
      rw [← hDc, hdiv]; exact hb.symm
    rw [h', hDc]
    simp only [hS _ _ hn]
  have hbW : ∀ (n : ℕ) (hn : 1 ≤ n), (curveCount (N * n) (φ n hn x) c b : ℂ) =
      ∑ k ∈ range c, S ((cs ^ (q ^ β)) ^ k) n := by
    intro n hn
    have hm0 : N * n ≠ 0 := by positivity
    rw [curveCount_eq_sum hm0 (φ n hn x) (D := c) ((Dvd.intro_left _ rfl).trans hDk) ε hε b]
    have hc' : (p - 1) / c = q ^ β * m' := by
      apply Nat.div_eq_of_eq_mul_left hcpos
      rw [hm', hDc]; ring
    have h' : (fun i => ε ^ ((p - 1) / c * b i)) = cs ^ (q ^ β) := by
      funext i
      rw [Pi.pow_apply, congrFun hb i, ← pow_mul, hc']
      congr 1; ring
    rw [h']
    simp only [hS _ _ hn]
  have hYs := hasTotalMult_sum (range (orderOf cs)) (fun k n => S (cs ^ k) n)
    (fun k => E (cs ^ k)) (fun k _ => hE (cs ^ k))
  have hWs := hasTotalMult_sum (range c) (fun k n => S ((cs ^ (q ^ β)) ^ k) n)
    (fun k => E ((cs ^ (q ^ β)) ^ k)) (fun k _ => hE ((cs ^ (q ^ β)) ^ k))
  obtain ⟨κ, _, cc, a, ha, hrep, hsum⟩ := hYs
  obtain ⟨κ', _, cc', a', ha', hrep', hsum'⟩ := hWs
  have h1 := hY (fun z => (cc z : ℂ)) a ha (fun n hn => by rw [hbY n hn]; exact hrep n hn)
  have h2 := hW (fun z => (cc' z : ℂ)) a' ha' (fun n hn => by rw [hbW n hn]; exact hrep' n hn)
  rw [← hsum, ← hsum', h1, h2, hrel]
  push_cast
  ring

end Glue

end DirichletWeylBound.CharSum
