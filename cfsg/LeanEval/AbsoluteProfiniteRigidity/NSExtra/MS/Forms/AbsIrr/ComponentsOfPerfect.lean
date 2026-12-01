module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs

/-!
# Absolutely irreducible subgroups, case B: components of the perfect core

Node 8 (B2) of `BLUEPRINT-AbsIrr.md` (§2; split from `CaseB.lean`).

* Section `Generic`: group-theoretic lemmas (`cop_comm_eq_self`, `cop_central_eq_one`,
  `cop_comm_mul_central`, `cop_comm_central`, ...) and the abstract form `cop_generic`: if
  `π : G →* P` has kernel inside `Z(G)` and `π(H)` is a (commuting) product of nonabelian simple
  subgroups `T i`, then `[H,H]` is the product of pairwise commuting quasisimple subgroups `Q i`
  (commutator subgroups of the preimages of the `T i`, via the three subgroups lemma) and
  `H = [H,H] · Z(G)`-wise.
* `copPi`, `copPi_eq_one`, `copPi_map`: the projection `GL ι F → GL ι F / scalars`.
* `components_of_perfect`: for `H ≤ GL ι F` absolutely irreducible with image modulo scalars a
  product of nonabelian simple groups, `[H,H] = ⨆ i, Q i` with `Q i` quasisimple and pairwise
  commuting, and `[H,H]` is again absolutely irreducible.

Literature: components and layers of a finite group (Aschbacher, *Finite Group Theory*, §31);
the three subgroups lemma (Hall).  Nikolov-Segal, Ann. of Math. 165 (2007), §§ on `GL_n` reductions (arXiv 1102.3037).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open scoped commutatorElement
open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]


section Generic

variable {G P : Type*} [Group G] [Group P]

/-- A nonabelian simple subgroup is perfect. -/
lemma cop_comm_eq_self (T : Subgroup P) [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) :
    ⁅T, T⁆ = T := by
  have hm : Subgroup.map T.subtype (⁅(⊤ : Subgroup T), ⊤⁆ : Subgroup T) = ⁅T, T⁆ := by
    rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
  rcases (Subgroup.commutator_normal (⊤ : Subgroup T) ⊤).eq_bot_or_eq_top with h | h
  · exfalso
    apply hT
    refine ⟨⟨fun a b => ?_⟩⟩
    have : ⁅a, b⁆ ∈ (⁅(⊤ : Subgroup T), ⊤⁆ : Subgroup T) :=
      Subgroup.commutator_mem_commutator trivial trivial
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  · rw [← hm, h, Subgroup.map_top, Subgroup.range_subtype]

/-- A nonabelian simple subgroup has trivial centre. -/
lemma cop_central_eq_one (T : Subgroup P) [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) {x : P}
    (hx : x ∈ T) (h : ∀ y ∈ T, x * y = y * x) : x = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T) with h' | h'
  · have : (⟨x, hx⟩ : T) ∈ Subgroup.center T :=
      Subgroup.mem_center_iff.mpr (fun z => Subtype.ext (h z z.2).symm)
    rw [h', Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  · exfalso
    apply hT
    refine ⟨⟨fun a b => ?_⟩⟩
    have : a ∈ Subgroup.center T := h' ▸ trivial
    exact (Subgroup.mem_center_iff.mp this b).symm

/-- The commutator subgroup `⁅D, D⁆` of `D` is contained in `D`. -/
lemma cop_comm_le (D : Subgroup G) : ⁅D, D⁆ ≤ D :=
  Subgroup.commutator_le.mpr fun a ha b hb =>
    D.mul_mem (D.mul_mem (D.mul_mem ha hb) (D.inv_mem ha)) (D.inv_mem hb)

/-- Conjugation by a central element is trivial: `c * y * c⁻¹ = y`. -/
lemma cop_conj_central {c : G} (hc : c ∈ Subgroup.center G) (y : G) : c * y * c⁻¹ = y := by
  rw [← Subgroup.mem_center_iff.mp hc y, mul_inv_cancel_right]

/-- Commutators ignore central factors: `⁅q c, q' c'⁆ = ⁅q, q'⁆` for central `c, c'`. -/
lemma cop_comm_mul_central {q q' c c' : G} (hc : c ∈ Subgroup.center G)
    (hc' : c' ∈ Subgroup.center G) : ⁅q * c, q' * c'⁆ = ⁅q, q'⁆ := by
  have h1 : ∀ x y : G, ⁅x * c, y⁆ = ⁅x, y⁆ := fun x y => by
    simp only [commutatorElement_def, _root_.mul_inv_rev]
    calc x * c * y * (c⁻¹ * x⁻¹) * y⁻¹ = x * (c * y * c⁻¹) * x⁻¹ * y⁻¹ := by simp only [mul_assoc]
      _ = x * y * x⁻¹ * y⁻¹ := by rw [cop_conj_central hc]
  have h2 : ∀ x y : G, ⁅x, y * c'⁆ = ⁅x, y⁆ := fun x y => by
    have hi : c'⁻¹ ∈ Subgroup.center G := Subgroup.inv_mem _ hc'
    simp only [commutatorElement_def, _root_.mul_inv_rev]
    calc x * (y * c') * x⁻¹ * (c'⁻¹ * y⁻¹) = x * y * (c' * x⁻¹ * c'⁻¹) * y⁻¹ := by
          simp only [mul_assoc]
      _ = x * y * x⁻¹ * y⁻¹ := by rw [cop_conj_central hc']
  rw [h1, h2]

/-- If `⁅A, B⁆` is central then `⁅⁅A, B⁆, A⁆` is trivial (a step of the three subgroups lemma). -/
lemma cop_comm_central {A B : Subgroup G} (h : ⁅A, B⁆ ≤ Subgroup.center G) :
    ⁅⁅A, B⁆, A⁆ = ⊥ := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro x hx y _
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_center_iff.mp (h hx) y).symm

/-- Abstract form of node 8: if `π : G →* P` has kernel in `Z(G)` and `π(H)` is the commuting
product of nonabelian simple subgroups `T i`, then `⁅H, H⁆` is the product of pairwise commuting
quasisimple subgroups `Q i` (each perfect with `Q i / Z(Q i)` simple), and every `h ∈ H` is a product
of an element of `⁅H, H⁆` and a central element of `G`. -/
theorem cop_generic {m : ℕ} (π : G →* P) (hker : ∀ g, π g = 1 → g ∈ Subgroup.center G)
    (H : Subgroup G) (T : Fin m → Subgroup P) (hle : ∀ i, T i ≤ H.map π)
    (hsimp : ∀ i, IsSimpleGroup (T i)) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hsup : (⨆ i, T i) = H.map π) :
    ∃ Q : Fin m → Subgroup G, (∀ i, ⁅Q i, Q i⁆ = Q i ∧
        IsSimpleGroup (Q i ⧸ Subgroup.center (Q i))) ∧
      (∀ i j, i ≠ j → ∀ a ∈ Q i, ∀ b ∈ Q j, a * b = b * a) ∧ ⁅H, H⁆ = ⨆ i, Q i ∧
      ∀ h ∈ H, ∃ d ∈ ⁅H, H⁆, ∃ c ∈ Subgroup.center G, h = d * c := by
  obtain ⟨D, hD⟩ : ∃ D : Fin m → Subgroup G, ∀ i, D i = H ⊓ (T i).comap π := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin m → Subgroup G, ∀ i, Q i = ⁅D i, D i⁆ := ⟨_, fun _ => rfl⟩
  have hDmap : ∀ i, (D i).map π = T i := by
    intro i; ext x; rw [hD]; constructor
    · rintro ⟨d, ⟨_, hd⟩, rfl⟩; exact hd
    · intro hx; obtain ⟨h, hh, rfl⟩ := hle i hx; exact ⟨h, ⟨hh, hx⟩, rfl⟩
  have hQmap : ∀ i, (Q i).map π = T i := by
    intro i; haveI := hsimp i
    rw [hQ, Subgroup.map_commutator, hDmap, cop_comm_eq_self _ (hnab i)]
  have hQD : ∀ i, Q i ≤ D i := fun i => by rw [hQ]; exact cop_comm_le _
  have hDH : ∀ i, D i ≤ H := fun i => by rw [hD]; exact inf_le_left
  have hdec : ∀ i, ∀ d ∈ D i, ∃ q ∈ Q i, ∃ c ∈ Subgroup.center G, d = q * c := by
    intro i d hd
    have : π d ∈ (Q i).map π := by rw [hQmap, ← hDmap]; exact ⟨d, hd, rfl⟩
    obtain ⟨q, hq, hqd⟩ := this
    refine ⟨q, hq, q⁻¹ * d, hker _ (by simp [hqd]), by simp⟩
  have hperf : ∀ i, ⁅Q i, Q i⁆ = Q i := by
    intro i
    refine le_antisymm (cop_comm_le _) ?_
    rw [hQ i]
    refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
    obtain ⟨q, hq, c, hc, rfl⟩ := hdec i a ha
    obtain ⟨q', hq', c', hc', rfl⟩ := hdec i b hb
    rw [cop_comm_mul_central hc hc', ← hQ]
    exact Subgroup.commutator_mem_commutator hq hq'
  have hπT : ∀ i, ∀ a ∈ Q i, π a ∈ T i := fun i a ha => by
    rw [← hQmap]; exact ⟨a, ha, rfl⟩
  have hQsup : (⨆ i, Q i).map π = H.map π := by
    rw [Subgroup.map_iSup, ← hsup]; exact iSup_congr hQmap
  have hHdec : ∀ h ∈ H, ∃ q ∈ ⨆ i, Q i, ∃ c ∈ Subgroup.center G, h = q * c := by
    intro h hh
    have : π h ∈ (⨆ i, Q i).map π := by rw [hQsup]; exact ⟨h, hh, rfl⟩
    obtain ⟨q, hq, hqh⟩ := this
    exact ⟨q, hq, q⁻¹ * h, hker _ (by simp [hqh]), by simp⟩
  have hDeq : ⁅H, H⁆ = ⨆ i, Q i := by
    refine le_antisymm ?_ (iSup_le fun i => ?_)
    · refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
      obtain ⟨q, hq, c, hc, rfl⟩ := hHdec a ha
      obtain ⟨q', hq', c', hc', rfl⟩ := hHdec b hb
      rw [cop_comm_mul_central hc hc']
      exact cop_comm_le _ (Subgroup.commutator_mem_commutator hq hq')
    · rw [hQ i]; exact Subgroup.commutator_mono (hDH i) (hDH i)
  refine ⟨Q, fun i => ⟨hperf i, ?_⟩, ?_, ?_, ?_⟩
  · haveI := hsimp i
    let ψ : Q i →* T i := ((π.comp (Q i).subtype).codRestrict (T i) fun x => hπT i x x.2)
    have hsurj : Function.Surjective ψ := by
      intro t
      have : (t : P) ∈ (Q i).map π := by rw [hQmap]; exact t.2
      obtain ⟨q, hq, hqt⟩ := this
      exact ⟨⟨q, hq⟩, Subtype.ext hqt⟩
    have hk : ψ.ker = Subgroup.center (Q i) := by
      ext ⟨x, hx⟩
      rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
      constructor
      · intro h g
        have h1 : π x = 1 := congrArg Subtype.val h
        exact Subtype.ext (Subgroup.mem_center_iff.mp (hker _ h1) g)
      · intro h
        refine Subtype.ext ?_
        show π x = 1
        refine cop_central_eq_one (T i) (hnab i) (hπT i x hx) fun y hy => ?_
        have : y ∈ (Q i).map π := by rw [hQmap]; exact hy
        obtain ⟨q, hq, rfl⟩ := this
        have := congrArg Subtype.val (h ⟨q, hq⟩)
        simpa using congrArg π this |>.symm
    exact ((QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)).isSimpleGroup
  · intro i j hij a ha b hb
    have hc : ∀ {i j : Fin m}, i ≠ j → ⁅Q i, Q j⁆ ≤ Subgroup.center G := by
      intro i j hij
      refine Subgroup.commutator_le.mpr fun a ha b hb => hker _ ?_
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hcomm i j hij _ (hπT i a ha) _ (hπT j b hb)
    have h1 := cop_comm_central (hc hij)
    have h2 : ⁅⁅Q j, Q i⁆, Q i⁆ = ⊥ := by
      rw [Subgroup.commutator_comm (Q j) (Q i)]; exact h1
    have h3 := Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
    rw [hperf i] at h3
    have : ⁅a, b⁆ ∈ (⁅Q i, Q j⁆ : Subgroup G) := Subgroup.commutator_mem_commutator ha hb
    rw [h3, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  · exact hDeq
  · intro h hh
    obtain ⟨q, hq, c, hc, rfl⟩ := hHdec h hh
    exact ⟨q, hDeq ▸ hq, c, hc, rfl⟩

end Generic

open CFSG.Open in
/-- The projection `GL ι F → GL ι F / scalars`. -/
noncomputable def copPi (ι : Type) [Fintype ι] [DecidableEq ι] (F : Type) [Field F] :
    GL ι F →* StatedProj (⊤ : Subgroup (GL ι F)) :=
  (projS (⊤ : Subgroup (GL ι F))).comp Subgroup.topEquiv.symm.toMonoidHom

/-- The kernel of `copPi` is the centre of `GL ι F`. -/
lemma copPi_eq_one {g : GL ι F} (h : copPi ι F g = 1) : g ∈ Subgroup.center (GL ι F) := by
  have h' := (QuotientGroup.eq_one_iff _).mp h
  rw [Subgroup.mem_subgroupOf] at h'
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact h'

/-- The image of `H` under `copPi` is `modScalars H`. -/
lemma copPi_map (H : Subgroup (GL ι F)) : H.map (copPi ι F) = modScalars H := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, trivial⟩, hh, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.1, hy, rfl⟩

/-- A scalar matrix `scalar u` acts on vectors as multiplication by `u`. -/
lemma cop_scalar_mulVec (u : Fˣ) (v : ι → F) :
    (Matrix.GeneralLinearGroup.scalar ι u : Matrix ι ι F) *ᵥ v = u.1 • v := by
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext i
  simp [Matrix.mulVec_diagonal]

/-- **Node 8 (B2).**  For `H` absolutely irreducible with image modulo scalars a product of
nonabelian simple groups, `D = [H,H]` is a product of pairwise commuting quasisimple subgroups
`Q_i` (the commutator subgroups of the preimages of the simple factors; three subgroups lemma),
and `D` is again absolutely irreducible (`H = D · (H ∩ Z)`, same invariant subspaces and
commutant). -/
theorem components_of_perfect [Finite F] (H : Subgroup (GL ι F)) (hI : IsIrred H)
    (hS : IsScalarCommutant H) (hB : ModScalarsSimpleProd H) :
    ∃ (k : ℕ) (Q : Fin k → Subgroup (GL ι F)), (∀ i, IsQuasisimpleSub (Q i)) ∧
      (∀ i j, i ≠ j → ∀ a ∈ Q i, ∀ b ∈ Q j, a * b = b * a) ∧ ⁅H, H⁆ = ⨆ i, Q i ∧
      IsIrred (⨆ i, Q i) ∧ IsScalarCommutant (⨆ i, Q i) := by
  obtain ⟨_, m, T, _, hT⟩ := hB
  obtain ⟨Q, hQ, hc, hD, hdec⟩ := cop_generic (copPi ι F) (fun g => copPi_eq_one) H T
    (fun i => by rw [copPi_map]; exact hT.sup ▸ le_iSup T i) hT.simple hT.nonab hT.comm
    (by rw [copPi_map]; exact hT.sup)
  refine ⟨m, Q, fun i => hQ i, hc, hD, ?_, ?_⟩
  · rw [← hD]
    intro W hW
    refine hI W fun h hh v hv => ?_
    obtain ⟨d, hd, c, hcm, rfl⟩ := hdec h hh
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hcm
    obtain ⟨u, rfl⟩ := hcm
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, cop_scalar_mulVec]
    exact hW d hd _ (W.smul_mem _ hv)
  · rw [← hD]
    intro X hX
    refine hS X fun h hh => ?_
    obtain ⟨d, hd, c, hcm, rfl⟩ := hdec h hh
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hcm
    obtain ⟨u, rfl⟩ := hcm
    rw [Units.val_mul, ← mul_assoc, hX d hd, mul_assoc, mul_assoc,
      Matrix.GeneralLinearGroup.coe_scalar, (Matrix.scalar_commute _ (fun _ => Commute.all _ _) X).eq]

end NikolovSegal.MS.Forms.AbsIrr
