module

public import LeanEval.Ore.Lie.ExcResidue.BitF4Claim
public import CFSG.LieType.Chevalley.D4TripleA2Lemmas

/-!
# Transport of the table statement along a field isomorphism
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Adjoint
  CFSG.LeanEval.Ore.Chev

variable {τ : Tag} {K0 K : Type} [Field K0] [Field K]

theorem baseChange_prodE (f : K0 →+* K) (L : List (Fin τ.rank → ℤ)) (c0 : (Fin τ.rank → ℤ) → K0)
    (c : (Fin τ.rank → ℤ) → K) (h : ∀ α, f (c0 α) = c α) :
    BaseChange f ((prodE τ K0 L c0 : ModGL τ K0) : Module.End K0 (RootModule τ K0))
      ((prodE τ K L c : ModGL τ K) : Module.End K (RootModule τ K)) := by
  induction L with
  | nil => simpa [prodE] using BaseChange.one (τ := τ) (f := f)
  | cons a L ih =>
    have e1 : prodE τ K0 (a :: L) c0 = pinnedX τ K0 a (c0 a) * prodE τ K0 L c0 := by simp [prodE]
    have e2 : prodE τ K (a :: L) c = pinnedX τ K a (c a) * prodE τ K L c := by simp [prodE]
    rw [e1, e2, Units.val_mul, Units.val_mul]
    refine BaseChange.mul ?_ ih
    have := baseChange_pinnedX (τ := τ) f a (c0 a)
    rwa [h a] at this

theorem baseChange_yUnit (f : K0 →+* K) (i : Fin τ.rank) (w : K0) :
    BaseChange f ((yUnit τ K0 i w : ModGL τ K0) : Module.End K0 (RootModule τ K0))
      ((yUnit τ K i (f w) : ModGL τ K) : Module.End K (RootModule τ K)) :=
  BaseChange.yOp (f := f) i w

theorem ent_baseChange (f : K0 →+* K) {A : ModGL τ K0} {B : ModGL τ K}
    (h : BaseChange f (A : Module.End K0 (RootModule τ K0)) (B : Module.End K (RootModule τ K)))
    (a b : Label τ) : ent B a b = f (ent A a b) := by
  have := h b
  have h2 := congrArg (fun x => x a) this
  simp only [Finsupp.mapRange_apply] at h2
  unfold ent
  exact h2.symm

theorem TabStmt.transport (e : K ≃+* K0) {m : ℕ} {L0 L1 L2 : List (Fin τ.rank → ℤ)}
    (h : TabStmt τ K0 m L0 L1 L2) : TabStmt τ K m L0 L1 L2 := by
  intro c0 c1 c2 hnz
  obtain ⟨α, hα, hne⟩ := hnz
  obtain ⟨i, w0, a, b, hab, hlt, hent⟩ :=
    h (fun α => e (c0 α)) (fun α => e (c1 α)) (fun α => e (c2 α))
      ⟨α, hα, fun h0 => hne (e.injective (by rw [h0, map_zero]))⟩
  set f : K0 →+* K := (e.symm : K0 ≃+* K).toRingHom with hf
  have hfe : ∀ x : K, f (e x) = x := fun x => e.symm_apply_apply x
  refine ⟨i, f w0, a, b, hab, hlt, ?_⟩
  have hY := baseChange_yUnit (τ := τ) f i w0
  have hYi := BaseChange.units_inv hY
  have hP0 := baseChange_prodE (τ := τ) f L0 (fun α => e (c0 α)) c0 (fun α => hfe _)
  have hP1 := baseChange_prodE (τ := τ) f L1 (fun α => e (c1 α)) c1 (fun α => hfe _)
  have hP2 := baseChange_prodE (τ := τ) f L2 (fun α => e (c2 α)) c2 (fun α => hfe _)
  have hall : BaseChange f
      ((yUnit τ K0 i w0 * (prodE τ K0 L0 (fun α => e (c0 α)) * prodE τ K0 L1 (fun α => e (c1 α)) *
        prodE τ K0 L2 (fun α => e (c2 α))) * (yUnit τ K0 i w0)⁻¹ : ModGL τ K0) :
        Module.End K0 (RootModule τ K0))
      ((yUnit τ K i (f w0) * (prodE τ K L0 c0 * prodE τ K L1 c1 * prodE τ K L2 c2) *
        (yUnit τ K i (f w0))⁻¹ : ModGL τ K) : Module.End K (RootModule τ K)) := by
    simp only [Units.val_mul]
    exact ((hY.mul ((hP0.mul hP1).mul hP2)).mul hYi)
  rw [ent_baseChange f hall a b]
  intro h0
  exact hent (f.injective (by rw [h0, map_zero]))

/-- Product of root elements along a list with a *list* of coordinates (table form). -/
@[expose] def prodL (τ : Tag) (K : Type) [Field K] (L : List (Fin τ.rank → ℤ)) (cs : List K) :
    ModGL τ K :=
  (List.zipWith (fun α c => pinnedX τ K α c) L cs).prod

theorem prodL_map (L : List (Fin τ.rank → ℤ)) (c : (Fin τ.rank → ℤ) → K) :
    prodL τ K L (L.map c) = prodE τ K L c := by
  unfold prodL prodE
  congr 1
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.zipWith_cons_cons, ih]

/-- Table form: every coordinate list (of the right lengths) with a nonzero level-`m` entry has a
witness.  `TabTup … → TabStmt …`. -/
@[expose] def TabTup (τ : Tag) (K : Type) [Field K] (m : ℕ) (L0 L1 L2 : List (Fin τ.rank → ℤ)) :
    Prop :=
  ∀ cs0 cs1 cs2 : List K, cs0.length = L0.length → cs1.length = L1.length →
    cs2.length = L2.length → (∃ x ∈ cs0, x ≠ 0) →
    ∃ (i : Fin τ.rank) (w : K), ∃ a b : Label τ, a ≠ b ∧ wl τ 1 a < wl τ 1 b + m ∧
      ent (yUnit τ K i w * (prodL τ K L0 cs0 * prodL τ K L1 cs1 * prodL τ K L2 cs2) *
        (yUnit τ K i w)⁻¹) a b ≠ 0

theorem TabStmt.of_tup {m : ℕ} {L0 L1 L2 : List (Fin τ.rank → ℤ)} (h : TabTup τ K m L0 L1 L2) :
    TabStmt τ K m L0 L1 L2 := by
  intro c0 c1 c2 hnz
  obtain ⟨α, hα, hne⟩ := hnz
  obtain ⟨i, w, a, b, hab, hlt, hent⟩ := h (L0.map c0) (L1.map c1) (L2.map c2)
    (by simp) (by simp) (by simp) ⟨c0 α, List.mem_map.2 ⟨α, hα, rfl⟩, hne⟩
  refine ⟨i, w, a, b, hab, hlt, ?_⟩
  rwa [prodL_map, prodL_map, prodL_map] at hent

end CFSG.LeanEval.Ore.ExcResidue
