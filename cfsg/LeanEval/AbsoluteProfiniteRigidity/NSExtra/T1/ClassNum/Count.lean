module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Count.Quad

/-!
# Class numbers of finite classical groups: counting (step C)

Conjugacy classes of an isometry group of a nondegenerate `ε`-hermitian (or quadratic) form on a
finite-dimensional space over a finite field are bounded by the number of "types": lists of
piece data (conjugacy class in `GL_d`, invariant form, extra data) of total dimension `dim V`.

Blueprint node: step C (counting) of `BLUEPRINT-ClassNumber.md` (node KC of `BLUEPRINT.md`).  Main
results: `card_conjClasses_le_general` (`k(Γ) ≤ (4 q³ m)^{dim V}` for subgroups admitting charts),
`card_conjClasses_isometryGroup_le` (`k ≤ (4 q³)^{dim V}`) and
`card_conjClasses_quadIsometryGroup_le` (`k ≤ (4 q⁴)^{dim V}`).

Reference: G. E. Wall, J. Austral. Math. Soc. 3 (1963) for the correspondence between classes and
types; the polynomial bound replaces the sharp Liebeck–Shalev / Fulman–Guralnick estimates in the
argument of Nikolov–Segal, Ann. of Math. 165 (2007), arXiv:1102.3037.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.ClassNum

open Module

variable {F : Type*} [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {σ : F →+* F} {ε : F}

/-- **General counting bound**: a subgroup `Γ` of isometries such that the isometry `P` built from
charts with the same type lies in `Γ` has at most `(4 q³ m)^(dim V)` conjugacy classes. -/
theorem card_conjClasses_le_general {B : V →ₗ[F] V →ₛₗ[σ] F} (hB : IsEpsHermitian σ ε B)
    (hnd : NondegOn B ⊤) (Γ : Subgroup (V ≃ₗ[F] V)) (hΓ : Γ ≤ isometryGroup B)
    (X : ℕ → Type*) [∀ d, Finite (X d)] (m : ℕ) (hX : ∀ d, Nat.card (X d) ≤ m ^ d)
    (ex : ∀ {d}, ((Fin d → F) →ₗ[F] V) → X d)
    (hlift : ∀ P : V ≃ₗ[F] V, (∀ u v, B (P u) (P v) = B u v) → ∀ {s : ℕ} {d : Fin s → ℕ}
      (e e' : ∀ i, (Fin (d i) → F) →ₗ[F] V), DirectSum.IsInternal (fun i => LinearMap.range (e i)) →
      (∀ i x, P (e i x) = e' i x) → (∀ i, ex (e i) = ex (e' i)) → P ∈ Γ) :
    Nat.card (ConjClasses Γ) ≤ (4 * Fintype.card F ^ 3 * m) ^ finrank F V := by
  classical
  haveI : ∀ d, Finite (PieceData σ X d) := fun d => (card_pieceData_le X m hX d).1
  have hP := finite_pieceLists_card_le (P := PieceData σ X) (2 * Fintype.card F ^ 3 * m)
    (fun d => (card_pieceData_le X m hX d).2) (finrank F V)
  have D : ∀ g : Γ, TypedDecomp B (g : V ≃ₗ[F] V) X ex := fun g =>
    (exists_typedDecomp hB hnd (hΓ g.2) ex).some
  let ty : Γ → PieceLists (PieceData σ X) (finrank F V) := fun g =>
    ⟨(D g).toList, (D g).toList_spec⟩
  have key : ∀ g h : Γ, ty g = ty h → IsConj g h := by
    intro g h hgh
    obtain ⟨P, hPΓ, hP⟩ := TypedDecomp.exists_lift Γ hlift (D g) (D h)
      (congrArg Subtype.val hgh)
    refine isConj_iff.2 ⟨⟨P, hPΓ⟩, ?_⟩
    refine Subtype.ext (LinearEquiv.ext fun u => ?_)
    show P ((g : V ≃ₗ[F] V) (P.symm u)) = (h : V ≃ₗ[F] V) u
    rw [hP, LinearEquiv.apply_symm_apply]
  let f : ConjClasses Γ → PieceLists (PieceData σ X) (finrank F V) :=
    fun κ => ty (ConjClasses.mk_surjective κ).choose
  have hf : Function.Injective f := by
    intro κ κ' h
    rw [← (ConjClasses.mk_surjective κ).choose_spec, ← (ConjClasses.mk_surjective κ').choose_spec,
      ConjClasses.mk_eq_mk_iff_isConj]
    exact key _ _ h
  haveI := hP.1
  refine (Nat.card_le_card_of_injective f hf).trans (hP.2.trans ?_)
  rw [show 2 * (2 * Fintype.card F ^ 3 * m) = 4 * Fintype.card F ^ 3 * m by ring]

/-- **Class number of an isometry group** (step C): at most `(4 q³)^(dim V)`. -/
theorem card_conjClasses_isometryGroup_le {B : V →ₗ[F] V →ₛₗ[σ] F}
    (hB : IsEpsHermitian σ ε B) (hnd : NondegOn B ⊤) :
    Nat.card (ConjClasses (isometryGroup B)) ≤
      (4 * Fintype.card F ^ 3) ^ Module.finrank F V := by
  have := card_conjClasses_le_general hB hnd (isometryGroup B) le_rfl (fun _ => PUnit.{1} : ℕ → Type) 1
    (fun d => by simp) (fun _ => PUnit.unit) (fun P hP _ _ _ _ _ _ _ => hP)
  simpa using this

/-- **Class number of the orthogonal group of a quadratic form with nondegenerate polar form**
(all characteristics; step C with quadratic data): at most `(4 q⁴)^(dim V)`. -/
theorem card_conjClasses_quadIsometryGroup_le (Q : QuadraticForm F V)
    (hnd : NondegOn (QuadraticMap.polarBilin Q) ⊤) :
    Nat.card (ConjClasses (quadIsometryGroup Q)) ≤
      (4 * Fintype.card F ^ 4) ^ Module.finrank F V := by
  have hB : IsEpsHermitian (RingHom.id F) (1 : F) (QuadraticMap.polarBilin Q) :=
    ⟨fun _ => rfl, fun u v => by
      simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q u v]⟩
  have hΓ : quadIsometryGroup Q ≤ isometryGroup (QuadraticMap.polarBilin Q) := by
    intro g hg u v
    show QuadraticMap.polarBilin Q (g u) (g v) = QuadraticMap.polarBilin Q u v
    have h1 : Q (g u + g v) = Q (u + v) := by rw [← map_add]; exact hg _
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, h1]
    rw [show Q (g u) = Q u from hg u, show Q (g v) = Q v from hg v]
  have := card_conjClasses_le_general (σ := RingHom.id F) hB hnd (quadIsometryGroup Q) hΓ
    (fun d => Fin d → F) (Fintype.card F) (fun d => by simp)
    (fun {d} e a => Q (e (Pi.single a 1)))
    (fun P hP s d e e' hint hPe hex => quad_mem_of_charts Q P hP e e' hint hPe
      (fun i a => congrFun (hex i) a))
  have h4 : 4 * Fintype.card F ^ 3 * Fintype.card F = 4 * Fintype.card F ^ 4 := by ring
  rwa [h4] at this

end NikolovSegal.KeyThm.T1.ClassNum
