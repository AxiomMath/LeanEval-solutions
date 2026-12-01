module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Heis2
public import LeanEval.Ore.Sporadic.MLoc.C5B.Cert

/-!
# The action of `G` on `G ⧸ ⟨z⟩` and the points `P v`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

variable {G : Type*} [Group G] (D : HeisData G)

/-- `⟨z⟩` is normal in `G` (it is central). -/
instance zpowersNormal : (Subgroup.zpowers D.z).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
  have : g * D.z ^ k * g⁻¹ = D.z ^ k := by
    have h : g * D.z ^ k = D.z ^ k * g := (Commute.zpow_right (show Commute g D.z from D.hzc g) k).eq
    rw [h]; group
  rw [this]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _

/-- the quotient by `⟨z⟩`, as a type synonym so that the conjugation action does not clash -/
@[expose] def Qt : Type _ := G ⧸ Subgroup.zpowers D.z

/-- Group structure on the quotient `Qt D = G / ⟨z⟩`. -/
instance : Group (Qt D) := inferInstanceAs (Group (G ⧸ Subgroup.zpowers D.z))

/-- the quotient map -/
@[expose] def piQ : G →* Qt D := QuotientGroup.mk' (Subgroup.zpowers D.z)

/-- `G` acts on `Qt D` by conjugation. -/
instance : MulAction G (Qt D) :=
  MulAction.compHom (Qt D) ((MulAut.conj : Qt D →* MulAut (Qt D)).comp (piQ D))

/-- The action on `Qt D` is conjugation of the image. -/
theorem smul_def (g : G) (x : Qt D) : g • x = piQ D g * x * (piQ D g)⁻¹ := rfl

/-- The central element `z` maps to `1` in `Qt D`. -/
theorem piQ_z : piQ D D.z = 1 := by
  show ((D.z : G) : G ⧸ Subgroup.zpowers D.z) = 1
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)

/-- generators in the quotient -/
@[expose] def pq (D : HeisData G) : Fin 6 → Qt D := fun i => piQ D (D.q i)

/-- The projection of a monomial `Pp D.q u` is the monomial in the images `pq D`. -/
theorem piQ_Pp (u : Fin 6 → ℕ) : piQ D (Pp D.q u) = Pp (pq D) u := by
  simp [Pp, pq, map_mul, map_pow]

/-- The images `pq D` pairwise commute. -/
theorem commHyp : CommHyp (pq D) := by
  intro i j
  unfold pq
  rw [← map_mul, ← map_mul, D.hcom i j, map_mul, map_pow, piQ_z D, one_pow, one_mul]

/-- Each image `pq D i` has fifth power `1`. -/
theorem pq_pow5 : ∀ i, pq D i ^ 5 = 1 := by
  intro i
  unfold pq
  rw [← map_pow, D.hq5 i, map_pow, piQ_z D, one_pow]

end CFSG.LeanEval.Ore.M.C5B
