module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.EichlerGL

/-!
# Orthogonal groups: Eichler transformations lying in `[O, O]`

`BLUEPRINT-MSForms.md` §4 (family data for `StatedOmega`).

For a quadratic form `Q` on `ι → K` (polar form `B`), the Eichler (Siegel) transformations
`E(x, y) : v ↦ v + B(v,x) y − (B(v,y) + Q(y) B(v,x)) x` (`Q x = 0`, `B x y = 0`) are isometries
(corpus: `RandomGeneration.EichData`; see Taylor, *The geometry of the classical groups*, and
Kleidman–Liebeck, ch. 2).  We show `E(x, y) ∈ ⁅O, O⁆` for the vectors needed for irreducibility and
the scalar commutant of `Ω`.

Main definitions and results:
* `omegaEichData`, `OmE`: the Eichler data of `Q`, and the predicate "`E(x, w)` is admissible and
  lies in `⁅isomQ Q, isomQ Q⁆`";
* `OFrame`, `UData`, `AllRoots`: two orthogonal hyperbolic pairs, an orthogonal complement, and the
  collection of root elements known to lie in `⁅O, O⁆` (`allRoots`);
* `eq_top_of_roots`: a nonzero subspace stable under these root elements is everything;
* `scalar_of_roots`: a matrix commuting with these root elements is scalar.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix RandomGeneration RandomGeneration.EichData

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- Eichler data of a quadratic form (polar form `polarBilin`, `H = ⊤`). -/
noncomputable def omegaEichData (Q : QuadraticForm K (ι → K)) : EichData K ι where
  Q := ⇑Q
  B := QuadraticMap.polarBilin Q
  H := ⊤
  hQadd v y _ := by
    rw [QuadraticMap.polarBilin_apply_apply]; exact QuadraticMap.map_add Q v y
  hQsmul c y _ := by rw [QuadraticMap.map_smul]; ring
  hsymm u _ v _ := by
    simp only [QuadraticMap.polarBilin_apply_apply]; exact QuadraticMap.polar_comm _ _ _

section
variable (Q : QuadraticForm K (ι → K))

/-- `E(x, w)` is admissible and lies in `⁅isomQ, isomQ⁆`. -/
def OmE (x w : ι → K) : Prop :=
  ∃ h : (omegaEichData Q).Adm x w, eichGL h ∈ ⁅isomQ Q, isomQ Q⁆

/-- The quadratic map of `omegaEichData Q` is `Q`. -/
theorem omegaEichData_Q (v : ι → K) : (omegaEichData Q).Q v = Q v := rfl

/-- The bilinear form of `omegaEichData Q` is the polar form of `Q`. -/
theorem omegaEichData_B (u v : ι → K) : (omegaEichData Q).B u v = QuadraticMap.polarBilin Q u v :=
  rfl

/-- The isometry group of `omegaEichData Q` is contained in `isomQ Q`. -/
theorem omegaEichData_isom_le : (omegaEichData Q).Isom ≤ isomQ Q := fun _ hg => hg

variable {Q}

/-- An `OmE` pair is admissible for the Eichler data of `Q`. -/
theorem OmE.adm {x w : ι → K} (h : OmE Q x w) : (omegaEichData Q).Adm x w := h.1

/-- `OmE` is closed under addition in the second variable (Eichler transformations `E(x, ·)` are additive). -/
theorem OmE.add {x w w' : ι → K} (h : OmE Q x w) (h' : OmE Q x w') : OmE Q x (w + w') := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a.add b, by rw [← eichGL_mul a b]; exact Subgroup.mul_mem _ ha hb⟩

/-- `OmE Q x w` may be transported along an equality `w = w'`. -/
theorem OmE.of_eq {x w w' : ι → K} (h : OmE Q x w) (e : w = w') : OmE Q x w' := e ▸ h

/-- If `W` is stable under `⁅O, O⁆` and `OmE Q x w`, then `W` is stable under the Eichler map `E(x, w)`. -/
theorem OmE.eichFun_mem {x w : ι → K} (h : OmE Q x w) {W : Submodule K (ι → K)}
    (hW : ∀ g ∈ ⁅isomQ Q, isomQ Q⁆, ∀ v ∈ W, (g : Matrix ι ι K) *ᵥ v ∈ W) {v : ι → K}
    (hv : v ∈ W) : (omegaEichData Q).eichFun x w v ∈ W := by
  obtain ⟨a, ha⟩ := h
  have := hW _ ha v hv
  have e := gact_eichGL a v
  simp only [gact] at e
  rwa [e] at this

/-- If `X` commutes with `⁅O, O⁆` and `OmE Q x w`, then `X` commutes with the Eichler map `E(x, w)`. -/
theorem OmE.comm {x w : ι → K} (h : OmE Q x w) {X : Matrix ι ι K}
    (hX : ∀ g ∈ ⁅isomQ Q, isomQ Q⁆, X * (g : Matrix ι ι K) = (g : Matrix ι ι K) * X) (v : ι → K) :
    X *ᵥ (omegaEichData Q).eichFun x w v = (omegaEichData Q).eichFun x w (X *ᵥ v) := by
  obtain ⟨a, ha⟩ := h
  have := congrArg (fun M => M *ᵥ v) (hX _ ha)
  simp only [← Matrix.mulVec_mulVec] at this
  rw [← gact_eichGL a v, ← gact_eichGL a (X *ᵥ v)]
  exact this

/-- Commutator of an isometry fixing `x` with `E(x, y)`. -/
theorem omE_of_comm {g : GL ι K} (hg : g ∈ (omegaEichData Q).Isom) {x y : ι → K}
    (h : (omegaEichData Q).Adm x y) (hgx : gact g x = x)
    (h' : (omegaEichData Q).Adm x (gact g y - y)) : OmE Q x (gact g y - y) := by
  refine ⟨h', ?_⟩
  rw [← commutator_eichGL hg h hgx trivial h']
  have := Subgroup.commutator_mem_commutator (H₁ := isomQ Q) (H₂ := isomQ Q)
    (omegaEichData_isom_le Q hg) (omegaEichData_isom_le Q (eichGL_mem_Isom h))
  rwa [commutatorElement_def] at this

/-- Admissibility from the four scalar conditions. -/
theorem adm_mk {x w : ι → K} (hx : Q x = 0) (hxw : QuadraticMap.polarBilin Q x w = 0) :
    (omegaEichData Q).Adm x w := ⟨trivial, trivial, hx, hxw⟩

/-- The action of `E(z, a)`. -/
theorem eich_apply {z a : ι → K} (h : (omegaEichData Q).Adm z a) (v : ι → K) :
    gact (eichGL h) v = v + QuadraticMap.polarBilin Q v z • a -
      (QuadraticMap.polarBilin Q v a + Q a * QuadraticMap.polarBilin Q v z) • z := by
  rw [gact_eichGL]; rfl

/-- Key commutator: `⁅E(z,a), E(x,y)⁆ = E(x, B(y,z) a − (B(y,a) + Q(a) B(y,z)) z)`. -/
theorem omE_comm_key {x z a y : ι → K} (hx : Q x = 0) (hz : Q z = 0)
    (hxz : QuadraticMap.polarBilin Q x z = 0) (hxa : QuadraticMap.polarBilin Q x a = 0)
    (hza : QuadraticMap.polarBilin Q z a = 0) (hxy : QuadraticMap.polarBilin Q x y = 0) :
    OmE Q x (QuadraticMap.polarBilin Q y z • a -
      (QuadraticMap.polarBilin Q y a + Q a * QuadraticMap.polarBilin Q y z) • z) := by
  have hZ : (omegaEichData Q).Adm z a := adm_mk hz hza
  have hgx : gact (eichGL hZ) x = x := by
    rw [eich_apply, QuadraticMap.polarBilin_apply_apply] 
    have h1 : QuadraticMap.polar Q x z = 0 := hxz
    have h2 : QuadraticMap.polar Q x a = 0 := hxa
    simp [QuadraticMap.polarBilin_apply_apply, h1, h2]
  have key : gact (eichGL hZ) y - y = QuadraticMap.polarBilin Q y z • a -
      (QuadraticMap.polarBilin Q y a + Q a * QuadraticMap.polarBilin Q y z) • z := by
    rw [eich_apply]; abel
  have hxK : (omegaEichData Q).Adm x (gact (eichGL hZ) y - y) := by
    rw [key]
    refine adm_mk hx ?_
    simp only [map_sub, map_smul, smul_eq_mul, hxz, hxa, mul_zero, sub_zero]
  exact (omE_of_comm (eichGL_mem_Isom hZ) (adm_mk hx hxy) hgx hxK).of_eq key

/-- The polar form of a quadratic form is symmetric. -/
theorem pb_comm (u v : ι → K) :
    QuadraticMap.polarBilin Q u v = QuadraticMap.polarBilin Q v u := by
  simp only [QuadraticMap.polarBilin_apply_apply]; exact QuadraticMap.polar_comm _ _ _

/-- `E(x, c z) ∈ Ω` when `⟨x,z⟩^⊥` contains two vectors with nonzero pairing. -/
theorem omE_smul {x z a a' : ι → K} (hx : Q x = 0) (hz : Q z = 0)
    (hxz : QuadraticMap.polarBilin Q x z = 0) (hxa : QuadraticMap.polarBilin Q x a = 0)
    (hza : QuadraticMap.polarBilin Q z a = 0) (hxa' : QuadraticMap.polarBilin Q x a' = 0)
    (hza' : QuadraticMap.polarBilin Q z a' = 0) (hne : QuadraticMap.polarBilin Q a a' ≠ 0)
    (c : K) : OmE Q x (c • z) := by
  set β := QuadraticMap.polarBilin Q a a' with hβ
  have hβ' : QuadraticMap.polarBilin Q a' a = β := pb_comm _ _
  have hy1 : QuadraticMap.polarBilin Q x ((-c / β) • a') = 0 := by
    rw [map_smul, hxa', smul_zero]
  have h := omE_comm_key (Q := Q) (y := (-c / β) • a') hx hz hxz hxa hza hy1
  refine h.of_eq ?_
  have e1 : QuadraticMap.polarBilin Q ((-c / β) • a') z = 0 := by
    rw [map_smul, LinearMap.smul_apply, pb_comm a' z, hza', smul_zero]
  have e2 : QuadraticMap.polarBilin Q ((-c / β) • a') a = -c := by
    rw [map_smul, LinearMap.smul_apply, hβ', smul_eq_mul]; field_simp
  rw [e1, e2]; simp

/-- For singular `x, z` with `x ⊥ z`, `a ⊥ x, z`, and `y` with `B(x,y)=0`, `B(y,a)=0`, `B(y,z)=1`, the Eichler vector `a - Q a • z` is an `OmE` partner of `x`. -/
theorem omE_sub {x z a y : ι → K} (hx : Q x = 0) (hz : Q z = 0)
    (hxz : QuadraticMap.polarBilin Q x z = 0) (hxa : QuadraticMap.polarBilin Q x a = 0)
    (hza : QuadraticMap.polarBilin Q z a = 0) (hxy : QuadraticMap.polarBilin Q x y = 0)
    (hya : QuadraticMap.polarBilin Q y a = 0) (hyz : QuadraticMap.polarBilin Q y z = 1) :
    OmE Q x (a - Q a • z) := by
  have h := omE_comm_key (Q := Q) (y := y) hx hz hxz hxa hza hxy
  refine h.of_eq ?_
  rw [hya, hyz]; simp

/-- Under the hypotheses of `omE_sub` and two vectors `a₀, a₀'` in `⟨x,z⟩^⊥` with nonzero pairing, `OmE Q x a` holds for every `a ∈ ⟨x,z⟩^⊥`. -/
theorem omE_vec {x z a y a₀ a₀' : ι → K} (hx : Q x = 0) (hz : Q z = 0)
    (hxz : QuadraticMap.polarBilin Q x z = 0) (hxa : QuadraticMap.polarBilin Q x a = 0)
    (hza : QuadraticMap.polarBilin Q z a = 0) (hxy : QuadraticMap.polarBilin Q x y = 0)
    (hya : QuadraticMap.polarBilin Q y a = 0) (hyz : QuadraticMap.polarBilin Q y z = 1)
    (hxa₀ : QuadraticMap.polarBilin Q x a₀ = 0) (hza₀ : QuadraticMap.polarBilin Q z a₀ = 0)
    (hxa₀' : QuadraticMap.polarBilin Q x a₀' = 0) (hza₀' : QuadraticMap.polarBilin Q z a₀' = 0)
    (hne : QuadraticMap.polarBilin Q a₀ a₀' ≠ 0) : OmE Q x a := by
  have h1 := omE_sub hx hz hxz hxa hza hxy hya hyz
  have h2 := omE_smul hx hz hxz hxa₀ hza₀ hxa₀' hza₀' hne (Q a)
  exact (h1.add h2).of_eq (by abel)

/-- Two orthogonal hyperbolic pairs `(e₁,f₁)`, `(e₂,f₂)`. -/
structure OFrame (Q : QuadraticForm K (ι → K)) (e1 f1 e2 f2 : ι → K) : Prop where
  q1 : Q e1 = 0
  q2 : Q f1 = 0
  q3 : Q e2 = 0
  q4 : Q f2 = 0
  b1 : QuadraticMap.polarBilin Q e1 f1 = 1
  b2 : QuadraticMap.polarBilin Q e2 f2 = 1
  c1 : QuadraticMap.polarBilin Q e1 e2 = 0
  c2 : QuadraticMap.polarBilin Q e1 f2 = 0
  c3 : QuadraticMap.polarBilin Q f1 e2 = 0
  c4 : QuadraticMap.polarBilin Q f1 f2 = 0

/-- A singular vector is orthogonal to itself for the polar form. -/
theorem pb_self_of_singular {x : ι → K} (hx : Q x = 0) : QuadraticMap.polarBilin Q x x = 0 :=
  (omegaEichData Q).Bxx x trivial hx

/-- All sixteen pairings of a frame. -/
theorem OFrame.vals {e1 f1 e2 f2 : ι → K} (F : OFrame Q e1 f1 e2 f2) :
    QuadraticMap.polarBilin Q e1 e1 = 0 ∧ QuadraticMap.polarBilin Q e1 f1 = 1 ∧
    QuadraticMap.polarBilin Q e1 e2 = 0 ∧ QuadraticMap.polarBilin Q e1 f2 = 0 ∧
    QuadraticMap.polarBilin Q f1 e1 = 1 ∧ QuadraticMap.polarBilin Q f1 f1 = 0 ∧
    QuadraticMap.polarBilin Q f1 e2 = 0 ∧ QuadraticMap.polarBilin Q f1 f2 = 0 ∧
    QuadraticMap.polarBilin Q e2 e1 = 0 ∧ QuadraticMap.polarBilin Q e2 f1 = 0 ∧
    QuadraticMap.polarBilin Q e2 e2 = 0 ∧ QuadraticMap.polarBilin Q e2 f2 = 1 ∧
    QuadraticMap.polarBilin Q f2 e1 = 0 ∧ QuadraticMap.polarBilin Q f2 f1 = 0 ∧
    QuadraticMap.polarBilin Q f2 e2 = 1 ∧ QuadraticMap.polarBilin Q f2 f2 = 0 :=
  ⟨pb_self_of_singular F.q1, F.b1, F.c1, F.c2, (pb_comm _ _).trans F.b1,
    pb_self_of_singular F.q2, F.c3, F.c4, (pb_comm _ _).trans F.c1, (pb_comm _ _).trans F.c3,
    pb_self_of_singular F.q3, F.b2, (pb_comm _ _).trans F.c2, (pb_comm _ _).trans F.c4,
    (pb_comm _ _).trans F.b2, pb_self_of_singular F.q4⟩

/-- Swapping `e₁` and `f₁` preserves an `OFrame`. -/
theorem OFrame.swap1 {e1 f1 e2 f2 : ι → K} (F : OFrame Q e1 f1 e2 f2) : OFrame Q f1 e1 e2 f2 := by
  obtain ⟨p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41, p42, p43, p44⟩ := F.vals
  exact ⟨F.q2, F.q1, F.q3, F.q4, p21, F.b2, F.c3, F.c4, F.c1, F.c2⟩

/-- Swapping `e₂` and `f₂` preserves an `OFrame`. -/
theorem OFrame.swap2 {e1 f1 e2 f2 : ι → K} (F : OFrame Q e1 f1 e2 f2) : OFrame Q e1 f1 f2 e2 := by
  obtain ⟨p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41, p42, p43, p44⟩ := F.vals
  exact ⟨F.q1, F.q2, F.q4, F.q3, F.b1, p43, F.c2, F.c1, F.c4, F.c3⟩

/-- Exchanging the two hyperbolic pairs preserves an `OFrame`. -/
theorem OFrame.swapP {e1 f1 e2 f2 : ι → K} (F : OFrame Q e1 f1 e2 f2) : OFrame Q e2 f2 e1 f1 := by
  obtain ⟨p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41, p42, p43, p44⟩ := F.vals
  exact ⟨F.q3, F.q4, F.q1, F.q2, F.b2, F.b1, p31, p32, p41, p42⟩

/-- A complement `U` of the frame: orthogonal, projection, nondegenerate, dimension `≥ 2`. -/
structure UData (Q : QuadraticForm K (ι → K)) (e1 f1 e2 f2 : ι → K) (U : (ι → K) → Prop) : Prop where
  ort : ∀ a, U a → QuadraticMap.polarBilin Q a e1 = 0 ∧ QuadraticMap.polarBilin Q a f1 = 0 ∧
    QuadraticMap.polarBilin Q a e2 = 0 ∧ QuadraticMap.polarBilin Q a f2 = 0
  proj : ∀ v, U (v - QuadraticMap.polarBilin Q v f1 • e1 - QuadraticMap.polarBilin Q v e1 • f1 -
    QuadraticMap.polarBilin Q v f2 • e2 - QuadraticMap.polarBilin Q v e2 • f2)
  nd : ∀ a, U a → a ≠ 0 → ∃ a', U a' ∧ QuadraticMap.polarBilin Q a a' ≠ 0
  dim : ∀ w, ∃ a, U a ∧ a ≠ 0 ∧ QuadraticMap.polarBilin Q w a = 0

/-- Swapping `e₁` and `f₁` preserves `UData`. -/
theorem UData.swap1 {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop} (d : UData Q e1 f1 e2 f2 U) :
    UData Q f1 e1 e2 f2 U where
  ort a ha := by obtain ⟨h1, h2, h3, h4⟩ := d.ort a ha; exact ⟨h2, h1, h3, h4⟩
  proj v := by
    exact cast (congrArg U (by abel)) (d.proj v)
  nd := d.nd
  dim := d.dim

/-- Swapping `e₂` and `f₂` preserves `UData`. -/
theorem UData.swap2 {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop} (d : UData Q e1 f1 e2 f2 U) :
    UData Q e1 f1 f2 e2 U where
  ort a ha := by obtain ⟨h1, h2, h3, h4⟩ := d.ort a ha; exact ⟨h1, h2, h4, h3⟩
  proj v := by
    exact cast (congrArg U (by abel)) (d.proj v)
  nd := d.nd
  dim := d.dim

/-- Exchanging the two hyperbolic pairs preserves `UData`. -/
theorem UData.swapP {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop} (d : UData Q e1 f1 e2 f2 U) :
    UData Q e2 f2 e1 f1 U where
  ort a ha := by obtain ⟨h1, h2, h3, h4⟩ := d.ort a ha; exact ⟨h3, h4, h1, h2⟩
  proj v := by
    exact cast (congrArg U (by abel)) (d.proj v)
  nd := d.nd
  dim := d.dim

/-- The root elements used. -/
def AllRoots (Q : QuadraticForm K (ι → K)) (e1 f1 e2 f2 : ι → K) (U : (ι → K) → Prop) : Prop :=
  (OmE Q e1 e2 ∧ OmE Q e1 f2 ∧ OmE Q f1 e2 ∧ OmE Q f1 f2 ∧ OmE Q e2 e1 ∧ OmE Q e2 f1 ∧
    OmE Q f2 e1 ∧ OmE Q f2 f1) ∧
  ∀ a, U a → OmE Q e1 a ∧ OmE Q f1 a ∧ OmE Q e2 a ∧ OmE Q f2 a

/-- Swapping `e₁` and `f₁` preserves `AllRoots`. -/
theorem AllRoots.swap1 {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop}
    (h : AllRoots Q e1 f1 e2 f2 U) : AllRoots Q f1 e1 e2 f2 U := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hU⟩ := h
  exact ⟨⟨h3, h4, h1, h2, h6, h5, h8, h7⟩, fun a ha => by
    obtain ⟨u1, u2, u3, u4⟩ := hU a ha; exact ⟨u2, u1, u3, u4⟩⟩

/-- Exchanging the two hyperbolic pairs preserves `AllRoots`. -/
theorem AllRoots.swapP {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop}
    (h : AllRoots Q e1 f1 e2 f2 U) : AllRoots Q e2 f2 e1 f1 U := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hU⟩ := h
  exact ⟨⟨h5, h6, h7, h8, h1, h2, h3, h4⟩, fun a ha => by
    obtain ⟨u1, u2, u3, u4⟩ := hU a ha; exact ⟨u3, u4, u1, u2⟩⟩

/-- Roots for `x = e₁`, `z = e₂`. -/
theorem roots_aux {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop} (F : OFrame Q e1 f1 e2 f2)
    (d : UData Q e1 f1 e2 f2 U) : OmE Q e1 e2 ∧ ∀ a, U a → OmE Q e1 a := by
  obtain ⟨p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41, p42, p43, p44⟩ := F.vals
  obtain ⟨a₀, ha₀, ha₀0, -⟩ := d.dim 0
  obtain ⟨a₀', ha₀', hne⟩ := d.nd a₀ ha₀ ha₀0
  obtain ⟨o1, o2, o3, o4⟩ := d.ort a₀ ha₀
  obtain ⟨o1', o2', o3', o4'⟩ := d.ort a₀' ha₀'
  refine ⟨?_, fun a ha => ?_⟩
  · have := omE_smul (x := e1) (z := e2) (a := a₀) (a' := a₀') F.q1 F.q3 p13
      ((pb_comm _ _).trans o1) ((pb_comm _ _).trans o3) ((pb_comm _ _).trans o1')
      ((pb_comm _ _).trans o3') hne 1
    rwa [one_smul] at this
  · obtain ⟨u1, u2, u3, u4⟩ := d.ort a ha
    exact omE_vec (x := e1) (z := e2) (a := a) (y := f2) (a₀ := a₀) (a₀' := a₀') F.q1 F.q3 p13
      ((pb_comm _ _).trans u1) ((pb_comm _ _).trans u3) p14 ((pb_comm _ _).trans u4) p43
      ((pb_comm _ _).trans o1) ((pb_comm _ _).trans o3) ((pb_comm _ _).trans o1')
      ((pb_comm _ _).trans o3') hne

/-- Given an orthogonal pair of hyperbolic pairs and a suitable complement `U`, all the root elements in `AllRoots` lie in `⁅O, O⁆`. -/
theorem allRoots {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop} (F : OFrame Q e1 f1 e2 f2)
    (d : UData Q e1 f1 e2 f2 U) : AllRoots Q e1 f1 e2 f2 U := by
  refine ⟨⟨(roots_aux F d).1, (roots_aux F.swap2 d.swap2).1, (roots_aux F.swap1 d.swap1).1,
    (roots_aux F.swap1.swap2 d.swap1.swap2).1, (roots_aux F.swapP d.swapP).1,
    (roots_aux F.swapP.swap2 d.swapP.swap2).1, (roots_aux F.swapP.swap1 d.swapP.swap1).1,
    (roots_aux F.swapP.swap1.swap2 d.swapP.swap1.swap2).1⟩, fun a ha => ?_⟩
  exact ⟨(roots_aux F d).2 a ha, (roots_aux F.swap1 d.swap1).2 a ha,
    (roots_aux F.swapP d.swapP).2 a ha, (roots_aux F.swapP.swap1 d.swapP.swap1).2 a ha⟩

/-- Explicit formula for the Eichler map of `omegaEichData Q`: `v ↦ v + B(v,x) t - (B(v,t) + Q(t) B(v,x)) x`. -/
theorem ef_apply (x t v : ι → K) : (omegaEichData Q).eichFun x t v =
    v + QuadraticMap.polarBilin Q v x • t -
      (QuadraticMap.polarBilin Q v t + Q t * QuadraticMap.polarBilin Q v x) • x := rfl

section irred
variable {W : Submodule K (ι → K)}
  {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop}
  (hinv : ∀ x w, OmE Q x w → ∀ v ∈ W, (omegaEichData Q).eichFun x w v ∈ W)

include hinv in
/-- A subspace stable under all `OmE` Eichler maps and containing `e₁` is the whole space. -/
theorem top_of_e1 (F : OFrame Q e1 f1 e2 f2) (d : UData Q e1 f1 e2 f2 U)
    (R : AllRoots Q e1 f1 e2 f2 U) (he : e1 ∈ W) : W = ⊤ := by
  obtain ⟨p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41, p42, p43, p44⟩ := F.vals
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, rU⟩ := R
  have he2 : e2 ∈ W := by
    have := W.sub_mem (hinv _ _ r3 e1 he) he
    simp only [ef_apply, p12, p13, F.q3] at this
    convert this using 1; module
  have hf2 : f2 ∈ W := by
    have := W.sub_mem (hinv _ _ r4 e1 he) he
    simp only [ef_apply, p12, p14, F.q4] at this
    convert this using 1; module
  have hf1 : f1 ∈ W := by
    have := W.sub_mem (hinv _ _ r6 f2 hf2) hf2
    simp only [ef_apply, p43, p42, F.q2] at this
    convert this using 1; module
  have hU : ∀ a, U a → a ∈ W := by
    intro a ha
    obtain ⟨u1, u2, u3, u4⟩ := d.ort a ha
    have := W.sub_mem (hinv _ _ (rU a ha).2.1 e1 he) he
    simp only [ef_apply, p12, (pb_comm e1 a).trans u1] at this
    have h2 := W.add_mem this (W.smul_mem (Q a) hf1)
    convert h2 using 1; module
  rw [eq_top_iff]
  intro v _
  have hv := hU _ (d.proj v)
  have h3 : v = (v - QuadraticMap.polarBilin Q v f1 • e1 - QuadraticMap.polarBilin Q v e1 • f1 -
    QuadraticMap.polarBilin Q v f2 • e2 - QuadraticMap.polarBilin Q v e2 • f2) +
    QuadraticMap.polarBilin Q v f1 • e1 + QuadraticMap.polarBilin Q v e1 • f1 +
    QuadraticMap.polarBilin Q v f2 • e2 + QuadraticMap.polarBilin Q v e2 • f2 := by abel
  rw [h3]
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem hv (W.smul_mem _ he)) (W.smul_mem _ hf1))
    (W.smul_mem _ he2)) (W.smul_mem _ hf2)

include hinv in
/-- A stable subspace containing a vector `w` with `B(w, e₁) ≠ 0` contains `e₁`. -/
theorem mem_of_ne (F : OFrame Q e1 f1 e2 f2) (d : UData Q e1 f1 e2 f2 U)
    (R : AllRoots Q e1 f1 e2 f2 U) {w : ι → K} (hw : w ∈ W)
    (hne : QuadraticMap.polarBilin Q w e1 ≠ 0) : e1 ∈ W := by
  obtain ⟨p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41, p42, p43, p44⟩ := F.vals
  obtain ⟨-, rU⟩ := R
  obtain ⟨a, ha, ha0, hwa⟩ := d.dim w
  set β := QuadraticMap.polarBilin Q w e1 with hβ
  have hw' : β • a - (Q a * β) • e1 ∈ W := by
    have := W.sub_mem (hinv _ _ (rU a ha).1 w hw) hw
    simp only [ef_apply, hwa, ← hβ] at this
    convert this using 1; module
  obtain ⟨u1, u2, u3, u4⟩ := d.ort a ha
  obtain ⟨a', ha', hne'⟩ := d.nd a ha ha0
  obtain ⟨v1, v2, v3, v4⟩ := d.ort a' ha'
  have hpe : QuadraticMap.polarBilin Q (β • a - (Q a * β) • e1) e1 = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, u1, p11]
    ring
  have hpa : QuadraticMap.polarBilin Q (β • a - (Q a * β) • e1) a' =
      β * QuadraticMap.polarBilin Q a a' := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      (pb_comm e1 a').trans v1]
    ring
  have h2 := W.sub_mem (hinv _ _ (rU a' ha').1 _ hw') hw'
  simp only [ef_apply, hpe, hpa] at h2
  have h3 : (β * QuadraticMap.polarBilin Q a a') • e1 ∈ W := by
    convert W.neg_mem h2 using 1; module
  exact (Submodule.smul_mem_iff W (mul_ne_zero hne hne')).1 h3

include hinv in
/-- A stable subspace containing a nonzero vector of the complement `U` contains `e₁`. -/
theorem mem_of_U (F : OFrame Q e1 f1 e2 f2) (d : UData Q e1 f1 e2 f2 U)
    (R : AllRoots Q e1 f1 e2 f2 U) {w : ι → K} (hw : w ∈ W) (hU : U w) (h0 : w ≠ 0) :
    e1 ∈ W := by
  obtain ⟨-, rU⟩ := R
  obtain ⟨a', ha', hne'⟩ := d.nd w hU h0
  obtain ⟨u1, u2, u3, u4⟩ := d.ort w hU
  have h2 := W.sub_mem (hinv _ _ (rU a' ha').1 _ hw) hw
  simp only [ef_apply, u1] at h2
  have h3 : (QuadraticMap.polarBilin Q w a') • e1 ∈ W := by
    convert W.neg_mem h2 using 1; module
  exact (Submodule.smul_mem_iff W hne').1 h3

include hinv in
/-- A nonzero subspace stable under all `OmE` Eichler maps is the whole space (irreducibility of `Ω`). -/
theorem eq_top_of_roots (F : OFrame Q e1 f1 e2 f2) (d : UData Q e1 f1 e2 f2 U)
    (R : AllRoots Q e1 f1 e2 f2 U) (hW : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  by_cases h1 : QuadraticMap.polarBilin Q w e1 ≠ 0
  · exact top_of_e1 hinv F d R (mem_of_ne hinv F d R hw h1)
  by_cases h2 : QuadraticMap.polarBilin Q w f1 ≠ 0
  · exact top_of_e1 hinv F.swap1 d.swap1 R.swap1 (mem_of_ne hinv F.swap1 d.swap1 R.swap1 hw h2)
  by_cases h3 : QuadraticMap.polarBilin Q w e2 ≠ 0
  · exact top_of_e1 hinv F.swapP d.swapP R.swapP (mem_of_ne hinv F.swapP d.swapP R.swapP hw h3)
  by_cases h4 : QuadraticMap.polarBilin Q w f2 ≠ 0
  · exact top_of_e1 hinv F.swapP.swap1 d.swapP.swap1 R.swapP.swap1
      (mem_of_ne hinv F.swapP.swap1 d.swapP.swap1 R.swapP.swap1 hw h4)
  push Not at h1 h2 h3 h4
  have hU := d.proj w
  rw [h1, h2, h3, h4] at hU
  simp only [zero_smul, sub_zero] at hU
  exact top_of_e1 hinv F d R (mem_of_U hinv F d R hw hU hw0)

end irred

section comm
variable {X : Matrix ι ι K}
  (hC : ∀ x w, OmE Q x w → ∀ v, X *ᵥ (omegaEichData Q).eichFun x w v =
    (omegaEichData Q).eichFun x w (X *ᵥ v))

/-- If `c • u = d • u` and `B(u, y) ≠ 0` for some `y`, then `c = d`. -/
theorem pair_cancel {u y : ι → K} {c d : K} (h : c • u = d • u)
    (hy : QuadraticMap.polarBilin Q u y ≠ 0) : c = d := by
  have := congrArg (fun z => QuadraticMap.polarBilin Q z y) h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  exact mul_right_cancel₀ hy this

include hC in
/-- If `X` commutes with the Eichler maps, is an eigenvector-multiplier on `p` and `x` with `B(p,x)=1`, and `B(p,t)=0`, then `X t = cp • t + Q(t)(cx - cp) • x`. -/
theorem comm_transfer {x p t : ι → K} (h : OmE Q x t) {cp cx : K} (hp : X *ᵥ p = cp • p)
    (hx : X *ᵥ x = cx • x) (hpx : QuadraticMap.polarBilin Q p x = 1)
    (hpt : QuadraticMap.polarBilin Q p t = 0) :
    X *ᵥ t = cp • t + (Q t * (cx - cp)) • x := by
  have := hC x t h p
  simp only [ef_apply, hpx, hpt, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hp, hx,
    map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  linear_combination (norm := module) this

/-- A vector orthogonal to the frame (except `f₁`-direction free) and to `U`... decomposition. -/
theorem decomp_eq {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop} (d : UData Q e1 f1 e2 f2 U)
    (F : OFrame Q e1 f1 e2 f2) (v : ι → K) :
    v = (v - QuadraticMap.polarBilin Q v f1 • e1 - QuadraticMap.polarBilin Q v e1 • f1 -
    QuadraticMap.polarBilin Q v f2 • e2 - QuadraticMap.polarBilin Q v e2 • f2) +
    QuadraticMap.polarBilin Q v f1 • e1 + QuadraticMap.polarBilin Q v e1 • f1 +
    QuadraticMap.polarBilin Q v f2 • e2 + QuadraticMap.polarBilin Q v e2 • f2 := by abel

/-- A vector orthogonal to the complement `U` has vanishing projection onto the complement of the frame. -/
theorem proj_eq_zero {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop} (d : UData Q e1 f1 e2 f2 U)
    (F : OFrame Q e1 f1 e2 f2) (v : ι → K) (hv : ∀ a, U a → QuadraticMap.polarBilin Q v a = 0) :
    v - QuadraticMap.polarBilin Q v f1 • e1 - QuadraticMap.polarBilin Q v e1 • f1 -
    QuadraticMap.polarBilin Q v f2 • e2 - QuadraticMap.polarBilin Q v e2 • f2 = 0 := by
  by_contra hu
  obtain ⟨a', ha', hne⟩ := d.nd _ (d.proj v) hu
  obtain ⟨v1, v2, v3, v4⟩ := d.ort a' ha'
  apply hne
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    (pb_comm e1 a').trans v1, (pb_comm f1 a').trans v2, (pb_comm e2 a').trans v3,
    (pb_comm f2 a').trans v4, hv a' ha']
  ring

include hC in
/-- A matrix commuting with all `OmE` Eichler maps has `e₁` as an eigenvector. -/
theorem eigen_e1 {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop} (F : OFrame Q e1 f1 e2 f2)
    (d : UData Q e1 f1 e2 f2 U) (R : AllRoots Q e1 f1 e2 f2 U) :
    ∃ c : K, X *ᵥ e1 = c • e1 := by
  obtain ⟨p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41, p42, p43, p44⟩ := F.vals
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, rU⟩ := R
  set v := X *ᵥ e1 with hv
  have k1 := hC e1 e2 r1 e1
  simp only [ef_apply, p11, p13, F.q3, zero_smul, zero_add, mul_zero, sub_zero, add_zero,
    ← hv] at k1
  have k2 := hC e1 f2 r2 e1
  simp only [ef_apply, p11, p14, F.q4, zero_smul, zero_add, mul_zero, sub_zero, add_zero,
    ← hv] at k2
  have k1' : QuadraticMap.polarBilin Q v e1 • e2 - QuadraticMap.polarBilin Q v e2 • e1 = 0 := by
    linear_combination (norm := module) (-1 : K) • k1
  have k2' : QuadraticMap.polarBilin Q v e1 • f2 - QuadraticMap.polarBilin Q v f2 • e1 = 0 := by
    linear_combination (norm := module) (-1 : K) • k2
  have a1 : QuadraticMap.polarBilin Q v e2 = 0 := by
    have := congrArg (fun z => QuadraticMap.polarBilin Q z f1) k1'
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, p32,
      p12, LinearMap.zero_apply, map_zero] at this
    linear_combination -this
  have a2 : QuadraticMap.polarBilin Q v f2 = 0 := by
    have := congrArg (fun z => QuadraticMap.polarBilin Q z f1) k2'
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, p42,
      p12, LinearMap.zero_apply, map_zero] at this
    linear_combination -this
  have a0 : QuadraticMap.polarBilin Q v e1 = 0 := by
    have := congrArg (fun z => QuadraticMap.polarBilin Q z f2) k1'
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, p34,
      p14, LinearMap.zero_apply, map_zero] at this
    linear_combination this
  have a3 : ∀ a, U a → QuadraticMap.polarBilin Q v a = 0 := by
    intro a ha
    have k3 := hC e1 a (rU a ha).1 e1
    obtain ⟨u1, u2, u3, u4⟩ := d.ort a ha
    simp only [ef_apply, p11, (pb_comm e1 a).trans u1, zero_smul, zero_add, mul_zero, sub_zero,
      add_zero, ← hv] at k3
    have k3' : QuadraticMap.polarBilin Q v e1 • a - (QuadraticMap.polarBilin Q v a +
        Q a * QuadraticMap.polarBilin Q v e1) • e1 = 0 := by
      linear_combination (norm := module) (-1 : K) • k3
    rw [a0] at k3'
    have := congrArg (fun z => QuadraticMap.polarBilin Q z f1) k3'
    simp only [map_sub, map_neg, map_smul, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, p12,
      u2, LinearMap.zero_apply, map_zero, zero_smul, zero_sub, zero_mul, mul_zero, add_zero] at this
    simpa using this
  have h0 := proj_eq_zero d F v a3
  rw [a0, a1, a2] at h0
  exact ⟨QuadraticMap.polarBilin Q v f1, by
    simp only [zero_smul, sub_zero] at h0
    exact sub_eq_zero.1 h0⟩

include hC in
/-- A matrix commuting with all `OmE` Eichler maps is scalar (the scalar commutant of `Ω`). -/
theorem scalar_of_roots {e1 f1 e2 f2 : ι → K} {U : (ι → K) → Prop} (F : OFrame Q e1 f1 e2 f2)
    (d : UData Q e1 f1 e2 f2 U) (R : AllRoots Q e1 f1 e2 f2 U) :
    ∃ c : K, X = c • (1 : Matrix ι ι K) := by
  obtain ⟨c1, h1⟩ := eigen_e1 hC F d R
  obtain ⟨c2, h2⟩ := eigen_e1 hC F.swap1 d.swap1 R.swap1
  obtain ⟨c3, h3⟩ := eigen_e1 hC F.swapP d.swapP R.swapP
  obtain ⟨c4, h4⟩ := eigen_e1 hC F.swapP.swap1 d.swapP.swap1 R.swapP.swap1
  obtain ⟨p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41, p42, p43, p44⟩ := F.vals
  have R' := R
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, rU⟩ := R'
  have t3 := comm_transfer hC r1 h2 h1 p21 p23
  have t4 := comm_transfer hC r2 h2 h1 p21 p24
  have t1 := comm_transfer hC r5 h4 h3 p43 p41
  simp only [F.q3, F.q4, F.q1, zero_mul, zero_smul, add_zero] at t3 t4 t1
  have e32 : c3 = c2 := pair_cancel (y := f2) (h3.symm.trans t3) (by rw [p34]; exact one_ne_zero)
  have e42 : c4 = c2 := pair_cancel (y := e2) (h4.symm.trans t4) (by rw [p43]; exact one_ne_zero)
  have e14 : c1 = c4 := pair_cancel (y := f1) (h1.symm.trans t1) (by rw [p12]; exact one_ne_zero)
  have hU : ∀ a, U a → X *ᵥ a = c2 • a := by
    intro a ha
    obtain ⟨u1, u2, u3, u4⟩ := d.ort a ha
    have := comm_transfer hC (rU a ha).1 h2 h1 p21 ((pb_comm f1 a).trans u2)
    rw [this, e14, e42]; simp
  refine ⟨c2, ?_⟩
  have hX : ∀ v, X *ᵥ v = c2 • v := by
    intro v
    have hv := decomp_eq d F v
    have hXu := hU _ (d.proj v)
    set u := v - QuadraticMap.polarBilin Q v f1 • e1 - QuadraticMap.polarBilin Q v e1 • f1 -
      QuadraticMap.polarBilin Q v f2 • e2 - QuadraticMap.polarBilin Q v e2 • f2 with hu
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hXu, h1, h2,
      h3, h4, e14, e42, e32]
    module
  ext i j
  have := congrFun (hX (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    using this

end comm

/-- The complement `U` of a frame, as a predicate. -/
def FrameU (Q : QuadraticForm K (ι → K)) (e1 f1 e2 f2 : ι → K) (a : ι → K) : Prop :=
  QuadraticMap.polarBilin Q a e1 = 0 ∧ QuadraticMap.polarBilin Q a f1 = 0 ∧
    QuadraticMap.polarBilin Q a e2 = 0 ∧ QuadraticMap.polarBilin Q a f2 = 0

/-- The complement of a frame in a nondegenerate form of dimension `≥ 6` carries `UData`. -/
theorem uData_of_frame (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {e1 f1 e2 f2 : ι → K} (F : OFrame Q e1 f1 e2 f2) (hdim : 6 ≤ Fintype.card ι) :
    UData Q e1 f1 e2 f2 (FrameU Q e1 f1 e2 f2) := by
  obtain ⟨p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41, p42, p43, p44⟩ := F.vals
  have hproj : ∀ v, FrameU Q e1 f1 e2 f2 (v - QuadraticMap.polarBilin Q v f1 • e1 -
      QuadraticMap.polarBilin Q v e1 • f1 - QuadraticMap.polarBilin Q v f2 • e2 -
      QuadraticMap.polarBilin Q v e2 • f2) := by
    intro v
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        (pb_comm e1 e1), p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41, p42,
        p43, p44]
      first
        | (rw [pb_comm v e1]; ring) | (rw [pb_comm v f1]; ring) | (rw [pb_comm v e2]; ring)
        | (rw [pb_comm v f2]; ring)
  have hdecomp : ∀ v : ι → K, v = (v - QuadraticMap.polarBilin Q v f1 • e1 -
      QuadraticMap.polarBilin Q v e1 • f1 - QuadraticMap.polarBilin Q v f2 • e2 -
      QuadraticMap.polarBilin Q v e2 • f2) + QuadraticMap.polarBilin Q v f1 • e1 +
      QuadraticMap.polarBilin Q v e1 • f1 + QuadraticMap.polarBilin Q v f2 • e2 +
      QuadraticMap.polarBilin Q v e2 • f2 := fun v => by abel
  refine ⟨fun a ha => ha, hproj, ?_, ?_⟩
  · intro a ha ha0
    by_contra hcon
    push Not at hcon
    apply ha0
    refine hnd.1 a fun v => ?_
    rw [hdecomp v]
    simp only [map_add, map_smul, smul_eq_mul, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
      hcon _ (hproj v), mul_zero, add_zero]
  · intro w
    let Usub : Submodule K (ι → K) :=
      { carrier := {a | FrameU Q e1 f1 e2 f2 a}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_setOf_eq, FrameU, map_add, LinearMap.add_apply] at *
          rw [hx.1, hy.1, hx.2.1, hy.2.1, hx.2.2.1, hy.2.2.1, hx.2.2.2, hy.2.2.2]
          simp
        zero_mem' := by simp [FrameU]
        smul_mem' := fun c x hx => by
          simp only [Set.mem_setOf_eq, FrameU, map_smul, LinearMap.smul_apply, smul_eq_mul] at *
          rw [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
          simp }
    let S := Submodule.span K (Set.range ![e1, f1, e2, f2])
    have hS : Module.finrank K S ≤ 4 := by
      exact (finrank_range_le_card (R := K) ![e1, f1, e2, f2]).trans (by simp)
    have hcover : Usub ⊔ S = ⊤ := by
      rw [eq_top_iff]
      intro v _
      rw [hdecomp v]
      have mS : ∀ (c : K) (x : ι → K), x ∈ Set.range ![e1, f1, e2, f2] → c • x ∈ S :=
        fun c x hx => S.smul_mem c (Submodule.subset_span hx)
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_left (hproj v)) (Submodule.mem_sup_right (mS _ _ ⟨0, rfl⟩)))
        (Submodule.mem_sup_right (mS _ _ ⟨1, rfl⟩))) (Submodule.mem_sup_right (mS _ _ ⟨2, rfl⟩)))
        (Submodule.mem_sup_right (mS _ _ ⟨3, rfl⟩))
    have hfin : Module.finrank K (ι → K) ≤ Module.finrank K Usub + Module.finrank K S := by
      have := Submodule.finrank_add_le_finrank_add_finrank Usub S
      rw [hcover, finrank_top] at this
      exact this
    rw [Module.finrank_fintype_fun_eq_card] at hfin
    have hU2 : 2 ≤ Module.finrank K Usub := by omega
    let φ : Usub →ₗ[K] K := (QuadraticMap.polarBilin Q w).comp Usub.subtype
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hr : Module.finrank K (LinearMap.range φ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa using this
    have hk : 0 < Module.finrank K (LinearMap.ker φ) := by omega
    have hker : LinearMap.ker φ ≠ ⊥ := fun h => by rw [h] at hk; simp at hk
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    refine ⟨x.1, x.2, fun h0 => hx0 (Subtype.ext h0), ?_⟩
    simpa [φ] using hx

end
end NikolovSegal.MS.Forms
