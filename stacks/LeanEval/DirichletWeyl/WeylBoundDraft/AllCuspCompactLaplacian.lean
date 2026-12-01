module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNegativeResidual
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLogTestLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCompactLaplacian
open Classical Complex MeasureTheory AllCuspLogPackets CompactLogCuspTests
open AllCuspCompactSynthesis EffectiveNebentypus LogarithmicCompactOperator
open scoped ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual real logarithmic Laplacian test obtained from the original normalized height test. -/
def lapReal (g : CompactLogCuspTests.Test) : CompactLogCuspTests.Test :=
  ofHeight (OriginalIncompleteLaplacian.lapTest (toHeight g))

lemma toHeight_lapReal (g : CompactLogCuspTests.Test) :
    toHeight (lapReal g)=OriginalIncompleteLaplacian.lapTest (toHeight g) :=
  toHeight_ofHeight _

lemma lift_profile (φ : PositiveTestSpace.space) :
    LogarithmicL2Functions.lift (NormalizedIncompleteLaplacian.profile φ).val=
      fun r=>((ofHeight φ).val r:ℂ) := by
  funext r
  simp only [LogarithmicL2Functions.lift,NormalizedIncompleteLaplacian.profile_apply,
    ofHeight_apply,Complex.ofReal_mul]

lemma lapReal_op (g : CompactLogCuspTests.Test) :
    (fun r=>((lapReal g).val r:ℂ))=op (fun r=>(g.val r:ℂ)) := by
  funext r
  have h := NormalizedIncompleteLaplacian.log_profile_lapTest (toHeight g) r
  change LogarithmicL2Functions.lift (NormalizedIncompleteLaplacian.profile
    (OriginalIncompleteLaplacian.lapTest (toHeight g))).val r=
      -deriv (deriv (LogarithmicL2Functions.lift (NormalizedIncompleteLaplacian.profile (toHeight g)).val)) r+
        (1/4:ℂ)*LogarithmicL2Functions.lift (NormalizedIncompleteLaplacian.profile (toHeight g)).val r at h
  rw [lift_profile] at h
  have hi : LogarithmicL2Functions.lift (NormalizedIncompleteLaplacian.profile (toHeight g)).val=
      fun r=>(g.val r:ℂ) := lift_toHeight g
  simpa only [hi,lapReal,op] using h

def realTest (g : CompactLogCuspTests.Test) : CompactSmoothL2Tests.space :=
  ⟨fun r=>(g.val r:ℂ),Complex.ofRealCLM.contDiff.comp g.property.1,
    g.property.2.comp_left (show ((0:ℝ):ℂ)=0 from rfl)⟩

lemma packet_real (i : SingularCusp χ) (g : CompactLogCuspTests.Test) :
    packetLinear χ i (realTest g)=AllCuspLogPackets.packet χ i g :=
  AllCuspComplexLogPackets.packet_ofReal χ i g

/-- The literal -d²+1/4 operator on genuine compact complex logarithmic tests. -/
def logOp : CompactSmoothL2Tests.space→ₗ[ℂ] CompactSmoothL2Tests.space where
  toFun g := ⟨op g.val,op_smooth g.property.1,op_compact g.property.2⟩
  map_add' g h := Subtype.ext (op_add g.property.1 h.property.1)
  map_smul' c g := Subtype.ext (op_smul c g.val)

lemma logOp_real (g : CompactLogCuspTests.Test) : logOp (realTest g)=realTest (lapReal g) :=
  Subtype.ext (lapReal_op g).symm

lemma real_action (i : SingularCusp χ) (g : CompactLogCuspTests.Test) :
    ∃ hd : packetLinear χ i (realTest g)∈AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨packetLinear χ i (realTest g),hd⟩=packetLinear χ i (logOp (realTest g)) := by
  simp only [logOp_real,packet_real]
  change ∃ hd : OriginalIncompleteEisenstein.value χ (RationalCuspAtlas.matrix i.val) (toHeight g)∈_,
    AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
      ⟨OriginalIncompleteEisenstein.value χ (RationalCuspAtlas.matrix i.val) (toHeight g),hd⟩=
        OriginalIncompleteEisenstein.value χ (RationalCuspAtlas.matrix i.val) (toHeight (lapReal g))
  rw [toHeight_lapReal]
  exact OriginalIncompleteLaplacian.laplacian_value χ (RationalCuspAtlas.matrix i.val) i.property (toHeight g)

lemma test_parts (g : CompactSmoothL2Tests.space) :
    g=realTest (AllCuspComplexLogPackets.realPart (test g))+
      I • realTest (AllCuspComplexLogPackets.imagPart (test g)) := by
  apply Subtype.ext
  funext r
  change g.val r=((g.val r).re:ℂ)+I*((g.val r).im:ℂ)
  rw [mul_comm]
  exact (Complex.re_add_im (g.val r)).symm

/-- Original unbounded Laplacian action at every actual singular normalized cusp. -/
lemma action (i : SingularCusp χ) (g : CompactSmoothL2Tests.space) :
    ∃ hd : packetLinear χ i g∈AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨packetLinear χ i g,hd⟩=packetLinear χ i (logOp g) := by
  have hr := real_action χ i (AllCuspComplexLogPackets.realPart (test g))
  have hi := real_action χ i (AllCuspComplexLogPackets.imagPart (test g))
  have H := OriginalLogTestLaplacian.graph_add_smul χ I hr hi
  have hx : packetLinear χ i g=packetLinear χ i (realTest (AllCuspComplexLogPackets.realPart (test g)))+
      I • packetLinear χ i (realTest (AllCuspComplexLogPackets.imagPart (test g))) := by
    conv_lhs => rw [test_parts g]
    rw [map_add,map_smul]
  have hy : packetLinear χ i (logOp g)=
      packetLinear χ i (logOp (realTest (AllCuspComplexLogPackets.realPart (test g))))+
        I • packetLinear χ i (logOp (realTest (AllCuspComplexLogPackets.imagPart (test g)))) := by
    conv_lhs => rw [test_parts g]
    rw [map_add,map_smul,map_add,map_smul]
  rw [hx,hy]
  exact H

/-- The genuine original base resolvent recovers every compact cusp packet from its shifted test. -/
lemma base_packet (i : SingularCusp χ) (g : CompactSmoothL2Tests.space) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (packetLinear χ i (logOp g+g))=packetLinear χ i g := by
  obtain ⟨hd,ha⟩ := action χ i g
  have H := ResolventOperator.inverse_identity
    (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ))
    (AutomorphicLaplacian.base_injective (character χ) (norm_character χ)) ⟨packetLinear χ i g,hd⟩
  change AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
    (AutomorphicLaplacian.laplacian (character χ) (norm_character χ) ⟨packetLinear χ i g,hd⟩+
      packetLinear χ i g)=_ at H
  rw [ha,←map_add] at H
  exact H

lemma base_synthesis (g : SingularCusp χ→CompactSmoothL2Tests.space) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (synthesis χ (fun i=>logOp (g i)+g i))=synthesis χ g := by
  change AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
    (∑ i,packetLinear χ i (logOp (g i)+g i))=∑ i,packetLinear χ i (g i)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _=>base_packet χ i (g i))

end DirichletWeylBound.AllCuspCompactLaplacian
