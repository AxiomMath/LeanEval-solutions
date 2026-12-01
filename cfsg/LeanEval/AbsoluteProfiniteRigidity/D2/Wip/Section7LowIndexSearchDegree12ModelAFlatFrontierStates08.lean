module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates08

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelAFlatFrontierState512 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 4), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState512_eq_flat :
    degreeTwelveModelAFrontierState512 = degreeTwelveModelAFlatFrontierState512 := by
  unfold degreeTwelveModelAFrontierState512 degreeTwelveModelAFlatFrontierState512
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState513 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (5, 10), (3, 4), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState513_eq_flat :
    degreeTwelveModelAFrontierState513 = degreeTwelveModelAFlatFrontierState513 := by
  unfold degreeTwelveModelAFrontierState513 degreeTwelveModelAFlatFrontierState513
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState514 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (5, 10), (3, 4), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState514_eq_flat :
    degreeTwelveModelAFrontierState514 = degreeTwelveModelAFlatFrontierState514 := by
  unfold degreeTwelveModelAFrontierState514 degreeTwelveModelAFlatFrontierState514
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState515 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (5, 10), (3, 4), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState515_eq_flat :
    degreeTwelveModelAFrontierState515 = degreeTwelveModelAFlatFrontierState515 := by
  unfold degreeTwelveModelAFrontierState515 degreeTwelveModelAFlatFrontierState515
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState516 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 4), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState516_eq_flat :
    degreeTwelveModelAFrontierState516 = degreeTwelveModelAFlatFrontierState516 := by
  unfold degreeTwelveModelAFrontierState516 degreeTwelveModelAFlatFrontierState516
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState517 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (5, 11), (3, 4), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState517_eq_flat :
    degreeTwelveModelAFrontierState517 = degreeTwelveModelAFlatFrontierState517 := by
  unfold degreeTwelveModelAFrontierState517 degreeTwelveModelAFlatFrontierState517
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState518 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (5, 11), (3, 4), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState518_eq_flat :
    degreeTwelveModelAFrontierState518 = degreeTwelveModelAFlatFrontierState518 := by
  unfold degreeTwelveModelAFrontierState518 degreeTwelveModelAFlatFrontierState518
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState519 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (5, 11), (3, 4), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState519_eq_flat :
    degreeTwelveModelAFrontierState519 = degreeTwelveModelAFlatFrontierState519 := by
  unfold degreeTwelveModelAFrontierState519 degreeTwelveModelAFlatFrontierState519
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState520 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 5), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState520_eq_flat :
    degreeTwelveModelAFrontierState520 = degreeTwelveModelAFlatFrontierState520 := by
  unfold degreeTwelveModelAFrontierState520 degreeTwelveModelAFlatFrontierState520
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState521 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 10), (3, 5), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState521_eq_flat :
    degreeTwelveModelAFrontierState521 = degreeTwelveModelAFlatFrontierState521 := by
  unfold degreeTwelveModelAFrontierState521 degreeTwelveModelAFlatFrontierState521
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState522 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 10), (3, 5), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState522_eq_flat :
    degreeTwelveModelAFrontierState522 = degreeTwelveModelAFlatFrontierState522 := by
  unfold degreeTwelveModelAFrontierState522 degreeTwelveModelAFlatFrontierState522
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState523 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 10), (3, 5), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState523_eq_flat :
    degreeTwelveModelAFrontierState523 = degreeTwelveModelAFlatFrontierState523 := by
  unfold degreeTwelveModelAFrontierState523 degreeTwelveModelAFlatFrontierState523
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState524 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 5), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState524_eq_flat :
    degreeTwelveModelAFrontierState524 = degreeTwelveModelAFlatFrontierState524 := by
  unfold degreeTwelveModelAFrontierState524 degreeTwelveModelAFlatFrontierState524
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState525 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 11), (3, 5), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState525_eq_flat :
    degreeTwelveModelAFrontierState525 = degreeTwelveModelAFlatFrontierState525 := by
  unfold degreeTwelveModelAFrontierState525 degreeTwelveModelAFlatFrontierState525
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState526 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 11), (3, 5), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState526_eq_flat :
    degreeTwelveModelAFrontierState526 = degreeTwelveModelAFlatFrontierState526 := by
  unfold degreeTwelveModelAFrontierState526 degreeTwelveModelAFlatFrontierState526
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState527 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 11), (3, 5), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState527_eq_flat :
    degreeTwelveModelAFrontierState527 = degreeTwelveModelAFlatFrontierState527 := by
  unfold degreeTwelveModelAFrontierState527 degreeTwelveModelAFlatFrontierState527
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState528 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState528_eq_flat :
    degreeTwelveModelAFrontierState528 = degreeTwelveModelAFlatFrontierState528 := by
  unfold degreeTwelveModelAFrontierState528 degreeTwelveModelAFlatFrontierState528
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState529 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState529_eq_flat :
    degreeTwelveModelAFrontierState529 = degreeTwelveModelAFlatFrontierState529 := by
  unfold degreeTwelveModelAFrontierState529 degreeTwelveModelAFlatFrontierState529
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState530 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState530_eq_flat :
    degreeTwelveModelAFrontierState530 = degreeTwelveModelAFlatFrontierState530 := by
  unfold degreeTwelveModelAFrontierState530 degreeTwelveModelAFlatFrontierState530
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState531 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState531_eq_flat :
    degreeTwelveModelAFrontierState531 = degreeTwelveModelAFlatFrontierState531 := by
  unfold degreeTwelveModelAFrontierState531 degreeTwelveModelAFlatFrontierState531
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState532 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState532_eq_flat :
    degreeTwelveModelAFrontierState532 = degreeTwelveModelAFlatFrontierState532 := by
  unfold degreeTwelveModelAFrontierState532 degreeTwelveModelAFlatFrontierState532
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState533 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState533_eq_flat :
    degreeTwelveModelAFrontierState533 = degreeTwelveModelAFlatFrontierState533 := by
  unfold degreeTwelveModelAFrontierState533 degreeTwelveModelAFlatFrontierState533
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState534 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 10), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState534_eq_flat :
    degreeTwelveModelAFrontierState534 = degreeTwelveModelAFlatFrontierState534 := by
  unfold degreeTwelveModelAFrontierState534 degreeTwelveModelAFlatFrontierState534
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState535 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 5), (3, 10), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState535_eq_flat :
    degreeTwelveModelAFrontierState535 = degreeTwelveModelAFlatFrontierState535 := by
  unfold degreeTwelveModelAFrontierState535 degreeTwelveModelAFlatFrontierState535
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState536 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 5), (3, 10), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState536_eq_flat :
    degreeTwelveModelAFrontierState536 = degreeTwelveModelAFlatFrontierState536 := by
  unfold degreeTwelveModelAFrontierState536 degreeTwelveModelAFlatFrontierState536
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState537 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 5), (3, 10), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState537_eq_flat :
    degreeTwelveModelAFrontierState537 = degreeTwelveModelAFlatFrontierState537 := by
  unfold degreeTwelveModelAFrontierState537 degreeTwelveModelAFlatFrontierState537
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState538 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 11), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState538_eq_flat :
    degreeTwelveModelAFrontierState538 = degreeTwelveModelAFlatFrontierState538 := by
  unfold degreeTwelveModelAFrontierState538 degreeTwelveModelAFlatFrontierState538
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState539 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 5), (3, 11), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState539_eq_flat :
    degreeTwelveModelAFrontierState539 = degreeTwelveModelAFlatFrontierState539 := by
  unfold degreeTwelveModelAFrontierState539 degreeTwelveModelAFlatFrontierState539
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState540 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 5), (3, 11), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState540_eq_flat :
    degreeTwelveModelAFrontierState540 = degreeTwelveModelAFlatFrontierState540 := by
  unfold degreeTwelveModelAFrontierState540 degreeTwelveModelAFlatFrontierState540
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState541 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 5), (3, 11), (1, 2), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState541_eq_flat :
    degreeTwelveModelAFrontierState541 = degreeTwelveModelAFlatFrontierState541 := by
  unfold degreeTwelveModelAFrontierState541 degreeTwelveModelAFlatFrontierState541
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState542 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState542_eq_flat :
    degreeTwelveModelAFrontierState542 = degreeTwelveModelAFlatFrontierState542 := by
  unfold degreeTwelveModelAFrontierState542 degreeTwelveModelAFlatFrontierState542
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState543 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState543_eq_flat :
    degreeTwelveModelAFrontierState543 = degreeTwelveModelAFlatFrontierState543 := by
  unfold degreeTwelveModelAFrontierState543 degreeTwelveModelAFlatFrontierState543
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState544 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState544_eq_flat :
    degreeTwelveModelAFrontierState544 = degreeTwelveModelAFlatFrontierState544 := by
  unfold degreeTwelveModelAFrontierState544 degreeTwelveModelAFlatFrontierState544
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState545 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState545_eq_flat :
    degreeTwelveModelAFrontierState545 = degreeTwelveModelAFlatFrontierState545 := by
  unfold degreeTwelveModelAFrontierState545 degreeTwelveModelAFlatFrontierState545
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState546 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState546_eq_flat :
    degreeTwelveModelAFrontierState546 = degreeTwelveModelAFlatFrontierState546 := by
  unfold degreeTwelveModelAFrontierState546 degreeTwelveModelAFlatFrontierState546
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState547 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState547_eq_flat :
    degreeTwelveModelAFrontierState547 = degreeTwelveModelAFlatFrontierState547 := by
  unfold degreeTwelveModelAFrontierState547 degreeTwelveModelAFlatFrontierState547
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState548 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState548_eq_flat :
    degreeTwelveModelAFrontierState548 = degreeTwelveModelAFlatFrontierState548 := by
  unfold degreeTwelveModelAFrontierState548 degreeTwelveModelAFlatFrontierState548
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState549 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState549_eq_flat :
    degreeTwelveModelAFrontierState549 = degreeTwelveModelAFlatFrontierState549 := by
  unfold degreeTwelveModelAFrontierState549 degreeTwelveModelAFlatFrontierState549
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState550 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState550_eq_flat :
    degreeTwelveModelAFrontierState550 = degreeTwelveModelAFlatFrontierState550 := by
  unfold degreeTwelveModelAFrontierState550 degreeTwelveModelAFlatFrontierState550
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState551 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState551_eq_flat :
    degreeTwelveModelAFrontierState551 = degreeTwelveModelAFlatFrontierState551 := by
  unfold degreeTwelveModelAFrontierState551 degreeTwelveModelAFlatFrontierState551
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState552 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 4), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState552_eq_flat :
    degreeTwelveModelAFrontierState552 = degreeTwelveModelAFlatFrontierState552 := by
  unfold degreeTwelveModelAFrontierState552 degreeTwelveModelAFlatFrontierState552
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState553 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (5, 9), (3, 4), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState553_eq_flat :
    degreeTwelveModelAFrontierState553 = degreeTwelveModelAFlatFrontierState553 := by
  unfold degreeTwelveModelAFrontierState553 degreeTwelveModelAFlatFrontierState553
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState554 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (5, 9), (3, 4), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState554_eq_flat :
    degreeTwelveModelAFrontierState554 = degreeTwelveModelAFlatFrontierState554 := by
  unfold degreeTwelveModelAFrontierState554 degreeTwelveModelAFlatFrontierState554
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState555 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (5, 9), (3, 4), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState555_eq_flat :
    degreeTwelveModelAFrontierState555 = degreeTwelveModelAFlatFrontierState555 := by
  unfold degreeTwelveModelAFrontierState555 degreeTwelveModelAFlatFrontierState555
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState556 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 4), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState556_eq_flat :
    degreeTwelveModelAFrontierState556 = degreeTwelveModelAFlatFrontierState556 := by
  unfold degreeTwelveModelAFrontierState556 degreeTwelveModelAFlatFrontierState556
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState557 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (5, 11), (3, 4), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState557_eq_flat :
    degreeTwelveModelAFrontierState557 = degreeTwelveModelAFlatFrontierState557 := by
  unfold degreeTwelveModelAFrontierState557 degreeTwelveModelAFlatFrontierState557
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState558 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (5, 11), (3, 4), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState558_eq_flat :
    degreeTwelveModelAFrontierState558 = degreeTwelveModelAFlatFrontierState558 := by
  unfold degreeTwelveModelAFrontierState558 degreeTwelveModelAFlatFrontierState558
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState559 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (5, 11), (3, 4), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState559_eq_flat :
    degreeTwelveModelAFrontierState559 = degreeTwelveModelAFlatFrontierState559 := by
  unfold degreeTwelveModelAFrontierState559 degreeTwelveModelAFlatFrontierState559
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState560 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 5), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState560_eq_flat :
    degreeTwelveModelAFrontierState560 = degreeTwelveModelAFlatFrontierState560 := by
  unfold degreeTwelveModelAFrontierState560 degreeTwelveModelAFlatFrontierState560
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState561 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 9), (3, 5), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState561_eq_flat :
    degreeTwelveModelAFrontierState561 = degreeTwelveModelAFlatFrontierState561 := by
  unfold degreeTwelveModelAFrontierState561 degreeTwelveModelAFlatFrontierState561
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState562 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 9), (3, 5), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState562_eq_flat :
    degreeTwelveModelAFrontierState562 = degreeTwelveModelAFlatFrontierState562 := by
  unfold degreeTwelveModelAFrontierState562 degreeTwelveModelAFlatFrontierState562
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState563 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 9), (3, 5), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState563_eq_flat :
    degreeTwelveModelAFrontierState563 = degreeTwelveModelAFlatFrontierState563 := by
  unfold degreeTwelveModelAFrontierState563 degreeTwelveModelAFlatFrontierState563
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState564 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 5), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState564_eq_flat :
    degreeTwelveModelAFrontierState564 = degreeTwelveModelAFlatFrontierState564 := by
  unfold degreeTwelveModelAFrontierState564 degreeTwelveModelAFlatFrontierState564
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState565 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (4, 11), (3, 5), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState565_eq_flat :
    degreeTwelveModelAFrontierState565 = degreeTwelveModelAFlatFrontierState565 := by
  unfold degreeTwelveModelAFrontierState565 degreeTwelveModelAFlatFrontierState565
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState566 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (4, 11), (3, 5), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState566_eq_flat :
    degreeTwelveModelAFrontierState566 = degreeTwelveModelAFlatFrontierState566 := by
  unfold degreeTwelveModelAFrontierState566 degreeTwelveModelAFlatFrontierState566
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState567 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (4, 11), (3, 5), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState567_eq_flat :
    degreeTwelveModelAFrontierState567 = degreeTwelveModelAFlatFrontierState567 := by
  unfold degreeTwelveModelAFrontierState567 degreeTwelveModelAFlatFrontierState567
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState568 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState568_eq_flat :
    degreeTwelveModelAFrontierState568 = degreeTwelveModelAFlatFrontierState568 := by
  unfold degreeTwelveModelAFrontierState568 degreeTwelveModelAFlatFrontierState568
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState569 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState569_eq_flat :
    degreeTwelveModelAFrontierState569 = degreeTwelveModelAFlatFrontierState569 := by
  unfold degreeTwelveModelAFrontierState569 degreeTwelveModelAFlatFrontierState569
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState570 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState570_eq_flat :
    degreeTwelveModelAFrontierState570 = degreeTwelveModelAFlatFrontierState570 := by
  unfold degreeTwelveModelAFrontierState570 degreeTwelveModelAFlatFrontierState570
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState571 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState571_eq_flat :
    degreeTwelveModelAFrontierState571 = degreeTwelveModelAFlatFrontierState571 := by
  unfold degreeTwelveModelAFrontierState571 degreeTwelveModelAFlatFrontierState571
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState572 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState572_eq_flat :
    degreeTwelveModelAFrontierState572 = degreeTwelveModelAFlatFrontierState572 := by
  unfold degreeTwelveModelAFrontierState572 degreeTwelveModelAFlatFrontierState572
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState573 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState573_eq_flat :
    degreeTwelveModelAFrontierState573 = degreeTwelveModelAFlatFrontierState573 := by
  unfold degreeTwelveModelAFrontierState573 degreeTwelveModelAFlatFrontierState573
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState574 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 9), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState574_eq_flat :
    degreeTwelveModelAFrontierState574 = degreeTwelveModelAFlatFrontierState574 := by
  unfold degreeTwelveModelAFrontierState574 degreeTwelveModelAFlatFrontierState574
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState575 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 5), (3, 9), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState575_eq_flat :
    degreeTwelveModelAFrontierState575 = degreeTwelveModelAFlatFrontierState575 := by
  unfold degreeTwelveModelAFrontierState575 degreeTwelveModelAFlatFrontierState575
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
