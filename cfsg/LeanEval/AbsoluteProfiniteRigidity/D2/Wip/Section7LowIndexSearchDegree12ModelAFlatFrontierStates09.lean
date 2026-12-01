module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates09

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelAFlatFrontierState576 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 5), (3, 9), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState576_eq_flat :
    degreeTwelveModelAFrontierState576 = degreeTwelveModelAFlatFrontierState576 := by
  unfold degreeTwelveModelAFrontierState576 degreeTwelveModelAFlatFrontierState576
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState577 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 5), (3, 9), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState577_eq_flat :
    degreeTwelveModelAFrontierState577 = degreeTwelveModelAFlatFrontierState577 := by
  unfold degreeTwelveModelAFrontierState577 degreeTwelveModelAFlatFrontierState577
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState578 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 11), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState578_eq_flat :
    degreeTwelveModelAFrontierState578 = degreeTwelveModelAFlatFrontierState578 := by
  unfold degreeTwelveModelAFrontierState578 degreeTwelveModelAFlatFrontierState578
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState579 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (4, 5), (3, 11), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState579_eq_flat :
    degreeTwelveModelAFrontierState579 = degreeTwelveModelAFlatFrontierState579 := by
  unfold degreeTwelveModelAFrontierState579 degreeTwelveModelAFlatFrontierState579
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState580 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (4, 5), (3, 11), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState580_eq_flat :
    degreeTwelveModelAFrontierState580 = degreeTwelveModelAFlatFrontierState580 := by
  unfold degreeTwelveModelAFrontierState580 degreeTwelveModelAFlatFrontierState580
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState581 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (4, 5), (3, 11), (1, 2), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState581_eq_flat :
    degreeTwelveModelAFrontierState581 = degreeTwelveModelAFlatFrontierState581 := by
  unfold degreeTwelveModelAFrontierState581 degreeTwelveModelAFlatFrontierState581
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState582 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState582_eq_flat :
    degreeTwelveModelAFrontierState582 = degreeTwelveModelAFlatFrontierState582 := by
  unfold degreeTwelveModelAFrontierState582 degreeTwelveModelAFlatFrontierState582
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState583 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState583_eq_flat :
    degreeTwelveModelAFrontierState583 = degreeTwelveModelAFlatFrontierState583 := by
  unfold degreeTwelveModelAFrontierState583 degreeTwelveModelAFlatFrontierState583
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState584 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState584_eq_flat :
    degreeTwelveModelAFrontierState584 = degreeTwelveModelAFlatFrontierState584 := by
  unfold degreeTwelveModelAFrontierState584 degreeTwelveModelAFlatFrontierState584
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState585 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState585_eq_flat :
    degreeTwelveModelAFrontierState585 = degreeTwelveModelAFlatFrontierState585 := by
  unfold degreeTwelveModelAFrontierState585 degreeTwelveModelAFlatFrontierState585
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState586 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState586_eq_flat :
    degreeTwelveModelAFrontierState586 = degreeTwelveModelAFlatFrontierState586 := by
  unfold degreeTwelveModelAFrontierState586 degreeTwelveModelAFlatFrontierState586
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState587 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState587_eq_flat :
    degreeTwelveModelAFrontierState587 = degreeTwelveModelAFlatFrontierState587 := by
  unfold degreeTwelveModelAFrontierState587 degreeTwelveModelAFlatFrontierState587
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState588 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState588_eq_flat :
    degreeTwelveModelAFrontierState588 = degreeTwelveModelAFlatFrontierState588 := by
  unfold degreeTwelveModelAFrontierState588 degreeTwelveModelAFlatFrontierState588
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState589 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState589_eq_flat :
    degreeTwelveModelAFrontierState589 = degreeTwelveModelAFlatFrontierState589 := by
  unfold degreeTwelveModelAFrontierState589 degreeTwelveModelAFlatFrontierState589
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState590 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState590_eq_flat :
    degreeTwelveModelAFrontierState590 = degreeTwelveModelAFlatFrontierState590 := by
  unfold degreeTwelveModelAFrontierState590 degreeTwelveModelAFlatFrontierState590
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState591 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState591_eq_flat :
    degreeTwelveModelAFrontierState591 = degreeTwelveModelAFlatFrontierState591 := by
  unfold degreeTwelveModelAFrontierState591 degreeTwelveModelAFlatFrontierState591
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState592 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 4), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState592_eq_flat :
    degreeTwelveModelAFrontierState592 = degreeTwelveModelAFlatFrontierState592 := by
  unfold degreeTwelveModelAFrontierState592 degreeTwelveModelAFlatFrontierState592
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState593 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (5, 9), (3, 4), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState593_eq_flat :
    degreeTwelveModelAFrontierState593 = degreeTwelveModelAFlatFrontierState593 := by
  unfold degreeTwelveModelAFrontierState593 degreeTwelveModelAFlatFrontierState593
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState594 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (5, 9), (3, 4), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState594_eq_flat :
    degreeTwelveModelAFrontierState594 = degreeTwelveModelAFlatFrontierState594 := by
  unfold degreeTwelveModelAFrontierState594 degreeTwelveModelAFlatFrontierState594
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState595 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (5, 9), (3, 4), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState595_eq_flat :
    degreeTwelveModelAFrontierState595 = degreeTwelveModelAFlatFrontierState595 := by
  unfold degreeTwelveModelAFrontierState595 degreeTwelveModelAFlatFrontierState595
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState596 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 4), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState596_eq_flat :
    degreeTwelveModelAFrontierState596 = degreeTwelveModelAFlatFrontierState596 := by
  unfold degreeTwelveModelAFrontierState596 degreeTwelveModelAFlatFrontierState596
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState597 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (5, 10), (3, 4), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState597_eq_flat :
    degreeTwelveModelAFrontierState597 = degreeTwelveModelAFlatFrontierState597 := by
  unfold degreeTwelveModelAFrontierState597 degreeTwelveModelAFlatFrontierState597
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState598 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (5, 10), (3, 4), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState598_eq_flat :
    degreeTwelveModelAFrontierState598 = degreeTwelveModelAFlatFrontierState598 := by
  unfold degreeTwelveModelAFrontierState598 degreeTwelveModelAFlatFrontierState598
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState599 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (5, 10), (3, 4), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState599_eq_flat :
    degreeTwelveModelAFrontierState599 = degreeTwelveModelAFlatFrontierState599 := by
  unfold degreeTwelveModelAFrontierState599 degreeTwelveModelAFlatFrontierState599
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState600 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 5), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState600_eq_flat :
    degreeTwelveModelAFrontierState600 = degreeTwelveModelAFlatFrontierState600 := by
  unfold degreeTwelveModelAFrontierState600 degreeTwelveModelAFlatFrontierState600
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState601 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 9), (3, 5), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState601_eq_flat :
    degreeTwelveModelAFrontierState601 = degreeTwelveModelAFlatFrontierState601 := by
  unfold degreeTwelveModelAFrontierState601 degreeTwelveModelAFlatFrontierState601
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState602 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 9), (3, 5), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState602_eq_flat :
    degreeTwelveModelAFrontierState602 = degreeTwelveModelAFlatFrontierState602 := by
  unfold degreeTwelveModelAFrontierState602 degreeTwelveModelAFlatFrontierState602
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState603 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 9), (3, 5), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState603_eq_flat :
    degreeTwelveModelAFrontierState603 = degreeTwelveModelAFlatFrontierState603 := by
  unfold degreeTwelveModelAFrontierState603 degreeTwelveModelAFlatFrontierState603
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState604 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 5), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState604_eq_flat :
    degreeTwelveModelAFrontierState604 = degreeTwelveModelAFlatFrontierState604 := by
  unfold degreeTwelveModelAFrontierState604 degreeTwelveModelAFlatFrontierState604
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState605 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (4, 10), (3, 5), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState605_eq_flat :
    degreeTwelveModelAFrontierState605 = degreeTwelveModelAFlatFrontierState605 := by
  unfold degreeTwelveModelAFrontierState605 degreeTwelveModelAFlatFrontierState605
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState606 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (4, 10), (3, 5), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState606_eq_flat :
    degreeTwelveModelAFrontierState606 = degreeTwelveModelAFlatFrontierState606 := by
  unfold degreeTwelveModelAFrontierState606 degreeTwelveModelAFlatFrontierState606
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState607 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (4, 10), (3, 5), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState607_eq_flat :
    degreeTwelveModelAFrontierState607 = degreeTwelveModelAFlatFrontierState607 := by
  unfold degreeTwelveModelAFrontierState607 degreeTwelveModelAFlatFrontierState607
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState608 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState608_eq_flat :
    degreeTwelveModelAFrontierState608 = degreeTwelveModelAFlatFrontierState608 := by
  unfold degreeTwelveModelAFrontierState608 degreeTwelveModelAFlatFrontierState608
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState609 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState609_eq_flat :
    degreeTwelveModelAFrontierState609 = degreeTwelveModelAFlatFrontierState609 := by
  unfold degreeTwelveModelAFrontierState609 degreeTwelveModelAFlatFrontierState609
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState610 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState610_eq_flat :
    degreeTwelveModelAFrontierState610 = degreeTwelveModelAFlatFrontierState610 := by
  unfold degreeTwelveModelAFrontierState610 degreeTwelveModelAFlatFrontierState610
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState611 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState611_eq_flat :
    degreeTwelveModelAFrontierState611 = degreeTwelveModelAFlatFrontierState611 := by
  unfold degreeTwelveModelAFrontierState611 degreeTwelveModelAFlatFrontierState611
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState612 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState612_eq_flat :
    degreeTwelveModelAFrontierState612 = degreeTwelveModelAFlatFrontierState612 := by
  unfold degreeTwelveModelAFrontierState612 degreeTwelveModelAFlatFrontierState612
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState613 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState613_eq_flat :
    degreeTwelveModelAFrontierState613 = degreeTwelveModelAFlatFrontierState613 := by
  unfold degreeTwelveModelAFrontierState613 degreeTwelveModelAFlatFrontierState613
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState614 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 9), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState614_eq_flat :
    degreeTwelveModelAFrontierState614 = degreeTwelveModelAFlatFrontierState614 := by
  unfold degreeTwelveModelAFrontierState614 degreeTwelveModelAFlatFrontierState614
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState615 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 5), (3, 9), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState615_eq_flat :
    degreeTwelveModelAFrontierState615 = degreeTwelveModelAFlatFrontierState615 := by
  unfold degreeTwelveModelAFrontierState615 degreeTwelveModelAFlatFrontierState615
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState616 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 5), (3, 9), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState616_eq_flat :
    degreeTwelveModelAFrontierState616 = degreeTwelveModelAFlatFrontierState616 := by
  unfold degreeTwelveModelAFrontierState616 degreeTwelveModelAFlatFrontierState616
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState617 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 5), (3, 9), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState617_eq_flat :
    degreeTwelveModelAFrontierState617 = degreeTwelveModelAFlatFrontierState617 := by
  unfold degreeTwelveModelAFrontierState617 degreeTwelveModelAFlatFrontierState617
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState618 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 10), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState618_eq_flat :
    degreeTwelveModelAFrontierState618 = degreeTwelveModelAFlatFrontierState618 := by
  unfold degreeTwelveModelAFrontierState618 degreeTwelveModelAFlatFrontierState618
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState619 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (4, 5), (3, 10), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState619_eq_flat :
    degreeTwelveModelAFrontierState619 = degreeTwelveModelAFlatFrontierState619 := by
  unfold degreeTwelveModelAFrontierState619 degreeTwelveModelAFlatFrontierState619
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState620 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (4, 5), (3, 10), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState620_eq_flat :
    degreeTwelveModelAFrontierState620 = degreeTwelveModelAFlatFrontierState620 := by
  unfold degreeTwelveModelAFrontierState620 degreeTwelveModelAFlatFrontierState620
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState621 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (4, 5), (3, 10), (1, 2), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState621_eq_flat :
    degreeTwelveModelAFrontierState621 = degreeTwelveModelAFlatFrontierState621 := by
  unfold degreeTwelveModelAFrontierState621 degreeTwelveModelAFlatFrontierState621
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
