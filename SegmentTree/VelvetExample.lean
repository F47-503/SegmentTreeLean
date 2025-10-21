import CaseStudies.Velvet.Std
import SegmentTree.Defs


open PartialCorrectness DemonicChoice Lean.Elab.Term.DoNames


open Lean Elab Tactic

set_option auto.smt.trust true
set_option auto.smt true
set_option auto.smt.timeout 4
set_option auto.smt.solver.name "cvc5"


variable {α : Type} [Inhabited α] [AddMonoid α]

attribute [local solverHint] validTree

method buildTreeMethod (arr : Array α) (l : Nat) (r : Nat) return (tree : st α)
require l ≤ r
require r < arr.size
ensures validTree arr tree
ensures getBnds tree = (l, r)
do
  if r < l then
    return .Leaf default 0
  else
    if l = r then
      return .Leaf arr[l]! l
    else
      let ⟨left, _⟩ ← buildTreeMethod arr l ((l + r) / 2)
      let ⟨right, _⟩ ← buildTreeMethod arr ((l + r) / 2 + 1) r
      return .Node l ((l + r) / 2) r (getVal left + getVal right) left right

elab_rules : tactic
  | `(tactic| loom_goals_intro) => withMainContext do
    let vlsIntro <- `(tactic| (
      repeat' loom_intro
      wpgen
      --using dsimp instead of simp.
      --should be fixed in 4.24.0 release
      try dsimp only [loomWpSimp]
      try unfold spec
      try simp only [invariants]
      try simp only [WithName.mk']
      try simp only [WithName.erase]
      try simp only [typeWithName.erase]
      try simp only [List.foldr]
      try simp only [loomLogicSimp]
      try simp only [iSup_apply, iSup_Prop_eq, exists_and_left, exists_and_right,
                     iInf_apply, iInf_Prop_eq, forall_and_left, forall_and_right]
      repeat loom_intro
      repeat' (loom_split <;> (repeat loom_intro))))
    evalTactic vlsIntro

prove_correct buildTreeMethod by
  loom_solve
  all_goals try simp [getBnds]
  all_goals try grind
  { simp [validTree, getVal]
    rw [arrFold]
    simp [getBnds] }
  { simp [validTree]
    rw [getVal, getBnds]
    simp [i_5, i_2] at *
    simp [*]
    constructor
    { rw [validTree.eq_def] at *
      simp [*]
      apply foldAdd
      { grind }
      { grind } }
    grind }
