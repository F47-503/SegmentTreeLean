import Mathlib.Algebra.MonoidAlgebra.Basic


inductive st : Type → Type where
| Leaf: {α: Type} → α → Nat → st α
| Node: {α: Type} → Nat → Nat → Nat → α → st α → st α → st α

variable {α : Type}

def getVal : st α → α
| .Leaf val _ => val
| .Node _ _ _ val _ _ => val

def getBnds : st α → Nat × Nat
| .Leaf _ i => (i, i)
| .Node l _ r _ _ _ => (l, r)

variable [AddMonoid α]

variable [Inhabited α]

def arrFold (arr : Array α) (l r : Nat) : α :=
  if l ≤ r then
    if l < r then
      arr[l]! + arrFold arr (l + 1) r
    else
      arr[l]!
  else
    0
  termination_by (r - l)

def validTree (arr : Array α) (tree : st α) : Prop :=
 getVal tree = arrFold arr (getBnds tree).1 (getBnds tree).2 ∧
(match tree with
| .Leaf _ _ => True
| .Node l m r _ left right =>
  (l ≤ m ∧ m < r) ∧
  (getBnds left = (l, m) ∧ getBnds right = (m + 1, r)) ∧
  (validTree arr left ∧ validTree arr right))

lemma foldAdd (arr : Array α) (l m r : Nat) :
  l ≤ m → m ≤ r →
  arrFold arr l m + arrFold arr (m + 1) r = arrFold arr l r := by
  induction m generalizing r
  { intro h0
    simp at *
    simp [h0]
    rw [arrFold]
    simp
    nth_rw 2 [arrFold]
    simp
    intro h1
    rw [arrFold]
    simp [h1] }
  rename_i n ih
  intro h₀ h₁
  by_cases hl: l = n + 1
  { rw [hl]
    nth_rw 3 [arrFold]
    split <;> split <;> try omega
    { rw [arrFold]
      simp }
    rw [arrFold]
    simp
    rw [arrFold]
    split
    { split <;> omega }
    simp }
  by_cases hr: r = n + 1
  { rw [hr]
    nth_rw 2 [arrFold]
    simp }
  have ih₁ := ih (n + 1) (by omega) (by simp)
  have ih₂ := ih r (by omega) (by omega)
  rw [←ih₁, ←ih₂]
  nth_rw 5 [arrFold]
  split <;> split <;> try omega
  nth_rw 2 [arrFold]
  simp
  rw [add_assoc]

def buildTree (arr : Array α) (l r : Nat) : st α :=
  if r < l then
    .Leaf default 0
  else
    if l = r then
      .Leaf arr[l]! l
    else
      let left := buildTree arr l ((l + r) / 2)
      let right := buildTree arr ((l + r) / 2 + 1) r
      .Node l ((l + r) / 2) r (getVal left + getVal right) left right

lemma buildTreeValidGen (arr : Array α) (l r : Nat) (hlt : l ≤ r) :
  ∀ k, r - l < k → validTree arr (buildTree arr l r) ∧ getBnds (buildTree arr l r) = (l, r) := by
  intro k
  induction k generalizing l r
  { simp }
  rename_i n ih
  by_cases heq: r - l = n
  { intros
    rw [buildTree]
    split
    { omega }
    split
    { simp [validTree, getBnds, getVal, arrFold, *] }
    simp [validTree]
    repeat' constructor
    { have ih₁ := ih l ((l + r) / 2) (by grind) (by omega)
      have ih₂ := ih ((l + r) / 2 + 1) r (by grind) (by omega)
      rw [getVal]
      simp [getBnds]
      rw [validTree.eq_def] at *
      simp [ih₁, ih₂]
      apply foldAdd <;> omega }
    { grind }
    { grind }
    { have ih₁ := ih l ((l + r) / 2) (by grind) (by omega)
      simp [ih₁] }
    { have ih₁ := ih ((l + r) / 2 + 1) r (by grind) (by omega)
      simp [ih₁] }
    { have ih₁ := ih l ((l + r) / 2) (by grind) (by omega)
      simp [ih₁] }
    { have ih₁ := ih ((l + r) / 2 + 1) r (by grind) (by omega)
      simp [ih₁] } }
  grind

lemma buildTreeValid (arr : Array α) (l r : Nat) (hlt : l ≤ r) :
  validTree arr (buildTree arr l r) ∧ getBnds (buildTree arr l r) = (l, r) := by
  apply buildTreeValidGen (k := r - l + 1) <;> grind

def query (l r : Nat) : st α → α
| .Leaf val ind =>
  if ind < l ∨ r < ind then
    0
  else
    val
| .Node l₁ _ r₁ val left right =>
  if l ≤ l₁ ∧ r₁ ≤ r then
    val
  else
    let lres := query l r left
    let rres := query l r right
    lres + rres

lemma queryCorrect (tree : st α) (l r : Nat) (arr : Array α) :
  validTree arr tree → l ≤ r →
  let ⟨l₁, r₁⟩ := getBnds tree
  query l r tree = arrFold arr (max l l₁) (min r r₁) := by
  induction tree
  { simp [query, validTree, getVal, getBnds]
    simp [arrFold]
    grind }
  { rename_i l₁ m r₁ val left right il ir
    intro hv le
    simp [validTree] at hv
    simp [hv, le] at il
    simp [hv, le] at ir
    simp [getBnds, query]
    split_ifs with h
    { rw [getBnds, getVal] at hv
      simp at hv
      grind }
    simp [il, ir]
    by_cases hint: m + 1 ≤ r ∧ l ≤ m
    { simp at h
      have : min r m + 1 = max l (m + 1) := by grind
      rw [←this]
      apply foldAdd <;> grind }
    simp at hint
    by_cases hl₁: m + 1 ≤ r
    { have lm: max l l₁ = l ∧ min r m = m ∧ max l (m + 1) = l := by grind
      simp [lm]
      rw [arrFold]
      split_ifs with h₁ h₂ <;> try omega
      simp }
    have lm: min r m = r ∧ max l (m + 1) = m + 1 ∧ min r r₁ = r := by grind
    simp [lm]
    nth_rw 2 [arrFold]
    split_ifs
    simp }
