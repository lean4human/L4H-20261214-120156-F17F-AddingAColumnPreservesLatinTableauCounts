import Mathlib

/-- A partition is a weakly decreasing list of positive row lengths. -/
def DaughertyConjecture62.IsPartition (rows : List ℕ) : Prop :=
  rows.Pairwise (fun a b => b ≤ a) ∧ ∀ r ∈ rows, 0 < r

/-- A filling is indexed by its fixed row and column positions. A value
    `v : Fin rows[i]` stands for the integer symbol `v.val + 1`. -/
def DaughertyConjecture62.Tableaux (rows : List ℕ) :=
  {T : (i : Fin rows.length) → Fin rows[i] → Fin rows[i] //
    (∀ i, Function.Injective (T i)) ∧
    ∀ (i i' : Fin rows.length) (j : Fin rows[i]) (j' : Fin rows[i']),
      j.val = j'.val → (T i j).val = (T i' j').val → i = i'}

/-- Every literal filling is counted once. -/
noncomputable def DaughertyConjecture62.LT (rows : List ℕ) : ℕ :=
  Nat.card (DaughertyConjecture62.Tableaux rows)

/-- Componentwise addition of a column of height `k` when `rows.length ≤ k`. -/
def DaughertyConjecture62.addColumn (rows : List ℕ) (k : ℕ) : List ℕ :=
  rows.map Nat.succ ++ List.replicate (k - rows.length) 1

/-- Daugherty et al., Counting and Constructing Latin Tableaux, Conjecture 6.2. -/
def wishpool_target_prop : Prop :=
  ∀ (μ : List ℕ) (k : ℕ),
    DaughertyConjecture62.IsPartition μ →
    μ.length ≤ k →
    k ≤ μ.length + 1 →
    DaughertyConjecture62.LT μ ≤
      DaughertyConjecture62.LT (DaughertyConjecture62.addColumn μ k)
