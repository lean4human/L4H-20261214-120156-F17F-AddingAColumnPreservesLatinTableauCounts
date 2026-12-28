import Target
import ColumnSwitch

open DaughertyConjecture62
theorem wishpool_solution : wishpool_target_prop := by
  intro r k d _ b
  have : Finite (Tableaux (addColumn r k)) := by unfold Tableaux; infer_instance
  exact Nat.card_le_card_of_injective _ (ExtendLatin.inject d b)
