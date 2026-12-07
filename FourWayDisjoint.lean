module

public import FourWayDisjoint.Defs
public import FourWayDisjoint.Data
public import FourWayDisjoint.Bipartisan
public import FourWayDisjoint.CopelandBanks
public import FourWayDisjoint.SlaterDP
public import FourWayDisjoint.Slater

public section

/-!
# Main Theorem: Order-177 Tournament with Mutually Disjoint Banks, Slater, Copeland, and Bipartisan Sets

Zero-`sorry`, zero-`native_decide`, zero-Mathlib Lean 4.36.0 proof of
`FourWayDisjoint.exists_four_way_disjoint_tournament_order_177`.
-/

namespace FourWayDisjoint

/-- Existence of a strict tournament of order 177 whose Banks set, Slater set, Copeland set,
    and Bipartisan set are all nonempty and mutually pairwise disjoint. -/
theorem exists_four_way_disjoint_tournament_order_177 :
    ∃ T : Tournament 177,
      (∃ v : Fin 177, InBanks T v) ∧
      (∃ v : Fin 177, InSlater T (Nat.zero_lt_succ 176) v) ∧
      (∃ v : Fin 177, InCopeland T v) ∧
      (∃ v : Fin 177, InBipartisan T v) ∧
      (∀ v : Fin 177, InBanks T v → ¬ InSlater T (Nat.zero_lt_succ 176) v) ∧
      (∀ v : Fin 177, InBanks T v → ¬ InCopeland T v) ∧
      (∀ v : Fin 177, InBanks T v → ¬ InBipartisan T v) ∧
      (∀ v : Fin 177, InSlater T (Nat.zero_lt_succ 176) v → ¬ InCopeland T v) ∧
      (∀ v : Fin 177, InSlater T (Nat.zero_lt_succ 176) v → ¬ InBipartisan T v) ∧
      (∀ v : Fin 177, InCopeland T v → ¬ InBipartisan T v) := by
  refine ⟨T177, banks_nonempty, slater_nonempty, copeland_nonempty, bipartisan_nonempty,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hba hsl
    rw [slater_unique] at hsl
    subst hsl
    exact not_banks_zero hba
  · intro v hba hco
    rw [copeland_unique] at hco
    subst hco
    exact not_banks_one hba
  · intro v hba hbp
    exact not_banks_of_bipartisan v hbp hba
  · intro v hsl hco
    rw [slater_unique] at hsl
    rw [copeland_unique] at hco
    rw [hsl] at hco
    exact absurd hco (by decide)
  · intro v hsl hbp
    rw [slater_unique] at hsl
    subst hsl
    exact not_bipartisan_zero hbp
  · intro v hco hbp
    rw [copeland_unique] at hco
    subst hco
    exact not_bipartisan_one hbp

end FourWayDisjoint
