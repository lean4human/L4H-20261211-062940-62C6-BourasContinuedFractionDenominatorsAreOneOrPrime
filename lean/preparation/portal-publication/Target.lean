import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Prime.Defs

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let tail : ℚ :=
      (List.range' 2 (n - 2)).foldr
        (fun (k : ℕ) (t : ℚ) => (k : ℚ) - ((k : ℚ) + 1) / t)
        ((n : ℚ) + 5)
    let denominator : ℕ := ((1 : ℚ) / tail).den
    denominator = 1 ∨ Nat.Prime denominator
