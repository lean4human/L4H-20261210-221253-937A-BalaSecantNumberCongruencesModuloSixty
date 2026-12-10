import Mathlib

def wishpool_target_prop : Prop :=
  ∀ a : Nat → Int,
    a 0 = 1 →
    (∀ n : Nat,
      a (n + 1) =
        Finset.sum Finset.univ (fun j : Fin (n + 1) =>
          (-1 : Int) ^ (j.val + 2) *
            (Nat.choose (2 * (n + 1)) (2 * (j.val + 1)) : Int) *
            a (n - j.val))) →
    (∀ n : Nat, 1 ≤ n → a (2 * n) % 60 = 5) ∧
    (∀ n : Nat, a (2 * n + 1) % 60 = 1)
