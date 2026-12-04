import Mathlib

open scoped BigOperators

theorem sum_one_to_n (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) / 2 := by
  have hreverse :
      (∑ i ∈ Finset.range (n + 1), (n - i)) =
        (∑ i ∈ Finset.range (n + 1), i) := by
    simpa using Finset.sum_range_reflect (fun i : ℕ => i) (n + 1)

  have hdouble :
      (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1) := by
    calc
      (∑ i ∈ Finset.range (n + 1), i) * 2 =
          (∑ i ∈ Finset.range (n + 1), i) +
            (∑ i ∈ Finset.range (n + 1), (n - i)) := by
        rw [hreverse, mul_two]
      _ = ∑ i ∈ Finset.range (n + 1), (i + (n - i)) :=
        Finset.sum_add_distrib.symm
      _ = ∑ _i ∈ Finset.range (n + 1), n := by
        apply Finset.sum_congr rfl
        intro i hi
        have hlt : i < n + 1 := Finset.mem_range.mp hi
        omega
      _ = n * (n + 1) := by
        rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, Nat.mul_comm]

  rw [← hdouble, Nat.mul_div_cancel _ (by decide : 0 < (2 : ℕ))]
