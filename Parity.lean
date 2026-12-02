import Mathlib

namespace ParityPractice

def IsEven (n : ℤ) : Prop :=
  ∃ k : ℤ, n = 2 * k

def IsOdd (n : ℤ) : Prop :=
  ∃ k : ℤ, n = 2 * k + 1

theorem even_plus_even (a b : ℤ) (ha : IsEven a) (hb : IsEven b) :
    IsEven (a + b) := by
  obtain ⟨j, hj⟩ := ha
  obtain ⟨i, hi⟩ := hb
  refine ⟨i + j , ?_⟩
  rw[hi, hj]
  ring

theorem odd_plus_odd (a b : ℤ) (ha : IsOdd a) (hb : IsOdd b) :
    IsEven (a + b) := by
 obtain ⟨j, hj⟩ := ha
 obtain ⟨i, hi⟩ := hb
 refine ⟨i + j + 1, ?_⟩
 rw[hi,hj]
 ring


theorem odd_plus_even (a b : ℤ) (ha : IsOdd a) (hb : IsEven b) :
    IsOdd (a + b) := by
  obtain⟨j, hj⟩ := ha
  obtain⟨i, hi⟩ := hb
  refine⟨i + j, ?_⟩
  rw[hi,hj]
  ring

end ParityPractice
