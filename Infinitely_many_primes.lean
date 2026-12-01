import Mathlib

theorem euclid_primes (n : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p := by
 let p := Nat.minFac (n.factorial + 1)
 have hpos : 0 < n.factorial := Nat.factorial_pos n --have is the tactic. We say take this statement and let us build on that. have name : statement := proof. So, for instance here we say that have hpos :  n! > 0, by the Nat.factorial_pos n, which in library of lean it's proven that n! > 0.
 have hne : n.factorial + 1 ≠ 1 := by omega
 have hp : Nat.Prime p := Nat.minFac_prime hne --here we let this p to be the smallest prime factor of hne which is n! + 1.
 have hdiv : p ∣ n.factorial + 1 := Nat.minFac_dvd _
-- refine let us to give lean a partial proof. so that refine statement from left to right:
-- p — “Here’s the number I chose.”
-- hp — “Here’s my proof that p is prime.”
-- ?_ — “I’ll prove n < p next.”
 refine ⟨p, hp, ?_⟩
-- so we say here by contra!, means we need to do contrapositive. So, let's assume the statement is fals, then we will reach a contradtction.
-- we want to argue by contradiction, and we call that hsmall arguemnt.
 by_contra! hsmall
 -- but this is a fact that actually p is a factor of n!. We prove this by nat.dvd_factor... of lean library.
 have hfact : p ∣ n.factorial := Nat.dvd_factorial hp.pos hsmall
 have hone : p ∣ 1 := (Nat.dvd_add_iff_right hfact).2 hdiv
 exact hp.not_dvd_one hone
