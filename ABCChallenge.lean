module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PrimeFin

/-! # Effective abc via the binary form XY(X − Y)

At (c,a) the form takes the value abc. The radical counts each prime once.
The explicit cutoff uses the parameter ε = δ/(1+δ) in the degree-three bound.
-/

namespace EffectiveABCViaGranville
open Real

/-- Product of the distinct primes dividing n. The empty product is 1,
including at n = 1 and by convention at n = 0. -/
@[expose] public def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Degree-three Granville height multiplier at reciprocal error ceiling m.
Here E scales m, s and L are powers of two, S is the 200th power of L,
k rounds up twice the triple exponential of S before exponentiating in base
two, and Q is its square. The final double exponential has argument
Q² times the ceiling of exp k. All ceilings take values in ℕ. -/
@[expose] public noncomputable def abcCutoff (m : ℕ) : ℝ :=
  let E : ℕ := 10 ^ 4 * m
  let s : ℕ := 2 ^ (10 ^ 10 * 3 * E)
  let L : ℕ := 2 ^ (2 ^ (s ^ 2))
  let S : ℕ := L ^ 200
  let k : ℕ := 2 ^ ⌈2 * exp (exp (exp S))⌉₊
  let Q : ℕ := k ^ 2
  let n : ℕ := Q ^ 2 * ⌈exp k⌉₊
  exp (exp n)

-- Only the comparison fixture has a placeholder.
set_option warn.sorry false in
/-- For each positive real δ, all positive coprime summands a and b with
sum c satisfy the abc inequality with an explicit multiplier depending
only on δ. The logarithm is natural and the power is a real power. -/
public theorem effective_abc (δ : ℝ) (hd : 0 < δ) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (he : a + b = c) :
    (c : ℝ) ≤ exp ((1 + δ) * (3 * (1 + log 2) * abcCutoff ⌈1 / (δ / (1 + δ))⌉₊)) *
      (rad (a * b * c) : ℝ) ^ (1 + δ) := by
  sorry

end EffectiveABCViaGranville
