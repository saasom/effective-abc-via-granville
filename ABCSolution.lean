module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PrimeFin
import EffectiveGranville.Charts
import EffectiveGranville.Main

/-! # Effective abc from the additive Granville inequality

The affine polynomial X² − X is homogenized to degree three. The simple
factor at infinity supplies the second coordinate of the binary form.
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

private theorem cutoff_eq (m : ℕ) : abcCutoff m = EffectiveGranville.granvilleCutoff 3 m := rfl

private theorem rad_eq (n : ℕ) : rad n = EffectiveGranville.rad n := rfl

open Polynomial EffectiveGranville

/-- Affine polynomial for the cubic XY(X − Y) in the chart Y = 1. -/
private noncomputable abbrev f : ℤ[X] := X ^ 2 - X

private theorem primitive : f.IsPrimitive :=
  (monic_X_pow_sub (by rw [degree_X]; norm_num : (X : ℤ[X]).degree < ↑(2 : ℕ))).isPrimitive

private theorem separable : (f.map (Int.castRingHom ℚ)).Separable := by
  rw [f, Polynomial.map_sub, Polynomial.map_pow, map_X,
    show (X : ℚ[X]) ^ 2 - X = X * (X - C 1) by simp; ring]
  exact separable_X.mul separable_X_sub_C ⟨1, -1, by simp⟩

private theorem deg : f.natDegree = 2 := by
  simp [f, natDegree_sub_eq_left_of_natDegree_lt
    (show (X : ℤ[X]).natDegree < (X ^ 2 : ℤ[X]).natDegree by simp)]

private theorem supp : f.support = {1, 2} := by
  ext i
  simp only [f, mem_support_iff, coeff_sub, coeff_X_pow, coeff_X,
    Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all; omega

private theorem value (a b c : ℕ) (he : a + b = c) :
    homEval f 3 c a = (↑(a * b * c) : ℤ) := by
  subst c
  rw [homEval, supp]
  norm_num [f, coeff_X_pow, coeff_X]
  ring

private theorem ht : height f = 1 + log 2 := by
  rw [height, coeffNorm, supp]
  norm_num [f, coeff_X_pow, coeff_X]

/-- Apply the additive inequality to the entire value at (c,a). -/
private theorem specialize (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (he : a + b = c) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    (1 - ε) * log c < log (rad (a * b * c)) + 3 * (1 + log 2) * abcCutoff ⌈1 / ε⌉₊ := by
  have cop : c.Coprime a := he ▸ Nat.coprime_self_add_left.mpr hc.symm
  have hv := value a b c he
  have hc' : 0 < c := by omega
  have hh : H c a = log c := by
    simp [H, abs_of_nonneg, max_eq_left (show (a : ℝ) ≤ c by exact_mod_cast (by omega : a ≤ c))]
  -- This application is the body of EffectiveGranville.effective_granville_additive.
  have g := Descent.granville_additive Descent.strong f 3 primitive separable
    (by rw [deg]; decide) (by rw [deg]) (by decide) ε hε hε' c a cop.isCoprime
    (hv.trans_ne (by positivity))
  rw [hv, Int.natAbs_natCast, hh, ht, show (↑(3 : ℕ) : ℝ) - 2 = 1 by norm_num] at g
  rw [cutoff_eq, rad_eq]
  exact g

private theorem finish (c r : ℕ) (hc : 0 < c) (hr : 0 < r) (δ B : ℝ) (hd : 0 < δ)
    (h : (1 - δ / (1 + δ)) * log c < log r + B) :
    (c : ℝ) ≤ exp ((1 + δ) * B) * (r : ℝ) ^ (1 + δ) := by
  rw [rpow_def_of_pos (by positivity), ← exp_add, ← log_le_iff_le_exp (by positivity)]
  rw [show 1 - δ / (1 + δ) = 1 / (1 + δ) by field_simp; ring, one_div, inv_mul_eq_div] at h
  linarith only [(div_lt_iff₀ (by positivity : 0 < 1 + δ)).mp h]

/-- For each positive real δ, all positive coprime summands a and b with
sum c satisfy the abc inequality with an explicit multiplier depending
only on δ. The logarithm is natural and the power is a real power. -/
public theorem effective_abc (δ : ℝ) (hd : 0 < δ) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (he : a + b = c) :
    (c : ℝ) ≤ exp ((1 + δ) * (3 * (1 + log 2) * abcCutoff ⌈1 / (δ / (1 + δ))⌉₊)) *
      (rad (a * b * c) : ℝ) ^ (1 + δ) := by
  have hr : 0 < rad (a * b * c) :=
    Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact finish c _ (by omega) hr δ _ hd
    (specialize a b c ha hb hc he _ (by positivity) (by
      rw [div_le_iff₀ (by positivity : 0 < 1 + δ)]
      linarith))

end EffectiveABCViaGranville
