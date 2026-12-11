import Mathlib

-- Flow series `S_a, C_a` of Section 3: `S' = C^a`, `C' = S C^{a-1}`, `S(0)=0`, `C(0)=1`.
def balaFlow (a : ℕ) (S C : PowerSeries ℚ) : Prop :=
  PowerSeries.derivativeFun S = C ^ a ∧ PowerSeries.derivativeFun C = S * C ^ (a - 1) ∧
    PowerSeries.constantCoeff S = 0 ∧ PowerSeries.constantCoeff C = 1

-- "least period `P` from first index `i` modulo `m`": the shift `P` holds for all `n ≥ i`,
-- and no positive shift `P' < P` holds eventually.
def balaLeastPer (x : ℕ → ℤ) (m P i : ℕ) : Prop :=
  (∀ n : ℕ, i ≤ n → x (n + P) ≡ x n [ZMOD (m : ℤ)]) ∧
  ∀ P' : ℕ, 0 < P' → P' < P → ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x (n + P') ≡ x n [ZMOD (m : ℤ)]

-- Corollary cor:certificates. A281180(n) = (2n-1)! [x^{2n-1}] S_4 (n ≥ 1);
-- A281181, A281183, A281184 = (2n)! [x^{2n}] C_4^k for k = 1, 2, 3; A281440 = (2n)! [x^{2n}] C_8.
def wishpool_target_prop : Prop :=
  ∀ S4 C4 S8 C8 : PowerSeries ℚ, balaFlow 4 S4 C4 → balaFlow 8 S8 C8 →
    ∃ a180 a181 a183 a184 a440 : ℕ → ℤ,
      (∀ n : ℕ, 1 ≤ n →
        (a180 n : ℚ) = ((2 * n - 1).factorial : ℚ) * PowerSeries.coeff (2 * n - 1) S4) ∧
      (∀ n : ℕ, (a181 n : ℚ) = ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) C4) ∧
      (∀ n : ℕ, (a183 n : ℚ) = ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) (C4 ^ 2)) ∧
      (∀ n : ℕ, (a184 n : ℚ) = ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) (C4 ^ 3)) ∧
      (∀ n : ℕ, (a440 n : ℚ) = ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) C8) ∧
      balaLeastPer a180 7 18 1 ∧
      balaLeastPer a181 10 8 0 ∧
      balaLeastPer a181 9 3 1 ∧
      balaLeastPer a181 13 72 0 ∧
      balaLeastPer a183 11 25 1 ∧
      balaLeastPer a184 11 25 1 ∧
      balaLeastPer a440 13 72 0 ∧
      (∀ n : ℕ, a181 n ≡ 1 [ZMOD 12]) ∧
      (∀ n : ℕ, 1 ≤ n → a184 n ≡ 3 [ZMOD 9])
