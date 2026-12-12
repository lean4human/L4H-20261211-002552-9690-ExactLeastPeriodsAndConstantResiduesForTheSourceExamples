import Target

def wpRow (r : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => (k : ℤ) * (((k+r+1 : ℕ) : ℤ) * wpRow r n (k+r+r+2)
      - ((k+r : ℕ) : ℤ) * wpRow r n (k+r+r))

-- Write a = r + 2. The even derivatives close on powers of C.
open PowerSeries in
theorem wpInvariant {r : ℕ} {S C : PowerSeries ℚ} (hf : balaFlow (r+2) S C) :
    S ^ 2 = C ^ 2 - 1 := by
  obtain ⟨hs, hc, hs0, hc0⟩ := hf
  change derivative S = C ^ (r+2) at hs
  change derivative C = S * C ^ (r+1) at hc
  have : HasUniqueDiv ℚ := .of_module_rat ℚ
  apply derivative.ext
  · rw [map_sub, derivative_one, derivative_pow, derivative_pow, hs, hc]
    simp only [Nat.reduceSub, pow_succ]
    ring
  · simp [hs0, hc0]

open PowerSeries in
theorem wpFirst {r : ℕ} {S C : PowerSeries ℚ} (hf : balaFlow (r+2) S C) (k : ℕ) :
    derivative (C ^ k) = k • (S * C ^ (k+r)) := by
  have hc : derivative C = S * C ^ (r+1) := hf.2.1
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_pow, hc, nsmul_eq_mul, Nat.add_sub_cancel, Nat.succ_add,
      pow_succ, pow_succ, pow_add]
    ring

open PowerSeries in
theorem wpSecond {r : ℕ} {S C : PowerSeries ℚ} (hf : balaFlow (r+2) S C) (k : ℕ) :
    derivative (derivative (C ^ k)) =
      k • ((k+r+1) • C ^ (k+r+r+2) - (k+r) • C ^ (k+r+r)) := by
  have hs : derivative S = C ^ (r+2) := hf.1
  rw [wpFirst hf, map_nsmul, Derivation.leibniz, wpFirst hf, hs,
    smul_eq_mul, smul_eq_mul, nsmul_eq_mul (k+r), nsmul_eq_mul (k+r+1)]
  congr 1
  have hprod : S * ((↑(k+r : ℕ) : PowerSeries ℚ) * (S * C ^ (k+r+r))) =
      ↑(k+r : ℕ) * (C^2 - 1) * C ^ (k+r+r) := by
    rw [← wpInvariant hf]
    ring
  rw [hprod, ← pow_add, show k+r+(r+2) = k+r+r+2 by omega,
    pow_add _ (k+r+r) 2, Nat.cast_add (k+r) 1, Nat.cast_one, Nat.cast_add k r]
  ring

open PowerSeries in
theorem wpCoeff {r : ℕ} {S C : PowerSeries ℚ} (hf : balaFlow (r+2) S C) (n k : ℕ) :
    (wpRow r n k : ℚ) = ((2*n).factorial : ℚ) * coeff (2*n) (C ^ k) := by
  induction n generalizing k with
  | zero =>
    simp [wpRow, coeff_zero_eq_constantCoeff, hf.2.2.2]
  | succ n ih =>
    rw [wpRow, Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [ih, ih]
    have h := congrArg (coeff (R := ℚ) (2*n)) (wpSecond hf k)
    simp only [coeff_derivative, map_nsmul, map_sub] at h
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    linear_combination -((2*n).factorial : ℚ) * h

open PowerSeries in
theorem wpOdd {S C : PowerSeries ℚ} (hf : balaFlow 4 S C) (n : ℕ) (hn : 1 ≤ n) :
    (wpRow 2 (n-1) 4 : ℚ) = ((2*n-1).factorial : ℚ) * coeff (2*n-1) S := by
  have hs : derivative S = C ^ 4 := hf.1
  rw [wpCoeff (r := 2) hf, ← hs, coeff_derivative, show 2*n-1 = 2*(n-1)+1 by omega,
      Nat.factorial_succ]
  push_cast
  ring

-- The row modulo m depends only on the exponent modulo m.
theorem wpReduce (r n : ℕ) {m k l : ℕ} (hk : k ≡ l [MOD m]) :
    wpRow r n k ≡ wpRow r n l [ZMOD (m : ℤ)] := by
  induction n generalizing k l with
  | zero => simp only [wpRow, Int.ModEq.refl]
  | succ n ih =>
    rw [wpRow, wpRow]
    exact (Int.natCast_modEq_iff.mpr hk).mul
      (((Int.natCast_modEq_iff.mpr ((hk.add_right r).add_right 1)).mul
        (ih (((hk.add_right r).add_right r).add_right 2))).sub
        ((Int.natCast_modEq_iff.mpr (hk.add_right r)).mul
        (ih ((hk.add_right r).add_right r))))

-- A scalar relation on one complete row is preserved by every subsequent step.
theorem wpPropagate {r b h m : ℕ} {g : ℤ} (hm : 0 < m)
    (seed : ∀ k : Fin m, wpRow r (b+h) k.val ≡ g * wpRow r b k.val [ZMOD (m : ℤ)])
    (n : ℕ) (hn : b ≤ n) (k : ℕ) :
    wpRow r (n+h) k ≡ g * wpRow r n k [ZMOD (m : ℤ)] := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    have hk := Nat.mod_modEq k m
    exact (wpReduce r _ hk).symm.trans
      ((seed ⟨k%m, Nat.mod_lt k hm⟩).trans ((wpReduce r _ hk).mul_left g))
  | succ n _ ih =>
    rw [Nat.succ_add, wpRow, wpRow]
    refine Int.ModEq.trans (Int.ModEq.mul_left (k : ℤ)
      (((ih (k+r+r+2)).mul_left ((k+r+1 : ℕ) : ℤ)).sub
        ((ih (k+r+r)).mul_left ((k+r : ℕ) : ℤ)))) ?_
    apply congrArg (fun z : ℤ => z % (m : ℤ))
    ring

theorem wpTimes {x : ℕ → ℤ} {i m h : ℕ} {g : ℤ}
    (step : ∀ n, i ≤ n → x (n+h) ≡ g * x n [ZMOD (m : ℤ)])
    (n : ℕ) (hn : i ≤ n) (t : ℕ) :
    x (n+h*t) ≡ g^t * x n [ZMOD (m : ℤ)] := by
  induction t with
  | zero => simp only [Nat.mul_zero, Nat.add_zero, pow_zero, one_mul, Int.ModEq.refl]
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ', mul_assoc]
    exact (step _ (by omega)).trans (ih.mul_left g)

-- Move the comparison past N by adding sufficiently many full periods.
theorem wpPullback {x : ℕ → ℤ} {i m P d N : ℕ}
    (hp : 0 < P) (per : ∀ n, i ≤ n → x (n+P) ≡ x n [ZMOD (m : ℤ)])
    (late : ∀ n, N ≤ n → x (n+d) ≡ x n [ZMOD (m : ℤ)])
    (n : ℕ) (hn : i ≤ n) : x (n+d) ≡ x n [ZMOD (m : ℤ)] := by
  have move (j : ℕ) (hj : i ≤ j) : x (j+P*N) ≡ x j [ZMOD (m : ℤ)] := by
    have st : ∀ a, i ≤ a → x (a+P) ≡ 1 * x a [ZMOD (m : ℤ)] := by
      simpa only [one_mul] using per
    simpa only [one_pow, one_mul] using wpTimes st j hj N
  have big : N ≤ P*N := Nat.le_mul_of_pos_left _ hp
  have h := late (n+P*N) (by omega)
  rw [Nat.add_right_comm] at h
  exact (move (n+d) (by omega)).symm.trans (h.trans (move n hn))

def wpSample (r k h : ℕ) (g : ℤ) (j : ℕ) : ℤ :=
  g ^ (j / h) * wpRow r (1 + j % h) k

theorem wpSampleEq {x : ℕ → ℤ} {r k off i m h : ℕ} {g : ℤ}
    (hx : ∀ n, x (off+n) = wpRow r n k) (hi : i ≤ off+1)
    (step : ∀ n, i ≤ n → x (n+h) ≡ g * x n [ZMOD (m : ℤ)]) (j : ℕ) :
    x (off+1+j) ≡ wpSample r k h g j [ZMOD (m : ℤ)] := by
  have e := wpTimes step (off+(1+j%h)) (by omega) (j/h)
  rw [hx (1+j%h), Nat.add_assoc, Nat.add_assoc, Nat.mod_add_div, ← Nat.add_assoc] at e
  exact e

def wpMatch (r k h : ℕ) (g : ℤ) (m d j : ℕ) : Prop :=
  wpSample r k h g (j+d) ≡ wpSample r k h g j [ZMOD (m : ℤ)]

instance wpMatchDec (r k h : ℕ) (g : ℤ) (m d j : ℕ) :
    Decidable (wpMatch r k h g m d j) := by
  unfold wpMatch
  infer_instance

def wpColumn (r k off n : ℕ) : ℤ := wpRow r (n-off) k

theorem wpCriterion (r k off m P i h t : ℕ) (g : ℤ)
    (hm : 0 < m) (hp : 0 < P) (hi : off ≤ i) (hi' : i ≤ off+1)
    (ht : P = h*t) (hg : g^t ≡ 1 [ZMOD (m : ℤ)])
    (seed : ∀ j : Fin m, wpRow r (1+h) j.val ≡ g * wpRow r 1 j.val [ZMOD (m : ℤ)])
    (first : i = off → wpRow r h k ≡ g * wpRow r 0 k [ZMOD (m : ℤ)])
    (sep : ∀ d : Fin P, 0 < d.val → ¬ (wpMatch r k h g m d.val 0 ∧
        wpMatch r k h g m d.val 1 ∧ wpMatch r k h g m d.val 2)) :
    balaLeastPer (wpColumn r k off) m P i := by
  have hx (n : ℕ) : wpColumn r k off (off+n) = wpRow r n k := by
    simp [wpColumn]
  have step (n : ℕ) (hn : i ≤ n) :
      wpColumn r k off (n+h) ≡ g * wpColumn r k off n [ZMOD (m : ℤ)] := by
    unfold wpColumn
    rw [show n+h-off = n-off+h by omega]
    by_cases hz : n = off
    · rw [hz, Nat.sub_self, Nat.zero_add]
      exact first (by omega)
    exact wpPropagate (b := 1) (h := h) hm seed (n-off) (by omega) k
  have per (n : ℕ) (hn : i ≤ n) :
      wpColumn r k off (n+P) ≡ wpColumn r k off n [ZMOD (m : ℤ)] := by
    rw [ht]
    apply (wpTimes step n hn t).trans
    simpa only [one_mul] using hg.mul_right (wpColumn r k off n)
  refine ⟨per, ?_⟩
  rintro d hd hdP ⟨N, late⟩
  have agree (j : ℕ) : wpMatch r k h g m d j := by
    have he := wpPullback hp per late (off+1+j) (by omega)
    rw [Nat.add_assoc (off+1) j d] at he
    exact (wpSampleEq hx hi' step (j+d)).symm.trans
      (he.trans (wpSampleEq hx hi' step j))
  exact sep ⟨d, hdP⟩ hd ⟨agree 0, agree 1, agree 2⟩

theorem wpPeriod24Mod7 :
    balaLeastPer (wpColumn 2 4 1) 7 18 1 := by
  apply wpCriterion 2 4 1 7 18 1 3 6 3 <;> decide +kernel

theorem wpPeriod21Mod10 :
    balaLeastPer (wpColumn 2 1 0) 10 8 0 := by
  apply wpCriterion 2 1 0 10 8 0 2 4 3 <;> decide +kernel

theorem wpPeriod21Mod9 :
    balaLeastPer (wpColumn 2 1 0) 9 3 1 := by
  apply wpCriterion 2 1 0 9 3 1 3 1 1 <;> decide +kernel

theorem wpPeriod21Mod13 :
    balaLeastPer (wpColumn 2 1 0) 13 72 0 := by
  apply wpCriterion 2 1 0 13 72 0 6 12 7 <;> decide +kernel

theorem wpPeriod22Mod11 :
    balaLeastPer (wpColumn 2 2 0) 11 25 1 := by
  apply wpCriterion 2 2 0 11 25 1 5 5 5 <;> decide +kernel

theorem wpPeriod23Mod11 :
    balaLeastPer (wpColumn 2 3 0) 11 25 1 := by
  apply wpCriterion 2 3 0 11 25 1 5 5 5 <;> decide +kernel

theorem wpPeriod61Mod13 :
    balaLeastPer (wpColumn 6 1 0) 13 72 0 := by
  apply wpCriterion 6 1 0 13 72 0 6 12 6 <;> decide +kernel

theorem wpFixed (r k m b h : ℕ) (c : ℤ) (hm : 0 < m) (hh : 0 < h)
    (seed : ∀ j : Fin m, wpRow r (b+h) j.val ≡ 1 * wpRow r b j.val [ZMOD (m : ℤ)])
    (block : ∀ j : Fin h, wpRow r (b+j.val) k ≡ c [ZMOD (m : ℤ)])
    (n : ℕ) (hn : b ≤ n) : wpRow r n k ≡ c [ZMOD (m : ℤ)] := by
  have step (a : ℕ) (ha : b ≤ a) :
      wpRow r (a+h) k ≡ 1 * wpRow r a k [ZMOD (m : ℤ)] :=
    wpPropagate (b := b) (h := h) hm seed a ha k
  have e := wpTimes (x := fun a => wpRow r a k) step (b+(n-b)%h) (by omega) ((n-b)/h)
  rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hn, one_pow, one_mul] at e
  exact e.trans (block ⟨(n-b)%h, Nat.mod_lt _ hh⟩)

theorem wpOne (n : ℕ) : wpColumn 2 1 0 n ≡ 1 [ZMOD 12] := by
  match n with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | j+2 =>
    exact wpFixed 2 1 12 2 2 1 (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (j+2) (by omega)

theorem wpThree (n : ℕ) (hn : 1 ≤ n) : wpColumn 2 3 0 n ≡ 3 [ZMOD 9] := by
  exact wpFixed 2 3 9 1 3 3 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) n hn

theorem wishpool_solution : wishpool_target_prop := by
  intro S4 C4 S8 C8 hf4 hf8
  refine ⟨wpColumn 2 4 1, wpColumn 2 1 0, wpColumn 2 2 0, wpColumn 2 3 0, wpColumn 6 1 0,
    wpOdd hf4, ?_, ?_, ?_, ?_, wpPeriod24Mod7, wpPeriod21Mod10, wpPeriod21Mod9,
    wpPeriod21Mod13, wpPeriod22Mod11, wpPeriod23Mod11, wpPeriod61Mod13, wpOne, wpThree⟩
  · intro n
    simpa only [wpColumn, Nat.sub_zero, pow_one] using wpCoeff (r := 2) hf4 n 1
  · intro n
    exact wpCoeff (r := 2) hf4 n 2
  · intro n
    exact wpCoeff (r := 2) hf4 n 3
  · intro n
    simpa only [wpColumn, Nat.sub_zero, pow_one] using wpCoeff (r := 6) hf8 n 1
